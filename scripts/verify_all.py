#!/usr/bin/env python3
"""
Standalone integrity, rational certificate, and TCB audit for linnik-goldbach-k3-grh-eh.

Checks:
  1. Independently verifies all exact rational margins and all 13 x 512 Collatz-Wielandt
     row & pressure inequalities in `scripts/cw_certificate.json` using pure `Fraction`.
  2. Verifies the 4-divisor (`d in {1, 3, 5, 7}`) congruence minimums exactly.
  3. Scans ALL `.lean` files under `lean/` and under the vendored GRH sources
     `Migrated/lsernau/grh-lean/grh_show_term/src/` for zero forbidden TCB tokens
     (`sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, `@[extern]`)
     and complete self-contained import closure over Mathlib.
  4. Verifies exact SHA-256 digests of all 5 route entry files against
     `tasks/verified-closure-manifest.json`, the EH-only corollary entry and the vendored
     GRH entry against `tasks/eh-only-closure.json`, and checks `tasks/linnik-k3-grh-eh.json`.
  5. Optional `--lean`: runs `lake build VerifyAll Audit`, re-elaborates `lean/VerifyAll.lean`
     and `lean/Audit.lean` with `lake env lean`, and audits every `#print axioms` line.
     `--lean-threads` sets `LEAN_NUM_THREADS`, which bounds Lake's parallel build jobs.
"""

import argparse
import hashlib
import json
import os
import re
import subprocess
from collections import Counter
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = ROOT / "lean"
GRH_SRC_DIR = ROOT / "Migrated" / "lsernau" / "grh-lean" / "grh_show_term" / "src"
SOURCE_DIRS = (LEAN_DIR, GRH_SRC_DIR)
MANIFEST_PATH = ROOT / "tasks" / "verified-closure-manifest.json"
EH_ONLY_MANIFEST_PATH = ROOT / "tasks" / "eh-only-closure.json"

FORBIDDEN_PATTERNS = [
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("axiom_decl", re.compile(r"^\s*(?:private\s+|protected\s+)?axiom\b", re.M)),
    ("unsafe", re.compile(r"\bunsafe\b")),
    ("implemented_by", re.compile(r"implemented_by")),
    ("extern_attr", re.compile(r"@\[\s*extern\b")),
]

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
# Pin the per-file coverage documented in REPRODUCTION.md. The two audits overlap.
AUDIT_COUNTS = {"lean/VerifyAll.lean": 16, "lean/Audit.lean": 23}


def require(condition, message):
    # Verification must run even under python -O or PYTHONOPTIMIZE.
    if not condition:
        raise ValueError(message)


def strip_lean_comments_and_strings(src: str) -> str:
    out = []
    i = 0
    n = len(src)
    block_depth = 0
    in_str = False
    while i < n:
        if block_depth > 0:
            if src[i : i + 2] == "/-":
                block_depth += 1
                i += 2
            elif src[i : i + 2] == "-/":
                block_depth -= 1
                i += 2
            else:
                if src[i] == "\n":
                    out.append("\n")
                i += 1
        elif in_str:
            if src[i] == "\\" and i + 1 < n:
                i += 2
            elif src[i] == '"':
                in_str = False
                i += 1
            else:
                i += 1
        else:
            if src[i : i + 2] == "/-":
                block_depth = 1
                i += 2
            elif src[i : i + 2] == "--":
                while i < n and src[i] != "\n":
                    i += 1
            elif src[i] == '"':
                in_str = True
                i += 1
            else:
                out.append(src[i])
                i += 1
    return "".join(out)


def check_rational_margins():
    s4 = Fraction(1) + Fraction(1, 4) + Fraction(1, 3) * Fraction(3, 16) + Fraction(1, 5) * Fraction(1, 9)
    require(s4 == Fraction(961, 720), f"Unexpected 4-divisor sum: {s4}")
    main_lb = s4 * Fraction(6601, 10000)
    require(main_lb > Fraction(881, 1000), f"Main floor failed: {float(main_lb)}")

    pair_ceil = Fraction(6602, 10000) * Fraction(1952, 1000) + (Fraction(1) - Fraction(4999, 10000)) / 2 * Fraction(694, 1000)
    require(pair_ceil < Fraction(1463, 1000), f"Pair energy ceiling failed: {float(pair_ceil)}")

    H_dil = (Fraction(1) + Fraction(1, 10000)) * Fraction(59, 100)
    require(H_dil < Fraction(5901, 10000), f"Dilated radius failed: {float(H_dil)}")

    eps = Fraction(1, 5000)
    net = 2 * ((Fraction(881, 1000) - eps) - 2 * eps - Fraction(5901, 10000) * (Fraction(1463, 1000) + eps)) - eps
    require(net > Fraction(31, 1000), f"Net margin failed: {float(net)}")
    print(f"[PASS] Rational margins: main={float(main_lb):.6f} > 0.881, pair={float(pair_ceil):.6f} < 1.463, net_r3_coeff={float(net - Fraction(1, 1000)):.6f} > 0.030")


def check_four_divisors():
    specs = [(1, 1, Fraction(1, 1)), (3, 2, Fraction(1, 4)), (5, 4, Fraction(3, 16)), (7, 3, Fraction(1, 9))]
    for d, o, expected in specs:
        require(pow(2, o, d) == (0 if d == 1 else 1), f"Invalid order {o} for divisor {d}")
        pows = [pow(2, j, d) for j in range(o)]
        cnt = [0] * d
        for a in pows:
            for b in pows:
                for c in pows:
                    cnt[(a + b + c) % d] += 1
        actual = Fraction(min(cnt), o**3)
        require(actual >= expected, f"Divisor {d}: {actual} < {expected}")
    print("[PASS] Four-divisor congruence floors verified for d in {1, 3, 5, 7}")


def check_cw_certificate():
    cert = json.loads((ROOT / "scripts" / "cw_certificate.json").read_text(encoding="utf-8"))
    total_rows = verify_cw_witnesses(cert)
    print(f"[PASS] Exact rational Collatz-Wielandt certificate: 13 angles, {total_rows} rows, all pressures verified")


def verify_cw_witnesses(cert):
    N = cert["N"]
    angles = cert["angles"]
    require(type(N) is int and N == 512 and cert["M"] == 24 and len(angles) == 13,
            "Expected a 512 x 24 certificate with 13 angles")
    indices = [ang.get("j") for ang in angles]
    require(all(type(j) is int for j in indices) and sorted(indices) == list(range(13)),
            f"Expected angle indices 0..12 exactly once, got {indices}")
    # Keep the pressure target fixed even if a regenerated JSON file changes
    # both its parameters and its claimed exponents consistently.
    r0 = Fraction(cert["r0_clean"])
    log2_hi = Fraction(cert["log2_hi"])
    a_rate = Fraction(cert["a_rate"])
    require(r0 == Fraction(29247623, 50000000) and log2_hi == Fraction(13863, 20000)
            and a_rate == Fraction(67, 200), "Pressure parameters differ from CWCertData")

    total_rows = 0
    for ang in angles:
        j = ang["j"]
        for field in ("w_scale", "mu_scale", "mu_int", "tau_num", "tau_den", "s_lo_num", "s_lo_den"):
            require(type(ang.get(field)) is int and ang[field] > 0,
                    f"Angle {j}: expected a positive integer for {field}")
        # CWCertData.checkRows cancels the common scale, and checkPressure
        # interprets muInt / 10^6 and tauNum / 100.
        require(ang["w_scale"] == ang["mu_scale"] == 10**6,
                f"Angle {j}: expected w_scale = mu_scale = 1000000")
        require(ang["tau_den"] == 100, f"Angle {j}: expected tau_den = 100")
        W = ang["W_int"]
        H = ang["h_int"]
        mu = ang["mu_int"]
        require(len(W) == N and len(H) == N, f"Angle {j}: incorrect certificate vector length")
        for i in range(N):
            require(type(W[i]) is int and W[i] > 0 and type(H[i]) is int and H[i] > 0,
                    f"Angle {j}: expected positive integer weight and witness at row {i}")
        for i in range(N):
            i0 = i // 2
            i1 = i0 + N // 2
            require(W[i0] * H[i0] + W[i1] * H[i1] <= 2 * mu * H[i],
                    f"Angle {j}: Collatz-Wielandt bound failed at row {i}")
            total_rows += 1
        tau = Fraction(ang["tau_num"], ang["tau_den"])
        s_lo = tau * r0 - a_rate * log2_hi
        require(Fraction(ang["s_lo_num"], ang["s_lo_den"]) == s_lo,
                f"Angle {j}: inconsistent s_lo, expected {s_lo}")
        # Match the generator's downward rounding before Lean's degree-8 test.
        s = Fraction(s_lo.numerator * 10**6 // s_lo.denominator, 10**6)
        require(s > 0, f"Angle {j}: nonpositive rounded pressure exponent")
        acc = Fraction(0)
        term = Fraction(1)
        for k in range(9):
            acc += term
            term = term * s / (k + 1)
        require(Fraction(mu, ang["mu_scale"]) <= acc,
                f"Angle {j}: pressure bound failed at rounded exponent {s}")
    return total_rows


def check_lean_closure_and_sha():
    lean_files = []
    local_mods = set()
    for src in SOURCE_DIRS:
        files = sorted(src.rglob("*.lean"))
        lean_files.extend(files)
        local_mods |= {str(p.relative_to(src))[:-5].replace(os.sep, ".") for p in files}
    total_lines = 0
    total_bytes = 0
    tcb_hits = []
    external_imports = []

    for p in lean_files:
        rel = str(p.relative_to(ROOT))
        raw = p.read_bytes()
        total_bytes += len(raw)
        txt = raw.decode("utf-8")
        total_lines += txt.count("\n") + (0 if txt.endswith("\n") else 1)
        code = strip_lean_comments_and_strings(txt)
        for label, pat in FORBIDDEN_PATTERNS:
            if pat.search(code):
                tcb_hits.append((rel, label))
        for imp in re.findall(r"^\s*import\s+([A-Za-z0-9_.']+)", code, re.M):
            if imp == "Mathlib" or imp.startswith(("Mathlib.", "Init.", "Std.", "Lean.")):
                continue
            if imp not in local_mods:
                external_imports.append((rel, imp))

    require(not tcb_hits, f"Forbidden TCB tokens found: {tcb_hits}")
    require(not external_imports, f"Unresolved external imports: {external_imports}")
    print(f"[PASS] Full Lean closure: {len(lean_files)} files ({total_lines:,} lines, {total_bytes:,} bytes), 0 forbidden tokens, 0 external imports")

    manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    require(len(manifest) == 5, f"Expected 5 proved entries in manifest, found {len(manifest)}")
    for entry in manifest:
        entry_path = ROOT / entry["entry_file"]
        require(entry_path.exists(), f"Missing entry file: {entry_path}")
        actual = hashlib.sha256(entry_path.read_bytes()).hexdigest()
        require(actual == entry["entry_sha256"],
                f"SHA mismatch for {entry['id']}: {actual} != {entry['entry_sha256']}")
    print(f"[PASS] Verified {len(manifest)}/{len(manifest)} route entry SHA-256 digests against verified-closure-manifest.json")

    eh_manifest = json.loads(EH_ONLY_MANIFEST_PATH.read_text(encoding="utf-8"))
    for entry in eh_manifest:
        entry_path = ROOT / entry["entry_file"]
        require(entry_path.exists(), f"Missing entry file: {entry_path}")
        actual = hashlib.sha256(entry_path.read_bytes()).hexdigest()
        require(actual == entry["entry_sha256"],
                f"SHA mismatch for {entry['id']}: {actual} != {entry['entry_sha256']}")
        grh_path = ROOT / entry["grh_entry"]
        require(grh_path.exists(), f"Missing GRH entry file: {grh_path}")
        actual_grh = hashlib.sha256(grh_path.read_bytes()).hexdigest()
        require(actual_grh == entry["grh_entry_sha256"],
                f"SHA mismatch for {entry['grh_entry']}: {actual_grh} != {entry['grh_entry_sha256']}")
    print(f"[PASS] Verified {len(eh_manifest)}/{len(eh_manifest)} EH-only closure digests against eh-only-closure.json")


def check_tasks_json():
    data = json.loads((ROOT / "tasks" / "linnik-k3-grh-eh.json").read_text(encoding="utf-8"))
    require(data["desk"] == "goldbach" and len(data["tasks"]) == 5, "Expected 5 Goldbach tasks")
    for t in data["tasks"]:
        require(t["id"].startswith("L-goldbach-linnik-k3-"), f"Unexpected task ID: {t['id']}")
        require(t["route_id"] == "linnik-k3-grh-eh", f"Unexpected route for {t['id']}")
        require("open " not in t["statement"], f"Unexpected open directive in {t['id']}")
    print("[PASS] Task manifest: 5 coarse-grained tasks verified")


def check_axiom_output(target, output):
    source = strip_lean_comments_and_strings((ROOT / target).read_text(encoding="utf-8"))
    names = re.findall(r"^[ \t]*#print[ \t]+axioms[ \t]+(\S+)[ \t]*$", source, re.M)
    require(len(names) == len(set(names)) == AUDIT_COUNTS[target],
            f"{target}: expected {AUDIT_COUNTS[target]} distinct #print axioms directives")

    expected = Counter(names)
    observed = Counter()
    for match in re.finditer(r"^'([^'\r\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|"
                             r"does not depend on any axioms)[ \t]*$", output, re.M):
        name, ax_str = match.groups()
        observed[name] += 1
        axioms = {a.strip() for a in (ax_str or "").split(",") if a.strip()}
        extra = axioms - ALLOWED_AXIOMS
        require(not extra, f"Disallowed axioms on {name}: {sorted(extra)}")
    require(observed == expected,
            f"{target}: missing {sorted((expected - observed).elements())}, "
            f"unexpected or duplicate {sorted((observed - expected).elements())}")
    return len(names)


def check_lean_build(threads=None):
    env = dict(os.environ)
    if threads:
        env["LEAN_NUM_THREADS"] = str(threads)
    build_cmd = ["lake", "build", "VerifyAll", "Audit"]
    print("[Lean] Running `" + " ".join(build_cmd) + "` (LEAN_NUM_THREADS=%s) ..." % env.get("LEAN_NUM_THREADS", "default"))
    p = subprocess.run(build_cmd, cwd=ROOT, capture_output=True, text=True, encoding="utf-8", errors="replace", env=env)
    output = (p.stdout or "") + "\n" + (p.stderr or "")
    print(output)
    require(p.returncode == 0, f"{' '.join(build_cmd)} failed with exit code {p.returncode}")

    checked = 0
    # `lake build` does not replay `#print axioms` output for up-to-date targets, so the two audit
    # files are re-elaborated from source with `lake env lean`, which always prints it.
    for target in AUDIT_COUNTS:
        print(f"[Lean] Auditing `{target}` with `lake env lean` ...")
        q = subprocess.run(["lake", "env", "lean", target], cwd=ROOT, capture_output=True, text=True,
                           encoding="utf-8", errors="replace", env=env)
        audit_output = (q.stdout or "") + "\n" + (q.stderr or "")
        print(audit_output)
        require(q.returncode == 0, f"lake env lean {target} failed with exit code {q.returncode}")
        checked += check_axiom_output(target, audit_output)
    print(f"[PASS] Lean kernel build and audit: all {checked} printed theorems depend strictly on standard axioms")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--lean", action="store_true",
                    help="Also run `lake build VerifyAll Audit`, re-elaborate both audit files with `lake env lean`, and check #print axioms")
    ap.add_argument("--lean-threads", type=int, default=None,
                    help="value for the LEAN_NUM_THREADS environment variable (bounds Lake's parallel build jobs)")
    args = ap.parse_args()
    check_rational_margins()
    check_four_divisors()
    check_cw_certificate()
    check_lean_closure_and_sha()
    check_tasks_json()
    if args.lean:
        check_lean_build(threads=args.lean_threads)
    print("ALL VERIFICATION CHECKS PASSED.")


if __name__ == "__main__":
    main()
