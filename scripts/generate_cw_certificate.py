#!/usr/bin/env python3
"""
Exact outward-rounded Collatz-Wielandt certificate generator and verifier for:
  Linnik-Goldbach K = 3 under GRH + Elliott-Halberstam.

Parameters:
  - Regular M-gon with M = 24 (13 non-conjugate angles theta_j = 2*pi*j/24, j = 0..12)
  - Circumradius H0 = 59/100 = 0.59, inradius r0 = H0 * cos(pi/24)
  - Decay rate a = 67/200 = 0.335 > 1/3
  - Period-1 doubling transfer operator on N = 2^B = 512 equal cells on [0, 1)

Every inequality verified in exact integer / rational arithmetic (zero float trust
in the verification phase):
  1. For each cell i in {0..N-1}, the two inverse branches of doubling u -> 2u mod 1
     lie in input cells i0 = i // 2 and i1 = i // 2 + N // 2, each of angular radius
     pi / (2N) around its midpoint (when mapping cell i of length 1/N back by 1/2,
     each preimage half-cell has length 1/(2N), so angle radius pi/(2N) in radians!).
     We conservatively use full-cell radius pi / N on input cell centers.
  2. For each angle j = 0..12, we find rational tilt tau_j = p_j / 1000, rational upper
     eigenvalue mu_j = mu_num_j / 10^6, and positive integer step vector h_j[0..N-1]
     such that:
       (a) For every cell i in 0..N-1:
             (w_upper(i0) * h[i0] + w_upper(i1) * h[i1]) <= 2 * mu_j * h[i]
           where w_upper(k) is a rigorous rational upper bound on
             sup_{u in cell k} exp(tau_j * cos(2*pi*u - theta_j)).
       (b) Pressure inequality:
             mu_j <= exp(tau_j * r0_lower - a * log2_upper)
           verified via exact rational lower Taylor sum of exp(s) on s > 0.

Also emits:
  - scripts/cw_certificate.json (human-readable exact rational certificate)
  - lean/LinnikK3/CWCertData.lean (zero-Mathlib Lean 4.36.0 pure-kernel checker)
"""

import json
import math
from fractions import Fraction
from pathlib import Path


# Rigorous rational brackets (elementary Taylor / Machin / atanh bounds):
# 3.14159265358 < pi < 3.14159265359
PI_LO = Fraction(314159265358, 10**11)
PI_HI = Fraction(314159265359, 10**11)
# log(2) = 2 * atanh(1/3) < 0.69314718056 < 69315/100000
LOG2_HI = Fraction(69315, 100000)


def cos_bounds_rad(x_lo: Fraction, x_hi: Fraction, terms: int = 12):
    """Rigorous rational (lo, hi) enclosing cos(x) for x in [x_lo, x_hi]."""
    # Reduce modulo 2*pi using exact PI_LO/PI_HI or directly via Taylor on [-2*pi, 2*pi]
    # Note: for |x| <= 7, 12 terms gives remainder <= 7^24 / 24! < 4e-4; use 18 terms -> < 1e-13!
    assert abs(x_lo) <= 8 and abs(x_hi) <= 8
    # Since |cos'(t)| <= 1, cos(x) for x in [x_lo, x_hi] lies within [cos(x_mid) - rad, cos(x_mid) + rad]
    x_mid = (x_lo + x_hi) / 2
    rad = (x_hi - x_lo) / 2
    # Evaluate Taylor series of cos(x_mid) with 18 terms (order 36)
    s = Fraction(0)
    x2 = x_mid * x_mid
    term = Fraction(1)
    for k in range(18):
        s += term
        term = -term * x2 / ((2 * k + 1) * (2 * k + 2))
    rem = abs(term)
    # Verify remaining series is strictly bounded by |term| (valid whenever x^2 < (2*18+1)*(2*18+2) = 1406, huge!)
    assert x2 < 100
    lo = s - rem - rad
    hi = s + rem + rad
    return max(Fraction(-1), lo), min(Fraction(1), hi)


def exp_upper_rat(x_hi: Fraction) -> Fraction:
    """Rigorous rational upper bound on exp(x) for x <= x_hi (|x_hi| <= 8)."""
    # Split x_hi = m + r where m = round(x_hi) or just evaluate at x_hi/16 and raise to 16th power!
    # Using halving k=4 (divide by 16): |y| <= 0.5, degree-10 Taylor has remainder <= 2 * 0.5^11 / 11! < 3e-11
    y = x_hi / 16
    assert abs(y) <= Fraction(1, 2)
    s = Fraction(0)
    term = Fraction(1)
    for k in range(11):
        s += term
        term = term * y / (k + 1)
    # Remainder for |y| <= 1/2: |sum_{k>=11} y^k/k!| <= 2 * |y|^11 / 11!
    rem = 2 * abs(term)
    e_y_hi = s + rem
    assert e_y_hi > 0
    val = e_y_hi ** 16
    return val


def exp_lower_pos_rat(s_lo: Fraction) -> Fraction:
    """Rigorous rational lower bound on exp(s) for s >= s_lo >= 0."""
    assert s_lo >= 0
    # Every term s_lo^k / k! >= 0, so any partial sum is a rigorous lower bound!
    acc = Fraction(0)
    term = Fraction(1)
    for k in range(20):
        acc += term
        term = term * s_lo / (k + 1)
    return acc


def ceil_scale(q: Fraction, scale: int) -> int:
    num = q.numerator * scale
    den = q.denominator
    return (num + den - 1) // den


def floor_scale(q: Fraction, scale: int) -> int:
    num = q.numerator * scale
    den = q.denominator
    return num // den


def main():
    M = 24
    B = 9
    N = 1 << B  # 512 cells
    H0 = Fraction(59, 100)
    a_rate = Fraction(67, 200)
    W_SCALE = 10**6   # integer scale for upper branch weights w_upper[k]
    MU_SCALE = 10**6  # integer scale for eigenvalue upper bound mu_j
    H_SCALE = 10**6   # integer scale for positive step vector h[i]

    # Rigorous lower bound on r0 = H0 * cos(pi / 24):
    cos_p24_lo, _ = cos_bounds_rad(PI_LO / M, PI_HI / M)
    r0_lo = H0 * cos_p24_lo
    # Round r0_lo slightly down to a clean rational (scale 10^8)
    r0_clean = Fraction(floor_scale(r0_lo, 10**8), 10**8)
    assert r0_clean <= r0_lo
    print(f"Rigorous r0_clean = {r0_clean} ({float(r0_clean):.8f}) <= H0*cos(pi/{M})")

    cert_angles = []
    min_proven_gamma = 1e9

    for j in range(M // 2 + 1):
        theta_f = 2.0 * math.pi * j / M
        # 1. Float search for optimal tilt tau (multiples of 1/100) and eigenvector h
        best_tau_num = 100
        best_margin = -1e9
        best_h_vec = None
        for tau_num in range(60, 420, 5):
            tau_f = tau_num / 100.0
            ang_f = 2.0 * math.pi * ( [i + 0.5 for i in range(N)] ) if False else [2.0 * math.pi * (i + 0.5) / N for i in range(N)]
            cushion = tau_f * math.pi / N
            w_f = [math.exp(tau_f * math.cos(a - theta_f) + cushion) for a in ang_f]
            h = [1.0] * N
            for _ in range(70):
                h_new = [0.5 * (w_f[i // 2] * h[i // 2] + w_f[i // 2 + N // 2] * h[i // 2 + N // 2]) for i in range(N)]
                mean_h = sum(h_new) / N
                h = [x / mean_h for x in h_new]
            rho = max(0.5 * (w_f[i // 2] * h[i // 2] + w_f[i // 2 + N // 2] * h[i // 2 + N // 2]) / h[i] for i in range(N))
            rate = (tau_f * float(r0_clean) - math.log(rho)) / math.log(2.0)
            if rate > best_margin:
                best_margin = rate
                best_tau_num = tau_num
                best_h_vec = h

        tau_q = Fraction(best_tau_num, 100)

        # 2. Compute RIGOROUS rational upper weights W_int[k] >= W_SCALE * sup_{u in [k/N, (k+1)/N]} exp(tau * cos(2*pi*u - 2*pi*j/M))
        W_int = []
        for k in range(N):
            # Exact angle interval for 2*pi*u - 2*pi*j/M as u ranges over [k/N, (k+1)/N]
            # Wait: 2*pi*(u - j/M) where u - j/M in [k/N - j/M, (k+1)/N - j/M]
            d_lo = Fraction(k, N) - Fraction(j, M)
            d_hi = Fraction(k + 1, N) - Fraction(j, M)
            # Reduce both by integers so interval lies in [-1, 1]
            shift = math.floor(float(d_lo) + 0.5)
            d_lo -= shift
            d_hi -= shift
            # Bounds on 2*pi*d for d in [d_lo, d_hi]:
            cand = [2 * PI_LO * d_lo, 2 * PI_HI * d_lo, 2 * PI_LO * d_hi, 2 * PI_HI * d_hi]
            x_lo, x_hi = min(cand), max(cand)
            _, c_hi = cos_bounds_rad(x_lo, x_hi)
            # Upper bound on exp(tau * c_hi)
            w_hi = exp_upper_rat(tau_q * c_hi)
            W_int.append(ceil_scale(w_hi, W_SCALE))

        # 3. Quantize positive integer eigenvector h_int[i] (all >= 1) and refine using W_int directly!
        h_f = list(best_h_vec)
        for _ in range(40):
            h_new = [0.5 * (W_int[i // 2] * h_f[i // 2] + W_int[i // 2 + N // 2] * h_f[i // 2 + N // 2]) / W_SCALE for i in range(N)]
            mean_h = sum(h_new) / N
            h_f = [x / mean_h for x in h_new]
        h_int = [max(1, int(round(x * H_SCALE))) for x in h_f]

        # 4. Exact integer Collatz-Wielandt upper bound:
        #    We need: W_int[i0]*h_int[i0] + W_int[i1]*h_int[i1] <= 2 * (MU_int / MU_SCALE) * W_SCALE * h_int[i]
        #    Since W_SCALE == MU_SCALE == 10^6, this is:
        #      W_int[i0]*h_int[i0] + W_int[i1]*h_int[i1] <= 2 * MU_int * h_int[i]
        assert W_SCALE == MU_SCALE
        max_ratio = Fraction(0)
        for i in range(N):
            i0 = i // 2
            i1 = i0 + (N // 2)
            lhs = W_int[i0] * h_int[i0] + W_int[i1] * h_int[i1]
            r_i = Fraction(lhs, 2 * h_int[i])
            if r_i > max_ratio:
                max_ratio = r_i
        MU_int = ceil_scale(max_ratio, 1)  # integer >= max_ratio

        # Verify ALL N rows strictly in exact integer arithmetic!
        for i in range(N):
            i0 = i // 2
            i1 = i0 + (N // 2)
            assert h_int[i] > 0
            assert W_int[i0] * h_int[i0] + W_int[i1] * h_int[i1] <= 2 * MU_int * h_int[i]

        # 5. Verify EXACT pressure inequality:
        #    mu_q = MU_int / MU_SCALE <= exp(tau_q * r0_clean - a_rate * LOG2_HI)
        mu_q = Fraction(MU_int, MU_SCALE)
        s_lo = tau_q * r0_clean - a_rate * LOG2_HI
        assert s_lo > 0, f"Angle {j}: s_lo = {s_lo} <= 0!"
        exp_s_lo = exp_lower_pos_rat(s_lo)
        assert mu_q <= exp_s_lo, f"Angle {j}: mu_q={float(mu_q)} > exp_s_lo={float(exp_s_lo)}"

        proven_gamma = (float(tau_q * r0_clean) - math.log(float(mu_q))) / float(LOG2_HI)
        if proven_gamma < min_proven_gamma:
            min_proven_gamma = proven_gamma
        print(
            f"  j={j:2d}/{M//2}: tau={float(tau_q):.2f}, MU_int={MU_int}, "
            f"mu={float(mu_q):.6f} <= exp_lo={float(exp_s_lo):.6f} "
            f"(slack={float(exp_s_lo - mu_q):+.6f}, proven gamma >= {proven_gamma:.6f})"
        )

        cert_angles.append({
            "j": j,
            "tau_num": best_tau_num,
            "tau_den": 100,
            "mu_int": MU_int,
            "mu_scale": MU_SCALE,
            "w_scale": W_SCALE,
            "s_lo_num": s_lo.numerator,
            "s_lo_den": s_lo.denominator,
            "W_int": W_int,
            "h_int": h_int,
        })

    print(f"\nALL {len(cert_angles)} ANGLES STRICTLY VERIFIED IN EXACT RATIONAL ARITHMETIC!")
    print(f"Minimum proven decay exponent gamma >= {min_proven_gamma:.6f} > 67/200 = 0.335000 > 1/3!")

    root = Path(__file__).resolve().parent.parent
    out_json = root / "scripts" / "cw_certificate.json"
    with open(out_json, "w") as f:
        json.dump({
            "M": M,
            "B": B,
            "N": N,
            "H0": "59/100",
            "a_rate": "67/200",
            "r0_clean": f"{r0_clean.numerator}/{r0_clean.denominator}",
            "log2_hi": f"{LOG2_HI.numerator}/{LOG2_HI.denominator}",
            "min_proven_gamma": min_proven_gamma,
            "angles": cert_angles,
        }, f, indent=2)
    print(f"Wrote exact certificate JSON: {out_json} ({out_json.stat().st_size} bytes)")

    # Emit zero-Mathlib pure-kernel Lean 4 checker file: lean/LinnikK3/CWCertData.lean
    lean_lines = [
        "/-!",
        "Zero-Mathlib pure-kernel Collatz-Wielandt certificate for Linnik-Goldbach K = 3.",
        "Certifies all 13 non-conjugate angles theta_j = 2*pi*j/24 (j = 0..12) on N = 512",
        "equal cells with circumradius H0 = 59/100 and decay rate a = 67/200 > 1/3.",
        "Generated and cross-verified by `scripts/generate_cw_certificate.py`.",
        "-/",
        "",
        "set_option autoImplicit false",
        "set_option relaxedAutoImplicit false",
        "",
        "namespace LinnikK3.CWCertData",
        "",
        "def numAngles : Nat := 24",
        "def numCells : Nat := 512",
        "def weightScale : Nat := 1000000",
        "def r0Num : Nat := " + str(r0_clean.numerator),
        "def r0Den : Nat := " + str(r0_clean.denominator),
        "def log2HiNum : Nat := " + str(LOG2_HI.numerator),
        "def log2HiDen : Nat := " + str(LOG2_HI.denominator),
        "",
        "structure AngleWitness where",
        "  j : Nat",
        "  tauNum : Nat",
        "  muInt : Nat",
        "  sNum : Nat",
        "  sDen : Nat",
        "  wLo : List Nat",
        "  wHi : List Nat",
        "  hLo : List Nat",
        "  hHi : List Nat",
        "",
        "/-- Linear-time O(N) structural check of all 512 Collatz-Wielandt row inequalities.",
        "    For each k in 0..255, output cells 2k and 2k+1 both share preimage cells",
        "    i0 = k (wLo, hLo) and i1 = k + 256 (wHi, hHi). -/",
        "def checkRowPairs (muInt : Nat) :",
        "    List Nat → List Nat → List Nat → List Nat → List Nat → Nat → Bool",
        "  | [], [], [], [], [], 0 => true",
        "  | w0 :: wLo, w1 :: wHi, h0 :: hLo, h1 :: hHi, ha :: hb :: hAll, n + 1 =>",
        "    let lhs := w0 * h0 + w1 * h1",
        "    match Nat.blt 0 ha, Nat.blt 0 hb,",
        "          Nat.ble lhs (2 * muInt * ha), Nat.ble lhs (2 * muInt * hb) with",
        "    | true, true, true, true => checkRowPairs muInt wLo wHi hLo hHi hAll n",
        "    | _, _, _, _ => false",
        "  | _, _, _, _, _, _ => false",
        "",
        "def checkRows (w : AngleWitness) : Bool :=",
        "  checkRowPairs w.muInt w.wLo w.wHi w.hLo w.hHi (w.hLo ++ w.hHi) 256",
        "",
        "/-- Exact degree-8 positive lower Taylor check: muInt/10^6 <= sum_{k=0}^8 (sNum/sDen)^k / k! -/",
        "def checkPressure (w : AngleWitness) : Bool :=",
        "  -- Verify sNum/sDen <= tauNum/100 * r0Num/r0Den - (67/200) * (log2HiNum/log2HiDen)",
        "  let targetNum : Int :=",
        "    (2 * (w.tauNum : Int) * (r0Num : Int) * (log2HiDen : Int))",
        "    - (67 * (r0Den : Int) * (log2HiNum : Int))",
        "  let targetDen : Nat := 200 * r0Den * log2HiDen",
        "  if w.sDen == 0 || targetNum <= 0 then false",
        "  else if Nat.ble (w.sNum * targetDen) (targetNum.toNat * w.sDen) == false then false",
        "  else",
        "    let d1 := w.sDen",
        "    let d2 := d1 * d1",
        "    let d4 := d2 * d2",
        "    let d8 := d4 * d4",
        "    let n1 := w.sNum",
        "    let n2 := n1 * n1",
        "    let n3 := n2 * n1",
        "    let n4 := n2 * n2",
        "    let n5 := n4 * n1",
        "    let n6 := n4 * n2",
        "    let n7 := n4 * n3",
        "    let n8 := n4 * n4",
        "    let lhs := w.muInt * 40320 * d8",
        "    let rhs := weightScale * (",
        "        40320 * d8",
        "      + 40320 * n1 * d4 * d2 * d1",
        "      + 20160 * n2 * d4 * d2",
        "      +  6720 * n3 * d4 * d1",
        "      +  1680 * n4 * d4",
        "      +   336 * n5 * d2 * d1",
        "      +    56 * n6 * d2",
        "      +     8 * n7 * d1",
        "      +         n8)",
        "    Nat.ble lhs rhs",
        "",
        "def checkWitness (w : AngleWitness) : Bool :=",
        "  checkRows w && checkPressure w",
        "",
    ]

    for a in cert_angles:
        j = a["j"]
        # Use a clean 6-digit downward-rounded rational s_q <= s_lo so kernel Nat arithmetic is tiny!
        s_lo_exact = Fraction(a["s_lo_num"], a["s_lo_den"])
        s_clean = Fraction(floor_scale(s_lo_exact, 10**6), 10**6)
        assert s_clean > 0 and s_clean <= s_lo_exact
        w_lo = ", ".join(str(x) for x in a["W_int"][: N // 2])
        w_hi = ", ".join(str(x) for x in a["W_int"][N // 2 :])
        h_lo = ", ".join(str(x) for x in a["h_int"][: N // 2])
        h_hi = ", ".join(str(x) for x in a["h_int"][N // 2 :])
        lean_lines.append(f"def witness_{j} : AngleWitness where")
        lean_lines.append(f"  j := {j}")
        lean_lines.append(f"  tauNum := {a['tau_num']}")
        lean_lines.append(f"  muInt := {a['mu_int']}")
        lean_lines.append(f"  sNum := {s_clean.numerator}")
        lean_lines.append(f"  sDen := {s_clean.denominator}")
        lean_lines.append(f"  wLo := [{w_lo}]")
        lean_lines.append(f"  wHi := [{w_hi}]")
        lean_lines.append(f"  hLo := [{h_lo}]")
        lean_lines.append(f"  hHi := [{h_hi}]")
        lean_lines.append("")
        lean_lines.append(f"theorem witness_{j}_valid : checkWitness witness_{j} = true := by decide +kernel")
        lean_lines.append("")

    lean_lines.append("def allWitnesses : List AngleWitness := [")
    lean_lines.append("  " + ", ".join(f"witness_{a['j']}" for a in cert_angles))
    lean_lines.append("]")
    lean_lines.append("")
    lean_lines.append("theorem allWitnesses_valid : allWitnesses.all checkWitness = true := by")
    lean_lines.append("  simp only [allWitnesses, List.all_cons, List.all_nil, Bool.and_true,")
    lean_lines.append("    " + ", ".join(f"witness_{a['j']}_valid" for a in cert_angles) + "]")
    lean_lines.append("")
    lean_lines.append("end LinnikK3.CWCertData")
    lean_lines.append("")

    out_lean = root / "lean" / "LinnikK3" / "CWCertData.lean"
    out_lean.write_text("\n".join(lean_lines))
    print(f"Wrote pure-kernel Lean 4 certificate: {out_lean} ({out_lean.stat().st_size} bytes)")


if __name__ == "__main__":
    main()
