"""Offline verifier regressions. No Lean installation or Lake cache is required."""

import io
import json
import subprocess
import sys
import unittest
from contextlib import redirect_stdout
from pathlib import Path
from unittest.mock import patch

from scripts import verify_all as verify


class CertificateTests(unittest.TestCase):
    def setUp(self):
        path = verify.ROOT / "scripts" / "cw_certificate.json"
        self.cert = json.loads(path.read_text(encoding="utf-8"))
        self.angles = self.cert["angles"]

    def test_complete_certificate_in_any_order(self):
        self.assertEqual(verify.verify_cw_witnesses(self.cert), 6656)
        self.angles.reverse()
        self.assertEqual(verify.verify_cw_witnesses(self.cert), 6656)

    def test_duplicate_angle_masks_missing_witness(self):
        self.angles[12] = self.angles[11]
        with self.assertRaisesRegex(ValueError, "angle indices .* exactly once"):
            verify.verify_cw_witnesses(self.cert)

    def test_out_of_range_or_noninteger_angle(self):
        for j in (13, False):
            self.angles[0]["j"] = j
            with self.subTest(j=j), self.assertRaisesRegex(ValueError, "angle indices"):
                verify.verify_cw_witnesses(self.cert)

    def test_scales_must_match_lean(self):
        for w, mu in ((500000, 1000000), (1000000, 2000000), (2000000, 2000000)):
            self.angles[0].update(w_scale=w, mu_scale=mu)
            with self.subTest(w=w, mu=mu), self.assertRaisesRegex(ValueError, "Angle 0: .*w_scale"):
                verify.verify_cw_witnesses(self.cert)

    def test_pressure_uses_lean_rounded_exponent(self):
        # floor(10^6 * T8(s)) is 1342122 for the exact s, but only
        # 1342120 for the generated Lean witness's s = 294251/1000000.
        self.angles[2]["mu_int"] = 1342120
        self.assertEqual(verify.verify_cw_witnesses(self.cert), 6656)
        self.angles[2]["mu_int"] = 1342121
        with self.assertRaisesRegex(ValueError, "Angle 2: pressure bound failed .*294251/1000000"):
            verify.verify_cw_witnesses(self.cert)

    def test_inconsistent_stored_pressure_exponent(self):
        self.angles[0]["s_lo_num"] += 1
        with self.assertRaisesRegex(ValueError, "Angle 0: inconsistent s_lo"):
            verify.verify_cw_witnesses(self.cert)

    def test_pressure_target_is_fixed(self):
        for field in ("r0_clean", "log2_hi", "a_rate"):
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "Pressure parameters"):
                verify.verify_cw_witnesses({**self.cert, field: "1/2"})

    def test_noninteger_weight(self):
        self.angles[0]["W_int"][0] = 1.5
        with self.assertRaisesRegex(ValueError, "Angle 0: .*integer weight .*row 0"):
            verify.verify_cw_witnesses(self.cert)


def output_for(target):
    lines = (verify.ROOT / "lean" / target).read_text(encoding="utf-8").splitlines()
    names = [line.split()[-1] for line in lines if line.startswith("#print axioms ")]
    return [f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]" for name in names]


class VerificationTests(unittest.TestCase):
    def setUp(self):
        self.route = output_for("VerifyAll.lean")
        self.full = output_for("Audit.lean")
        self.assertEqual((len(self.route), len(self.full)), (16, 23))

    def run_audit(self, codes=(0, 0, 0)):
        def result(index, lines):
            return subprocess.CompletedProcess([], codes[index], stdout="\n".join(lines), stderr="")

        responses = [result(0, []), result(1, self.route), result(2, self.full)]
        with patch.object(subprocess, "run", side_effect=responses), redirect_stdout(io.StringIO()) as log:
            verify.check_lean_build()
        return log.getvalue()

    def test_complete_overlapping_audits(self):
        self.route[0] = self.route[0].split(" depends")[0] + " does not depend on any axioms"
        self.full[0] = self.full[0].replace("Classical.choice", "\n Classical.choice")
        self.full.insert(0, "Additional #check output")
        self.assertIn("all 39 printed theorems", self.run_audit())

    def test_nonzero_build_or_audit_exit(self):
        for codes in ((1, 0, 0), (0, 1, 0), (0, 0, 1)):
            with self.subTest(codes=codes), self.assertRaisesRegex(ValueError, "exit code 1"):
                self.run_audit(codes)

    def test_second_file_empty(self):
        self.full.clear()
        with self.assertRaisesRegex(ValueError, "Audit.lean: missing"):
            self.run_audit()

    def test_misplaced_line_with_unchanged_global_total(self):
        self.route.append(self.full.pop())
        with self.assertRaisesRegex(ValueError, "VerifyAll.lean: .*unexpected"):
            self.run_audit()

    def test_duplicate_masks_missing_name(self):
        self.full[0] = self.full[1]
        with self.assertRaisesRegex(ValueError, "Audit.lean: missing .*duplicate"):
            self.run_audit()

    def test_unknown_name_with_correct_count(self):
        self.route[-1] = "'Unrelated' does not depend on any axioms"
        with self.assertRaisesRegex(ValueError, "unexpected .*Unrelated"):
            self.run_audit()

    def test_disallowed_axiom(self):
        self.full[-1] = self.full[-1].replace("propext", "sorryAx")
        with self.assertRaisesRegex(ValueError, "Disallowed axioms .*sorryAx"):
            self.run_audit()

    def test_missing_source_directive(self):
        source = (verify.ROOT / "lean" / "VerifyAll.lean").read_text(encoding="utf-8")
        with patch.object(Path, "read_text", return_value=source.replace("#print", "-- #print", 1)):
            with self.assertRaisesRegex(ValueError, "16 distinct"):
                self.run_audit()

    def test_optimized_python_rejects_invalid_task_manifest(self):
        snippet = """
from pathlib import Path
from unittest.mock import patch
from scripts import verify_all
with patch.object(Path, 'read_text', return_value='{"desk":"goldbach","tasks":[]}'):
    verify_all.check_tasks_json()
"""
        proc = subprocess.run([sys.executable, "-O", "-c", snippet], cwd=verify.ROOT,
                              capture_output=True)
        self.assertNotEqual(proc.returncode, 0)
        self.assertIn(b"Expected 5 Goldbach tasks", proc.stderr)
        self.assertNotIn(b"[PASS]", proc.stdout)


if __name__ == "__main__":
    unittest.main()
