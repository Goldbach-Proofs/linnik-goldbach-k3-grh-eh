/-!
Zero-Mathlib pure-kernel verification of the 4-divisor positive singular-series
lower bound for three powers of two (`d ∈ {1, 3, 5, 7}`):
  - `d = 1`, `ord_1(2) = 1`: `P_1(r) ≥ 1`
  - `d = 3`, `ord_3(2) = 2`: `P_3(r) ≥ 1/4`
  - `d = 5`, `ord_5(2) = 4`: `P_5(r) ≥ 3/16`
  - `d = 7`, `ord_7(2) = 3`: `P_7(r) ≥ 1/9`
Giving `1 + 1*(1/4) + (1/3)*(3/16) + (1/5)*(1/9) = 961/720` uniformly for all even `N`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LinnikK3.DivisorLowerBound

/-- Exact count of ordered triples `(a, b, c) ∈ {0, ..., o-1}^3` satisfying
    `2^a + 2^b + 2^c ≡ r (mod d)`. -/
def tripleHitCount (d o r : Nat) : Nat :=
  let rec loopA (a accA : Nat) : Nat :=
    match a with
    | 0 => accA
    | a' + 1 =>
      let pa := (2 ^ a') % d
      let rec loopB (b accB : Nat) : Nat :=
        match b with
        | 0 => accB
        | b' + 1 =>
          let pb := (2 ^ b') % d
          let rec loopC (c accC : Nat) : Nat :=
            match c with
            | 0 => accC
            | c' + 1 =>
              let pc := (2 ^ c') % d
              let hit := if (pa + pb + pc) % d == r % d then 1 else 0
              loopC c' (accC + hit)
          loopB b' (loopC o accB)
      loopA a' (loopB o accA)
  loopA o 0

theorem period_d1 : 2 ^ 1 % 1 = 0 := by decide
theorem period_d3 : 2 ^ 2 % 3 = 1 := by decide
theorem period_d5 : 2 ^ 4 % 5 = 1 := by decide
theorem period_d7 : 2 ^ 3 % 7 = 1 := by decide

/-- For `d = 1, o = 1`: `P_1(r) = 1` for all `r < 1`. -/
theorem hit_lower_d1 :
    (List.range 1).all (fun r => 1 <= tripleHitCount 1 1 r) = true := by
  decide +kernel

/-- For `d = 3, o = 2`: `P_3(r) ≥ 1/4` for all `r < 3` (uniform in `N mod 3`). -/
theorem hit_lower_d3 :
    (List.range 3).all (fun r => 2 ^ 3 <= 4 * tripleHitCount 3 2 r) = true := by
  decide +kernel

/-- For `d = 5, o = 4`: `P_5(r) ≥ 3/16` for all `r < 5`. -/
theorem hit_lower_d5 :
    (List.range 5).all (fun r => 3 * (4 ^ 3) <= 16 * tripleHitCount 5 4 r) = true := by
  decide +kernel

/-- For `d = 7, o = 3`: `P_7(r) ≥ 1/9` for all `r < 7`. -/
theorem hit_lower_d7 :
    (List.range 7).all (fun r => 3 ^ 3 <= 9 * tripleHitCount 7 3 r) = true := by
  decide +kernel

/-- Stronger `3 ∤ N` bound at `d = 3`: `P_3(1) = P_3(2) = 3/8`. -/
theorem hit_lower_d3_coprime :
    [1, 2].all (fun r => 3 * (2 ^ 3) <= 8 * tripleHitCount 3 2 r) = true := by
  decide +kernel

end LinnikK3.DivisorLowerBound
