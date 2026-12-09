import Mathlib


namespace Conjectures.Goldbach.LinnikK3ThreePowersGrhEh.BundledOutside

namespace LinnikK3CwPolytopeAux

private lemma nonneg_of_deriv_nonneg_Ici {f f' : ℝ → ℝ}
    (hf : ∀ x : ℝ, HasDerivAt f (f' x) x) (h0 : 0 ≤ f 0)
    (hderiv : ∀ x : ℝ, 0 ≤ x → 0 ≤ f' x) : ∀ x : ℝ, 0 ≤ x → 0 ≤ f x := by
  intro x hx
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ => (hf y).continuousAt.continuousWithinAt)
      (fun y _ => (hf y).differentiableAt.differentiableWithinAt)
      (fun y hy => by rw [(hf y).deriv]; exact hderiv y (interior_subset hy))
  exact h0.trans (hmono (le_rfl : (0 : ℝ) ≤ 0) hx hx)

private lemma nonpos_of_deriv_nonneg_Iic {f f' : ℝ → ℝ}
    (hf : ∀ x : ℝ, HasDerivAt f (f' x) x) (h0 : f 0 ≤ 0)
    (hderiv : ∀ x : ℝ, x ≤ 0 → 0 ≤ f' x) : ∀ x : ℝ, x ≤ 0 → f x ≤ 0 := by
  intro x hx
  have hmono : MonotoneOn f (Set.Iic 0) :=
    monotoneOn_of_deriv_nonneg (convex_Iic 0)
      (fun y _ => (hf y).continuousAt.continuousWithinAt)
      (fun y _ => (hf y).differentiableAt.differentiableWithinAt)
      (fun y hy => by rw [(hf y).deriv]; exact hderiv y (interior_subset hy))
  exact (hmono hx (le_rfl : (0 : ℝ) ≤ 0) hx).trans h0

private lemma nonneg_of_deriv_nonpos_Iic {f f' : ℝ → ℝ}
    (hf : ∀ x : ℝ, HasDerivAt f (f' x) x) (h0 : 0 ≤ f 0)
    (hderiv : ∀ x : ℝ, x ≤ 0 → f' x ≤ 0) : ∀ x : ℝ, x ≤ 0 → 0 ≤ f x := by
  intro x hx
  have hanti : AntitoneOn f (Set.Iic 0) :=
    antitoneOn_of_deriv_nonpos (convex_Iic 0)
      (fun y _ => (hf y).continuousAt.continuousWithinAt)
      (fun y _ => (hf y).differentiableAt.differentiableWithinAt)
      (fun y hy => by rw [(hf y).deriv]; exact hderiv y (interior_subset hy))
  exact h0.trans (hanti hx (le_rfl : (0 : ℝ) ≤ 0) hx)

private lemma cos_ge_deg2_nonneg : ∀ u : ℝ, 0 ≤ u → 0 ≤ u ^ 2 / 2 - 1 + Real.cos u := by
  have h1 : ∀ u : ℝ, 0 ≤ u → 0 ≤ u - Real.sin u := by
    refine nonneg_of_deriv_nonneg_Ici (f' := fun u => 1 - Real.cos u) (fun u => ?_) (by norm_num) ?_
    · exact (hasDerivAt_id' u).sub (Real.hasDerivAt_sin u)
    · intro u _; linarith [Real.cos_le_one u]
  refine nonneg_of_deriv_nonneg_Ici (f' := fun u => u - Real.sin u) (fun u => ?_) (by norm_num) h1
  have h := (((hasDerivAt_pow 2 u).div_const 2).sub_const 1).add (Real.hasDerivAt_cos u)
  exact h.congr_deriv (by norm_num; ring)

private lemma cos_ge_deg2 (u : ℝ) : 1 - u ^ 2 / 2 ≤ Real.cos u := by
  rcases le_total 0 u with hu | hu
  · linarith [cos_ge_deg2_nonneg u hu]
  · have h := cos_ge_deg2_nonneg (-u) (by linarith)
    rw [Real.cos_neg] at h
    linarith [show (-u) ^ 2 = u ^ 2 by ring]

private lemma cos_ge_deg6_and_le_deg8_nonneg :
    (∀ u : ℝ, 0 ≤ u → 0 ≤ u ^ 6 / 720 - u ^ 4 / 24 + u ^ 2 / 2 - 1 + Real.cos u) ∧
    (∀ u : ℝ, 0 ≤ u → 0 ≤ u ^ 8 / 40320 - u ^ 6 / 720 + u ^ 4 / 24 - u ^ 2 / 2 + 1 - Real.cos u) := by
  have h3 : ∀ u : ℝ, 0 ≤ u → 0 ≤ u ^ 3 / 6 - u + Real.sin u := by
    refine nonneg_of_deriv_nonneg_Ici
      (f' := fun u => u ^ 2 / 2 - 1 + Real.cos u) (fun u => ?_) (by norm_num) cos_ge_deg2_nonneg
    exact ((((hasDerivAt_pow 3 u).div_const 6).sub (hasDerivAt_id' u)).add
      (Real.hasDerivAt_sin u)).congr_deriv (by norm_num; ring)
  have h4 : ∀ u : ℝ, 0 ≤ u → 0 ≤ u ^ 4 / 24 - u ^ 2 / 2 + 1 - Real.cos u := by
    refine nonneg_of_deriv_nonneg_Ici
      (f' := fun u => u ^ 3 / 6 - u + Real.sin u) (fun u => ?_) (by norm_num) h3
    exact (((((hasDerivAt_pow 4 u).div_const 24).sub ((hasDerivAt_pow 2 u).div_const 2)).add_const 1).sub
      (Real.hasDerivAt_cos u)).congr_deriv (by norm_num; ring)
  have h5 : ∀ u : ℝ, 0 ≤ u → 0 ≤ u ^ 5 / 120 - u ^ 3 / 6 + u - Real.sin u := by
    refine nonneg_of_deriv_nonneg_Ici
      (f' := fun u => u ^ 4 / 24 - u ^ 2 / 2 + 1 - Real.cos u) (fun u => ?_) (by norm_num) h4
    exact (((((hasDerivAt_pow 5 u).div_const 120).sub ((hasDerivAt_pow 3 u).div_const 6)).add
      (hasDerivAt_id' u)).sub (Real.hasDerivAt_sin u)).congr_deriv (by norm_num; ring)
  have h6 : ∀ u : ℝ, 0 ≤ u → 0 ≤ u ^ 6 / 720 - u ^ 4 / 24 + u ^ 2 / 2 - 1 + Real.cos u := by
    refine nonneg_of_deriv_nonneg_Ici
      (f' := fun u => u ^ 5 / 120 - u ^ 3 / 6 + u - Real.sin u) (fun u => ?_) (by norm_num) h5
    exact ((((((hasDerivAt_pow 6 u).div_const 720).sub ((hasDerivAt_pow 4 u).div_const 24)).add
      ((hasDerivAt_pow 2 u).div_const 2)).sub_const 1).add
      (Real.hasDerivAt_cos u)).congr_deriv (by norm_num; ring)
  have h7 : ∀ u : ℝ, 0 ≤ u → 0 ≤ u ^ 7 / 5040 - u ^ 5 / 120 + u ^ 3 / 6 - u + Real.sin u := by
    refine nonneg_of_deriv_nonneg_Ici
      (f' := fun u => u ^ 6 / 720 - u ^ 4 / 24 + u ^ 2 / 2 - 1 + Real.cos u) (fun u => ?_) (by norm_num) h6
    exact ((((((hasDerivAt_pow 7 u).div_const 5040).sub ((hasDerivAt_pow 5 u).div_const 120)).add
      ((hasDerivAt_pow 3 u).div_const 6)).sub (hasDerivAt_id' u)).add
      (Real.hasDerivAt_sin u)).congr_deriv (by norm_num; ring)
  have h8 : ∀ u : ℝ, 0 ≤ u → 0 ≤ u ^ 8 / 40320 - u ^ 6 / 720 + u ^ 4 / 24 - u ^ 2 / 2 + 1 - Real.cos u := by
    refine nonneg_of_deriv_nonneg_Ici
      (f' := fun u => u ^ 7 / 5040 - u ^ 5 / 120 + u ^ 3 / 6 - u + Real.sin u) (fun u => ?_) (by norm_num) h7
    exact (((((((hasDerivAt_pow 8 u).div_const 40320).sub ((hasDerivAt_pow 6 u).div_const 720)).add
      ((hasDerivAt_pow 4 u).div_const 24)).sub ((hasDerivAt_pow 2 u).div_const 2)).add_const 1).sub
      (Real.hasDerivAt_cos u)).congr_deriv (by norm_num; ring)
  exact ⟨h6, h8⟩

private lemma cos_ge_deg6 (u : ℝ) (hu : 0 ≤ u) :
    1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 ≤ Real.cos u := by
  linarith [cos_ge_deg6_and_le_deg8_nonneg.1 u hu]

private lemma cos_le_deg8 (u : ℝ) (hu : 0 ≤ u) :
    Real.cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320 := by
  linarith [cos_ge_deg6_and_le_deg8_nonneg.2 u hu]

private lemma exp_le_poly6 (y : ℝ) (hy : y ≤ 1 / 2) :
    Real.exp y ≤ 1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 + y ^ 5 / 120 + y ^ 6 / 360 := by
  have hexp2 : ∀ x : ℝ, x ≤ 1 / 2 → Real.exp x ≤ 2 := by
    intro x hx
    have h1 : Real.exp x ≤ Real.exp (1 / 2 : ℝ) := Real.exp_le_exp.mpr hx
    have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) ≤ 4 := by
      rw [← Real.exp_add]
      have : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
      rw [this]
      linarith [Real.exp_one_lt_d9]
    have hpos : 0 ≤ Real.exp (1 / 2 : ℝ) := (Real.exp_pos _).le
    nlinarith
  have hd5 : ∀ x : ℝ, HasDerivAt (fun t : ℝ => 2 * t - Real.exp t + 1) (2 - Real.exp x) x := fun x =>
    ((((hasDerivAt_id' x).const_mul 2).sub (Real.hasDerivAt_exp x)).add_const 1).congr_deriv (by ring)
  have hd4 : ∀ x : ℝ, HasDerivAt (fun t : ℝ => t ^ 2 - Real.exp t + 1 + t) (2 * x - Real.exp x + 1) x := fun x =>
    ((((hasDerivAt_pow 2 x).sub (Real.hasDerivAt_exp x)).add_const 1).add
      (hasDerivAt_id' x)).congr_deriv (by norm_num)
  have hd3 : ∀ x : ℝ, HasDerivAt (fun t : ℝ => t ^ 3 / 3 - Real.exp t + 1 + t + t ^ 2 / 2)
      (x ^ 2 - Real.exp x + 1 + x) x := fun x =>
    (((((hasDerivAt_pow 3 x).div_const 3).sub (Real.hasDerivAt_exp x)).add_const 1).add
      (hasDerivAt_id' x) |>.add ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv (by norm_num)
  have hd2 : ∀ x : ℝ, HasDerivAt (fun t : ℝ => t ^ 4 / 12 - Real.exp t + 1 + t + t ^ 2 / 2 + t ^ 3 / 6)
      (x ^ 3 / 3 - Real.exp x + 1 + x + x ^ 2 / 2) x := fun x =>
    (((((((hasDerivAt_pow 4 x).div_const 12).sub (Real.hasDerivAt_exp x)).add_const 1).add
      (hasDerivAt_id' x)).add ((hasDerivAt_pow 2 x).div_const 2)).add
      ((hasDerivAt_pow 3 x).div_const 6)).congr_deriv (by norm_num; ring)
  have hd1 : ∀ x : ℝ, HasDerivAt (fun t : ℝ => t ^ 5 / 60 - Real.exp t + 1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24)
      (x ^ 4 / 12 - Real.exp x + 1 + x + x ^ 2 / 2 + x ^ 3 / 6) x := fun x =>
    ((((((((hasDerivAt_pow 5 x).div_const 60).sub (Real.hasDerivAt_exp x)).add_const 1).add
      (hasDerivAt_id' x)).add ((hasDerivAt_pow 2 x).div_const 2)).add
      ((hasDerivAt_pow 3 x).div_const 6)).add ((hasDerivAt_pow 4 x).div_const 24)).congr_deriv (by norm_num; ring)
  have hd0 : ∀ x : ℝ, HasDerivAt
      (fun t : ℝ => t ^ 6 / 360 - Real.exp t + 1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120)
      (x ^ 5 / 60 - Real.exp x + 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24) x := fun x =>
    (((((((((hasDerivAt_pow 6 x).div_const 360).sub (Real.hasDerivAt_exp x)).add_const 1).add
      (hasDerivAt_id' x)).add ((hasDerivAt_pow 2 x).div_const 2)).add
      ((hasDerivAt_pow 3 x).div_const 6)).add ((hasDerivAt_pow 4 x).div_const 24)).add
      ((hasDerivAt_pow 5 x).div_const 120)).congr_deriv (by norm_num; ring)
  rcases le_total 0 y with hy0 | hy0
  · have hstep : ∀ {f f' : ℝ → ℝ}, (∀ x, HasDerivAt f (f' x) x) → 0 ≤ f 0 →
        (∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), 0 ≤ f' x) → ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), 0 ≤ f x := by
      intro f f' hf hf0 hder x hx
      have hmono : MonotoneOn f (Set.Icc 0 (1 / 2)) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
          (fun t _ => (hf t).continuousAt.continuousWithinAt)
          (fun t _ => (hf t).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            rw [(hf t).deriv]
            exact hder t (interior_subset ht))
      exact hf0.trans (hmono ⟨le_rfl, by norm_num⟩ hx hx.1)
    have h5 := hstep hd5 (by norm_num) (fun x hx => by linarith [hexp2 x hx.2])
    have h4 := hstep hd4 (by norm_num) h5
    have h3 := hstep hd3 (by norm_num) h4
    have h2 := hstep hd2 (by norm_num) h3
    have h1 := hstep hd1 (by norm_num) h2
    have h0 := hstep hd0 (by norm_num) h1 y ⟨hy0, hy⟩
    linarith
  · have h5 := nonpos_of_deriv_nonneg_Iic hd5 (by norm_num) (fun x hx => by linarith [hexp2 x (by linarith)])
    have h4 := nonneg_of_deriv_nonpos_Iic hd4 (by norm_num) h5
    have h3 := nonpos_of_deriv_nonneg_Iic hd3 (by norm_num) h4
    have h2 := nonneg_of_deriv_nonpos_Iic hd2 (by norm_num) h3
    have h1 := nonpos_of_deriv_nonneg_Iic hd1 (by norm_num) h2
    have h0 := nonneg_of_deriv_nonpos_Iic hd0 (by norm_num) h1 y hy0
    linarith

private lemma a_lower_bound : (58494 / 100000 : ℝ) ≤ (59 / 100 : ℝ) * Real.cos (Real.pi / 24) := by
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have hcos : 1 - (Real.pi / 24) ^ 2 / 2 ≤ Real.cos (Real.pi / 24) := cos_ge_deg2 (Real.pi / 24)
  nlinarith

private lemma rho_nat_ineq : 7927 ^ 200 * 2 ^ 67 ≤ 10000 ^ 200 := by decide

private lemma rho_le_rpow : (7927 / 10000 : ℝ) ≤ (2 : ℝ) ^ (-(67 / 200 : ℝ)) := by
  have hpow : (7927 / 10000 : ℝ) ^ (200 : ℕ) ≤ ((2 : ℝ) ^ (-(67 / 200 : ℝ))) ^ (200 : ℕ) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
    have hexp : -(67 / 200 : ℝ) * (200 : ℕ) = (-67 : ℤ) := by norm_num
    rw [hexp, Real.rpow_intCast, zpow_neg, div_pow]
    have hnat : (7927 : ℝ) ^ (200 : ℕ) * (2 : ℝ) ^ (67 : ℕ) ≤ (10000 : ℝ) ^ (200 : ℕ) := by
      exact_mod_cast rho_nat_ineq
    rw [div_le_iff₀ (by positivity), inv_eq_one_div, one_div_mul_eq_div, le_div_iff₀ (by positivity)]
    linarith only [hnat]
  exact le_of_pow_le_pow_left₀ (by decide : (200 : ℕ) ≠ 0) (by positivity) hpow

-- Pure integer certificate computation
private def cdivInt (a b : ℤ) : ℤ := Int.ediv (a + b - 1) b

private lemma le_mul_cdivInt (a b : ℤ) (hb : 0 < b) : a ≤ b * cdivInt a b := by
  unfold cdivInt
  have h1 := Int.emod_add_mul_ediv (a + b - 1) b
  have h2 := Int.emod_lt_of_pos (a + b - 1) hb
  change a ≤ b * ((a + b - 1) / b)
  linarith only [h1, h2]

private def rNumInt (M m b : ℕ) : ℤ :=
  let D : ℤ := 24 * (M : ℤ)
  let a0 : ℤ := 24 * (b : ℤ) - (M : ℤ) * (m : ℤ)
  let s0 : ℤ := Int.emod a0 D
  let s1 : ℤ := s0 + 24
  if s0 = 0 ∨ D ≤ s1 then 0
  else if 2 * s1 ≤ D then s0
  else if D ≤ 2 * s0 then D - s1
  else min s0 (D - s1)

private lemma rNumInt_bounds (M m b : ℕ) (hM : 0 < M) :
    0 ≤ rNumInt M m b ∧ 2 * rNumInt M m b ≤ 24 * (M : ℤ) := by
  unfold rNumInt
  dsimp only
  have hD : (0 : ℤ) < 24 * (M : ℤ) := by positivity
  have hs0_nn : 0 ≤ Int.emod (24 * (b : ℤ) - (M : ℤ) * (m : ℤ)) (24 * (M : ℤ)) :=
    Int.emod_nonneg _ (ne_of_gt hD)
  have hs0_lt : Int.emod (24 * (b : ℤ) - (M : ℤ) * (m : ℤ)) (24 * (M : ℤ)) < 24 * (M : ℤ) :=
    Int.emod_lt_of_pos _ hD
  split_ifs with h1 h2 h3
  · constructor <;> omega
  · constructor <;> omega
  · constructor <;> omega
  · constructor
    · exact le_min hs0_nn (by omega)
    · exact le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)) (by omega)

private def qLoInt (M m b : ℕ) : ℤ :=
  Int.ediv (628318 * rNumInt M m b) (10 * (24 * (M : ℤ)))

private def cHiInt (M m b : ℕ) : ℤ :=
  let q := qLoInt M m b
  if q ≤ 15700 then
    let q2 := q * q
    let q4 := q2 * q2
    let q6 := q4 * q2
    let q8 := q4 * q4
    let num := 40320 * (10 ^ 32 : ℤ) - 20160 * (10 ^ 24 : ℤ) * q2 +
      1680 * (10 ^ 16 : ℤ) * q4 - 56 * (10 ^ 8 : ℤ) * q6 + q8
    cdivInt num (40320 * (10 ^ 27 : ℤ))
  else
    let qp := 31416 - q
    let qp2 := qp * qp
    let qp4 := qp2 * qp2
    let qp6 := qp4 * qp2
    let num := -(720 * (10 ^ 24 : ℤ)) + 360 * (10 ^ 16 : ℤ) * qp2 -
      30 * (10 ^ 8 : ℤ) * qp4 + qp6
    cdivInt num (720 * (10 ^ 19 : ℤ))

private def yHiInt (M m ln ld b : ℕ) : ℤ :=
  cdivInt ((ln : ℤ) * (cHiInt M m b - 58494)) (8 * (ld : ℤ))

private def pHiInt (M m ln ld b : ℕ) : ℤ :=
  let y := yHiInt M m ln ld b
  let y2 := y * y
  let y3 := y2 * y
  let y4 := y2 * y2
  let y5 := y4 * y
  let y6 := y4 * y2
  let pnum := 360 * (10 ^ 30 : ℤ) + 360 * (10 ^ 25 : ℤ) * y +
    180 * (10 ^ 20 : ℤ) * y2 + 60 * (10 ^ 15 : ℤ) * y3 +
    15 * (10 ^ 10 : ℤ) * y4 + 3 * (10 ^ 5 : ℤ) * y5 + y6
  cdivInt pnum (360 * (10 ^ 25 : ℤ))

private def uNumInt (M m ln ld b : ℕ) : ℤ :=
  let p := pHiInt M m ln ld b
  cdivInt (p ^ 8) (10 ^ 35 : ℤ)

private lemma cos_le_cHiInt (M m b : ℕ) (hM : 0 < M) (x : ℝ)
    (hx0 : (b : ℝ) / (M : ℝ) ≤ x) (hx1 : x ≤ ((b + 1 : ℕ) : ℝ) / (M : ℝ)) :
    Real.cos (2 * Real.pi * x - 2 * Real.pi * (m : ℝ) / 24) ≤ (cHiInt M m b : ℝ) / 100000 := by
  have hMr : (0 : ℝ) < (M : ℝ) := by positivity
  set D : ℤ := 24 * (M : ℤ)
  have hD : (0 : ℤ) < D := by positivity
  have hDr : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  set a0 : ℤ := 24 * (b : ℤ) - (M : ℤ) * (m : ℤ)
  set k : ℤ := Int.ediv a0 D
  set s0 : ℤ := Int.emod a0 D
  have hdiv : s0 + D * k = a0 := Int.emod_add_mul_ediv a0 D
  have hs0_nn : 0 ≤ s0 := Int.emod_nonneg a0 (ne_of_gt hD)
  have hs0_lt : s0 < D := Int.emod_lt_of_pos a0 hD
  set t : ℝ := x - (m : ℝ) / 24 - (k : ℝ)
  have hcos_eq : Real.cos (2 * Real.pi * x - 2 * Real.pi * (m : ℝ) / 24) = Real.cos (2 * Real.pi * t) := by
    have harg : 2 * Real.pi * x - 2 * Real.pi * (m : ℝ) / 24 = 2 * Real.pi * t + (k : ℤ) * (2 * Real.pi) := by
      dsimp [t]; ring
    rw [harg, Real.cos_add_int_mul_two_pi]
  rw [hcos_eq]
  have hs0_eq : (s0 : ℝ) / (D : ℝ) = (b : ℝ) / (M : ℝ) - (m : ℝ) / 24 - (k : ℝ) := by
    have h1 : (a0 : ℝ) = (s0 : ℝ) + (D : ℝ) * (k : ℝ) := by exact_mod_cast hdiv.symm
    have h2 : (a0 : ℝ) = 24 * (b : ℝ) - (M : ℝ) * (m : ℝ) := by dsimp [a0]; push_cast; ring
    have h3 : (D : ℝ) = 24 * (M : ℝ) := by dsimp [D]; push_cast; ring
    have hDne : (D : ℝ) ≠ 0 := ne_of_gt hDr
    rw [div_eq_iff hDne, h3]
    field_simp [ne_of_gt hMr]
    rw [h3] at h1
    linarith only [h1, h2]
  have ht0 : (s0 : ℝ) / (D : ℝ) ≤ t := by dsimp [t]; linarith
  have ht1 : t ≤ ((s0 + 24 : ℤ) : ℝ) / (D : ℝ) := by
    have hD3 : (D : ℝ) = 24 * (M : ℝ) := by dsimp [D]; push_cast; ring
    have h4 : ((b + 1 : ℕ) : ℝ) / (M : ℝ) - (b : ℝ) / (M : ℝ) = 24 / (D : ℝ) := by
      rw [hD3]; push_cast; field_simp; ring
    have h5 : ((s0 + 24 : ℤ) : ℝ) / (D : ℝ) = (s0 : ℝ) / (D : ℝ) + 24 / (D : ℝ) := by
      push_cast; ring
    dsimp [t]; linarith
  have hr_def : rNumInt M m b =
      if s0 = 0 ∨ D ≤ s0 + 24 then 0
      else if 2 * (s0 + 24) ≤ D then s0
      else if D ≤ 2 * s0 then D - (s0 + 24)
      else min s0 (D - (s0 + 24)) := rfl
  have hstep1 : Real.cos (2 * Real.pi * t) ≤ Real.cos (2 * Real.pi * (rNumInt M m b : ℝ) / (D : ℝ)) := by
    rw [hr_def, mul_div_assoc]
    have hpi0 : 0 < Real.pi := Real.pi_pos
    split_ifs with h1 h2 h3
    · simp [Real.cos_le_one]
    · apply Real.strictAntiOn_cos.antitoneOn
      · constructor
        · positivity
        · have : 2 * (s0 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 2 * s0 ≤ D)
          have : (s0 : ℝ) / (D : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ hDr]; linarith
          nlinarith only [hpi0, this]
      · constructor
        · have : 0 ≤ (s0 : ℝ) / (D : ℝ) := by positivity
          nlinarith only [hpi0, ht0, this]
        · have : ((s0 + 24 : ℤ) : ℝ) / (D : ℝ) ≤ 1 / 2 := by
            rw [div_le_iff₀ hDr]
            have : 2 * ((s0 + 24 : ℤ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast h2
            linarith
          nlinarith only [hpi0, ht1, this]
      · nlinarith only [hpi0, ht0]
    · have hcos1 : Real.cos (2 * Real.pi * t) = Real.cos (2 * Real.pi * (1 - t)) := by
        have : 2 * Real.pi * (1 - t) = -(2 * Real.pi * t) + (1 : ℤ) * (2 * Real.pi) := by push_cast; ring
        rw [this, Real.cos_add_int_mul_two_pi, Real.cos_neg]
      rw [hcos1]
      have hds_nn : (0 : ℝ) ≤ ((D - (s0 + 24) : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 ≤ D - (s0 + 24))
      have hds_le : 2 * ((D - (s0 + 24) : ℤ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 2 * (D - (s0 + 24)) ≤ D)
      have hsub : ((D - (s0 + 24) : ℤ) : ℝ) / (D : ℝ) = 1 - ((s0 + 24 : ℤ) : ℝ) / (D : ℝ) := by
        push_cast; field_simp
      apply Real.strictAntiOn_cos.antitoneOn
      · constructor
        · positivity
        · have : ((D - (s0 + 24) : ℤ) : ℝ) / (D : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ hDr]; linarith
          nlinarith only [hpi0, this]
      · constructor
        · have hle1 : ((s0 + 24 : ℤ) : ℝ) / (D : ℝ) ≤ 1 := by
            rw [div_le_iff₀ hDr]
            have : ((s0 + 24 : ℤ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : s0 + 24 ≤ D)
            linarith
          nlinarith only [hpi0, ht1, hle1]
        · have : 1 / 2 ≤ (s0 : ℝ) / (D : ℝ) := by
            rw [le_div_iff₀ hDr]
            have : (D : ℝ) ≤ 2 * (s0 : ℝ) := by exact_mod_cast h3
            linarith
          nlinarith only [hpi0, ht0, this]
      · have : ((D - (s0 + 24) : ℤ) : ℝ) / (D : ℝ) ≤ 1 - t := by linarith only [hsub, ht1]
        nlinarith only [hpi0, this]
    · have hmin_nn : (0 : ℝ) ≤ ((min s0 (D - (s0 + 24)) : ℤ) : ℝ) := by
        exact_mod_cast le_min hs0_nn (by omega : 0 ≤ D - (s0 + 24))
      have hmin_l : ((min s0 (D - (s0 + 24)) : ℤ) : ℝ) ≤ (s0 : ℝ) := by exact_mod_cast min_le_left _ _
      have hmin_r : ((min s0 (D - (s0 + 24)) : ℤ) : ℝ) ≤ ((D - (s0 + 24) : ℤ) : ℝ) := by
        exact_mod_cast min_le_right _ _
      have hmin_half : ((min s0 (D - (s0 + 24)) : ℤ) : ℝ) / (D : ℝ) ≤ 1 / 2 := by
        rw [div_le_iff₀ hDr]
        have : 2 * (s0 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 2 * s0 ≤ D)
        linarith
      have hmin_div_nn : 0 ≤ ((min s0 (D - (s0 + 24)) : ℤ) : ℝ) / (D : ℝ) := div_nonneg hmin_nn hDr.le
      rcases le_total t (1 / 2) with hth | hth
      · apply Real.strictAntiOn_cos.antitoneOn
        · exact ⟨by nlinarith only [hpi0, hmin_div_nn], by nlinarith only [hpi0, hmin_half]⟩
        · constructor
          · have : 0 ≤ (s0 : ℝ) / (D : ℝ) := by positivity
            nlinarith only [hpi0, ht0, this]
          · nlinarith only [hpi0, hth]
        · have : ((min s0 (D - (s0 + 24)) : ℤ) : ℝ) / (D : ℝ) ≤ (s0 : ℝ) / (D : ℝ) :=
            div_le_div_of_nonneg_right hmin_l hDr.le
          nlinarith only [hpi0, ht0, this]
      · have hcos1 : Real.cos (2 * Real.pi * t) = Real.cos (2 * Real.pi * (1 - t)) := by
          have : 2 * Real.pi * (1 - t) = -(2 * Real.pi * t) + (1 : ℤ) * (2 * Real.pi) := by push_cast; ring
          rw [this, Real.cos_add_int_mul_two_pi, Real.cos_neg]
        rw [hcos1]
        have hsub : ((D - (s0 + 24) : ℤ) : ℝ) / (D : ℝ) = 1 - ((s0 + 24 : ℤ) : ℝ) / (D : ℝ) := by
          push_cast; field_simp
        apply Real.strictAntiOn_cos.antitoneOn
        · exact ⟨by nlinarith only [hpi0, hmin_div_nn], by nlinarith only [hpi0, hmin_half]⟩
        · constructor
          · have hle1 : ((s0 + 24 : ℤ) : ℝ) / (D : ℝ) ≤ 1 := by
              rw [div_le_iff₀ hDr]
              have : ((s0 + 24 : ℤ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : s0 + 24 ≤ D)
              linarith
            nlinarith only [hpi0, ht1, hle1]
          · nlinarith only [hpi0, hth]
        · have : ((min s0 (D - (s0 + 24)) : ℤ) : ℝ) / (D : ℝ) ≤ ((D - (s0 + 24) : ℤ) : ℝ) / (D : ℝ) :=
            div_le_div_of_nonneg_right hmin_r hDr.le
          nlinarith only [hpi0, hsub, ht1, this]
  have hr_b := rNumInt_bounds M m b hM
  set q : ℤ := qLoInt M m b
  have hq_nn : 0 ≤ q := by
    dsimp [q, qLoInt]
    exact Int.ediv_nonneg (by nlinarith only [hr_b.1]) (by positivity)
  have hq_mul : (10 * D) * q ≤ 628318 * rNumInt M m b := by
    dsimp only [q, qLoInt, D]
    have h1 := Int.emod_add_mul_ediv (628318 * rNumInt M m b) (10 * (24 * (M : ℤ)))
    have h2 := Int.emod_nonneg (628318 * rNumInt M m b) (by positivity : 10 * (24 * (M : ℤ)) ≠ 0)
    change 10 * (24 * (M : ℤ)) * ((628318 * rNumInt M m b) / (10 * (24 * (M : ℤ)))) ≤ 628318 * rNumInt M m b
    linarith only [h1, h2]
  have hq_le_max : q ≤ 31415 := by
    have h2 : 2 * rNumInt M m b ≤ D := hr_b.2
    have h3 : (10 * q) * D ≤ 314159 * D := by nlinarith only [hq_mul, h2]
    have h4 : 10 * q ≤ 314159 := le_of_mul_le_mul_right h3 hD
    omega
  have hq_le_arg : (q : ℝ) / 10000 ≤ 2 * Real.pi * (rNumInt M m b : ℝ) / (D : ℝ) := by
    have hpi_lo : (3.14159 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
    have hq_r : (10 * (D : ℝ)) * (q : ℝ) ≤ 628318 * (rNumInt M m b : ℝ) := by exact_mod_cast hq_mul
    have hr_r : (0 : ℝ) ≤ (rNumInt M m b : ℝ) := by exact_mod_cast hr_b.1
    rw [div_le_div_iff₀ (by norm_num) hDr]
    nlinarith
  have harg_le_pi : 2 * Real.pi * (rNumInt M m b : ℝ) / (D : ℝ) ≤ Real.pi := by
    have hr_r : 2 * (rNumInt M m b : ℝ) ≤ (D : ℝ) := by exact_mod_cast hr_b.2
    have hpi0 : 0 < Real.pi := Real.pi_pos
    rw [div_le_iff₀ hDr]
    nlinarith
  have hstep2 : Real.cos (2 * Real.pi * (rNumInt M m b : ℝ) / (D : ℝ)) ≤ Real.cos ((q : ℝ) / 10000) := by
    apply Real.strictAntiOn_cos.antitoneOn
    · exact ⟨by positivity, hq_le_arg.trans harg_le_pi⟩
    · exact ⟨(by positivity : (0 : ℝ) ≤ (q : ℝ) / 10000).trans hq_le_arg, harg_le_pi⟩
    · exact hq_le_arg
  have hstep3 : Real.cos ((q : ℝ) / 10000) ≤ (cHiInt M m b : ℝ) / 100000 := by
    have hc_def : cHiInt M m b =
        if q ≤ 15700 then
          let q2 := q * q
          let q4 := q2 * q2
          let q6 := q4 * q2
          let q8 := q4 * q4
          let num := 40320 * (10 ^ 32 : ℤ) - 20160 * (10 ^ 24 : ℤ) * q2 +
            1680 * (10 ^ 16 : ℤ) * q4 - 56 * (10 ^ 8 : ℤ) * q6 + q8
          cdivInt num (40320 * (10 ^ 27 : ℤ))
        else
          let qp := 31416 - q
          let qp2 := qp * qp
          let qp4 := qp2 * qp2
          let qp6 := qp4 * qp2
          let num := -(720 * (10 ^ 24 : ℤ)) + 360 * (10 ^ 16 : ℤ) * qp2 -
            30 * (10 ^ 8 : ℤ) * qp4 + qp6
          cdivInt num (720 * (10 ^ 19 : ℤ)) := rfl
    rw [hc_def]
    split_ifs with hq_half
    · have hcos8 := cos_le_deg8 ((q : ℝ) / 10000) (by positivity)
      set num : ℤ := 40320 * (10 ^ 32 : ℤ) - 20160 * (10 ^ 24 : ℤ) * (q * q) +
        1680 * (10 ^ 16 : ℤ) * ((q * q) * (q * q)) -
        56 * (10 ^ 8 : ℤ) * (((q * q) * (q * q)) * (q * q)) +
        ((q * q) * (q * q)) * ((q * q) * (q * q))
      have hcd : num ≤ (40320 * (10 ^ 27 : ℤ)) * cdivInt num (40320 * (10 ^ 27 : ℤ)) :=
        le_mul_cdivInt num _ (by positivity)
      have hcd_r : (num : ℝ) ≤ (40320 * (10 ^ 27 : ℝ)) * (cdivInt num (40320 * (10 ^ 27 : ℤ)) : ℝ) := by
        exact_mod_cast hcd
      have hpoly : 1 - ((q : ℝ) / 10000) ^ 2 / 2 + ((q : ℝ) / 10000) ^ 4 / 24 -
          ((q : ℝ) / 10000) ^ 6 / 720 + ((q : ℝ) / 10000) ^ 8 / 40320 =
          (num : ℝ) / (40320 * (10 ^ 32 : ℝ)) := by
        dsimp [num]; push_cast; ring
      rw [hpoly] at hcos8
      have hdiv_le : (num : ℝ) / (40320 * (10 ^ 32 : ℝ)) ≤
          (cdivInt num (40320 * (10 ^ 27 : ℤ)) : ℝ) / 100000 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      exact hcos8.trans hdiv_le
    · set qp : ℤ := 31416 - q
      have hqp_nn : 0 ≤ qp := by omega
      have hqp_le : (qp : ℝ) / 10000 ≤ Real.pi := by
        have hqp_int : qp ≤ 15715 := by omega
        have hqp_r : (qp : ℝ) ≤ 15715 := by exact_mod_cast hqp_int
        linarith [Real.pi_gt_d4]
      have hpi_sub_nn : 0 ≤ Real.pi - (q : ℝ) / 10000 := by
        have hq_r : (q : ℝ) ≤ 31415 := by exact_mod_cast hq_le_max
        linarith [Real.pi_gt_d4]
      have hpi_sub_le : Real.pi - (q : ℝ) / 10000 ≤ (qp : ℝ) / 10000 := by
        have : (qp : ℝ) = 31416 - (q : ℝ) := by dsimp [qp]; push_cast; ring
        rw [this]
        linarith [Real.pi_lt_d4]
      have hcos_anti : Real.cos ((qp : ℝ) / 10000) ≤ Real.cos (Real.pi - (q : ℝ) / 10000) := by
        apply Real.strictAntiOn_cos.antitoneOn
        · exact ⟨hpi_sub_nn, hpi_sub_le.trans hqp_le⟩
        · exact ⟨by positivity, hqp_le⟩
        · exact hpi_sub_le
      rw [Real.cos_pi_sub] at hcos_anti
      have hcos6 := cos_ge_deg6 ((qp : ℝ) / 10000) (by positivity)
      set num : ℤ := -(720 * (10 ^ 24 : ℤ)) + 360 * (10 ^ 16 : ℤ) * (qp * qp) -
        30 * (10 ^ 8 : ℤ) * ((qp * qp) * (qp * qp)) +
        ((qp * qp) * (qp * qp)) * (qp * qp)
      have hcd : num ≤ (720 * (10 ^ 19 : ℤ)) * cdivInt num (720 * (10 ^ 19 : ℤ)) :=
        le_mul_cdivInt num _ (by positivity)
      have hcd_r : (num : ℝ) ≤ (720 * (10 ^ 19 : ℝ)) * (cdivInt num (720 * (10 ^ 19 : ℤ)) : ℝ) := by
        exact_mod_cast hcd
      have hpoly : -(1 - ((qp : ℝ) / 10000) ^ 2 / 2 + ((qp : ℝ) / 10000) ^ 4 / 24 -
          ((qp : ℝ) / 10000) ^ 6 / 720) = (num : ℝ) / (720 * (10 ^ 24 : ℝ)) := by
        dsimp [num]; push_cast; ring
      have hdiv_le : (num : ℝ) / (720 * (10 ^ 24 : ℝ)) ≤
          (cdivInt num (720 * (10 ^ 19 : ℤ)) : ℝ) / 100000 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith only [hcd_r]
      change Real.cos ((q : ℝ) / 10000) ≤ (cdivInt num (720 * (10 ^ 19 : ℤ)) : ℝ) / 100000
      linarith only [hcos_anti, hcos6, hpoly, hdiv_le]
  exact (hstep1.trans hstep2).trans hstep3

private lemma weight_le_uNumInt (M m ln ld b : ℕ) (hM : 0 < M) (hld : 0 < ld)
    (hy_ok : yHiInt M m ln ld b ≤ 50000)
    (x : ℝ) (hx0 : (b : ℝ) / (M : ℝ) ≤ x) (hx1 : x ≤ ((b + 1 : ℕ) : ℝ) / (M : ℝ)) :
    Real.exp (((ln : ℝ) / (ld : ℝ)) * (Real.cos (2 * Real.pi * x - 2 * Real.pi * (m : ℝ) / 24) -
      (59 / 100 : ℝ) * Real.cos (Real.pi / 24))) ≤ (uNumInt M m ln ld b : ℝ) / 100000 := by
  have hcos := cos_le_cHiInt M m b hM x hx0 hx1
  have ha := a_lower_bound
  have hlam_nn : 0 ≤ (ln : ℝ) / (ld : ℝ) := by positivity
  set y : ℤ := yHiInt M m ln ld b
  have hy_div : ((ln : ℝ) / (ld : ℝ)) * (Real.cos (2 * Real.pi * x - 2 * Real.pi * (m : ℝ) / 24) -
      (59 / 100 : ℝ) * Real.cos (Real.pi / 24)) ≤ 8 * ((y : ℝ) / 100000) := by
    have h1 : Real.cos (2 * Real.pi * x - 2 * Real.pi * (m : ℝ) / 24) -
        (59 / 100 : ℝ) * Real.cos (Real.pi / 24) ≤ ((cHiInt M m b : ℝ) - 58494) / 100000 := by
      linarith
    have h2 : ((ln : ℝ) / (ld : ℝ)) * (Real.cos (2 * Real.pi * x - 2 * Real.pi * (m : ℝ) / 24) -
        (59 / 100 : ℝ) * Real.cos (Real.pi / 24)) ≤
        ((ln : ℝ) / (ld : ℝ)) * (((cHiInt M m b : ℝ) - 58494) / 100000) :=
      mul_le_mul_of_nonneg_left h1 hlam_nn
    have hcd : (ln : ℤ) * (cHiInt M m b - 58494) ≤ (8 * (ld : ℤ)) * y :=
      le_mul_cdivInt _ _ (by positivity)
    have hcd_r : (ln : ℝ) * ((cHiInt M m b : ℝ) - 58494) ≤ (8 * (ld : ℝ)) * (y : ℝ) := by
      exact_mod_cast hcd
    have hld_r : (0 : ℝ) < (ld : ℝ) := by positivity
    have h3 : ((ln : ℝ) / (ld : ℝ)) * (((cHiInt M m b : ℝ) - 58494) / 100000) ≤
        8 * ((y : ℝ) / 100000) := by
      rw [show ((ln : ℝ) / (ld : ℝ)) * (((cHiInt M m b : ℝ) - 58494) / 100000) =
        ((ln : ℝ) * ((cHiInt M m b : ℝ) - 58494)) / ((ld : ℝ) * 100000) by ring]
      rw [div_le_iff₀ (by positivity)]
      linarith
    exact h2.trans h3
  have hexp1 : Real.exp (((ln : ℝ) / (ld : ℝ)) *
      (Real.cos (2 * Real.pi * x - 2 * Real.pi * (m : ℝ) / 24) -
        (59 / 100 : ℝ) * Real.cos (Real.pi / 24))) ≤ (Real.exp ((y : ℝ) / 100000)) ^ 8 := by
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by simpa using hy_div)
  have hy_half : (y : ℝ) / 100000 ≤ 1 / 2 := by
    have : (y : ℝ) ≤ 50000 := by exact_mod_cast hy_ok
    linarith
  have hexp_p := exp_le_poly6 ((y : ℝ) / 100000) hy_half
  set p : ℤ := pHiInt M m ln ld b
  have hp_le : 1 + (y : ℝ) / 100000 + ((y : ℝ) / 100000) ^ 2 / 2 +
      ((y : ℝ) / 100000) ^ 3 / 6 + ((y : ℝ) / 100000) ^ 4 / 24 +
      ((y : ℝ) / 100000) ^ 5 / 120 + ((y : ℝ) / 100000) ^ 6 / 360 ≤ (p : ℝ) / 100000 := by
    set pnum : ℤ := 360 * (10 ^ 30 : ℤ) + 360 * (10 ^ 25 : ℤ) * y +
      180 * (10 ^ 20 : ℤ) * (y * y) + 60 * (10 ^ 15 : ℤ) * ((y * y) * y) +
      15 * (10 ^ 10 : ℤ) * ((y * y) * (y * y)) +
      3 * (10 ^ 5 : ℤ) * (((y * y) * (y * y)) * y) +
      ((y * y) * (y * y)) * (y * y)
    have hcd : pnum ≤ (360 * (10 ^ 25 : ℤ)) * p := le_mul_cdivInt pnum _ (by positivity)
    have hcd_r : (pnum : ℝ) ≤ (360 * (10 ^ 25 : ℝ)) * (p : ℝ) := by exact_mod_cast hcd
    have hpoly : 1 + (y : ℝ) / 100000 + ((y : ℝ) / 100000) ^ 2 / 2 +
        ((y : ℝ) / 100000) ^ 3 / 6 + ((y : ℝ) / 100000) ^ 4 / 24 +
        ((y : ℝ) / 100000) ^ 5 / 120 + ((y : ℝ) / 100000) ^ 6 / 360 =
        (pnum : ℝ) / (360 * (10 ^ 30 : ℝ)) := by
      dsimp [pnum]; push_cast; ring
    rw [hpoly, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hexp_pow : (Real.exp ((y : ℝ) / 100000)) ^ 8 ≤ ((p : ℝ) / 100000) ^ 8 :=
    pow_le_pow_left₀ (Real.exp_pos _).le (hexp_p.trans hp_le) 8
  have hu_le : ((p : ℝ) / 100000) ^ 8 ≤ (uNumInt M m ln ld b : ℝ) / 100000 := by
    have hcd : p ^ 8 ≤ (10 ^ 35 : ℤ) * uNumInt M m ln ld b :=
      le_mul_cdivInt (p ^ 8) (10 ^ 35 : ℤ) (by positivity)
    have hcd_r : (p : ℝ) ^ 8 ≤ (10 ^ 35 : ℝ) * (uNumInt M m ln ld b : ℝ) := by exact_mod_cast hcd
    rw [div_pow, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  exact (hexp1.trans hexp_pow).trans hu_le

-- Boolean certificate checker
private def checkBin (M m ln ld : ℕ) (v : List ℕ) (b : ℕ) : Bool :=
  let vb := v.getD b 0
  let v0 := v.getD ((2 * b) % M) 0
  let v1 := v.getD ((2 * b + 1) % M) 0
  decide (1 ≤ vb) && decide (vb ≤ 1000000) &&
  decide (yHiInt M m ln ld b ≤ 50000) &&
  decide (uNumInt M m ln ld b * ((v0 + v1 : ℕ) : ℤ) ≤ 158540 * (vb : ℤ))

private def checkAll (M m ln ld : ℕ) (v : List ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => checkBin M m ln ld v k && checkAll M m ln ld v k

private lemma checkAll_sound (M m ln ld : ℕ) (v : List ℕ) :
    ∀ n : ℕ, checkAll M m ln ld v n = true → ∀ b : ℕ, b < n → checkBin M m ln ld v b = true
  | 0, _, _, hb => by omega
  | k + 1, h, b, hb => by
    simp only [checkAll, Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hb) with hlt | rfl
    · exact checkAll_sound M m ln ld v k h.2 b hlt
    · exact h.1

-- 1D transfer operator induction
private noncomputable def wFun (lam : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  Real.exp (lam * (Real.cos (2 * Real.pi * x - 2 * Real.pi * (m : ℝ) / 24) -
    (59 / 100 : ℝ) * Real.cos (Real.pi / 24)))

private noncomputable def gFun (lam : ℝ) (m : ℕ) (n : ℕ) (x : ℝ) : ℝ :=
  Finset.prod (Finset.range n) (fun k => wFun lam m (((2 ^ k : ℕ) : ℝ) * x))

private lemma continuous_fprod {α : Type*} [TopologicalSpace α] {ι : Type*} (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => Finset.prod s (fun i => f i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma continuous_wFun (lam : ℝ) (m : ℕ) : Continuous (wFun lam m) := by
  unfold wFun
  fun_prop

private lemma continuous_gFun (lam : ℝ) (m n : ℕ) : Continuous (gFun lam m n) := by
  unfold gFun
  exact continuous_fprod _ _ (fun k _ => (continuous_wFun lam m).comp (continuous_const.mul continuous_id))

private lemma gFun_nonneg (lam : ℝ) (m n : ℕ) (x : ℝ) : 0 ≤ gFun lam m n x := by
  unfold gFun wFun
  exact Finset.prod_nonneg (fun _ _ => (Real.exp_pos _).le)

private lemma wFun_periodic_pow (lam : ℝ) (m k : ℕ) (x : ℝ) :
    wFun lam m (((2 ^ k : ℕ) : ℝ) * (x + 1)) = wFun lam m (((2 ^ k : ℕ) : ℝ) * x) := by
  unfold wFun
  have hcos : Real.cos (2 * Real.pi * (((2 ^ k : ℕ) : ℝ) * (x + 1)) - 2 * Real.pi * (m : ℝ) / 24) =
      Real.cos (2 * Real.pi * (((2 ^ k : ℕ) : ℝ) * x) - 2 * Real.pi * (m : ℝ) / 24) := by
    have harg : 2 * Real.pi * (((2 ^ k : ℕ) : ℝ) * (x + 1)) - 2 * Real.pi * (m : ℝ) / 24 =
        (2 * Real.pi * (((2 ^ k : ℕ) : ℝ) * x) - 2 * Real.pi * (m : ℝ) / 24) +
        ((2 ^ k : ℕ) : ℤ) * (2 * Real.pi) := by push_cast; ring
    rw [harg, Real.cos_add_int_mul_two_pi]
  rw [hcos]

private lemma gFun_periodic (lam : ℝ) (m n : ℕ) (x : ℝ) : gFun lam m n (x + 1) = gFun lam m n x := by
  unfold gFun
  exact Finset.prod_congr rfl fun k _ => wFun_periodic_pow lam m k x

private lemma gFun_succ (lam : ℝ) (m n : ℕ) (x : ℝ) :
    gFun lam m (n + 1) x = wFun lam m x * gFun lam m n (2 * x) := by
  unfold gFun
  rw [Finset.prod_range_succ', mul_comm, pow_zero, Nat.cast_one, one_mul]
  apply congrArg (wFun lam m x * ·)
  refine Finset.prod_congr rfl fun k _ => ?_
  have hmul : ((2 ^ (k + 1) : ℕ) : ℝ) * x = ((2 ^ k : ℕ) : ℝ) * (2 * x) := by
    rw [pow_succ]; push_cast; ring
  rw [hmul]

private lemma bin_integral_bound (M m ln ld : ℕ) (v : List ℕ) (hM : 0 < M) (hld : 0 < ld)
    (hcert : checkAll M m ln ld v M = true) :
    ∀ n : ℕ, ∀ b : ℕ, b < M →
      ∫ x in ((b : ℝ) / (M : ℝ))..(((b + 1 : ℕ) : ℝ) / (M : ℝ)),
        gFun ((ln : ℝ) / (ld : ℝ)) m n x ≤
        (1 / (M : ℝ)) * (7927 / 10000 : ℝ) ^ n * ((v.getD b 0 : ℕ) : ℝ) := by
  have hMr : (0 : ℝ) < (M : ℝ) := by positivity
  set lam : ℝ := (ln : ℝ) / (ld : ℝ)
  intro n
  induction n with
  | zero =>
    intro b hb
    have hcb := checkAll_sound M m ln ld v M hcert b hb
    simp only [checkBin, Bool.and_eq_true, decide_eq_true_eq] at hcb
    have hvb : (1 : ℝ) ≤ ((v.getD b 0 : ℕ) : ℝ) := by exact_mod_cast hcb.1.1.1
    have hg0 : ∀ x : ℝ, gFun lam m 0 x = 1 := fun x => by simp [gFun]
    simp_rw [hg0]
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, pow_zero, mul_one]
    have hdiff : ((b + 1 : ℕ) : ℝ) / (M : ℝ) - (b : ℝ) / (M : ℝ) = 1 / (M : ℝ) := by
      push_cast; field_simp; ring
    rw [hdiff]
    have h1M : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
    nlinarith
  | succ n ih =>
    intro b hb
    have hcb := checkAll_sound M m ln ld v M hcert b hb
    simp only [checkBin, Bool.and_eq_true, decide_eq_true_eq] at hcb
    have hy_ok : yHiInt M m ln ld b ≤ 50000 := hcb.1.2
    have hcw_int : uNumInt M m ln ld b * (((v.getD ((2 * b) % M) 0 + v.getD ((2 * b + 1) % M) 0 : ℕ) : ℤ)) ≤
        158540 * ((v.getD b 0 : ℕ) : ℤ) := hcb.2
    have hba : (b : ℝ) / (M : ℝ) ≤ ((b + 1 : ℕ) : ℝ) / (M : ℝ) := by
      apply div_le_div_of_nonneg_right _ hMr.le
      exact_mod_cast Nat.le_succ b
    have hstep_pt : ∫ x in ((b : ℝ) / (M : ℝ))..(((b + 1 : ℕ) : ℝ) / (M : ℝ)), gFun lam m (n + 1) x ≤
        ∫ x in ((b : ℝ) / (M : ℝ))..(((b + 1 : ℕ) : ℝ) / (M : ℝ)),
          ((uNumInt M m ln ld b : ℝ) / 100000) * gFun lam m n (2 * x) := by
      apply intervalIntegral.integral_mono_on hba
      · exact (continuous_gFun lam m (n + 1)).intervalIntegrable _ _
      · exact (continuous_const.mul ((continuous_gFun lam m n).comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
      · intro x hx
        rw [gFun_succ]
        exact mul_le_mul_of_nonneg_right
          (weight_le_uNumInt M m ln ld b hM hld hy_ok x hx.1 hx.2) (gFun_nonneg lam m n (2 * x))
    rw [intervalIntegral.integral_const_mul] at hstep_pt
    have hcomp : ∫ x in ((b : ℝ) / (M : ℝ))..(((b + 1 : ℕ) : ℝ) / (M : ℝ)), gFun lam m n (2 * x) =
        (1 / 2 : ℝ) * ∫ u in ((2 * b : ℕ) : ℝ) / (M : ℝ)..(((2 * b + 2 : ℕ) : ℝ) / (M : ℝ)),
          gFun lam m n u := by
      have hc := intervalIntegral.integral_comp_mul_left (gFun lam m n) (a := (b : ℝ) / (M : ℝ))
        (b := ((b + 1 : ℕ) : ℝ) / (M : ℝ)) (c := (2 : ℝ)) (by norm_num)
      rw [hc, smul_eq_mul]
      have ha_eq : (2 : ℝ) * ((b : ℝ) / (M : ℝ)) = ((2 * b : ℕ) : ℝ) / (M : ℝ) := by push_cast; ring
      have hb_eq : (2 : ℝ) * (((b + 1 : ℕ) : ℝ) / (M : ℝ)) = ((2 * b + 2 : ℕ) : ℝ) / (M : ℝ) := by push_cast; ring
      rw [ha_eq, hb_eq, inv_eq_one_div]
    have hadj : ∫ u in ((2 * b : ℕ) : ℝ) / (M : ℝ)..(((2 * b + 2 : ℕ) : ℝ) / (M : ℝ)), gFun lam m n u =
        (∫ u in ((2 * b : ℕ) : ℝ) / (M : ℝ)..(((2 * b + 1 : ℕ) : ℝ) / (M : ℝ)), gFun lam m n u) +
        (∫ u in ((2 * b + 1 : ℕ) : ℝ) / (M : ℝ)..(((2 * b + 2 : ℕ) : ℝ) / (M : ℝ)), gFun lam m n u) :=
      (intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
        ((continuous_gFun lam m n).intervalIntegrable _ _)
        ((continuous_gFun lam m n).intervalIntegrable _ _)).symm
    have hshift : ∀ k : ℕ, k < 2 * M →
        ∫ u in ((k : ℝ) / (M : ℝ))..(((k + 1 : ℕ) : ℝ) / (M : ℝ)), gFun lam m n u =
        ∫ u in (((k % M : ℕ) : ℝ) / (M : ℝ))..((((k % M + 1 : ℕ) : ℝ) / (M : ℝ))), gFun lam m n u := by
      intro k hk
      by_cases hlt : k < M
      · rw [Nat.mod_eq_of_lt hlt]
      · have hge : M ≤ k := Nat.le_of_not_lt hlt
        have hmod : k % M = k - M := by
          have hkm : k = (k - M) + M := by omega
          conv_lhs => rw [hkm]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        have h1 : (k : ℝ) / (M : ℝ) = (((k - M : ℕ) : ℝ) / (M : ℝ)) + 1 := by
          have hk' : (k : ℝ) = ((k - M : ℕ) : ℝ) + (M : ℝ) := by exact_mod_cast (by omega : k = (k - M) + M)
          rw [hk']; field_simp
        have h2 : ((k + 1 : ℕ) : ℝ) / (M : ℝ) = ((((k - M + 1 : ℕ) : ℝ) / (M : ℝ))) + 1 := by
          have hk' : ((k + 1 : ℕ) : ℝ) = ((k - M + 1 : ℕ) : ℝ) + (M : ℝ) := by
            exact_mod_cast (by omega : k + 1 = (k - M + 1) + M)
          rw [hk']; field_simp
        rw [h1, h2]
        have htr := intervalIntegral.integral_comp_add_right (gFun lam m n) (1 : ℝ)
          (a := ((k - M : ℕ) : ℝ) / (M : ℝ)) (b := ((k - M + 1 : ℕ) : ℝ) / (M : ℝ))
        rw [← htr]
        exact intervalIntegral.integral_congr (fun u _ => gFun_periodic lam m n u)
    have h2b_lt : 2 * b < 2 * M := by omega
    have h2b1_lt : 2 * b + 1 < 2 * M := by omega
    have hJ0 := ih ((2 * b) % M) (Nat.mod_lt _ hM)
    have hJ1 := ih ((2 * b + 1) % M) (Nat.mod_lt _ hM)
    rw [← hshift (2 * b) h2b_lt] at hJ0
    rw [← hshift (2 * b + 1) h2b1_lt] at hJ1
    have hu_nn : (0 : ℝ) ≤ (uNumInt M m ln ld b : ℝ) / 100000 := by
      have h0 : 0 ≤ Real.exp (lam * (Real.cos (2 * Real.pi * ((b : ℝ) / (M : ℝ)) - 2 * Real.pi * (m : ℝ) / 24) -
        (59 / 100 : ℝ) * Real.cos (Real.pi / 24))) := (Real.exp_pos _).le
      exact h0.trans (weight_le_uNumInt M m ln ld b hM hld hy_ok ((b : ℝ) / (M : ℝ)) le_rfl hba)
    have hcomb : ((uNumInt M m ln ld b : ℝ) / 100000) *
        ((1 / 2 : ℝ) * ((∫ u in ((2 * b : ℕ) : ℝ) / (M : ℝ)..(((2 * b + 1 : ℕ) : ℝ) / (M : ℝ)), gFun lam m n u) +
          (∫ u in ((2 * b + 1 : ℕ) : ℝ) / (M : ℝ)..(((2 * b + 2 : ℕ) : ℝ) / (M : ℝ)), gFun lam m n u))) ≤
        ((uNumInt M m ln ld b : ℝ) / 100000) * ((1 / 2 : ℝ) *
          ((1 / (M : ℝ)) * (7927 / 10000 : ℝ) ^ n * ((v.getD ((2 * b) % M) 0 : ℕ) : ℝ) +
           (1 / (M : ℝ)) * (7927 / 10000 : ℝ) ^ n * ((v.getD ((2 * b + 1) % M) 0 : ℕ) : ℝ))) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add hJ0 hJ1) (by norm_num)) hu_nn
    have hcw_r : (uNumInt M m ln ld b : ℝ) *
        (((v.getD ((2 * b) % M) 0 : ℕ) : ℝ) + ((v.getD ((2 * b + 1) % M) 0 : ℕ) : ℝ)) ≤
        158540 * ((v.getD b 0 : ℕ) : ℝ) := by exact_mod_cast hcw_int
    have hfac : 0 ≤ (1 / (M : ℝ)) * (7927 / 10000 : ℝ) ^ n := by positivity
    have hfinal : ((uNumInt M m ln ld b : ℝ) / 100000) * ((1 / 2 : ℝ) *
        ((1 / (M : ℝ)) * (7927 / 10000 : ℝ) ^ n * ((v.getD ((2 * b) % M) 0 : ℕ) : ℝ) +
         (1 / (M : ℝ)) * (7927 / 10000 : ℝ) ^ n * ((v.getD ((2 * b + 1) % M) 0 : ℕ) : ℝ))) ≤
        (1 / (M : ℝ)) * (7927 / 10000 : ℝ) ^ (n + 1) * ((v.getD b 0 : ℕ) : ℝ) := by
      rw [pow_succ]
      have hlhs : ((uNumInt M m ln ld b : ℝ) / 100000) * ((1 / 2 : ℝ) *
          ((1 / (M : ℝ)) * (7927 / 10000 : ℝ) ^ n * ((v.getD ((2 * b) % M) 0 : ℕ) : ℝ) +
           (1 / (M : ℝ)) * (7927 / 10000 : ℝ) ^ n * ((v.getD ((2 * b + 1) % M) 0 : ℕ) : ℝ))) =
          ((1 / (M : ℝ)) * (7927 / 10000 : ℝ) ^ n) *
          ((uNumInt M m ln ld b : ℝ) * (((v.getD ((2 * b) % M) 0 : ℕ) : ℝ) +
            ((v.getD ((2 * b + 1) % M) 0 : ℕ) : ℝ)) / 200000) := by ring
      rw [hlhs]
      have hdiv : (uNumInt M m ln ld b : ℝ) * (((v.getD ((2 * b) % M) 0 : ℕ) : ℝ) +
          ((v.getD ((2 * b + 1) % M) 0 : ℕ) : ℝ)) / 200000 ≤
          (7927 / 10000 : ℝ) * ((v.getD b 0 : ℕ) : ℝ) := by linarith
      calc ((1 / (M : ℝ)) * (7927 / 10000 : ℝ) ^ n) * _
          ≤ ((1 / (M : ℝ)) * (7927 / 10000 : ℝ) ^ n) * ((7927 / 10000 : ℝ) * ((v.getD b 0 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hdiv hfac
        _ = (1 / (M : ℝ)) * ((7927 / 10000 : ℝ) ^ n * (7927 / 10000 : ℝ)) * ((v.getD b 0 : ℕ) : ℝ) := by ring
    calc ∫ x in ((b : ℝ) / (M : ℝ))..(((b + 1 : ℕ) : ℝ) / (M : ℝ)), gFun lam m (n + 1) x
        ≤ ((uNumInt M m ln ld b : ℝ) / 100000) *
          ∫ x in ((b : ℝ) / (M : ℝ))..(((b + 1 : ℕ) : ℝ) / (M : ℝ)), gFun lam m n (2 * x) := hstep_pt
      _ = ((uNumInt M m ln ld b : ℝ) / 100000) *
          ((1 / 2 : ℝ) * ((∫ u in ((2 * b : ℕ) : ℝ) / (M : ℝ)..(((2 * b + 1 : ℕ) : ℝ) / (M : ℝ)), gFun lam m n u) +
            (∫ u in ((2 * b + 1 : ℕ) : ℝ) / (M : ℝ)..(((2 * b + 2 : ℕ) : ℝ) / (M : ℝ)), gFun lam m n u))) := by
          rw [hcomp, hadj]
      _ ≤ _ := hcomb.trans hfinal

private lemma unit_integral_bound_of_cert (M m ln ld : ℕ) (v : List ℕ)
    (hM : 0 < M) (hln : 0 < ln) (hld : 0 < ld)
    (hcert : checkAll M m ln ld v M = true) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ n : ℕ,
      ∫ x in (0 : ℝ)..1, gFun lam m n x ≤ (1000000 : ℝ) * (7927 / 10000 : ℝ) ^ n := by
  refine ⟨(ln : ℝ) / (ld : ℝ), by positivity, fun n => ?_⟩
  have hMr : (0 : ℝ) < (M : ℝ) := by positivity
  have hsum_eq : ∑ b ∈ Finset.range M,
      ∫ x in ((b : ℝ) / (M : ℝ))..(((b + 1 : ℕ) : ℝ) / (M : ℝ)), gFun ((ln : ℝ) / (ld : ℝ)) m n x =
      ∫ x in (0 : ℝ)..1, gFun ((ln : ℝ) / (ld : ℝ)) m n x := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume)
      (a := fun k : ℕ => (k : ℝ) / (M : ℝ))
      (f := gFun ((ln : ℝ) / (ld : ℝ)) m n) (n := M)
      (fun k _ => (continuous_gFun _ m n).intervalIntegrable _ _)
    simp only [Nat.cast_zero, zero_div, div_self (ne_of_gt hMr)] at h
    exact h
  rw [← hsum_eq]
  calc ∑ b ∈ Finset.range M,
        ∫ x in ((b : ℝ) / (M : ℝ))..(((b + 1 : ℕ) : ℝ) / (M : ℝ)), gFun ((ln : ℝ) / (ld : ℝ)) m n x
      ≤ ∑ b ∈ Finset.range M, (1 / (M : ℝ)) * (7927 / 10000 : ℝ) ^ n * ((v.getD b 0 : ℕ) : ℝ) := by
        refine Finset.sum_le_sum fun b hb => ?_
        exact bin_integral_bound M m ln ld v hM hld hcert n b (Finset.mem_range.mp hb)
    _ ≤ ∑ _b ∈ Finset.range M, (1 / (M : ℝ)) * (7927 / 10000 : ℝ) ^ n * (1000000 : ℝ) := by
        refine Finset.sum_le_sum fun b hb => ?_
        have hcb := checkAll_sound M m ln ld v M hcert b (Finset.mem_range.mp hb)
        simp only [checkBin, Bool.and_eq_true, decide_eq_true_eq] at hcb
        have hvb : ((v.getD b 0 : ℕ) : ℝ) ≤ 1000000 := by exact_mod_cast hcb.1.1.2
        exact mul_le_mul_of_nonneg_left hvb (by positivity)
    _ = (1000000 : ℝ) * (7927 / 10000 : ℝ) ^ n := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp

private def vec0 : List Nat := [
  1000000, 159287, 86965, 97864, 78649, 22535, 24987, 89395,
  79430, 13069, 8505, 18214, 18529, 11388, 17422, 90855,
  84568, 12922, 7103, 9177, 7827, 2945, 3884, 19610,
  19691, 4685, 3768, 11533, 13246, 10700, 18406, 109512,
  105630, 16493, 8909, 10254, 8306, 2526, 2927, 11479,
  10682, 1979, 1406, 3509, 3870, 2823, 4853, 30072,
  30670, 5598, 3492, 5438, 5131, 2307, 3424, 20166,
  22066, 6017, 5312, 18209, 22336, 19634, 35703, 223334,
  223334, 35703, 19634, 22336, 18209, 5312, 6017, 22066,
  20166, 3424, 2307, 5131, 5438, 3492, 5598, 30670,
  30072, 4853, 2823, 3870, 3509, 1406, 1979, 10682,
  11479, 2927, 2526, 8306, 10254, 8909, 16493, 105630,
  109512, 18406, 10700, 13246, 11533, 3768, 4685, 19691,
  19610, 3884, 2945, 7827, 9177, 7103, 12922, 84568,
  90855, 17422, 11388, 18529, 18214, 8505, 13069, 79430,
  89395, 24987, 22535, 78649, 97864, 86965, 159287, 1000000
]

private def vec1 : List Nat := [
  1000000, 174392, 122857, 80530, 120658, 21901, 27695, 65440,
  122092, 17248, 12517, 12772, 23656, 8334, 15282, 60471,
  123392, 18486, 12125, 8033, 12179, 2559, 3652, 11527,
  23866, 4558, 4087, 6055, 12797, 6068, 12945, 62909,
  135521, 22006, 14729, 9329, 13631, 2478, 3149, 7764,
  14718, 2220, 1704, 1945, 3815, 1531, 3084, 14260,
  31467, 5483, 4054, 3216, 5381, 1341, 2164, 8117,
  18385, 4064, 4062, 6945, 15867, 8429, 19407, 102842,
  232820, 39975, 27825, 18086, 26971, 4889, 6197, 14734,
  27752, 3973, 2931, 3052, 5789, 2095, 3961, 16208,
  34313, 5350, 3663, 2540, 4043, 894, 1346, 4495,
  9865, 2002, 1910, 3019, 6816, 3458, 7903, 41197,
  95277, 16626, 11968, 8157, 12829, 2509, 3430, 9100,
  18557, 3009, 2481, 3041, 6396, 2748, 5921, 29229,
  68732, 12744, 10002, 8405, 14864, 3906, 6627, 26073,
  61758, 14236, 14791, 26213, 61866, 33845, 79966, 433453
]

private def vec2 : List Nat := [
  1000000, 177512, 151358, 51164, 151826, 16835, 22751, 33391,
  148368, 17075, 12703, 5633, 20628, 4198, 9261, 27536,
  145958, 20516, 14973, 4695, 13529, 1613, 2418, 4583,
  23344, 3573, 3482, 2310, 10561, 3027, 8593, 34620,
  211262, 34939, 28191, 9165, 26596, 2931, 4008, 6049,
  28093, 3435, 2757, 1339, 5440, 1245, 3124, 10679,
  65679, 10794, 9268, 3435, 11734, 1660, 2951, 6627,
  39839, 7160, 8137, 6245, 32717, 10627, 33787, 150417
]

private def vec3 : List Nat := [
  1000000, 221353, 206633, 39819, 199100, 18249, 22491, 18599,
  182920, 22531, 15781, 3415, 21616, 3425, 7867, 14848,
  214720, 38259, 30764, 5494, 27471, 2717, 3887, 3993,
  51751, 8818, 8858, 2813, 26247, 6101, 20101, 52482
]

private def vec4 : List Nat := [
  1000000, 330849, 341510, 18599, 303081, 15175, 12425, 3202,
  218410, 24345, 11633, 483, 9254, 793, 1511, 1257,
  175732, 37438, 27062, 1138, 15934, 765, 678, 211,
  19291, 3163, 2404, 169, 5695, 875, 2974, 4310
]

private def vec5 : List Nat := [
  1000000, 493531, 475838, 25323, 373259, 27080, 17381, 3655,
  272259, 54027, 29340, 1327, 26667, 3892, 6755, 4431
]

private def vec6 : List Nat := [
  786603, 869818, 1000000, 38241, 744715, 72142, 25012, 2332,
  403301, 129206, 57610, 1320, 25699, 4156, 3715, 1196
]

private def vec7 : List Nat := [
  294410, 636613, 1000000, 54628, 839552, 151944, 37574, 2473,
  368520, 211370, 104013, 2514, 26917, 5889, 2845, 542
]

private def vec8 : List Nat := [
  112232, 435910, 993193, 84802, 1000000, 331473, 68821, 3655,
  338026, 348249, 217691, 6421, 38758, 10627, 3167, 380
]

private def vec9 : List Nat := [
  39265, 254746, 859867, 115115, 1000000, 687304, 122055, 5986,
  264330, 496860, 440864, 17100, 57610, 23718, 4212, 345
]

private def vec10 : List Nat := [
  10522, 107192, 538740, 111071, 652874, 1000000, 170018, 8498,
  138967, 489053, 674353, 36878, 67908, 46024, 5451, 329
]

private def vec11 : List Nat := [
  2517, 37173, 263962, 86856, 303911, 1000000, 205052, 12193,
  54686, 357388, 795012, 69389, 66612, 75716, 7947, 391
]

private def vec12 : List Nat := [
  872, 16594, 148544, 78908, 153903, 1000000, 288035, 25267,
  25267, 288035, 1000000, 153903, 78908, 148544, 16594, 872
]

private lemma cert_0 : checkAll 128 0 3 4 vec0 128 = true := by decide
private lemma cert_1 : checkAll 128 1 3 4 vec1 128 = true := by decide
private lemma cert_2 : checkAll 64 2 7 8 vec2 64 = true := by decide
private lemma cert_3 : checkAll 32 3 1 1 vec3 32 = true := by decide
private lemma cert_4 : checkAll 32 4 3 2 vec4 32 = true := by decide
private lemma cert_5 : checkAll 16 5 3 2 vec5 16 = true := by decide
private lemma cert_6 : checkAll 16 6 7 4 vec6 16 = true := by decide
private lemma cert_7 : checkAll 16 7 7 4 vec7 16 = true := by decide
private lemma cert_8 : checkAll 16 8 7 4 vec8 16 = true := by decide
private lemma cert_9 : checkAll 16 9 7 4 vec9 16 = true := by decide
private lemma cert_10 : checkAll 16 10 7 4 vec10 16 = true := by decide
private lemma cert_11 : checkAll 16 11 7 4 vec11 16 = true := by decide
private lemma cert_12 : checkAll 16 12 7 4 vec12 16 = true := by decide

private lemma mode_bound_le12 (m : ℕ) (hm : m ≤ 12) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ n : ℕ,
      ∫ x in (0 : ℝ)..1, gFun lam m n x ≤ (1000000 : ℝ) * (7927 / 10000 : ℝ) ^ n := by
  interval_cases m
  · exact unit_integral_bound_of_cert 128 0 3 4 vec0 (by decide) (by decide) (by decide) cert_0
  · exact unit_integral_bound_of_cert 128 1 3 4 vec1 (by decide) (by decide) (by decide) cert_1
  · exact unit_integral_bound_of_cert 64 2 7 8 vec2 (by decide) (by decide) (by decide) cert_2
  · exact unit_integral_bound_of_cert 32 3 1 1 vec3 (by decide) (by decide) (by decide) cert_3
  · exact unit_integral_bound_of_cert 32 4 3 2 vec4 (by decide) (by decide) (by decide) cert_4
  · exact unit_integral_bound_of_cert 16 5 3 2 vec5 (by decide) (by decide) (by decide) cert_5
  · exact unit_integral_bound_of_cert 16 6 7 4 vec6 (by decide) (by decide) (by decide) cert_6
  · exact unit_integral_bound_of_cert 16 7 7 4 vec7 (by decide) (by decide) (by decide) cert_7
  · exact unit_integral_bound_of_cert 16 8 7 4 vec8 (by decide) (by decide) (by decide) cert_8
  · exact unit_integral_bound_of_cert 16 9 7 4 vec9 (by decide) (by decide) (by decide) cert_9
  · exact unit_integral_bound_of_cert 16 10 7 4 vec10 (by decide) (by decide) (by decide) cert_10
  · exact unit_integral_bound_of_cert 16 11 7 4 vec11 (by decide) (by decide) (by decide) cert_11
  · exact unit_integral_bound_of_cert 16 12 7 4 vec12 (by decide) (by decide) (by decide) cert_12

private lemma wFun_sym (lam : ℝ) (m : Fin 24) (k : ℕ) (x : ℝ) :
    wFun lam m.val (((2 ^ k : ℕ) : ℝ) * x) = wFun lam (24 - m.val) (((2 ^ k : ℕ) : ℝ) * (1 - x)) := by
  unfold wFun
  have hcast : ((24 - m.val : ℕ) : ℝ) = 24 - (m.val : ℝ) := by
    rw [Nat.cast_sub (le_of_lt m.isLt)]; norm_num
  have hcos : Real.cos (2 * Real.pi * (((2 ^ k : ℕ) : ℝ) * (1 - x)) - 2 * Real.pi * ((24 - m.val : ℕ) : ℝ) / 24) =
      Real.cos (2 * Real.pi * (((2 ^ k : ℕ) : ℝ) * x) - 2 * Real.pi * (m.val : ℝ) / 24) := by
    rw [hcast]
    have harg : 2 * Real.pi * (((2 ^ k : ℕ) : ℝ) * (1 - x)) - 2 * Real.pi * (24 - (m.val : ℝ)) / 24 =
        -(2 * Real.pi * (((2 ^ k : ℕ) : ℝ) * x) - 2 * Real.pi * (m.val : ℝ) / 24) +
        ((((2 ^ k : ℕ) : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
    rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_neg]
  rw [hcos]

private lemma mode_bound_all (m : Fin 24) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ n : ℕ,
      ∫ x in (0 : ℝ)..1, gFun lam m.val n x ≤ (1000000 : ℝ) * (7927 / 10000 : ℝ) ^ n := by
  by_cases hm : m.val ≤ 12
  · exact mode_bound_le12 m.val hm
  · have hm' : 24 - m.val ≤ 12 := by omega
    obtain ⟨lam, hlam, hbd⟩ := mode_bound_le12 (24 - m.val) hm'
    refine ⟨lam, hlam, fun n => ?_⟩
    have hsym : ∫ x in (0 : ℝ)..1, gFun lam m.val n x = ∫ x in (0 : ℝ)..1, gFun lam (24 - m.val) n x := by
      have h1 : ∀ x : ℝ, gFun lam m.val n x = gFun lam (24 - m.val) n (1 - x) := fun x =>
        Finset.prod_congr rfl fun k _ => wFun_sym lam m k x
      have h2 := intervalIntegral.integral_comp_sub_left (gFun lam (24 - m.val) n) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
      have h3 : (1 : ℝ) - 1 = 0 := by norm_num
      have h4 : (1 : ℝ) - 0 = 1 := by norm_num
      rw [h3, h4] at h2
      rw [← h2]
      exact intervalIntegral.integral_congr (fun x _ => h1 x)
    rw [hsym]
    exact hbd n

private lemma re_rot_exp (θ t : ℝ) :
    (Complex.exp ((-(θ : ℝ) : ℂ) * Complex.I) * Complex.exp (((t : ℝ) : ℂ) * Complex.I)).re =
      Real.cos (t - θ) := by
  rw [← Complex.exp_add]
  have harg : (-(θ : ℝ) : ℂ) * Complex.I + ((t : ℝ) : ℂ) * Complex.I = ((t - θ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

end LinnikK3CwPolytopeAux

theorem LinnikK3Outside.polytopeMeasure :
    ∃ C : ℝ, 0 < C ∧ ∀ i j : ℕ, 1 ≤ i + j → let e : ℝ → ℂ := fun t => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I); let blk : ℝ × ℝ → ℂ := fun p => (((i + j : ℕ) : ℝ) : ℂ)⁻¹ * (Finset.sum (Finset.range i) (fun k => e (((2 ^ k : ℕ) : ℝ) * p.1)) + Finset.sum (Finset.range j) (fun k => e (((2 ^ k : ℕ) : ℝ) * p.2))); let inPoly : ℂ → Prop := fun w => ∀ m : Fin 24, (Complex.exp ((-(2 * Real.pi * (m : ℝ) / 24 : ℝ) : ℂ) * Complex.I) * w).re ≤ (59 / 100 : ℝ) * Real.cos (Real.pi / 24); MeasureTheory.volume {p : ℝ × ℝ | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 ∧ ¬inPoly (blk p)} ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-(67 / 200 : ℝ) * ((i + j : ℕ) : ℝ))) := by
  refine ⟨24 * (1000000 : ℝ) ^ 2, by positivity, ?_⟩
  intro i j hij
  dsimp only
  set e : ℝ → ℂ := fun t => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
  set blk : ℝ × ℝ → ℂ := fun p =>
    (((i + j : ℕ) : ℝ) : ℂ)⁻¹ *
      (Finset.sum (Finset.range i) (fun k => e (((2 ^ k : ℕ) : ℝ) * p.1)) +
       Finset.sum (Finset.range j) (fun k => e (((2 ^ k : ℕ) : ℝ) * p.2)))
  set a : ℝ := (59 / 100 : ℝ) * Real.cos (Real.pi / 24)
  set E : Fin 24 → Set (ℝ × ℝ) := fun m =>
    {p : ℝ × ℝ | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 ∧
      a < (Complex.exp ((-(2 * Real.pi * (m : ℝ) / 24 : ℝ) : ℂ) * Complex.I) * blk p).re}
  have hsub : {p : ℝ × ℝ | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 ∧
      ¬∀ m : Fin 24, (Complex.exp ((-(2 * Real.pi * (m : ℝ) / 24 : ℝ) : ℂ) * Complex.I) * blk p).re ≤ a} ⊆
      ⋃ m : Fin 24, E m := by
    intro p hp
    rcases hp with ⟨hp1, hp2, hnot⟩
    push Not at hnot
    rcases hnot with ⟨m, hm⟩
    exact Set.mem_iUnion.mpr ⟨m, hp1, hp2, hm⟩
  have hunion : MeasureTheory.volume {p : ℝ × ℝ | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 ∧
      ¬∀ m : Fin 24, (Complex.exp ((-(2 * Real.pi * (m : ℝ) / 24 : ℝ) : ℂ) * Complex.I) * blk p).re ≤ a} ≤
      ∑ m : Fin 24, MeasureTheory.volume (E m) := by
    calc MeasureTheory.volume _ ≤ MeasureTheory.volume (⋃ m : Fin 24, E m) := MeasureTheory.measure_mono hsub
      _ ≤ ∑' m : Fin 24, MeasureTheory.volume (E m) := MeasureTheory.measure_iUnion_le E
      _ = ∑ m : Fin 24, MeasureTheory.volume (E m) := tsum_fintype _
  have hmode : ∀ m : Fin 24, MeasureTheory.volume (E m) ≤
      ENNReal.ofReal ((1000000 : ℝ) ^ 2 * (7927 / 10000 : ℝ) ^ (i + j)) := by
    intro m
    obtain ⟨lam, hlam, hbd⟩ := LinnikK3CwPolytopeAux.mode_bound_all m
    have hre_blk : ∀ p : ℝ × ℝ,
        (Complex.exp ((-(2 * Real.pi * (m : ℝ) / 24 : ℝ) : ℂ) * Complex.I) * blk p).re =
        ((i + j : ℕ) : ℝ)⁻¹ *
          ((∑ k ∈ Finset.range i, Real.cos (2 * Real.pi * (((2 ^ k : ℕ) : ℝ) * p.1) - 2 * Real.pi * (m.val : ℝ) / 24)) +
           (∑ k ∈ Finset.range j, Real.cos (2 * Real.pi * (((2 ^ k : ℕ) : ℝ) * p.2) - 2 * Real.pi * (m.val : ℝ) / 24))) := by
      intro p
      dsimp only [blk, e]
      rw [← Complex.ofReal_inv, mul_left_comm, Complex.re_ofReal_mul, mul_add,
        Finset.mul_sum, Finset.mul_sum, Complex.add_re, Complex.re_sum, Complex.re_sum]
      congr 1
      congr 1
      · refine Finset.sum_congr rfl fun k _ => ?_
        exact LinnikK3CwPolytopeAux.re_rot_exp (2 * Real.pi * (m.val : ℝ) / 24)
          (2 * Real.pi * (((2 ^ k : ℕ) : ℝ) * p.1))
      · refine Finset.sum_congr rfl fun k _ => ?_
        exact LinnikK3CwPolytopeAux.re_rot_exp (2 * Real.pi * (m.val : ℝ) / 24)
          (2 * Real.pi * (((2 ^ k : ℕ) : ℝ) * p.2))
    have hpt : ∀ p ∈ E m,
        (1 : ENNReal) ≤ ENNReal.ofReal (LinnikK3CwPolytopeAux.gFun lam m.val i p.1 *
          LinnikK3CwPolytopeAux.gFun lam m.val j p.2) := by
      intro p hp
      have hlt : a < (Complex.exp ((-(2 * Real.pi * (m : ℝ) / 24 : ℝ) : ℂ) * Complex.I) * blk p).re := hp.2.2
      rw [hre_blk p] at hlt
      have hij_pos : (0 : ℝ) < ((i + j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < i + j)
      have hsum_pos : 0 <
          (∑ k ∈ Finset.range i, (Real.cos (2 * Real.pi * (((2 ^ k : ℕ) : ℝ) * p.1) - 2 * Real.pi * (m.val : ℝ) / 24) - a)) +
          (∑ k ∈ Finset.range j, (Real.cos (2 * Real.pi * (((2 ^ k : ℕ) : ℝ) * p.2) - 2 * Real.pi * (m.val : ℝ) / 24) - a)) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hmul_lt := (lt_inv_mul_iff₀ hij_pos).mp hlt
        have hij_cast : ((i + j : ℕ) : ℝ) = (i : ℝ) + (j : ℝ) := by push_cast; ring
        rw [hij_cast] at hmul_lt
        linarith
      have hprod_eq : LinnikK3CwPolytopeAux.gFun lam m.val i p.1 * LinnikK3CwPolytopeAux.gFun lam m.val j p.2 =
          Real.exp (lam *
            ((∑ k ∈ Finset.range i, (Real.cos (2 * Real.pi * (((2 ^ k : ℕ) : ℝ) * p.1) - 2 * Real.pi * (m.val : ℝ) / 24) - a)) +
             (∑ k ∈ Finset.range j, (Real.cos (2 * Real.pi * (((2 ^ k : ℕ) : ℝ) * p.2) - 2 * Real.pi * (m.val : ℝ) / 24) - a)))) := by
        unfold LinnikK3CwPolytopeAux.gFun LinnikK3CwPolytopeAux.wFun
        rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add]
        congr 1
        rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]
      have hge1 : (1 : ℝ) ≤ LinnikK3CwPolytopeAux.gFun lam m.val i p.1 * LinnikK3CwPolytopeAux.gFun lam m.val j p.2 := by
        rw [hprod_eq]
        exact Real.one_le_exp (mul_nonneg hlam.le hsum_pos.le)
      simpa using ENNReal.ofReal_le_ofReal hge1
    have hE_meas : MeasurableSet (E m) := by
      have hcont_re : Continuous (fun p : ℝ × ℝ =>
          (Complex.exp ((-(2 * Real.pi * (m : ℝ) / 24 : ℝ) : ℂ) * Complex.I) * blk p).re) := by
        have hfun : (fun p : ℝ × ℝ =>
            (Complex.exp ((-(2 * Real.pi * (m : ℝ) / 24 : ℝ) : ℂ) * Complex.I) * blk p).re) =
            (fun p : ℝ × ℝ => ((i + j : ℕ) : ℝ)⁻¹ *
              ((∑ k ∈ Finset.range i, Real.cos (2 * Real.pi * (((2 ^ k : ℕ) : ℝ) * p.1) - 2 * Real.pi * (m.val : ℝ) / 24)) +
               (∑ k ∈ Finset.range j, Real.cos (2 * Real.pi * (((2 ^ k : ℕ) : ℝ) * p.2) - 2 * Real.pi * (m.val : ℝ) / 24)))) :=
          funext hre_blk
        rw [hfun]
        fun_prop
      have h1 : MeasurableSet {p : ℝ × ℝ | p.1 ∈ Set.Icc (0 : ℝ) 1} := measurableSet_Icc.preimage measurable_fst
      have h2 : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Set.Icc (0 : ℝ) 1} := measurableSet_Icc.preimage measurable_snd
      have h3 : MeasurableSet {p : ℝ × ℝ | a < (Complex.exp ((-(2 * Real.pi * (m : ℝ) / 24 : ℝ) : ℂ) * Complex.I) * blk p).re} :=
        (isOpen_lt continuous_const hcont_re).measurableSet
      exact h1.inter (h2.inter h3)
    have hE_sub : E m ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := fun p hp => ⟨hp.1, hp.2.1⟩
    have hvol_le : MeasureTheory.volume (E m) ≤
        ∫⁻ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
          ENNReal.ofReal (LinnikK3CwPolytopeAux.gFun lam m.val i p.1 *
            LinnikK3CwPolytopeAux.gFun lam m.val j p.2) := by
      calc MeasureTheory.volume (E m)
          = ∫⁻ _ in E m, (1 : ENNReal) := by simp
        _ ≤ ∫⁻ p in E m, ENNReal.ofReal (LinnikK3CwPolytopeAux.gFun lam m.val i p.1 *
              LinnikK3CwPolytopeAux.gFun lam m.val j p.2) :=
            MeasureTheory.setLIntegral_mono_ae' hE_meas (Filter.Eventually.of_forall hpt)
        _ ≤ ∫⁻ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
              ENNReal.ofReal (LinnikK3CwPolytopeAux.gFun lam m.val i p.1 *
                LinnikK3CwPolytopeAux.gFun lam m.val j p.2) :=
            MeasureTheory.lintegral_mono_set hE_sub
    have hprod_lint :
        ∫⁻ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
          ENNReal.ofReal (LinnikK3CwPolytopeAux.gFun lam m.val i p.1 *
            LinnikK3CwPolytopeAux.gFun lam m.val j p.2) =
        (∫⁻ x in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (LinnikK3CwPolytopeAux.gFun lam m.val i x)) *
        (∫⁻ y in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (LinnikK3CwPolytopeAux.gFun lam m.val j y)) := by
      have hmul_ofReal : ∀ p : ℝ × ℝ,
          ENNReal.ofReal (LinnikK3CwPolytopeAux.gFun lam m.val i p.1 *
            LinnikK3CwPolytopeAux.gFun lam m.val j p.2) =
          ENNReal.ofReal (LinnikK3CwPolytopeAux.gFun lam m.val i p.1) *
          ENNReal.ofReal (LinnikK3CwPolytopeAux.gFun lam m.val j p.2) :=
        fun p => ENNReal.ofReal_mul (LinnikK3CwPolytopeAux.gFun_nonneg lam m.val i p.1)
      simp_rw [hmul_ofReal]
      rw [MeasureTheory.Measure.volume_eq_prod, ← MeasureTheory.Measure.prod_restrict]
      exact MeasureTheory.lintegral_prod_mul
        ((ENNReal.continuous_ofReal.comp (LinnikK3CwPolytopeAux.continuous_gFun lam m.val i)).measurable.aemeasurable)
        ((ENNReal.continuous_ofReal.comp (LinnikK3CwPolytopeAux.continuous_gFun lam m.val j)).measurable.aemeasurable)
    have h1d : ∀ n : ℕ,
        ∫⁻ x in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (LinnikK3CwPolytopeAux.gFun lam m.val n x) =
        ENNReal.ofReal (∫ x in (0 : ℝ)..1, LinnikK3CwPolytopeAux.gFun lam m.val n x) := by
      intro n
      have hIcc_Ioc : MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Icc (0 : ℝ) 1) =
          MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioc (0 : ℝ) 1) :=
        MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioc_ae_eq_Icc.symm
      rw [hIcc_Ioc]
      have hint : MeasureTheory.IntegrableOn (LinnikK3CwPolytopeAux.gFun lam m.val n) (Set.Ioc 0 1) MeasureTheory.volume :=
        ((LinnikK3CwPolytopeAux.continuous_gFun lam m.val n).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall (fun x => LinnikK3CwPolytopeAux.gFun_nonneg lam m.val n x))]
      rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    rw [hprod_lint, h1d i, h1d j] at hvol_le
    have hi_bd := hbd i
    have hj_bd := hbd j
    calc MeasureTheory.volume (E m)
        ≤ ENNReal.ofReal (∫ x in (0 : ℝ)..1, LinnikK3CwPolytopeAux.gFun lam m.val i x) *
          ENNReal.ofReal (∫ y in (0 : ℝ)..1, LinnikK3CwPolytopeAux.gFun lam m.val j y) := hvol_le
      _ ≤ ENNReal.ofReal ((1000000 : ℝ) * (7927 / 10000 : ℝ) ^ i) *
          ENNReal.ofReal ((1000000 : ℝ) * (7927 / 10000 : ℝ) ^ j) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hi_bd) (ENNReal.ofReal_le_ofReal hj_bd)
      _ = ENNReal.ofReal (((1000000 : ℝ) * (7927 / 10000 : ℝ) ^ i) *
            ((1000000 : ℝ) * (7927 / 10000 : ℝ) ^ j)) := (ENNReal.ofReal_mul (by positivity)).symm
      _ = ENNReal.ofReal ((1000000 : ℝ) ^ 2 * (7927 / 10000 : ℝ) ^ (i + j)) := by
          congr 1; rw [pow_add]; ring
  have hsum_bd : ∑ m : Fin 24, MeasureTheory.volume (E m) ≤
      ENNReal.ofReal (24 * (1000000 : ℝ) ^ 2 * (7927 / 10000 : ℝ) ^ (i + j)) := by
    calc ∑ m : Fin 24, MeasureTheory.volume (E m)
        ≤ ∑ _m : Fin 24, ENNReal.ofReal ((1000000 : ℝ) ^ 2 * (7927 / 10000 : ℝ) ^ (i + j)) :=
          Finset.sum_le_sum (fun m _ => hmode m)
      _ = (24 : ENNReal) * ENNReal.ofReal ((1000000 : ℝ) ^ 2 * (7927 / 10000 : ℝ) ^ (i + j)) := by
          simp
      _ = ENNReal.ofReal (24 : ℝ) * ENNReal.ofReal ((1000000 : ℝ) ^ 2 * (7927 / 10000 : ℝ) ^ (i + j)) := by
          norm_num
      _ = ENNReal.ofReal (24 * (1000000 : ℝ) ^ 2 * (7927 / 10000 : ℝ) ^ (i + j)) := by
          rw [← ENNReal.ofReal_mul (by norm_num)]; ring_nf
  have hrpow_bd : (24 * (1000000 : ℝ) ^ 2) * (7927 / 10000 : ℝ) ^ (i + j) ≤
      (24 * (1000000 : ℝ) ^ 2) * (2 : ℝ) ^ (-(67 / 200 : ℝ) * ((i + j : ℕ) : ℝ)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    exact pow_le_pow_left₀ (by norm_num) LinnikK3CwPolytopeAux.rho_le_rpow (i + j)
  exact (hunion.trans hsum_bd).trans (ENNReal.ofReal_le_ofReal hrpow_bd)
