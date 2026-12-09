import Conjectures.Goldbach.LinnikK3ThreePowersGrhEh.RamanujanCenters


namespace Conjectures.Goldbach.LinnikK3ThreePowersGrhEh.BundledOutside

open Finset

namespace LinnikK3Outside

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem e_nat_mul (n : ℕ) (x : ℝ) : e ((n : ℝ) * x) = e x ^ n := by
  unfold e
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem D_eq_geometric (N : ℕ) (x : ℝ) :
    D N x = e x * ∑ m ∈ range N, e x ^ m := by
  unfold D
  rw [show Icc 1 N = Ico 1 (N + 1) by
    ext n
    simp only [mem_Icc, mem_Ico]
    omega, sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel, mul_sum, e_nat_mul]
  refine sum_congr rfl fun m _ => ?_
  rw [add_comm 1 m, pow_succ']

theorem D_le_length (N : ℕ) (x : ℝ) : ‖D N x‖ ≤ (N : ℝ) := by
  unfold D
  exact (norm_sum_le _ _).trans_eq (by simp [norm_e, Nat.card_Icc])

theorem D_mul_chord_le (N : ℕ) (x : ℝ) : ‖D N x‖ * ‖1 - e x‖ ≤ 2 := by
  rw [D_eq_geometric, norm_mul, norm_e, one_mul, ← norm_mul, geom_sum_mul_neg]
  exact (norm_sub_le (1 : ℂ) (e x ^ N)).trans_eq (by simp [norm_pow, norm_e]; norm_num)

private theorem sin_lower {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    2 * min y (1 - y) ≤ Real.sin (Real.pi * y) := by
  by_cases hy : y ≤ 1 / 2
  · have hs := Real.mul_le_sin (x := Real.pi * y)
      (mul_nonneg Real.pi_pos.le hy0) (by nlinarith [Real.pi_pos])
    have heq : 2 / Real.pi * (Real.pi * y) = 2 * y := by field_simp
    rw [heq] at hs
    simpa only [min_eq_left (by linarith : y ≤ 1 - y)] using hs
  · have hy' : 0 ≤ 1 - y := by linarith
    have hs := Real.mul_le_sin (x := Real.pi * (1 - y))
      (mul_nonneg Real.pi_pos.le hy') (by nlinarith [Real.pi_pos])
    have heq : 2 / Real.pi * (Real.pi * (1 - y)) = 2 * (1 - y) := by field_simp
    rw [heq, show Real.pi * (1 - y) = Real.pi - Real.pi * y by ring, Real.sin_pi_sub] at hs
    simpa only [min_eq_right (by linarith : 1 - y ≤ y)] using hs

theorem D_le_inv_fract (N : ℕ) (x : ℝ)
    (h : 0 < min (Int.fract x) (1 - Int.fract x)) :
    ‖D N x‖ ≤ 1 / min (Int.fract x) (1 - Int.fract x) := by
  have hchord (y : ℝ) : ‖1 - e y‖ = 2 * |Real.sin (Real.pi * y)| := by
    rw [norm_sub_rev, e, mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one]
    have heq : 2 * Real.pi * y / 2 = Real.pi * y := by ring
    rw [heq, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hch : 2 * min (Int.fract x) (1 - Int.fract x) ≤ ‖1 - e x‖ := by
    have hsin := sin_lower (Int.fract_nonneg x) (Int.fract_lt_one x).le
    have hs : 0 ≤ Real.sin (Real.pi * Int.fract x) := by linarith
    have hc := hchord (Int.fract x)
    rw [e_fract, abs_of_nonneg hs] at hc
    linarith
  apply (le_div_iff₀ h).mpr
  have hp := mul_le_mul_of_nonneg_left hch (norm_nonneg (D N x))
  nlinarith only [hp, D_mul_chord_le N x]

theorem reduced_fraction_separation {q a q₀ a₀ : ℕ} (hq : 0 < q) (ha : a < q) (hcop : a.Coprime q)
    (hq₀ : 0 < q₀) (ha₀ : a₀ < q₀) (hcop₀ : a₀.Coprime q₀) (hne : (q, a) ≠ (q₀, a₀)) :
    1 / ((q : ℝ) * q₀) ≤ ‖(((a₀ : ℝ) / q₀ - (a : ℝ) / q : ℝ) : AddCircle (1 : ℝ))‖ := by
  rw [AddCircle.norm_eq]
  set m : ℤ := round ((1 : ℝ)⁻¹ * ((a₀ : ℝ) / q₀ - (a : ℝ) / q)) with hm
  set N : ℤ := (a₀ : ℤ) * q - (a : ℤ) * q₀ - m * q * q₀ with hN
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hq₀r : (0 : ℝ) < q₀ := by exact_mod_cast hq₀
  have hval : (a₀ : ℝ) / q₀ - (a : ℝ) / q - (m : ℝ) * 1 = (N : ℝ) / ((q : ℝ) * q₀) := by
    rw [hN]
    push_cast
    field_simp
  rw [hval, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (q : ℝ) * q₀)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hN0 : N ≠ 0 := by
    intro h0
    have hdq : (q : ℤ) ∣ (a : ℤ) * q₀ := ⟨(a₀ : ℤ) - m * q₀, by linear_combination -h0⟩
    have hdq₀ : (q₀ : ℤ) ∣ (a₀ : ℤ) * q := ⟨(a : ℤ) + m * q, by linear_combination h0⟩
    have h1 : q ∣ q₀ := Nat.Coprime.dvd_of_dvd_mul_left hcop.symm (by exact_mod_cast hdq)
    have h2 : q₀ ∣ q := Nat.Coprime.dvd_of_dvd_mul_left hcop₀.symm (by exact_mod_cast hdq₀)
    have h3 : q = q₀ := Nat.dvd_antisymm h1 h2
    subst h3
    have h4 : (q : ℤ) ∣ (a₀ : ℤ) - a := by
      refine ⟨m, ?_⟩
      have hq' : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
      apply mul_left_cancel₀ hq'
      linear_combination h0
    have h5 : |(a₀ : ℤ) - a| < q := by
      rw [abs_sub_lt_iff]
      constructor <;> omega
    have h6 := Int.eq_zero_of_abs_lt_dvd h4 h5
    apply hne
    have : a = a₀ := by omega
    rw [this]
  have := Int.one_le_abs hN0
  exact_mod_cast this

private noncomputable def binWeight (H : ℕ) (Y : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then Y else (H : ℝ) / j

private theorem binWeight_nonneg {H j : ℕ} {Y : ℝ} (hY : 0 ≤ Y) :
    0 ≤ binWeight H Y j := by
  unfold binWeight
  split_ifs
  · exact hY
  · positivity

theorem sum_binWeight_le (H : ℕ) (hH : 0 < H) (Y : ℝ) :
    (∑ j ∈ Finset.range H, binWeight H Y j) ≤
      Y + (H : ℝ) * (1 + Real.log (H : ℝ)) := by
  have hterm (j : ℕ) : binWeight H Y j =
      (if j = 0 then Y else 0) + (H : ℝ) * (1 / (j : ℝ)) := by
    by_cases hj : j = 0
    · simp [binWeight, hj]
    · simp [binWeight, hj, div_eq_mul_inv]
  have hsum : (∑ j ∈ Finset.range H, binWeight H Y j) =
      Y + (H : ℝ) * ∑ j ∈ Finset.range H, (1 / (j : ℝ)) := by
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [hH]
  have hrecip : (∑ j ∈ Finset.range H, (1 / (j : ℝ))) ≤ (harmonic H : ℝ) := by
    calc
      _ ≤ ∑ j ∈ Finset.range (H + 1), (1 / (j : ℝ)) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        intro j _ _
        positivity
      _ = (harmonic H : ℝ) := by
        rw [Finset.sum_range_succ']
        simp [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
  rw [hsum]
  apply add_le_add le_rfl
  exact mul_le_mul_of_nonneg_left (hrecip.trans (harmonic_le_one_add_log H)) (Nat.cast_nonneg H)

theorem separated_one_sided_row {ι : Type*} (s : Finset ι) (K : ℕ) (hK : 0 < K)
    (x u : ι → ℝ) {A : ℝ} (hA : 0 ≤ A)
    (hx : ∀ i ∈ s, x i ∈ Set.Icc (0 : ℝ) 1)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 / (K : ℝ) ≤ |x i - x j|)
    (hcap : ∀ i ∈ s, u i ≤ A) (hinv : ∀ i ∈ s, 0 < x i → u i ≤ 1 / x i) :
    ∑ i ∈ s, u i ≤ A + ((K + 1 : ℕ) : ℝ) * (1 + Real.log ((K + 1 : ℕ) : ℝ)) := by
  let bin := fun i => ⌊(K : ℝ) * x i⌋₊
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have hlo (i : ι) (hi : i ∈ s) : (bin i : ℝ) ≤ (K : ℝ) * x i :=
    Nat.floor_le (mul_nonneg hKR.le (hx i hi).1)
  have hhi (i : ι) : (K : ℝ) * x i < (bin i : ℝ) + 1 := Nat.lt_floor_add_one _
  have hbin : Set.InjOn bin s := by
    intro i hi j hj h
    by_contra hn
    have hse := hsep i hi j hj hn
    rw [le_abs] at hse
    have hlo' := hlo i hi
    have hhi' := hhi i
    rw [h] at hlo' hhi'
    rcases hse with hse | hse
    · have hmul := (div_le_iff₀ hKR).mp hse
      nlinarith only [hmul, hhi', hlo j hj]
    · have hmul := (div_le_iff₀ hKR).mp hse
      nlinarith only [hmul, hlo', hhi j]
  have hm (i : ι) (hi : i ∈ s) : bin i < K + 1 := by
    have h := (hlo i hi).trans (mul_le_of_le_one_right hKR.le (hx i hi).2)
    exact Nat.lt_succ_of_le (by exact_mod_cast h)
  have hu (i : ι) (hi : i ∈ s) : u i ≤ binWeight (K + 1) A (bin i) := by
    by_cases h0 : bin i = 0
    · simpa [binWeight, h0] using hcap i hi
    · rw [binWeight, ite_eq_right h0]
      have hp : (0 : ℝ) < bin i := by exact_mod_cast Nat.pos_of_ne_zero h0
      have hxi : 0 < x i := by
        have h := hlo i hi
        nlinarith only [h, hp, mul_nonpos_of_nonneg_of_nonpos hKR.le
          (show -x i ≤ 0 by linarith [(hx i hi).1])]
      apply (hinv i hi hxi).trans
      apply (div_le_div_iff₀ hxi hp).mpr
      simpa only [one_mul, Nat.cast_add, Nat.cast_one] using
        (hlo i hi).trans (mul_le_mul_of_nonneg_right (by linarith : (K : ℝ) ≤ K + 1) hxi.le)
  classical
  calc
    _ ≤ ∑ i ∈ s, binWeight (K + 1) A (bin i) := sum_le_sum hu
    _ = ∑ j ∈ s.image bin, binWeight (K + 1) A j := (sum_image hbin).symm
    _ ≤ ∑ j ∈ range (K + 1), binWeight (K + 1) A j := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => binWeight_nonneg hA)
      intro j hj
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
      exact mem_range.mpr (hm i hi)
    _ ≤ _ := sum_binWeight_le _ (by omega) _

theorem sum_D_of_separated {ι : Type*} (s : Finset ι) (N K : ℕ) (hK : 0 < K)
    (x : ι → ℝ) {A : ℝ} (hA : 0 ≤ A)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 / (K : ℝ) ≤ |Int.fract (x i) - Int.fract (x j)|)
    (hcap : ∀ i ∈ s, ‖D N (x i)‖ ≤ A) :
    ∑ i ∈ s, ‖D N (x i)‖ ≤ 2 * (A + ((K + 1 : ℕ) : ℝ) * (1 + Real.log ((K + 1 : ℕ) : ℝ))) := by
  classical
  let low := s.filter (fun i => Int.fract (x i) ≤ 1 / 2)
  let high := s.filter (fun i => ¬ Int.fract (x i) ≤ 1 / 2)
  let u := fun i => ‖D N (x i)‖
  have hi (i : ι) : Int.fract (x i) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hlow := separated_one_sided_row low K hK (fun i => Int.fract (x i)) u hA
    (fun i _ => hi i)
    (fun i hi j hj hn => hsep i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 hn)
    (fun i hi => hcap i (mem_filter.mp hi).1)
    (fun i hi hp => by
      have hm : min (Int.fract (x i)) (1 - Int.fract (x i)) = Int.fract (x i) :=
        min_eq_left (by linarith [(mem_filter.mp hi).2])
      simpa only [hm] using D_le_inv_fract N (x i) (by rw [hm]; exact hp))
  have hhigh := separated_one_sided_row high K hK (fun i => 1 - Int.fract (x i)) u hA
    (fun i _ => ⟨by have := (hi i).2; linarith, by have := (hi i).1; linarith⟩)
    (fun i hi j hj hn => by
      have hh := hsep i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 hn
      rw [show 1 - Int.fract (x i) - (1 - Int.fract (x j)) =
        Int.fract (x j) - Int.fract (x i) by ring, abs_sub_comm]
      exact hh)
    (fun i hi => hcap i (mem_filter.mp hi).1)
    (fun i hi hp => by
      have hh := lt_of_not_ge (mem_filter.mp hi).2
      have hm : min (Int.fract (x i)) (1 - Int.fract (x i)) = 1 - Int.fract (x i) :=
        min_eq_right (by linarith)
      simpa only [hm] using D_le_inv_fract N (x i) (by rw [hm]; exact hp))
  have he : ∑ i ∈ low, u i + ∑ i ∈ high, u i = ∑ i ∈ s, u i :=
    sum_filter_add_sum_filter_not s (fun i => Int.fract (x i) ≤ 1 / 2) u
  change ∑ i ∈ s, u i ≤ _
  rw [← he]
  linarith only [hlow, hhigh]

private theorem coe_norm_le_abs (y : ℝ) :
    ‖(y : AddCircle (1 : ℝ))‖ ≤ |y| := by
  rw [AddCircle.norm_eq, inv_one, one_mul, mul_one]
  simpa using round_le y (0 : ℤ)

theorem circle_norm_fract (x : ℝ) :
    ‖(x : AddCircle (1 : ℝ))‖ = min (Int.fract x) (1 - Int.fract x) := by
  rw [AddCircle.norm_eq, inv_one, one_mul, mul_one, abs_sub_round_eq_min]

theorem centers_fract_separation {R : ℕ} (hR : 0 < R) {p p' : ℕ × ℕ}
    (hp₁ : 0 < p.1) (hpR : p.1 ≤ R) (hp₂ : p.2 < p.1) (hp : p.2.Coprime p.1)
    (hp₁' : 0 < p'.1) (hpR' : p'.1 ≤ R) (hp₂' : p'.2 < p'.1) (hp' : p'.2.Coprime p'.1)
    (hne : p ≠ p') (α : ℝ) :
    1 / ((R ^ 2 : ℕ) : ℝ) ≤ |Int.fract (α + center p) - Int.fract (α + center p')| := by
  have hs := reduced_fraction_separation hp₁' hp₂' hp' hp₁ hp₂ hp hne.symm
  have h1 : (p.1 : ℝ) * (p'.1 : ℝ) ≤ ((R ^ 2 : ℕ) : ℝ) := by
    push_cast
    rw [pow_two]
    gcongr
  have hc : ((Int.fract (α + center p) - Int.fract (α + center p') : ℝ) : AddCircle (1 : ℝ)) =
      ((center p - center p' : ℝ) : AddCircle (1 : ℝ)) := by
    rw [AddCircle.coe_sub, AddCircle.coe_fract, AddCircle.coe_fract, ← AddCircle.coe_sub]
    congr 1
    ring
  calc
    _ ≤ 1 / ((p'.1 : ℝ) * (p.1 : ℝ)) := by
      rw [mul_comm]
      exact one_div_le_one_div_of_le (by positivity) h1
    _ ≤ ‖((center p - center p' : ℝ) : AddCircle (1 : ℝ))‖ := hs
    _ ≤ _ := by rw [← hc]; exact coe_norm_le_abs _

end LinnikK3Outside
