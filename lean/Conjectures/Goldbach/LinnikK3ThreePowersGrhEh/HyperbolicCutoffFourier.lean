import Mathlib


namespace Conjectures.Goldbach.LinnikK3ThreePowersGrhEh.BundledOutside

open Finset MeasureTheory

-- The cyclic expansion moves the cutoff into separated coefficients and preserves the product phase.
namespace LinnikK3Outside.HyperbolicCutoffFourier

abbrev period (M : ℕ) : ℕ := 2 * M + 1

noncomputable def basis (M : ℕ) (r : ZMod (period M)) (k : ℕ) : ℂ :=
  ZMod.stdAddChar (r * (k : ZMod (period M)))

theorem basis_eq_exp (M : ℕ) (r : ZMod (period M)) (k : ℕ) :
    basis M r k =
      Complex.exp (((2 * Real.pi * ((r.val : ℝ) * (k : ℝ) / (period M : ℝ)) : ℝ) : ℂ) *
        Complex.I) := by
  have h : (((r.val : ℤ) * (k : ℤ) : ℤ) : ZMod (period M)) = r * (k : ZMod (period M)) := by
    simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [basis, ← h, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

theorem norm_basis (M : ℕ) (r : ZMod (period M)) (k : ℕ) : ‖basis M r k‖ = 1 :=
  Circle.norm_coe _

def cutoffWindow (M N n : ℕ) : Finset ℕ :=
  Ico M (min (2 * M) (N / n + 1))

theorem mem_cutoffWindow {M N n k : ℕ} (hn : 0 < n) :
    k ∈ cutoffWindow M N n ↔ k ∈ Ico M (2 * M) ∧ n * k ≤ N := by
  simp only [cutoffWindow, mem_Ico, lt_min_iff, Nat.lt_succ_iff]
  rw [Nat.le_div_iff_mul_le hn, Nat.mul_comm k n, and_assoc]

noncomputable def rawWeight (M N : ℕ) (r : ZMod (period M)) (n : ℕ) : ℂ :=
  (∑ m ∈ cutoffWindow M N n, ZMod.stdAddChar (-(r * (m : ZMod (period M))))) /
    (period M : ℂ)

private theorem orthogonality {M k m : ℕ} (hk : k < period M) (hm : m < period M) :
    (∑ r : ZMod (period M), ZMod.stdAddChar (r * ((k : ZMod (period M)) - (m : ZMod (period M))))) =
      if k = m then (period M : ℂ) else 0 := by
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar (period M)), ZMod.card]
  have h : ((k : ZMod (period M)) - (m : ZMod (period M)) = 0) ↔ k = m := by
    rw [sub_eq_zero]
    exact ⟨fun he => by
      simpa only [ZMod.val_natCast_of_lt hk, ZMod.val_natCast_of_lt hm] using congrArg ZMod.val he,
      fun he => by rw [he]⟩
  by_cases he : k = m
  · simp [he]
  · simp [h, he]

theorem fourier_indicator {M N n k : ℕ} (hn : 0 < n) (hk : k ∈ Ico M (2 * M)) :
    (∑ r : ZMod (period M), rawWeight M N r n * basis M r k) =
      if n * k ≤ N then 1 else 0 := by
  classical
  have hP : (period M : ℂ) ≠ 0 := by exact_mod_cast (by dsimp [period]; omega : period M ≠ 0)
  have hkP : k < period M := (mem_Ico.mp hk).2.trans (by dsimp [period]; omega)
  have hw (r : ZMod (period M)) :
      rawWeight M N r n * basis M r k =
        (∑ m ∈ cutoffWindow M N n,
          ZMod.stdAddChar (r * ((k : ZMod (period M)) - (m : ZMod (period M))))) / (period M : ℂ) := by
    unfold rawWeight
    rw [div_mul_eq_mul_div, sum_mul]
    congr 1
    refine sum_congr rfl fun m _ => ?_
    rw [basis, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  rw [sum_congr rfl (fun r _ => hw r), ← sum_div, sum_comm]
  have he (m : ℕ) (hm : m ∈ cutoffWindow M N n) :
      (∑ r : ZMod (period M), ZMod.stdAddChar (r * ((k : ZMod (period M)) - (m : ZMod (period M))))) =
        if k = m then (period M : ℂ) else 0 :=
    orthogonality hkP ((mem_Ico.mp ((mem_cutoffWindow hn).mp hm).1).2.trans (by dsimp [period]; omega))
  rw [sum_congr rfl he]
  have hflip (m : ℕ) :
      (if k = m then (period M : ℂ) else 0) = if m = k then (period M : ℂ) else 0 := by
    have hh : (k = m) = (m = k) := propext eq_comm
    simp only [hh]
  simp only [hflip, sum_ite_eq', mem_cutoffWindow hn, hk, true_and]
  split_ifs <;> simp_all

noncomputable def boxSum (Z M : ℕ) (a b : ℕ → ℂ) (phase : ℕ → ℂ) : ℂ :=
  ∑ n ∈ Ico Z (2 * Z), ∑ k ∈ Ico M (2 * M), a n * b k * phase (n * k)

noncomputable def hyperbolicSum (Z M N : ℕ) (a b : ℕ → ℂ) (phase : ℕ → ℂ) : ℂ :=
  ∑ n ∈ Ico Z (2 * Z), ∑ k ∈ Ico M (2 * M),
    if n * k ≤ N then a n * b k * phase (n * k) else 0

theorem hyperbolicSum_fourier (Z M N : ℕ) (a b : ℕ → ℂ) (phase : ℕ → ℂ) :
    hyperbolicSum Z M N a b phase =
      ∑ r : ZMod (period M), boxSum Z M
        (fun n => a n * rawWeight M N r n) (fun k => b k * basis M r k) phase := by
  classical
  unfold hyperbolicSum boxSum
  calc
    _ = ∑ n ∈ Ico Z (2 * Z), ∑ k ∈ Ico M (2 * M), ∑ r : ZMod (period M),
        (a n * b k * phase (n * k)) * (rawWeight M N r n * basis M r k) := by
      refine sum_congr rfl fun n hn => sum_congr rfl fun k hk => ?_
      have hn0 : 0 < n := by have := mem_Ico.mp hn; omega
      rw [← mul_sum, fourier_indicator hn0 hk]
      split_ifs <;> simp
    _ = ∑ n ∈ Ico Z (2 * Z), ∑ r : ZMod (period M), ∑ k ∈ Ico M (2 * M),
        (a n * b k * phase (n * k)) * (rawWeight M N r n * basis M r k) :=
      sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun r _ => sum_congr rfl fun n _ => sum_congr rfl fun k _ => by ring

-- Each nonzero mode has two reciprocal terms. Reflection sums them to a single harmonic number.
noncomputable def envelope (M : ℕ) (r : ZMod (period M)) : ℝ :=
  if r = 0 then 1 / 2 else (2 * (r.val : ℝ))⁻¹ + (2 * ((period M - r.val : ℕ) : ℝ))⁻¹

private theorem val_pos_of_ne_zero {M : ℕ} {r : ZMod (period M)} (hr : r ≠ 0) :
    0 < r.val := by
  by_contra! h
  apply hr
  have hz : r.val = 0 := by omega
  rw [← ZMod.natCast_zmod_val r, hz, Nat.cast_zero]

theorem envelope_pos (M : ℕ) (r : ZMod (period M)) : 0 < envelope M r := by
  unfold envelope
  by_cases hr : r = 0
  · simp [hr]
  · have hrv := val_pos_of_ne_zero hr
    have hlt := ZMod.val_lt r
    have hrv' : 0 < period M - r.val := by omega
    rw [ite_eq_right hr]
    positivity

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

private theorem norm_interval_powers_le {z : ℂ} (hz : ‖z‖ = 1)
    (hCh : 0 < ‖1 - z‖) (A B : ℕ) :
    ‖∑ m ∈ Ico A B, z ^ m‖ ≤ 2 / ‖1 - z‖ := by
  apply (le_div_iff₀ hCh).mpr
  rw [sum_Ico_eq_sum_range, show (∑ m ∈ range (B - A), z ^ (A + m)) =
    z ^ A * ∑ m ∈ range (B - A), z ^ m by simp only [pow_add, mul_sum]]
  rw [norm_mul, norm_pow, hz, one_pow, one_mul, ← norm_mul, geom_sum_mul_neg]
  exact (norm_sub_le _ _).trans_eq (by rw [norm_pow, hz, one_pow, norm_one]; norm_num)

private theorem negative_root_chord {M : ℕ} (r : ZMod (period M)) :
    4 * min (r.val : ℝ) ((period M - r.val : ℕ) : ℝ) / (period M : ℝ) ≤
      ‖1 - ZMod.stdAddChar (-r)‖ := by
  let P : ℝ := period M
  let u : ℝ := r.val
  let y := u / P
  have hP : 0 < P := by dsimp [P,period]; positivity
  have hr := ZMod.val_lt r
  have hu : 0 ≤ y := by unfold y u; positivity
  have hy : y ≤ 1 := (div_le_one hP).mpr (by dsimp [u,P]; exact_mod_cast hr.le)
  have he :
      ZMod.stdAddChar (-r) = Complex.exp (Complex.I * (-(2 * Real.pi * y) : ℝ)) := by
    have hc : ((-(r.val : ℤ) : ℤ) : ZMod (period M)) = -r := by
      simp only [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [← hc, ZMod.stdAddChar_coe]
    congr 1
    simp only [Int.cast_neg, Int.cast_natCast, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat]
    unfold y u P
    push_cast
    ring
  have hsin := sin_lower hu hy
  have hsin0 : 0 ≤ Real.sin (Real.pi * y) :=
    le_trans (by positivity : 0 ≤ 2 * min y (1 - y)) hsin
  have hmin : min y (1 - y) =
      min u ((period M - r.val : ℕ) : ℝ) / P := by
    have heq : 1 - y = ((period M - r.val : ℕ) : ℝ) / P := by
      dsimp [y,u,P]
      rw [Nat.cast_sub hr.le]
      field_simp
    rw [heq, show y = u / P from rfl, min_div_div_right hP.le]
  rw [he, norm_sub_rev, Complex.norm_exp_I_mul_ofReal_sub_one,
    show -(2 * Real.pi * y) / 2 = -(Real.pi * y) by ring,
    Real.sin_neg, Real.norm_eq_abs, abs_mul, abs_neg,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hsin0]
  rw [hmin] at hsin
  change 4 * min u ((period M - r.val : ℕ) : ℝ) / P ≤ _
  calc
    _ = 2 * (2 * (min u ((period M - r.val : ℕ) : ℝ) / P)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsin (by norm_num)

theorem rawWeight_le_envelope (M N : ℕ) (r : ZMod (period M)) (n : ℕ) :
    ‖rawWeight M N r n‖ ≤ envelope M r := by
  let P : ℝ := period M
  have hP : 0 < P := by dsimp [P,period]; positivity
  by_cases hr : r = 0
  · subst r
    have hcard : (cutoffWindow M N n).card ≤ M := by
      have h := card_le_card (Ico_subset_Ico_right (min_le_left (2 * M) (N / n + 1)) :
        cutoffWindow M N n ⊆ Ico M (2 * M))
      simpa only [cutoffWindow, Nat.card_Ico, show 2 * M - M = M by omega] using h
    unfold rawWeight envelope
    simp only [zero_mul, neg_zero, AddChar.map_zero_eq_one, sum_const,
      Nat.smul_one_eq_cast, norm_div, Complex.norm_natCast, ↓reduceIte]
    apply (div_le_iff₀ hP).mpr
    have h : ((cutoffWindow M N n).card : ℝ) ≤ M := by exact_mod_cast hcard
    dsimp [P, period]
    push_cast
    linarith
  · have hrv : (0 : ℝ) < r.val := by exact_mod_cast val_pos_of_ne_zero hr
    have hrP := ZMod.val_lt r
    have hrv' : (0 : ℝ) < ((period M - r.val : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < period M - r.val)
    let d := min (r.val : ℝ) ((period M - r.val : ℕ) : ℝ)
    let u : ℂ := ZMod.stdAddChar (-r)
    have hd : 0 < d := lt_min hrv hrv'
    have hc := negative_root_chord r
    have hCh : 0 < ‖1 - u‖ := (by positivity : 0 < 4 * d / P).trans_le hc
    have hpow (m : ℕ) : ZMod.stdAddChar (-(r * (m : ZMod (period M)))) = u ^ m := by
      unfold u
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
      congr 1
      ring
    have hnorm : ‖u‖ = 1 := Circle.norm_coe _
    have hgeom := norm_interval_powers_le hnorm hCh M (min (2*M) (N/n+1))
    unfold rawWeight
    simp only [hpow, norm_div, Complex.norm_natCast]
    change ‖∑ m ∈ cutoffWindow M N n, u ^ m‖ / P ≤ _
    calc
      _ ≤ (2 / ‖1 - u‖) / P := div_le_div_of_nonneg_right hgeom hP.le
      _ ≤ (2 / (4 * d / P)) / P := by gcongr
      _ = (2 * d)⁻¹ := by field_simp; norm_num
      _ ≤ envelope M r := by
        rw [envelope, ite_eq_right hr]
        rcases min_choice (r.val : ℝ) ((period M - r.val : ℕ) : ℝ) with h | h
        · change min (r.val : ℝ) ((period M - r.val : ℕ) : ℝ) = (r.val : ℝ) at h
          dsimp only [d]
          rw [h]
          exact le_add_of_nonneg_right (by positivity)
        · dsimp only [d]
          rw [h]
          have hc : 0 ≤ (2 * (r.val : ℝ))⁻¹ := by positivity
          linarith


private noncomputable def envelopeNat (P j : ℕ) : ℝ :=
  if j = 0 then 1 / 2 else (2 * (j : ℝ))⁻¹ + (2 * ((P - j : ℕ) : ℝ))⁻¹

private theorem envelope_eq_nat (M : ℕ) (r : ZMod (period M)) :
    envelope M r = envelopeNat (period M) r.val := by
  by_cases hr : r = 0
  · simp [envelope, envelopeNat, hr]
  · simp [envelope, envelopeNat, hr, (val_pos_of_ne_zero hr).ne']

private theorem sum_envelope_eq_nat (M : ℕ) :
    (∑ r : ZMod (period M), envelope M r) =
      ∑ j ∈ range (period M), envelopeNat (period M) j := by
  classical
  simp only [envelope_eq_nat]
  refine sum_nbij' ZMod.val (fun j => (j : ZMod (period M))) ?_ ?_ ?_ ?_ ?_
  · intro r _
    exact mem_range.mpr (ZMod.val_lt r)
  · intro j _
    exact mem_univ _
  · intro r _
    exact ZMod.natCast_zmod_val r
  · intro j hj
    exact ZMod.val_natCast_of_lt (mem_range.mp hj)
  · intro r _
    rfl

theorem sum_envelope_le (M : ℕ) (hM : 0 < M) :
    (∑ r : ZMod (period M), envelope M r) ≤ 1 + 2 * Real.log (2 * (M : ℝ)) := by
  let H := 2 * M
  let h : ℕ → ℝ := fun j => (2 * ((j : ℝ) + 1))⁻¹
  have he (j : ℕ) (hj : j ∈ range H) :
      envelopeNat (period M) (j+1) = h j + h (H-1-j) := by
    have hle := mem_range.mp hj
    have hz : period M - (j + 1) = (H - 1 - j) + 1 := by dsimp [H,period] at *; omega
    rw [envelopeNat, ite_eq_right (by omega : j + 1 ≠ 0), hz]
    simp only [h, Nat.cast_add, Nat.cast_one]
  have hsum :
      (∑ j ∈ range (period M), envelopeNat (period M) j) =
        1 / 2 + (harmonic H : ℝ) := by
    rw [show period M = H + 1 from rfl, sum_range_succ']
    simp only [envelopeNat, ↓reduceIte] at *
    have he' : ∀ j ∈ range H,
        (if j + 1 = 0 then (1 / 2 : ℝ) else (2 * ((j + 1 : ℕ) : ℝ))⁻¹ +
          (2 * (((H + 1) - (j + 1) : ℕ) : ℝ))⁻¹) = h j + h (H - 1 - j) := he
    rw [sum_congr rfl he', sum_add_distrib, sum_range_reflect]
    have hHarm : ((harmonic H : ℚ) : ℝ) = 2 * ∑ j ∈ range H, h j := by
      rw [mul_sum]
      unfold harmonic
      rw [Rat.cast_sum]
      refine sum_congr rfl fun j _ => ?_
      simp only [h, Rat.cast_inv, Nat.cast_add, Nat.cast_one]
      push_cast
      field_simp
    linarith
  rw [sum_envelope_eq_nat, hsum]
  have hH := harmonic_le_one_add_log H
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
    (show (2 : ℝ) ≤ (H : ℝ) by dsimp [H]; exact_mod_cast (by omega : 2 ≤ 2 * M))
  have heq : (H : ℝ) = 2 * (M : ℝ) := by simp [H]
  rw [heq] at hH hlog
  linarith

theorem sum_sup_rawWeight_le (M N : ℕ) (hM : 0 < M) :
    (∑ r : ZMod (period M), ⨆ n : ℕ, ‖rawWeight M N r n‖) ≤
      1 + 2 * Real.log (2 * (M : ℝ)) := by
  exact (sum_le_sum fun r _ => ciSup_le fun n => rawWeight_le_envelope M N r n).trans
    (sum_envelope_le M hM)

noncomputable def leftMode (M N : ℕ) (r : ZMod (period M)) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  a n * (rawWeight M N r n / (envelope M r : ℂ))

noncomputable def rightMode (M : ℕ) (r : ZMod (period M)) (b : ℕ → ℂ) (k : ℕ) : ℂ :=
  b k * basis M r k

theorem norm_leftMode_le (M N : ℕ) (r : ZMod (period M)) (a : ℕ → ℂ) (n : ℕ) :
    ‖leftMode M N r a n‖ ≤ ‖a n‖ := by
  have hE := envelope_pos M r
  unfold leftMode
  rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hE]
  exact mul_le_of_le_one_right (norm_nonneg _) ((div_le_one hE).mpr (rawWeight_le_envelope M N r n))

theorem norm_rightMode (M : ℕ) (r : ZMod (period M)) (b : ℕ → ℂ) (k : ℕ) :
    ‖rightMode M r b k‖ = ‖b k‖ := by rw [rightMode, norm_mul, norm_basis, mul_one]

theorem hyperbolicSum_weighted (Z M N : ℕ) (a b : ℕ → ℂ) (phase : ℕ → ℂ) :
    hyperbolicSum Z M N a b phase =
      ∑ r : ZMod (period M), (envelope M r : ℂ) *
        boxSum Z M (leftMode M N r a) (rightMode M r b) phase := by
  rw [hyperbolicSum_fourier]
  refine sum_congr rfl fun r _ => ?_
  unfold boxSum leftMode rightMode
  simp only [mul_sum]
  refine sum_congr rfl fun n _ => sum_congr rfl fun k _ => ?_
  have hE : (envelope M r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (envelope_pos M r).ne'
  field_simp

theorem weighted_sum_norm_sq_le {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (f : ι → ℂ) :
    ‖∑ i ∈ s, (w i : ℂ) * f i‖ ^ 2 ≤
      (∑ i ∈ s, w i) * ∑ i ∈ s, w i * ‖f i‖ ^ 2 := by
  have hnorm : ‖∑ i ∈ s, (w i : ℂ) * f i‖ ≤ ∑ i ∈ s, w i * ‖f i‖ := by
    refine (norm_sum_le _ _).trans_eq (sum_congr rfl fun i hi => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw i hi)]
  refine (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans ?_
  have hcs := sum_mul_sq_le_sq_mul_sq s
    (fun i => Real.sqrt (w i)) (fun i => Real.sqrt (w i) * ‖f i‖)
  have h1 : (∑ i ∈ s, Real.sqrt (w i) * (Real.sqrt (w i) * ‖f i‖)) =
      ∑ i ∈ s, w i * ‖f i‖ := by
    exact sum_congr rfl fun i hi => by rw [← mul_assoc, ← pow_two, Real.sq_sqrt (hw i hi)]
  have h2 : (∑ i ∈ s, (Real.sqrt (w i)) ^ 2) = ∑ i ∈ s, w i :=
    sum_congr rfl fun i hi => Real.sq_sqrt (hw i hi)
  have h3 : (∑ i ∈ s, (Real.sqrt (w i) * ‖f i‖) ^ 2) =
      ∑ i ∈ s, w i * ‖f i‖ ^ 2 :=
    sum_congr rfl fun i hi => by rw [mul_pow, Real.sq_sqrt (hw i hi)]
  rw [h1,h2,h3] at hcs
  exact hcs

-- Normalizing the left coefficient lets every rectangular mode use the same energy budget.
theorem integral_hyperbolic_sq_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Z M N : ℕ) (a b : ℕ → ℂ) (phase : ℕ → Ω → ℂ)
    (hSharp : Integrable (fun t => ‖hyperbolicSum Z M N a b (fun j => phase j t)‖ ^ 2) μ)
    (hModes : ∀ r : ZMod (period M),
      Integrable (fun t => ‖boxSum Z M (leftMode M N r a) (rightMode M r b) (fun j => phase j t)‖ ^ 2) μ) :
    (∫ t, ‖hyperbolicSum Z M N a b (fun j => phase j t)‖ ^ 2 ∂μ) ≤
      (∑ r : ZMod (period M), envelope M r) *
        ∑ r : ZMod (period M), envelope M r *
          (∫ t, ‖boxSum Z M (leftMode M N r a) (rightMode M r b) (fun j => phase j t)‖ ^ 2 ∂μ) := by
  classical
  let u : ZMod (period M) → Ω → ℝ := fun r t =>
    envelope M r * ‖boxSum Z M (leftMode M N r a) (rightMode M r b) (fun j => phase j t)‖ ^ 2
  let S : ℝ := ∑ r : ZMod (period M), envelope M r
  have hu (r : ZMod (period M)) : Integrable (u r) μ := (hModes r).const_mul _
  have hsum : Integrable (fun t => ∑ r : ZMod (period M), u r t) μ := by
    have h := integrable_finsetSum Finset.univ (fun r _ => hu r)
    simpa using h
  have hle :
      (∫ t, ‖hyperbolicSum Z M N a b (fun j => phase j t)‖ ^ 2 ∂μ) ≤
      ∫ t, S * ∑ r : ZMod (period M), u r t ∂μ := by
    apply integral_mono hSharp (hsum.const_mul S)
    intro t
    change ‖hyperbolicSum Z M N a b (fun j => phase j t)‖ ^ 2 ≤ _
    rw [hyperbolicSum_weighted]
    exact weighted_sum_norm_sq_le Finset.univ (envelope M)
      (fun r _ => (envelope_pos M r).le) _
  refine hle.trans_eq ?_
  rw [integral_const_mul, integral_finsetSum _ (fun r _ => hu r)]
  simp only [u, integral_const_mul, S]

theorem integral_hyperbolic_sq_le_of_uniform {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Z M N : ℕ) (hM : 0 < M) (a b : ℕ → ℂ) (phase : ℕ → Ω → ℂ) {E : ℝ} (hE : 0 ≤ E)
    (hSharp : Integrable (fun t => ‖hyperbolicSum Z M N a b (fun j => phase j t)‖ ^ 2) μ)
    (hModes : ∀ r : ZMod (period M),
      Integrable (fun t => ‖boxSum Z M (leftMode M N r a) (rightMode M r b) (fun j => phase j t)‖ ^ 2) μ)
    (hBound : ∀ r : ZMod (period M),
      (∫ t, ‖boxSum Z M (leftMode M N r a) (rightMode M r b) (fun j => phase j t)‖ ^ 2 ∂μ) ≤ E) :
    (∫ t, ‖hyperbolicSum Z M N a b (fun j => phase j t)‖ ^ 2 ∂μ) ≤
      (1 + 2 * Real.log (2 * (M : ℝ))) ^ 2 * E := by
  let S := ∑ r : ZMod (period M), envelope M r
  have hS : 0 ≤ S := sum_nonneg fun r _ => (envelope_pos M r).le
  refine (integral_hyperbolic_sq_le μ Z M N a b phase hSharp hModes).trans ?_
  have h := sum_le_sum fun r (_ : r ∈ (Finset.univ : Finset (ZMod (period M)))) =>
      mul_le_mul_of_nonneg_left (hBound r) (envelope_pos M r).le
  rw [← sum_mul] at h
  refine (mul_le_mul_of_nonneg_left h hS).trans ?_
  change S * (S * E) ≤ _
  rw [← mul_assoc, ← pow_two]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hS (sum_envelope_le M hM) 2) hE

end LinnikK3Outside.HyperbolicCutoffFourier
