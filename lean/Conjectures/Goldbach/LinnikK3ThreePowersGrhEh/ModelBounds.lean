import Conjectures.Goldbach.LinnikK3ThreePowersGrhEh.CutoffTransfer
import Conjectures.Goldbach.LinnikK3ThreePowersGrhEh.ArithmeticBounds
import Conjectures.Goldbach.LinnikK3ThreePowersGrhEh.KernelSpacing


namespace Conjectures.Goldbach.LinnikK3ThreePowersGrhEh.BundledOutside

open Finset Filter Asymptotics

namespace LinnikK3Outside

theorem mem_centers {R T : ℕ} {p : ℕ × ℕ} :
    p ∈ centers R T ↔ R < p.1 ∧ p.1 ≤ T ∧ p.2 < p.1 ∧ p.2.Coprime p.1 := by
  constructor
  · intro h
    obtain ⟨⟨q,a⟩, ha, rfl⟩ := mem_image.mp h
    rcases mem_sigma.mp ha with ⟨hq, ha⟩
    exact ⟨(mem_Ioc.mp hq).1, (mem_Ioc.mp hq).2, mem_range.mp (mem_filter.mp ha).1, (mem_filter.mp ha).2⟩
  · rintro ⟨hlo, hhi, ha, hc⟩
    exact mem_image.mpr ⟨⟨p.1, p.2⟩, mem_sigma.mpr ⟨mem_Ioc.mpr ⟨hlo,hhi⟩,
      mem_filter.mpr ⟨mem_range.mpr ha, hc⟩⟩, rfl⟩

theorem sum_centers {A : Type*} [AddCommMonoid A] (R T : ℕ) (f : ℕ × ℕ → A) :
    ∑ p ∈ centers R T, f p =
      ∑ q ∈ Ioc R T, ∑ a ∈ (range q).filter (fun a => a.Coprime q), f (q,a) := by
  classical
  unfold centers
  rw [sum_image]
  · exact (sum_sigma' (f := fun (q a : ℕ) => f (q, a)) ..).symm
  · intro a _ b _ h
    cases a
    cases b
    simpa using h

theorem coefficient_bound {q : ℕ} (hq : 0 < q) :
    ‖(coefficient q : ℂ)‖ ≤ (1 + Real.log (q : ℝ) / Real.log 2) / (q : ℝ) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  unfold coefficient
  rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hφ, ← Int.cast_abs]
  have hμ : ((|ArithmeticFunction.moebius q| : ℤ) : ℝ) ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := q))
  refine (div_le_div_of_nonneg_right hμ hφ.le).trans ?_
  exact (le_div_iff₀ hqR).mpr (by
    rw [div_mul_eq_mul_div, one_mul]
    exact totient_ratio_le q hq)

theorem band_le (R T N : ℕ) (hRT : R ≤ T) (hT : 0 < T) (α : ℝ)
    {A : ℝ} (hA : 0 ≤ A) (hc : ∀ q ∈ Ioc R T, ‖(coefficient q : ℂ)‖ ≤ A) :
    ‖S N (fun n => g T n - g R n) α‖ ≤
      A * (2 * ((N : ℝ) + ((T ^ 2 + 1 : ℕ) : ℝ) * (1 + Real.log ((T ^ 2 + 1 : ℕ) : ℝ)))) := by
  have hform :
      S N (fun n => g T n - g R n) α =
        ∑ p ∈ centers R T, (coefficient p.1 : ℂ) * D N (α + center p) := by
    rw [modelBand_eq_centers hRT, sum_centers]
    simp only [center, mul_sum]
  rw [hform]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ p ∈ centers R T, A * ‖D N (α + center p)‖ := by
      refine sum_le_sum fun p hp => ?_
      rw [norm_mul]
      have h := mem_centers.mp hp
      exact mul_le_mul_of_nonneg_right (hc p.1 (mem_Ioc.mpr ⟨h.1, h.2.1⟩)) (norm_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ hA
      apply sum_D_of_separated (centers R T) N (T ^ 2) (by positivity)
        (fun p => α + center p) (Nat.cast_nonneg N) _ (fun _ _ => D_le_length _ _)
      intro p hp p' hp' hn
      obtain ⟨hl, hT₁, h₂, hc₁⟩ := mem_centers.mp hp
      obtain ⟨hl', hT₂, h₂', hc₂⟩ := mem_centers.mp hp'
      exact centers_fract_separation hT (by omega) hT₁ h₂ hc₁ (by omega) hT₂ h₂' hc₂ hn α

theorem eventually_R₁_le_R₂ : ∀ᶠ N : ℕ in atTop, R₁ N ≤ R₂ N := by
  let a : ℝ := 4999 / 10000
  have he : 0 < a - 1 / 3 := by norm_num [a]
  have hg := (tendsto_rpow_atTop he).eventually_ge_atTop ((3 : ℝ) ^ a)
  filter_upwards [hg.natCast_atTop, eventually_ge_atTop (3 : ℕ)] with N hpow hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hd : (N : ℝ) / 3 ≤ ((N / 2 : ℕ) : ℝ) := by
    have hd' : N ≤ 3 * (N / 2) := by omega
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 3)).mpr (by exact_mod_cast (by omega : N ≤ (N / 2) * 3))
  unfold R₁ R₂
  apply Nat.floor_mono
  calc
    (N : ℝ) ^ (1 / 3 : ℝ) = (N : ℝ) ^ a / (N : ℝ) ^ (a - 1 / 3) := by
      rw [← Real.rpow_sub hN0]
      congr 1
      ring
    _ ≤ (N : ℝ) ^ a / (3 : ℝ) ^ a := by gcongr
    _ = ((N : ℝ) / 3) ^ a := (Real.div_rpow hN0.le (by norm_num : (0 : ℝ) ≤ 3) a).symm
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hd (by norm_num [a])

theorem cutoff_bound : CutoffBound := by
  let δ : ℝ := 1 / 3000
  have hlog := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : 0 < δ)).def
    (by norm_num : (0 : ℝ) < 1 / 4)
  refine ⟨36, by norm_num, ?_⟩
  filter_upwards [hlog.natCast_atTop, eventually_R₁_le_R₂, eventually_ge_atTop (4 : ℕ)] with N hsmall hRT hN α _
  let X : ℝ := N
  let T := R₂ N
  let R := R₁ N
  have hX : 0 < X := by dsimp [X]; positivity
  have hX1 : 1 ≤ X := by dsimp [X]; exact_mod_cast (by omega : 1 ≤ N)
  have hX4 : 4 ≤ X := by dsimp [X]; exact_mod_cast hN
  have hL : 1 ≤ Real.log X := by
    have hlog2 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at hlog2
    have hlog4 : 1 ≤ Real.log 4 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith
    exact hlog4.trans (Real.log_le_log (by norm_num) hX4)
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2' : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hT : 0 < T := by
    have h : 1 ≤ (((N / 2 : ℕ) : ℝ) ^ (4999 / 10000 : ℝ)) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N / 2)) (by norm_num)
    exact Nat.le_floor (by simpa using h)
  have hTN : (T : ℝ) ≤ Real.sqrt X := by
    refine (Nat.floor_le (Real.rpow_nonneg (by positivity) _)).trans ?_
    rw [Real.sqrt_eq_rpow]
    refine (Real.rpow_le_rpow (by positivity) (show ((N / 2 : ℕ) : ℝ) ≤ X by dsimp [X]; exact_mod_cast Nat.div_le_self N 2) (by norm_num)).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
  have hTsq : (T : ℝ)^2 ≤ X := by
    simpa only [Real.sq_sqrt hX.le] using pow_le_pow_left₀ (Nat.cast_nonneg T) hTN 2
  have hTc : (T : ℝ) ≤ X := by
    have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
    nlinarith only [hTsq, mul_le_mul_of_nonneg_left hT1 (Nat.cast_nonneg (α := ℝ) T)]
  let L := Real.log X
  let A := (3 * (1 + L)) / X ^ (1 / 3 : ℝ)
  have hA : 0 ≤ A := by positivity
  have hc : ∀ q ∈ Ioc R T, ‖(coefficient q : ℂ)‖ ≤ A := by
    intro q hq
    obtain ⟨hqR, hqT⟩ := mem_Ioc.mp hq
    have hq0 : 0 < q := by omega
    have hqr : (0 : ℝ) < q := by exact_mod_cast hq0
    have hqN : (q : ℝ) ≤ X := (by exact_mod_cast hqT : (q : ℝ) ≤ T).trans hTc
    have hlogq : Real.log (q : ℝ) ≤ L := Real.log_le_log hqr hqN
    have hlogq0 : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq0)
    have hlogdiv : Real.log (q : ℝ) / Real.log 2 ≤ 2 * L := by
      apply (div_le_iff₀ (by positivity : 0 < Real.log 2)).mpr
      nlinarith [mul_le_mul_of_nonneg_right hlog2 (show 0 ≤ 2 * L by positivity)]
    have hRq : X ^ (1 / 3 : ℝ) ≤ (q : ℝ) := by
      have hh := Nat.lt_floor_add_one (X ^ (1 / 3 : ℝ))
      exact hh.le.trans (by exact_mod_cast (by omega : R + 1 ≤ q))
    refine (coefficient_bound hq0).trans ?_
    unfold A
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hRq |>.trans
      (div_le_div_of_nonneg_right (by linarith) (by positivity))
  have hK : (((T ^ 2 + 1 : ℕ) : ℝ)) ≤ 2 * X := by
    push_cast
    linarith
  have hKlog : Real.log (((T ^ 2 + 1 : ℕ) : ℝ)) ≤ 1 + L := by
    have hh := Real.log_le_log (by positivity : (0 : ℝ) < ((T ^ 2 + 1 : ℕ) : ℝ)) hK
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hX.ne'] at hh
    linarith
  have hrow :
      2 * (X + ((T ^ 2 + 1 : ℕ) : ℝ) * (1 + Real.log ((T ^ 2 + 1 : ℕ) : ℝ))) ≤
        12 * X * (1 + L) := by
    have h1 : ((T ^ 2 + 1 : ℕ) : ℝ) * (1 + Real.log ((T ^ 2 + 1 : ℕ) : ℝ)) ≤ 2 * X * (2 + L) := by
      exact mul_le_mul hK (by linarith) (by positivity) (by positivity)
    nlinarith only [h1, hX.le, mul_nonneg hX.le (show 0 ≤ L by linarith)]
  have hlogpow : (1 + L) ^ 2 ≤ X ^ δ := by
    change ‖(Real.log X) ^ (2 : ℝ)‖ ≤ (1 / 4 : ℝ) * ‖X ^ δ‖ at hsmall
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg _), abs_of_nonneg (Real.rpow_nonneg hX.le _)] at hsmall
    have hbound : (1 + L) ^ 2 ≤ (2 * L) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith only [hbound, hsmall]
  refine (band_le R T N hRT hT α hA hc).trans ((mul_le_mul_of_nonneg_left hrow hA).trans ?_)
  have he : A * (12 * X * (1 + L)) = 36 * (X ^ (2 / 3 : ℝ) * (1 + L) ^ 2) := by
    have hp : X / X ^ (1 / 3 : ℝ) = X ^ (2 / 3 : ℝ) := by
      have hp := (Real.rpow_sub hX 1 (1 / 3)).symm
      norm_num [Real.rpow_one] at hp ⊢
      exact hp
    unfold A
    rw [← hp]
    ring
  rw [he]
  have hh := mul_le_mul_of_nonneg_left hlogpow (Real.rpow_nonneg hX.le (2 / 3 : ℝ))
  rw [← Real.rpow_add hX] at hh
  exact mul_le_mul_of_nonneg_left hh (by norm_num)

end LinnikK3Outside
