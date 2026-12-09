import Conjectures.Goldbach.LinnikK3ThreePowersGrhEh.Shared


namespace Conjectures.Goldbach.LinnikK3ThreePowersGrhEh.BundledOutside

open Filter MeasureTheory Asymptotics
open scoped Interval

namespace LinnikK3Outside

def MassBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    mass (bad N) ≤ C * (N : ℝ) ^ (-(67 / 200 : ℝ)) * (Real.log (N : ℝ)) ^ 2

def CutoffBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ α ∈ bad N, ‖S N (fun n => g (R₂ N) n - g (R₁ N) n) α‖ ≤
      C * (N : ℝ) ^ (2 / 3 + 1 / 3000 : ℝ)

theorem small_rpow_log {b : ℝ} (hb : b < 1) (k : ℕ) :
    Small (fun N => (N : ℝ) ^ b * (Real.log (N : ℝ)) ^ k) := by
  intro ε hε
  have h := (isLittleO_log_rpow_rpow_atTop (k : ℝ) (sub_pos.mpr hb)).def hε
  have h' : ∀ᶠ x : ℝ in atTop, x ^ b * (Real.log x) ^ k ≤ ε * x := by
    filter_upwards [h, eventually_ge_atTop (2 : ℝ)] with x hx hx2
    have hx0 : 0 < x := by linarith
    have hl : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    change ‖(Real.log x) ^ (k : ℝ)‖ ≤ ε * ‖x ^ (1 - b)‖ at hx
    rw [Real.rpow_natCast, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg hl _), abs_of_nonneg (Real.rpow_nonneg hx0.le _)] at hx
    calc
      _ ≤ x ^ b * (ε * x ^ (1 - b)) := mul_le_mul_of_nonneg_left hx (Real.rpow_nonneg hx0.le _)
      _ = ε * x := by rw [mul_left_comm, ← Real.rpow_add hx0, show b + (1 - b) = 1 by ring, Real.rpow_one]
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp h'.natCast_atTop
  exact ⟨n₀, fun N hN _ => hn₀ N hN⟩

theorem normSquareTransfer (f g : ℂ) : ‖f - g‖ ^ 2 ≤ 2 * ‖f‖ ^ 2 + 2 * ‖g‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg (f - g)) (norm_sub_le f g) 2
  nlinarith only [h, sq_nonneg (‖f‖ - ‖g‖)]

theorem maskedTransfer {B : Set ℝ} (hB : MeasurableSet B)
    {f v : ℝ → ℂ} (hf : Continuous f) (hv : Continuous v) {A : ℝ}
    (hb : ∀ t ∈ B, ‖v t‖ ≤ A) :
    energy B (fun t => f t - v t) ≤ 2 * energy B f + 2 * A ^ 2 * mass B := by
  have h₁ := intervalIntegrable_indicator (f := fun t => ‖f t‖ ^ 2) hB (hf.norm.pow 2)
  have hc := intervalIntegrable_indicator hB (continuous_const (y := (1 : ℝ)))
  have h₂ := intervalIntegrable_indicator (f := fun t => ‖f t - v t‖ ^ 2)
    hB ((hf.sub hv).norm.pow 2)
  unfold energy mass
  have heq :
      (∫ t in (0 : ℝ)..1, 2 * B.indicator (fun t => ‖f t‖ ^ 2) t +
        (2 * A ^ 2) * B.indicator (fun _ => (1 : ℝ)) t) =
        2 * (∫ t in (0 : ℝ)..1, B.indicator (fun t => ‖f t‖ ^ 2) t) +
        (2 * A ^ 2) * ∫ t in (0 : ℝ)..1, B.indicator (fun _ => (1 : ℝ)) t := by
    rw [intervalIntegral.integral_add (h₁.const_mul 2) (hc.const_mul (2 * A ^ 2)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [← heq]
  apply intervalIntegral.integral_mono_on (by norm_num) h₂ ((h₁.const_mul 2).add (hc.const_mul (2 * A ^ 2)))
  intro t _
  by_cases ht : t ∈ B
  · simp only [Set.indicator_of_mem ht, mul_one]
    have hg := pow_le_pow_left₀ (norm_nonneg (v t)) (hb t ht) 2
    linarith only [normSquareTransfer (f t) (v t), hg]
  · simp [ht]

theorem cutoff_transfer (hMass : MassBound) (hCutoff : CutoffBound)
    (hOne : Small (fun N => energy (bad N) (F N (R₁ N)))) :
    Small (fun N => energy (bad N) (F N (R₂ N))) := by
  obtain ⟨C, hC, hMass⟩ := hMass
  obtain ⟨A, hA, hCutoff⟩ := hCutoff
  let K := 2 * A ^ 2 * C
  have hK : 0 < K := by dsimp [K]; positivity
  apply small_of_eventually_le (v := fun N =>
    2 * energy (bad N) (F N (R₁ N)) + K * ((N : ℝ) ^ (999 / 1000 : ℝ) * (Real.log (N : ℝ)) ^ 2))
  · filter_upwards [hMass, hCutoff, eventually_ge_atTop (1 : ℕ)] with N hm hd hN
    have hn : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hF : F N (R₂ N) = fun t => F N (R₁ N) t - S N (fun n => g (R₂ N) n - g (R₁ N) n) t := by
      funext t
      rw [← F_sub N (R₁ N) (R₂ N) t]
      ring
    rw [hF]
    refine (maskedTransfer (measurableSet_bad N) (continuous_F N (R₁ N)) (continuous_S _ _) hd).trans ?_
    apply add_le_add_right
    calc
      _ ≤ 2 * (A * (N : ℝ) ^ (2 / 3 + 1 / 3000 : ℝ)) ^ 2 *
          (C * (N : ℝ) ^ (-(67 / 200 : ℝ)) * (Real.log (N : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left hm (by positivity)
      _ = K * ((N : ℝ) ^ (999 / 1000 : ℝ) * (Real.log (N : ℝ)) ^ 2) := by
        rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (2 / 3 + 1 / 3000 : ℝ)),
          ← Real.rpow_mul hn.le]
        have hpow :
            (N : ℝ) ^ ((2 / 3 + 1 / 3000 : ℝ) * ((2 : ℕ) : ℝ)) *
              (N : ℝ) ^ (-(67 / 200 : ℝ)) = (N : ℝ) ^ (999 / 1000 : ℝ) := by
          rw [← Real.rpow_add hn]
          congr 1
          norm_num
        dsimp only [K]
        rw [← hpow]
        ring
  · exact small_add (small_const_mul hOne (by norm_num)) (small_const_mul (small_rpow_log (by norm_num) 2) hK)

end LinnikK3Outside
