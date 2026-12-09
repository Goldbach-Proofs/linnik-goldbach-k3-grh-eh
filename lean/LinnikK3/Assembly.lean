import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Tactic
import LinnikK3.Constants

/-!
Complete, zero-`sorry` Lean 4.36.0 assembly proving the main Linnik-Goldbach K = 3
theorem (both quantitative weighted lower bound `r_3(N) ≥ (3/100) N ℓ(N)^3` and
existential `N = p₁ + p₂ + 2^ν₁ + 2^ν₂ + 2^ν₃`) from the two analytic pillars:
  - `OutsideMassPillar` (`L-goldbach-linnik-k3-grh-outside-l2-mass`)
  - `ModelAndPairEnergyPillar` (`L-goldbach-linnik-k3-grh-model-and-pair-energy`)
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace LinnikK3

/-- Additive character `e(t) = exp(2πi t)`. -/
noncomputable def ePhase (t : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

/-- Integer Ramanujan sum `c_q(n) = ∑_{d | gcd(q, n)} d μ(q / d)`. -/
def ramanujanSum (q n : ℕ) : ℤ :=
  Finset.sum (Nat.divisors (Nat.gcd q n)) (fun d =>
    (d : ℤ) * (ArithmeticFunction.moebius (q / d) : ℤ))

/-- Truncated Ramanujan model `g_R(n) = ∑_{1 ≤ q ≤ R} (μ(q)/φ(q)) c_q(n)`. -/
noncomputable def ramanujanModel (R n : ℕ) : ℝ :=
  Finset.sum (Finset.Icc 1 R) (fun q =>
    ((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) * (ramanujanSum q n : ℝ))

/-- Scale `ℓ(N) = ⌊log₂(N / (16 (log N)²))⌋₊`. -/
noncomputable def ellScale (N : ℕ) : ℕ :=
  ⌊Real.log ((N : ℝ) / (16 * (Real.log (N : ℝ)) ^ 2)) / Real.log 2⌋₊

/-- Model cutoff `R₂(N) = ⌊(N/2)^{4999/10000}⌋₊`. -/
noncomputable def modelCutoff (N : ℕ) : ℕ :=
  ⌊((N / 2 : ℕ) : ℝ) ^ (4999 / 10000 : ℝ)⌋₊

/-- Normalized dyadic exponential sum `z(α) = ℓ⁻¹ ∑_{1 ≤ ν ≤ ℓ} e(2^ν α)`. -/
noncomputable def dyadicMean (ℓ : ℕ) (α : ℝ) : ℂ :=
  ((ℓ : ℝ) : ℂ)⁻¹ * Finset.sum (Finset.Icc 1 ℓ) (fun ν => ePhase (((2 ^ ν : ℕ) : ℝ) * α))

/-- Centered prime exponential sum `F₂(α) = ∑_{1 ≤ n ≤ N} (Λ(n) - g_{R₂}(n)) e(n α)`. -/
noncomputable def centeredSum (N : ℕ) (α : ℝ) : ℂ :=
  Finset.sum (Finset.Icc 1 N) (fun n =>
    ((ArithmeticFunction.vonMangoldt n - ramanujanModel (modelCutoff N) n : ℝ) : ℂ)
      * ePhase ((n : ℝ) * α))

/-- Weighted triple-power von Mangoldt count `R₃(N, ℓ)`. -/
noncomputable def R3_vonMangoldt (N ℓ : ℕ) : ℝ :=
  Finset.sum (Finset.Icc 1 ℓ) (fun ν₁ =>
    Finset.sum (Finset.Icc 1 ℓ) (fun ν₂ =>
      Finset.sum (Finset.Icc 1 ℓ) (fun ν₃ =>
        let M := N - 2 ^ ν₁ - 2 ^ ν₂ - 2 ^ ν₃
        Finset.sum (Finset.Icc 1 (M - 1)) (fun k =>
          ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (M - k)))))

/-- Weighted triple-power prime-pair count `r₃(N, ℓ)`. -/
noncomputable def r3_primes (N ℓ : ℕ) : ℝ :=
  Finset.sum (Finset.Icc 1 ℓ) (fun ν₁ =>
    Finset.sum (Finset.Icc 1 ℓ) (fun ν₂ =>
      Finset.sum (Finset.Icc 1 ℓ) (fun ν₃ =>
        let M := N - 2 ^ ν₁ - 2 ^ ν₂ - 2 ^ ν₃
        Finset.sum ((Finset.Icc 1 (M - 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (M - p)))
          (fun p => Real.log (p : ℝ) * Real.log ((M - p : ℕ) : ℝ)))))

/-- Model-model triple-power sum `S_{gg}(N, ℓ)`. -/
noncomputable def S_gg (N ℓ : ℕ) : ℝ :=
  let g₂ := ramanujanModel (modelCutoff N)
  Finset.sum (Finset.Icc 1 ℓ) (fun ν₁ =>
    Finset.sum (Finset.Icc 1 ℓ) (fun ν₂ =>
      Finset.sum (Finset.Icc 1 ℓ) (fun ν₃ =>
        let M := N - 2 ^ ν₁ - 2 ^ ν₂ - 2 ^ ν₃
        Finset.sum (Finset.Icc 1 (M - 1)) (fun k => g₂ k * g₂ (M - k)))))

/-- Centered-model cross sum `S_{fg}(N, ℓ)`. -/
noncomputable def S_fg (N ℓ : ℕ) : ℝ :=
  let g₂ := ramanujanModel (modelCutoff N)
  let f₂ : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n - g₂ n
  Finset.sum (Finset.Icc 1 ℓ) (fun ν₁ =>
    Finset.sum (Finset.Icc 1 ℓ) (fun ν₂ =>
      Finset.sum (Finset.Icc 1 ℓ) (fun ν₃ =>
        let M := N - 2 ^ ν₁ - 2 ^ ν₂ - 2 ^ ν₃
        Finset.sum (Finset.Icc 1 (M - 1)) (fun k => f₂ k * g₂ (M - k)))))

/-- Centered-centered triple-power sum `S_{ff}(N, ℓ)`. -/
noncomputable def S_ff (N ℓ : ℕ) : ℝ :=
  let g₂ := ramanujanModel (modelCutoff N)
  let f₂ : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n - g₂ n
  Finset.sum (Finset.Icc 1 ℓ) (fun ν₁ =>
    Finset.sum (Finset.Icc 1 ℓ) (fun ν₂ =>
      Finset.sum (Finset.Icc 1 ℓ) (fun ν₃ =>
        let M := N - 2 ^ ν₁ - 2 ^ ν₂ - 2 ^ ν₃
        Finset.sum (Finset.Icc 1 (M - 1)) (fun k => f₂ k * f₂ (M - k)))))

/-! ### Elementary identities and Fourier orthogonality -/

lemma norm_ePhase (t : ℝ) : ‖ePhase t‖ = 1 := by
  unfold ePhase
  exact Complex.norm_exp_ofReal_mul_I _

lemma ePhase_add (s t : ℝ) : ePhase (s + t) = ePhase s * ePhase t := by
  unfold ePhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma ePhase_int (m : ℤ) : ePhase (m : ℝ) = 1 := by
  unfold ePhase
  have h : (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) = (m : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

lemma norm_dyadicMean_le_one (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (α : ℝ) :
    ‖dyadicMean ℓ α‖ ≤ 1 := by
  unfold dyadicMean
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg ℓ)]
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
  have hsum : ‖Finset.sum (Finset.Icc 1 ℓ) (fun ν => ePhase (((2 ^ ν : ℕ) : ℝ) * α))‖ ≤ (ℓ : ℝ) := by
    calc
      ‖Finset.sum (Finset.Icc 1 ℓ) (fun ν => ePhase (((2 ^ ν : ℕ) : ℝ) * α))‖
          ≤ Finset.sum (Finset.Icc 1 ℓ) (fun ν => ‖ePhase (((2 ^ ν : ℕ) : ℝ) * α)‖) :=
            norm_sum_le _ _
      _ = Finset.sum (Finset.Icc 1 ℓ) (fun _ => (1 : ℝ)) := by
            refine Finset.sum_congr rfl fun _ _ => norm_ePhase _
      _ = (ℓ : ℝ) := by simp
  calc
    (ℓ : ℝ)⁻¹ * ‖Finset.sum (Finset.Icc 1 ℓ) (fun ν => ePhase (((2 ^ ν : ℕ) : ℝ) * α))‖
        ≤ (ℓ : ℝ)⁻¹ * (ℓ : ℝ) := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hℓpos.le)
    _ = 1 := inv_mul_cancel₀ hℓpos.ne'

lemma intervalIntegral_finset_sum_complex {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume 0 1) :
    IntervalIntegrable (fun α => Finset.sum s (fun i => f i α)) MeasureTheory.volume 0 1 ∧
    intervalIntegral (fun α => Finset.sum s (fun i => f i α)) 0 1 MeasureTheory.volume
      = Finset.sum s (fun i => intervalIntegral (f i) 0 1 MeasureTheory.volume) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simp, by simp⟩
  | @insert a t ha ih =>
    have hfa : IntervalIntegrable (f a) MeasureTheory.volume 0 1 := hf a (Finset.mem_insert_self a t)
    have hft : ∀ i ∈ t, IntervalIntegrable (f i) MeasureTheory.volume 0 1 :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    obtain ⟨ht_int, ht_eq⟩ := ih hft
    refine ⟨?_, ?_⟩
    · simp only [Finset.sum_insert ha]
      exact hfa.add ht_int
    · simp only [Finset.sum_insert ha]
      rw [intervalIntegral.integral_add hfa ht_int, ht_eq]

lemma integral_ePhase_int (m : ℤ) :
    intervalIntegral (fun α : ℝ => ePhase ((m : ℝ) * α)) (0 : ℝ) 1 MeasureTheory.volume
      = if m = 0 then (1 : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp [ePhase]
  · simp only [hm, ↓reduceIte]
    set c : ℂ := ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I
    have hc : c ≠ 0 := by
      dsimp [c]
      refine mul_ne_zero ?_ Complex.I_ne_zero
      norm_cast
      exact mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) (Int.cast_ne_zero.mpr hm)
    have hderiv : ∀ α ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)) / c)
          (ePhase ((m : ℝ) * α)) α := by
      intro α _
      have h1 : HasDerivAt (fun x : ℝ => c * (x : ℂ)) c α := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := α)).const_mul c
      have h2 : HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)))
          (Complex.exp (c * (α : ℂ)) * c) α := h1.cexp
      have h3 := h2.div_const c
      have heq : Complex.exp (c * (α : ℂ)) * c / c = ePhase ((m : ℝ) * α) := by
        rw [mul_div_cancel_right₀ _ hc]
        unfold ePhase
        dsimp [c]
        congr 1
        push_cast
        ring
      rwa [heq] at h3
    have hint : IntervalIntegrable (fun α : ℝ => ePhase ((m : ℝ) * α)) MeasureTheory.volume 0 1 := by
      apply Continuous.intervalIntegrable
      unfold ePhase
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have h1 : Complex.exp c = 1 := by
      simpa [ePhase, c] using ePhase_int m
    simp [h1]

/-- Exact bilinear expansion `R₃ = S_{gg} + 2 S_{fg} + S_{ff}` via `Λ = g₂ + f₂`. -/
lemma R3_bilinear_split (N ℓ : ℕ) :
    R3_vonMangoldt N ℓ = S_gg N ℓ + 2 * S_fg N ℓ + S_ff N ℓ := by
  unfold R3_vonMangoldt S_gg S_fg S_ff
  set g₂ := ramanujanModel (modelCutoff N)
  have hinner : ∀ M : ℕ,
      Finset.sum (Finset.Icc 1 (M - 1)) (fun k =>
        ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (M - k))
      = Finset.sum (Finset.Icc 1 (M - 1)) (fun k => g₂ k * g₂ (M - k))
        + 2 * Finset.sum (Finset.Icc 1 (M - 1)) (fun k => (ArithmeticFunction.vonMangoldt k - g₂ k) * g₂ (M - k))
        + Finset.sum (Finset.Icc 1 (M - 1)) (fun k =>
            (ArithmeticFunction.vonMangoldt k - g₂ k) * (ArithmeticFunction.vonMangoldt (M - k) - g₂ (M - k))) := by
    intro M
    have hsym :
        Finset.sum (Finset.Icc 1 (M - 1)) (fun k => g₂ k * (ArithmeticFunction.vonMangoldt (M - k) - g₂ (M - k)))
        = Finset.sum (Finset.Icc 1 (M - 1)) (fun k => (ArithmeticFunction.vonMangoldt k - g₂ k) * g₂ (M - k)) := by
      refine Finset.sum_bij (fun k _ => M - k) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_Icc] at hk ⊢
        omega
      · intro k₁ hk₁ k₂ hk₂ heq
        simp only [Finset.mem_Icc] at hk₁ hk₂
        omega
      · intro k hk
        refine ⟨M - k, ?_, ?_⟩
        · simp only [Finset.mem_Icc] at hk ⊢
          omega
        · simp only [Finset.mem_Icc] at hk
          omega
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        have hsub : M - (M - k) = k := by omega
        rw [hsub, mul_comm]
    have hpt : ∀ k ∈ Finset.Icc 1 (M - 1),
        ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (M - k)
        = g₂ k * g₂ (M - k)
          + (ArithmeticFunction.vonMangoldt k - g₂ k) * g₂ (M - k)
          + g₂ k * (ArithmeticFunction.vonMangoldt (M - k) - g₂ (M - k))
          + (ArithmeticFunction.vonMangoldt k - g₂ k) * (ArithmeticFunction.vonMangoldt (M - k) - g₂ (M - k)) := by
      intro k _
      ring
    rw [Finset.sum_congr rfl hpt]
    simp only [Finset.sum_add_distrib]
    linarith [hsym]
  simp only [hinner]
  simp only [Finset.sum_add_distrib, Finset.mul_sum]

/-- Fourier orthogonality: `S_{ff}(N, ℓ) = ℓ³ * Re ∫_0^1 F₂(α)² z(α)³ e(-Nα) dα`. -/
lemma S_ff_eq_centered_integral (N ℓ : ℕ) (hℓ : 1 ≤ ℓ) (h3 : 3 * 2 ^ ℓ < N) :
    S_ff N ℓ = ((ℓ : ℝ) ^ 3) *
      (intervalIntegral (fun α : ℝ =>
        (centeredSum N α) ^ 2 * (dyadicMean ℓ α) ^ 3 * ePhase (-(N : ℝ) * α))
        (0 : ℝ) 1 MeasureTheory.volume).re := by
  set f₂ : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n - ramanujanModel (modelCutoff N) n
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
  have hℓne : ((ℓ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hℓpos.ne'
  set G : ℝ → ℂ := fun α => Finset.sum (Finset.Icc 1 ℓ) (fun ν => ePhase (((2 ^ ν : ℕ) : ℝ) * α))
  have hscale : ∀ α : ℝ,
      (((ℓ : ℝ) ^ 3 : ℝ) : ℂ) * ((centeredSum N α) ^ 2 * (dyadicMean ℓ α) ^ 3 * ePhase (-(N : ℝ) * α))
      = (G α) ^ 3 * (centeredSum N α) ^ 2 * ePhase (-(N : ℝ) * α) := by
    intro α
    unfold dyadicMean
    change (((ℓ : ℝ) ^ 3 : ℝ) : ℂ) * ((centeredSum N α) ^ 2 * ((((ℓ : ℝ) : ℂ)⁻¹ * G α) ^ 3) * ePhase (-(N : ℝ) * α)) = _
    rw [mul_pow, inv_pow]
    have hcancel : (((ℓ : ℝ) ^ 3 : ℝ) : ℂ) * ((((ℓ : ℝ) : ℂ) ^ 3)⁻¹) = 1 := by
      push_cast
      exact mul_inv_cancel₀ (pow_ne_zero 3 hℓne)
    calc
      (((ℓ : ℝ) ^ 3 : ℝ) : ℂ) * ((centeredSum N α) ^ 2 * ((((ℓ : ℝ) : ℂ) ^ 3)⁻¹ * G α ^ 3) * ePhase (-(N : ℝ) * α))
          = ((((ℓ : ℝ) ^ 3 : ℝ) : ℂ) * (((ℓ : ℝ) : ℂ) ^ 3)⁻¹) * (G α ^ 3 * (centeredSum N α) ^ 2 * ePhase (-(N : ℝ) * α)) := by ring
      _ = _ := by rw [hcancel, one_mul]
  have hpull :
      ((ℓ : ℝ) ^ 3) * (intervalIntegral (fun α : ℝ =>
        (centeredSum N α) ^ 2 * (dyadicMean ℓ α) ^ 3 * ePhase (-(N : ℝ) * α))
        (0 : ℝ) 1 MeasureTheory.volume).re
      = (intervalIntegral (fun α : ℝ =>
        (G α) ^ 3 * (centeredSum N α) ^ 2 * ePhase (-(N : ℝ) * α))
        (0 : ℝ) 1 MeasureTheory.volume).re := by
    have hmul :
        (((ℓ : ℝ) ^ 3 : ℝ) : ℂ) * intervalIntegral (fun α : ℝ =>
          (centeredSum N α) ^ 2 * (dyadicMean ℓ α) ^ 3 * ePhase (-(N : ℝ) * α))
          (0 : ℝ) 1 MeasureTheory.volume
        = intervalIntegral (fun α : ℝ =>
          (G α) ^ 3 * (centeredSum N α) ^ 2 * ePhase (-(N : ℝ) * α))
          (0 : ℝ) 1 MeasureTheory.volume := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun α _ => hscale α
    rw [← hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hpull]
  have hexpand : ∀ α : ℝ,
      (G α) ^ 3 * (centeredSum N α) ^ 2 * ePhase (-(N : ℝ) * α)
      = Finset.sum (Finset.Icc 1 ℓ) (fun ν₁ =>
          Finset.sum (Finset.Icc 1 ℓ) (fun ν₂ =>
            Finset.sum (Finset.Icc 1 ℓ) (fun ν₃ =>
              Finset.sum (Finset.Icc 1 N) (fun k₁ =>
                Finset.sum (Finset.Icc 1 N) (fun k₂ =>
                  ((f₂ k₁ * f₂ k₂ : ℝ) : ℂ) *
                    ePhase (((((k₁ + k₂ + 2 ^ ν₁ + 2 ^ ν₂ + 2 ^ ν₃ : ℕ) : ℤ) - (N : ℤ) : ℤ) : ℝ) * α)))))) := by
    intro α
    have hassoc :
        (G α) ^ 3 * (centeredSum N α) ^ 2 * ePhase (-(N : ℝ) * α)
        = G α * (G α * (G α * (centeredSum N α * (centeredSum N α * ePhase (-(N : ℝ) * α))))) := by
      ring
    rw [hassoc]
    unfold centeredSum
    dsimp [G]
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ν₁ _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun ν₂ _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun ν₃ _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k₂ _ => ?_
    have hph :
        ePhase (((2 ^ ν₁ : ℕ) : ℝ) * α) * ePhase (((2 ^ ν₂ : ℕ) : ℝ) * α) *
          ePhase (((2 ^ ν₃ : ℕ) : ℝ) * α) * ePhase ((k₁ : ℝ) * α) * ePhase ((k₂ : ℝ) * α) *
          ePhase (-(N : ℝ) * α)
        = ePhase (((((k₁ + k₂ + 2 ^ ν₁ + 2 ^ ν₂ + 2 ^ ν₃ : ℕ) : ℤ) - (N : ℤ) : ℤ) : ℝ) * α) := by
      simp only [← ePhase_add]
      congr 1
      push_cast
      ring
    calc
      ePhase (((2 ^ ν₁ : ℕ) : ℝ) * α) *
          (ePhase (((2 ^ ν₂ : ℕ) : ℝ) * α) *
            (ePhase (((2 ^ ν₃ : ℕ) : ℝ) * α) *
              (((f₂ k₁ : ℂ) * ePhase ((k₁ : ℝ) * α)) *
                (((f₂ k₂ : ℂ) * ePhase ((k₂ : ℝ) * α)) * ePhase (-(N : ℝ) * α)))))
          = ((f₂ k₁ * f₂ k₂ : ℝ) : ℂ) *
              (ePhase (((2 ^ ν₁ : ℕ) : ℝ) * α) * ePhase (((2 ^ ν₂ : ℕ) : ℝ) * α) *
                ePhase (((2 ^ ν₃ : ℕ) : ℝ) * α) * ePhase ((k₁ : ℝ) * α) * ePhase ((k₂ : ℝ) * α) *
                ePhase (-(N : ℝ) * α)) := by
            push_cast
            ring
      _ = _ := by
            rw [hph]
            congr 2
  have hsum_int :
      intervalIntegral (fun α : ℝ => (G α) ^ 3 * (centeredSum N α) ^ 2 * ePhase (-(N : ℝ) * α))
        (0 : ℝ) 1 MeasureTheory.volume
      = Finset.sum (Finset.Icc 1 ℓ) (fun ν₁ =>
          Finset.sum (Finset.Icc 1 ℓ) (fun ν₂ =>
            Finset.sum (Finset.Icc 1 ℓ) (fun ν₃ =>
              Finset.sum (Finset.Icc 1 N) (fun k₁ =>
                Finset.sum (Finset.Icc 1 N) (fun k₂ =>
                  ((f₂ k₁ * f₂ k₂ : ℝ) : ℂ) *
                    (if ((((k₁ + k₂ + 2 ^ ν₁ + 2 ^ ν₂ + 2 ^ ν₃ : ℕ) : ℤ) - (N : ℤ)) = 0)
                      then (1 : ℂ) else 0)))))) := by
    rw [intervalIntegral.integral_congr (fun α _ => hexpand α)]
    rw [(intervalIntegral_finset_sum_complex _ _ fun ν₁ _ => by
      apply Continuous.intervalIntegrable; unfold ePhase; fun_prop).2]
    refine Finset.sum_congr rfl fun ν₁ _ => ?_
    rw [(intervalIntegral_finset_sum_complex _ _ fun ν₂ _ => by
      apply Continuous.intervalIntegrable; unfold ePhase; fun_prop).2]
    refine Finset.sum_congr rfl fun ν₂ _ => ?_
    rw [(intervalIntegral_finset_sum_complex _ _ fun ν₃ _ => by
      apply Continuous.intervalIntegrable; unfold ePhase; fun_prop).2]
    refine Finset.sum_congr rfl fun ν₃ _ => ?_
    rw [(intervalIntegral_finset_sum_complex _ _ fun k₁ _ => by
      apply Continuous.intervalIntegrable; unfold ePhase; fun_prop).2]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [(intervalIntegral_finset_sum_complex _ _ fun k₂ _ => by
      apply Continuous.intervalIntegrable; unfold ePhase; fun_prop).2]
    refine Finset.sum_congr rfl fun k₂ _ => ?_
    rw [intervalIntegral.integral_const_mul, integral_ePhase_int]
  rw [hsum_int]
  simp only [Complex.re_sum]
  unfold S_ff
  refine Finset.sum_congr rfl fun ν₁ hν₁ => ?_
  refine Finset.sum_congr rfl fun ν₂ hν₂ => ?_
  refine Finset.sum_congr rfl fun ν₃ hν₃ => ?_
  have hle1 : 2 ^ ν₁ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) (Finset.mem_Icc.mp hν₁).2
  have hle2 : 2 ^ ν₂ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) (Finset.mem_Icc.mp hν₂).2
  have hle3 : 2 ^ ν₃ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) (Finset.mem_Icc.mp hν₃).2
  have hp1 : 1 ≤ 2 ^ ν₁ := Nat.one_le_pow _ _ (by norm_num)
  have hsum_pow : 2 ^ ν₁ + 2 ^ ν₂ + 2 ^ ν₃ < N := by
    have : 2 ^ ν₁ + 2 ^ ν₂ + 2 ^ ν₃ ≤ 3 * 2 ^ ℓ := by omega
    exact lt_of_le_of_lt this h3
  set M : ℕ := N - 2 ^ ν₁ - 2 ^ ν₂ - 2 ^ ν₃
  have hM_def : M + 2 ^ ν₁ + 2 ^ ν₂ + 2 ^ ν₃ = N := by
    dsimp [M]
    omega
  have hM_lt : M < N := by
    have h1 : M + 1 ≤ M + 2 ^ ν₁ := Nat.add_le_add_left hp1 M
    have h2 : M + 2 ^ ν₁ ≤ M + 2 ^ ν₁ + 2 ^ ν₂ + 2 ^ ν₃ :=
      Nat.le_trans (Nat.le_add_right _ (2 ^ ν₂)) (Nat.le_add_right _ (2 ^ ν₃))
    omega
  have hk2_eval : ∀ k₁ ∈ Finset.Icc 1 N,
      Finset.sum (Finset.Icc 1 N) (fun k₂ =>
        (((f₂ k₁ * f₂ k₂ : ℝ) : ℂ) *
          (if ((((k₁ + k₂ + 2 ^ ν₁ + 2 ^ ν₂ + 2 ^ ν₃ : ℕ) : ℤ) - (N : ℤ)) = 0)
            then (1 : ℂ) else 0)).re)
      = if k₁ ∈ Finset.Icc 1 (M - 1) then f₂ k₁ * f₂ (M - k₁) else 0 := by
    intro k₁ hk₁
    have hk1_ge : 1 ≤ k₁ := (Finset.mem_Icc.mp hk₁).1
    by_cases hmem : k₁ ∈ Finset.Icc 1 (M - 1)
    · simp only [hmem, ↓reduceIte]
      have hk1_lt : k₁ < M := by
        have := (Finset.mem_Icc.mp hmem).2
        omega
      have hmk_mem : M - k₁ ∈ Finset.Icc 1 N := by
        simp only [Finset.mem_Icc]
        omega
      rw [Finset.sum_eq_single (M - k₁)]
      · have hzero : (((k₁ + (M - k₁) + 2 ^ ν₁ + 2 ^ ν₂ + 2 ^ ν₃ : ℕ) : ℤ) - (N : ℤ)) = 0 := by
          have : k₁ + (M - k₁) + 2 ^ ν₁ + 2 ^ ν₂ + 2 ^ ν₃ = N := by omega
          omega
        simp only [hzero, ↓reduceIte, mul_one, Complex.ofReal_re]
      · intro k₂ _ hne
        have hnz : (((k₁ + k₂ + 2 ^ ν₁ + 2 ^ ν₂ + 2 ^ ν₃ : ℕ) : ℤ) - (N : ℤ)) ≠ 0 := by
          intro h0
          have : k₁ + k₂ + 2 ^ ν₁ + 2 ^ ν₂ + 2 ^ ν₃ = N := by omega
          exact hne (by omega)
        simp only [hnz, ↓reduceIte, mul_zero, Complex.zero_re]
      · intro habs; exact False.elim (habs hmk_mem)
    · simp only [hmem, ↓reduceIte]
      refine Finset.sum_eq_zero fun k₂ hk₂ => ?_
      have hk2_ge : 1 ≤ k₂ := (Finset.mem_Icc.mp hk₂).1
      have hnz : (((k₁ + k₂ + 2 ^ ν₁ + 2 ^ ν₂ + 2 ^ ν₃ : ℕ) : ℤ) - (N : ℤ)) ≠ 0 := by
        intro h0
        have : k₁ + k₂ + 2 ^ ν₁ + 2 ^ ν₂ + 2 ^ ν₃ = N := by omega
        have : k₁ ≤ M - 1 := by omega
        exact hmem (Finset.mem_Icc.mpr ⟨hk1_ge, this⟩)
      simp only [hnz, ↓reduceIte, mul_zero, Complex.zero_re]
  rw [Finset.sum_congr rfl hk2_eval]
  rw [Finset.sum_ite_mem]
  have hinter : Finset.Icc 1 N ∩ Finset.Icc 1 (M - 1) = Finset.Icc 1 (M - 1) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_Icc]
    omega
  rw [hinter]

/-- Splitting `∫_0^1 F₂(α)² z(α)³ e(-Nα) dα` at `‖z(α)‖ > 5901/10000`. -/
lemma centered_integral_split_bound (N ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    |(intervalIntegral (fun α : ℝ =>
        (centeredSum N α) ^ 2 * (dyadicMean ℓ α) ^ 3 * ePhase (-(N : ℝ) * α))
        (0 : ℝ) 1 MeasureTheory.volume).re|
    ≤ (5901 / 10000 : ℝ) *
        intervalIntegral (fun α : ℝ => ‖centeredSum N α‖ ^ 2 * ‖dyadicMean ℓ α‖ ^ 2)
          (0 : ℝ) 1 MeasureTheory.volume
      + intervalIntegral (fun α : ℝ =>
          by
            classical
            exact if (5901 / 10000 : ℝ) < ‖dyadicMean ℓ α‖ then ‖centeredSum N α‖ ^ 2 else 0)
          (0 : ℝ) 1 MeasureTheory.volume := by
  classical
  set H' : ℝ := 5901 / 10000
  set f : ℝ → ℂ := fun α => (centeredSum N α) ^ 2 * (dyadicMean ℓ α) ^ 3 * ePhase (-(N : ℝ) * α)
  set g₁ : ℝ → ℝ := fun α => H' * (‖centeredSum N α‖ ^ 2 * ‖dyadicMean ℓ α‖ ^ 2)
  set g₂ : ℝ → ℝ := fun α => if H' < ‖dyadicMean ℓ α‖ then ‖centeredSum N α‖ ^ 2 else 0
  have hf_cont : Continuous f := by
    unfold f centeredSum dyadicMean ePhase
    fun_prop
  have hg1_cont : Continuous g₁ := by
    unfold g₁ centeredSum dyadicMean ePhase
    fun_prop
  have hnorm_le : ∀ α : ℝ, ‖f α‖ ≤ g₁ α + g₂ α := by
    intro α
    have hnf : ‖f α‖ = ‖centeredSum N α‖ ^ 2 * ‖dyadicMean ℓ α‖ ^ 3 := by
      dsimp [f]
      rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_ePhase, mul_one]
    rw [hnf]
    by_cases hgt : H' < ‖dyadicMean ℓ α‖
    · have hz1 : ‖dyadicMean ℓ α‖ ≤ 1 := norm_dyadicMean_le_one ℓ hℓ α
      have hz3 : ‖dyadicMean ℓ α‖ ^ 3 ≤ 1 := by
        calc
          ‖dyadicMean ℓ α‖ ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hz1 3
          _ = 1 := one_pow 3
      have h1 : ‖centeredSum N α‖ ^ 2 * ‖dyadicMean ℓ α‖ ^ 3 ≤ ‖centeredSum N α‖ ^ 2 := by
        nlinarith [sq_nonneg ‖centeredSum N α‖]
      have hg1_nn : 0 ≤ g₁ α := by dsimp [g₁, H']; positivity
      dsimp [g₂]
      simp only [hgt, ↓reduceIte]
      linarith
    · have hle : ‖dyadicMean ℓ α‖ ≤ H' := not_lt.mp hgt
      have hpow : ‖dyadicMean ℓ α‖ ^ 3 ≤ H' * ‖dyadicMean ℓ α‖ ^ 2 := by
        have hsq : 0 ≤ ‖dyadicMean ℓ α‖ ^ 2 := sq_nonneg _
        calc
          ‖dyadicMean ℓ α‖ ^ 3 = ‖dyadicMean ℓ α‖ * ‖dyadicMean ℓ α‖ ^ 2 := by ring
          _ ≤ H' * ‖dyadicMean ℓ α‖ ^ 2 := mul_le_mul_of_nonneg_right hle hsq
      have h1 : ‖centeredSum N α‖ ^ 2 * ‖dyadicMean ℓ α‖ ^ 3 ≤ g₁ α := by
        dsimp [g₁]
        have hsq : 0 ≤ ‖centeredSum N α‖ ^ 2 := sq_nonneg _
        nlinarith
      have hg2_nn : 0 ≤ g₂ α := by
        dsimp [g₂]
        simp only [hgt, ↓reduceIte, le_refl]
      linarith
  have hg2_int : IntervalIntegrable g₂ MeasureTheory.volume 0 1 := by
    have hcont_F : Continuous (fun α : ℝ => ‖centeredSum N α‖ ^ 2) := by
      unfold centeredSum ePhase; fun_prop
    have hcont_z : Continuous (fun α : ℝ => ‖dyadicMean ℓ α‖) := by
      unfold dyadicMean ePhase; fun_prop
    have hopen : IsOpen {α : ℝ | H' < ‖dyadicMean ℓ α‖} := isOpen_lt continuous_const hcont_z
    have hmeas : Measurable g₂ := by
      exact Measurable.ite hopen.measurableSet hcont_F.measurable measurable_const
    obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn hcont_F.continuousOn
    have hbd_ae : ∀ᵐ α ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)), ‖g₂ α‖ ≤ max C 0 := by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with α hα
      have hmem : α ∈ Set.uIcc (0 : ℝ) 1 := by
        rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
        exact ⟨hα.1.le, hα.2⟩
      dsimp [g₂]
      split_ifs
      · exact le_trans (hC α hmem) (le_max_left _ _)
      · simp
    have hI : MeasureTheory.IntegrableOn g₂ (Set.Ioc (0 : ℝ) 1) MeasureTheory.volume :=
      MeasureTheory.IntegrableOn.of_bound (by simp) hmeas.aestronglyMeasurable (max C 0) hbd_ae
    exact ⟨hI, by simp⟩
  have hg1_int : IntervalIntegrable g₁ MeasureTheory.volume 0 1 := hg1_cont.intervalIntegrable _ _
  calc
    |(intervalIntegral f 0 1 MeasureTheory.volume).re|
        ≤ ‖intervalIntegral f 0 1 MeasureTheory.volume‖ := Complex.abs_re_le_norm _
    _ ≤ intervalIntegral (fun α => ‖f α‖) 0 1 MeasureTheory.volume :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ intervalIntegral (fun α => g₁ α + g₂ α) 0 1 MeasureTheory.volume := by
          refine intervalIntegral.integral_mono_on zero_le_one
            (hf_cont.norm.intervalIntegrable _ _) (hg1_int.add hg2_int) fun α _ => hnorm_le α
    _ = intervalIntegral g₁ 0 1 MeasureTheory.volume
          + intervalIntegral g₂ 0 1 MeasureTheory.volume :=
          intervalIntegral.integral_add hg1_int hg2_int
    _ = H' * intervalIntegral (fun α => ‖centeredSum N α‖ ^ 2 * ‖dyadicMean ℓ α‖ ^ 2)
            0 1 MeasureTheory.volume
          + intervalIntegral g₂ 0 1 MeasureTheory.volume := by
          rw [intervalIntegral.integral_const_mul]

lemma minFac_prime_pow {p e : ℕ} (hp : Nat.Prime p) (he : 1 ≤ e) :
    (p ^ e).minFac = p := by
  have hne1 : p ^ e ≠ 1 := by
    have h2 : 2 ≤ p := hp.two_le
    have hge : 2 ≤ p ^ e := le_trans h2 (Nat.le_self_pow (by omega) p)
    omega
  have hmfP : Nat.Prime (p ^ e).minFac := Nat.minFac_prime hne1
  have hdvd : (p ^ e).minFac ∣ p := hmfP.dvd_of_dvd_pow (Nat.minFac_dvd (p ^ e))
  exact (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left hmfP.ne_one

/-- Bound on proper prime powers: `∑_{k ≤ N, ¬k.Prime} Λ(k) ≤ √N log N`. -/
lemma sum_vonMangoldt_nonprime_le (N : ℕ) (hN : 4 ≤ N) :
    Finset.sum ((Finset.Icc 1 N).filter (fun k => ¬Nat.Prime k))
      (fun k => ArithmeticFunction.vonMangoldt k)
    ≤ Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  set sqN : ℕ := Nat.sqrt N
  set BadPP := ((Finset.Icc 1 N).filter (fun k => ¬Nat.Prime k)).filter (fun k => IsPrimePow k)
  have hdrop :
      Finset.sum ((Finset.Icc 1 N).filter (fun k => ¬Nat.Prime k))
        (fun k => ArithmeticFunction.vonMangoldt k)
      = Finset.sum BadPP (fun k => ArithmeticFunction.vonMangoldt k) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot => ?_
    have hnotpp : ¬IsPrimePow k := fun hpp => hnot (Finset.mem_filter.mpr ⟨hk, hpp⟩)
    exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnotpp
  rw [hdrop]
  have hmaps : ∀ k ∈ BadPP, k.minFac ∈ Finset.Icc 2 sqN := by
    intro k hk
    have hmem := Finset.mem_filter.mp hk
    have hk_le : k ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem.1).1).2
    have hnp : ¬Nat.Prime k := (Finset.mem_filter.mp hmem.1).2
    have hpp : IsPrimePow k := hmem.2
    obtain ⟨p, e, hp_nat, he_pos, rfl⟩ := (isPrimePow_nat_iff k).mp hpp
    have he2 : 2 ≤ e := by
      by_contra hlt
      have he1 : e = 1 := by omega
      subst he1
      exact hnp (by simpa using hp_nat)
    have hmf : (p ^ e).minFac = p := minFac_prime_pow hp_nat (by omega)
    rw [hmf, Finset.mem_Icc]
    refine ⟨hp_nat.two_le, ?_⟩
    have hp2 : p * p ≤ N := by
      calc
        p * p = p ^ 2 := (sq p).symm
        _ ≤ p ^ e := Nat.pow_le_pow_right hp_nat.pos he2
        _ ≤ N := hk_le
    exact Nat.le_sqrt.mpr hp2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber : ∀ p ∈ Finset.Icc 2 sqN,
      Finset.sum (BadPP.filter (fun k => k.minFac = p)) (fun k => ArithmeticFunction.vonMangoldt k)
      ≤ Real.log (N : ℝ) := by
    intro p hp
    have hp2 : 2 ≤ p := (Finset.mem_Icc.mp hp).1
    by_cases hpP : Nat.Prime p
    · have hsub : BadPP.filter (fun k => k.minFac = p) ⊆
          (Finset.Icc 1 (Nat.log p N)).image (fun e => p ^ e) := by
        intro k hk
        have h1 := Finset.mem_filter.mp hk
        have h2 := Finset.mem_filter.mp h1.1
        have hk_le : k ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp h2.1).1).2
        obtain ⟨q, e, hqP, he_pos, rfl⟩ := (isPrimePow_nat_iff k).mp h2.2
        have hmf : (q ^ e).minFac = q := minFac_prime_pow hqP (by omega)
        have hqp : q = p := by rw [← hmf]; exact h1.2
        subst hqp
        refine Finset.mem_image.mpr ⟨e, Finset.mem_Icc.mpr ⟨he_pos, ?_⟩, rfl⟩
        exact Nat.le_log_of_pow_le hpP.one_lt hk_le
      have hterm : ∀ k ∈ BadPP.filter (fun k => k.minFac = p),
          ArithmeticFunction.vonMangoldt k = Real.log (p : ℝ) := by
        intro k hk
        have h1 := Finset.mem_filter.mp hk
        have h2 := Finset.mem_filter.mp h1.1
        rw [ArithmeticFunction.vonMangoldt_apply]
        simp only [h2.2, ↓reduceIte, h1.2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      have hcard : (BadPP.filter (fun k => k.minFac = p)).card ≤ Nat.log p N := by
        calc
          (BadPP.filter (fun k => k.minFac = p)).card
              ≤ ((Finset.Icc 1 (Nat.log p N)).image (fun e => p ^ e)).card :=
                Finset.card_le_card hsub
          _ ≤ (Finset.Icc 1 (Nat.log p N)).card := Finset.card_image_le
          _ = Nat.log p N := by simp
      have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
      calc
        ((BadPP.filter (fun k => k.minFac = p)).card : ℝ) * Real.log (p : ℝ)
            ≤ (Nat.log p N : ℝ) * Real.log (p : ℝ) := by
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hlogp_nn
        _ = Real.log (((p ^ Nat.log p N : ℕ) : ℝ)) := by
              rw [Nat.cast_pow, Real.log_pow]
        _ ≤ Real.log (N : ℝ) := by
              apply Real.log_le_log
              · exact_mod_cast Nat.pow_pos hpP.pos
              · exact_mod_cast Nat.pow_log_le_self p (by omega)
    · have hempty : BadPP.filter (fun k => k.minFac = p) = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr fun k hk => ?_
        have h1 := Finset.mem_filter.mp hk
        have h2 := Finset.mem_filter.mp h1.1
        obtain ⟨q, e, hqP, he_pos, rfl⟩ := (isPrimePow_nat_iff k).mp h2.2
        have hmf : (q ^ e).minFac = q := minFac_prime_pow hqP (by omega)
        rw [hmf] at h1
        exact hpP (h1.2 ▸ hqP)
      rw [hempty, Finset.sum_empty]
      exact hlog_nn
  calc
    Finset.sum (Finset.Icc 2 sqN) (fun p =>
      Finset.sum (BadPP.filter (fun k => k.minFac = p)) (fun k => ArithmeticFunction.vonMangoldt k))
        ≤ Finset.sum (Finset.Icc 2 sqN) (fun _ => Real.log (N : ℝ)) :=
          Finset.sum_le_sum hfiber
    _ = ((Finset.Icc 2 sqN).card : ℝ) * Real.log (N : ℝ) := by simp
    _ ≤ (sqN : ℝ) * Real.log (N : ℝ) := by
          have hc : (Finset.Icc 2 sqN).card ≤ sqN := by simp
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hlog_nn
    _ ≤ Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
          have hsq : (sqN : ℝ) ≤ Real.sqrt (N : ℝ) := by
            rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
            exact_mod_cast Nat.sqrt_le N
          exact mul_le_mul_of_nonneg_right hsq hlog_nn

/-- Proper prime-power removal for a single target `M ≤ N`. -/
lemma prime_power_removal_single (N M : ℕ) (hN : 4 ≤ N) (hMN : M ≤ N) :
    Finset.sum (Finset.Icc 1 (M - 1)) (fun k =>
      ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (M - k))
    - Finset.sum ((Finset.Icc 1 (M - 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (M - p)))
        (fun p => Real.log (p : ℝ) * Real.log ((M - p : ℕ) : ℝ))
    ≤ 2 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hΛ_le : ∀ k ≤ N, ArithmeticFunction.vonMangoldt k ≤ Real.log (N : ℝ) := by
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0; simp [hlog_nn]
    · calc
        ArithmeticFunction.vonMangoldt k ≤ Real.log (k : ℝ) :=
          ArithmeticFunction.vonMangoldt_le_log
        _ ≤ Real.log (N : ℝ) :=
          Real.log_le_log (by exact_mod_cast (Nat.pos_of_ne_zero hk0)) (by exact_mod_cast hk)
  have hprime_eq :
      Finset.sum ((Finset.Icc 1 (M - 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (M - p)))
        (fun p => Real.log (p : ℝ) * Real.log ((M - p : ℕ) : ℝ))
      = Finset.sum ((Finset.Icc 1 (M - 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (M - p)))
        (fun p => ArithmeticFunction.vonMangoldt p * ArithmeticFunction.vonMangoldt (M - p)) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpp := (Finset.mem_filter.mp hp).2
    rw [ArithmeticFunction.vonMangoldt_apply_prime hpp.1,
        ArithmeticFunction.vonMangoldt_apply_prime hpp.2]
  rw [hprime_eq]
  set S_all := Finset.Icc 1 (M - 1)
  have hsplit := (Finset.sum_filter_add_sum_filter_not S_all
    (fun p => Nat.Prime p ∧ Nat.Prime (M - p))
    (fun k => ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (M - k))).symm
  rw [hsplit, add_sub_cancel_left]
  set S_bad1 := S_all.filter (fun k => ¬Nat.Prime k)
  set S_bad2 := S_all.filter (fun k => ¬Nat.Prime (M - k))
  have hcov : S_all.filter (fun k => ¬(Nat.Prime k ∧ Nat.Prime (M - k))) ⊆ S_bad1 ∪ S_bad2 := by
    intro k hk
    have h1 := Finset.mem_filter.mp hk
    rw [Finset.mem_union]
    by_cases hp : Nat.Prime k
    · right
      exact Finset.mem_filter.mpr ⟨h1.1, fun h2 => h1.2 ⟨hp, h2⟩⟩
    · left
      exact Finset.mem_filter.mpr ⟨h1.1, hp⟩
  have hle_union :
      Finset.sum (S_all.filter (fun k => ¬(Nat.Prime k ∧ Nat.Prime (M - k))))
        (fun k => ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (M - k))
      ≤ Finset.sum S_bad1 (fun k => ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (M - k))
        + Finset.sum S_bad2 (fun k => ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (M - k)) := by
    have h1 :
        Finset.sum (S_all.filter (fun k => ¬(Nat.Prime k ∧ Nat.Prime (M - k))))
          (fun k => ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (M - k))
        ≤ Finset.sum (S_bad1 ∪ S_bad2)
            (fun k => ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (M - k)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hcov fun k _ _ =>
        mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg
    have h2 :
        Finset.sum (S_bad1 ∪ S_bad2)
          (fun k => ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (M - k))
        + Finset.sum (S_bad1 ∩ S_bad2)
          (fun k => ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (M - k))
        = Finset.sum S_bad1 (fun k => ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (M - k))
          + Finset.sum S_bad2 (fun k => ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (M - k)) :=
      Finset.sum_union_inter
    have h3 : 0 ≤ Finset.sum (S_bad1 ∩ S_bad2)
        (fun k => ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (M - k)) :=
      Finset.sum_nonneg fun _ _ =>
        mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg
    linarith
  have hsum1 :
      Finset.sum S_bad1 (fun k => ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (M - k))
      ≤ Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
    calc
      Finset.sum S_bad1 (fun k => ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (M - k))
          ≤ Finset.sum S_bad1 (fun k => ArithmeticFunction.vonMangoldt k * Real.log (N : ℝ)) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk_le : M - k ≤ N := by omega
            exact mul_le_mul_of_nonneg_left (hΛ_le (M - k) hk_le) ArithmeticFunction.vonMangoldt_nonneg
      _ = (Finset.sum S_bad1 (fun k => ArithmeticFunction.vonMangoldt k)) * Real.log (N : ℝ) :=
            (Finset.sum_mul _ _ _).symm
      _ ≤ (Finset.sum ((Finset.Icc 1 N).filter (fun k => ¬Nat.Prime k))
            (fun k => ArithmeticFunction.vonMangoldt k)) * Real.log (N : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ hlog_nn
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
            intro k hk
            have h1 := Finset.mem_filter.mp hk
            have h2 := Finset.mem_Icc.mp h1.1
            exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h2.1, by omega⟩, h1.2⟩
      _ ≤ (Real.sqrt (N : ℝ) * Real.log (N : ℝ)) * Real.log (N : ℝ) :=
            mul_le_mul_of_nonneg_right (sum_vonMangoldt_nonprime_le N hN) hlog_nn
      _ = Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by ring
  have hsum2 :
      Finset.sum S_bad2 (fun k => ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (M - k))
      ≤ Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
    have hbij :
        Finset.sum S_bad2 (fun k => ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (M - k))
        = Finset.sum S_bad1 (fun j => ArithmeticFunction.vonMangoldt j * ArithmeticFunction.vonMangoldt (M - j)) := by
      refine Finset.sum_bij (fun k _ => M - k) ?_ ?_ ?_ ?_
      · intro k hk
        have h1 := Finset.mem_filter.mp hk
        have h2 := Finset.mem_Icc.mp h1.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, h1.2⟩
      · intro k₁ hk₁ k₂ hk₂ heq
        have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hk₁).1
        have h2 := Finset.mem_Icc.mp (Finset.mem_filter.mp hk₂).1
        omega
      · intro j hj
        have h1 := Finset.mem_filter.mp hj
        have h2 := Finset.mem_Icc.mp h1.1
        refine ⟨M - j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, by omega⟩
        have : M - (M - j) = j := by omega
        rw [this]
        exact h1.2
      · intro k hk
        have h2 := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
        have : M - (M - k) = k := by omega
        rw [this, mul_comm]
    rw [hbij]
    exact hsum1
  linarith

/-! ### Elementary asymptotic bounds on `ellScale N` and `√N (log N)²` -/

lemma log_le_eight_rpow_eighth {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 8 * x ^ ((1 : ℝ) / 8) := by
  have hx8 : 0 < x ^ ((1 : ℝ) / 8) := Real.rpow_pos_of_pos hx _
  have h1 : Real.log (x ^ ((1 : ℝ) / 8)) ≤ x ^ ((1 : ℝ) / 8) - 1 :=
    Real.log_le_sub_one_of_pos hx8
  rw [Real.log_rpow hx] at h1
  linarith

/-- Explicit threshold constant `N_thr = 128000 ^ 4` kept opaque to `omega`. -/
def bigThreshold : ℕ := 128000 ^ 4

lemma sixteen_le_bigThreshold : 16 ≤ bigThreshold := by
  unfold bigThreshold
  exact le_trans (by norm_num : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_left (by norm_num) 4)

lemma sqrt_log_sq_le_small (N : ℕ) (hN : bigThreshold ≤ N) :
    2 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 ≤ (1 / 1000 : ℝ) * (N : ℝ) := by
  have h16 : 16 ≤ N := le_trans sixteen_le_bigThreshold hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hlog8 : Real.log (N : ℝ) ≤ 8 * (N : ℝ) ^ ((1 : ℝ) / 8) := log_le_eight_rpow_eighth hNpos
  have hN14 : (128000 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
    have h4 : ((128000 : ℝ) ^ (4 : ℕ)) ≤ (N : ℝ) := by
      unfold bigThreshold at hN
      exact_mod_cast hN
    calc
      (128000 : ℝ) = ((128000 : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      _ ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) h4 (by norm_num)
  have hpow_comb :
      Real.sqrt (N : ℝ) * ((N : ℝ) ^ ((1 : ℝ) / 8)) ^ 2 * (N : ℝ) ^ ((1 : ℝ) / 4) = (N : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((N : ℝ) ^ ((1 : ℝ) / 8)) 2,
        ← Real.rpow_mul hNpos.le, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
    norm_num
  have hsq : (Real.log (N : ℝ)) ^ 2 ≤ 64 * ((N : ℝ) ^ ((1 : ℝ) / 8)) ^ 2 := by
    calc
      (Real.log (N : ℝ)) ^ 2 ≤ (8 * (N : ℝ) ^ ((1 : ℝ) / 8)) ^ 2 :=
        pow_le_pow_left₀ hlog_nn hlog8 2
      _ = 64 * ((N : ℝ) ^ ((1 : ℝ) / 8)) ^ 2 := by ring
  calc
    2 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2
        ≤ 2 * Real.sqrt (N : ℝ) * (64 * ((N : ℝ) ^ ((1 : ℝ) / 8)) ^ 2) := by
          gcongr
    _ = (1 / 1000 : ℝ) * (128000 * (Real.sqrt (N : ℝ) * ((N : ℝ) ^ ((1 : ℝ) / 8)) ^ 2)) := by ring
    _ ≤ (1 / 1000 : ℝ) * ((N : ℝ) ^ ((1 : ℝ) / 4) * (Real.sqrt (N : ℝ) * ((N : ℝ) ^ ((1 : ℝ) / 8)) ^ 2)) := by
          have hnn : 0 ≤ Real.sqrt (N : ℝ) * ((N : ℝ) ^ ((1 : ℝ) / 8)) ^ 2 := by positivity
          have hmul := mul_le_mul_of_nonneg_right hN14 hnn
          linarith
    _ = (1 / 1000 : ℝ) * (N : ℝ) := by
          rw [mul_comm ((N : ℝ) ^ ((1 : ℝ) / 4)), hpow_comb]

lemma ellScale_bounds (N : ℕ) (hN : bigThreshold ≤ N) :
    1 ≤ ellScale N ∧ 3 * 2 ^ (ellScale N) < N := by
  have h16 : 16 ≤ N := le_trans sixteen_le_bigThreshold hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN16 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h16
  have hlog_gt1 : 1 < Real.log (N : ℝ) := by
    have hexp : Real.exp 1 < (N : ℝ) := lt_of_lt_of_le Real.exp_one_lt_d9 (by linarith)
    exact (Real.lt_log_iff_exp_lt hNpos).mpr hexp
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden_pos : 0 < 16 * (Real.log (N : ℝ)) ^ 2 := by positivity
  have harg_ge2 : (2 : ℝ) ≤ (N : ℝ) / (16 * (Real.log (N : ℝ)) ^ 2) := by
    rw [le_div_iff₀ hden_pos]
    have hlog8 := log_le_eight_rpow_eighth hNpos
    have hlog_nn : 0 ≤ Real.log (N : ℝ) := le_trans zero_le_one hlog_gt1.le
    have hsq : (Real.log (N : ℝ)) ^ 2 ≤ 64 * (N : ℝ) ^ ((1 : ℝ) / 4) := by
      calc
        (Real.log (N : ℝ)) ^ 2 ≤ (8 * (N : ℝ) ^ ((1 : ℝ) / 8)) ^ 2 :=
          pow_le_pow_left₀ hlog_nn hlog8 2
        _ = 64 * ((N : ℝ) ^ ((1 : ℝ) / 8)) ^ 2 := by ring
        _ = 64 * (N : ℝ) ^ ((1 : ℝ) / 4) := by
          rw [← Real.rpow_natCast ((N : ℝ) ^ ((1 : ℝ) / 8)) 2, ← Real.rpow_mul hNpos.le]
          norm_num
    have hN34 : (2048 : ℝ) ≤ (N : ℝ) ^ ((3 : ℝ) / 4) := by
      have h14 : (128000 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
        have h4 : ((128000 : ℝ) ^ (4 : ℕ)) ≤ (N : ℝ) := by
          unfold bigThreshold at hN
          exact_mod_cast hN
        calc
          (128000 : ℝ) = ((128000 : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            norm_num
          _ ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) h4 (by norm_num)
      have hge1 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by linarith
      calc
        (2048 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by linarith
        _ = (N : ℝ) ^ ((1 : ℝ) / 4) * 1 * 1 := by ring
        _ ≤ (N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) := by
          gcongr
        _ = (N : ℝ) ^ ((3 : ℝ) / 4) := by
          rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
          norm_num
    have hcomb : (N : ℝ) ^ ((3 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) = (N : ℝ) := by
      rw [← Real.rpow_add hNpos]; norm_num
    calc
      2 * (16 * (Real.log (N : ℝ)) ^ 2) = 32 * (Real.log (N : ℝ)) ^ 2 := by ring
      _ ≤ 32 * (64 * (N : ℝ) ^ ((1 : ℝ) / 4)) := by gcongr
      _ = 2048 * (N : ℝ) ^ ((1 : ℝ) / 4) := by ring
      _ ≤ (N : ℝ) ^ ((3 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) := by gcongr
      _ = (N : ℝ) := hcomb
  have h1 : 1 ≤ ellScale N := by
    unfold ellScale
    rw [Nat.one_le_floor_iff, le_div_iff₀ hlog2_pos, one_mul]
    exact Real.log_le_log (by norm_num) harg_ge2
  have h2 : 3 * 2 ^ (ellScale N) < N := by
    have hfloor_le : (ellScale N : ℝ) ≤ Real.log ((N : ℝ) / (16 * (Real.log (N : ℝ)) ^ 2)) / Real.log 2 := by
      unfold ellScale
      exact Nat.floor_le (div_nonneg (Real.log_nonneg (by linarith)) hlog2_pos.le)
    have hmul : (ellScale N : ℝ) * Real.log 2 ≤ Real.log ((N : ℝ) / (16 * (Real.log (N : ℝ)) ^ 2)) :=
      (le_div_iff₀ hlog2_pos).mp hfloor_le
    have hpowR : ((2 ^ (ellScale N) : ℕ) : ℝ) ≤ (N : ℝ) / (16 * (Real.log (N : ℝ)) ^ 2) := by
      have hexp := Real.exp_le_exp.mpr hmul
      rw [Real.exp_log (by positivity)] at hexp
      have hlhs : Real.exp ((ellScale N : ℝ) * Real.log 2) = ((2 ^ (ellScale N) : ℕ) : ℝ) := by
        rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
        norm_cast
      rwa [hlhs] at hexp
    have h3lt : (3 : ℝ) * ((2 ^ (ellScale N) : ℕ) : ℝ) < (N : ℝ) := by
      have hden_gt3 : (3 : ℝ) < 16 * (Real.log (N : ℝ)) ^ 2 := by
        have : 1 < (Real.log (N : ℝ)) ^ 2 := by nlinarith
        linarith
      calc
        (3 : ℝ) * ((2 ^ (ellScale N) : ℕ) : ℝ)
            ≤ 3 * ((N : ℝ) / (16 * (Real.log (N : ℝ)) ^ 2)) := by gcongr
        _ < 16 * (Real.log (N : ℝ)) ^ 2 * ((N : ℝ) / (16 * (Real.log (N : ℝ)) ^ 2)) := by
              exact mul_lt_mul_of_pos_right hden_gt3 (by positivity)
        _ = (N : ℝ) := mul_div_cancel₀ _ hden_pos.ne'
    exact_mod_cast h3lt
  exact ⟨h1, h2⟩

/-- Sealed existential asymptotic threshold keeping `128000 ^ 4` invisible to `whnf`/`omega`. -/
lemma exists_asymptotic_threshold :
    ∃ N₃ : ℕ, 16 ≤ N₃ ∧ ∀ N : ℕ, N₃ ≤ N →
      (1 ≤ ellScale N ∧ 3 * 2 ^ (ellScale N) < N) ∧
      2 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 ≤ (1 / 1000 : ℝ) * (N : ℝ) :=
  ⟨bigThreshold, sixteen_le_bigThreshold, fun N hN =>
    ⟨ellScale_bounds N hN, sqrt_log_sq_le_small N hN⟩⟩

/-! ### Main End-to-End Assembly Theorem (`0 sorry`) -/

/-- Exact signature of Community Task 3 (`L-goldbach-linnik-k3-grh-outside-l2-mass`). -/
def OutsideMassBound : Prop := by
  classical
  exact
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 64 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
      intervalIntegral (fun α : ℝ =>
        if (5901 / 10000 : ℝ) < ‖dyadicMean (ellScale N) α‖
          then ‖centeredSum N α‖ ^ 2 else 0)
        (0 : ℝ) 1 MeasureTheory.volume ≤ ε * (N : ℝ)

/-- Exact signature of Community Task 4 (`L-goldbach-linnik-k3-grh-model-and-pair-energy`). -/
def ModelAndPairEnergyBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 64 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
    let ℓ := ellScale N
    ((881 / 1000 - ε) * (2 * (N : ℝ) * (ℓ : ℝ) ^ 3) ≤ S_gg N ℓ) ∧
    (|S_fg N ℓ| ≤ ε * (2 * (N : ℝ) * (ℓ : ℝ) ^ 3)) ∧
    (intervalIntegral (fun α : ℝ => ‖centeredSum N α‖ ^ 2 * ‖dyadicMean ℓ α‖ ^ 2)
      (0 : ℝ) 1 MeasureTheory.volume ≤ (1463 / 1000 + ε) * (2 * (N : ℝ)))

/-- **Main Assembly Theorem (Zero `sorry`)**:
Combining the GRH outside-`L²` mass pillar and the GRH+EH Ramanujan model & pair-energy pillar
proves that for all sufficiently large even `N`:
1. `r₃(N, ℓ(N)) ≥ (3/100) N ℓ(N)³`, and
2. `N = p₁ + p₂ + 2^ν₁ + 2^ν₂ + 2^ν₃` with primes `p₁, p₂` and `ν₁, ν₂, ν₃ ≥ 1`. -/
theorem three_powers_assembly
    (hOut : OutsideMassBound)
    (hModel : ModelAndPairEnergyBound) :
    ∃ N₀ : ℕ, 64 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
      ((3 / 100 : ℝ) * (N : ℝ) * (ellScale N : ℝ) ^ 3 ≤ r3_primes N (ellScale N)) ∧
      (∃ p₁ p₂ ν₁ ν₂ ν₃ : ℕ,
        Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ 1 ≤ ν₁ ∧ 1 ≤ ν₂ ∧ 1 ≤ ν₃ ∧
        p₁ + p₂ + 2 ^ ν₁ + 2 ^ ν₂ + 2 ^ ν₃ = N) := by
  classical
  obtain ⟨N₁, hN₁_64, hOut_eps⟩ := hOut (1 / 5000) (by norm_num)
  obtain ⟨N₂, hN₂_64, hMod_eps⟩ := hModel (1 / 5000) (by norm_num)
  obtain ⟨N₃, _, hN₃_props⟩ := exists_asymptotic_threshold
  refine ⟨max (max N₁ N₂) N₃,
    le_trans hN₁_64 (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro N hN hEven
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN3 : N₃ ≤ N := le_trans (le_max_right _ _) hN
  have hN4 : 4 ≤ N := le_trans (by omega : 4 ≤ 64) (le_trans hN₁_64 hN1)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  set ℓ : ℕ := ellScale N
  obtain ⟨⟨hℓ_ge1, h3pow⟩, hsq_small⟩ := hN₃_props N hN3
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ_ge1
  have hℓ3_pos : (0 : ℝ) < (ℓ : ℝ) ^ 3 := pow_pos hℓpos 3
  have hout :
      intervalIntegral (fun α : ℝ =>
        if (5901 / 10000 : ℝ) < ‖dyadicMean ℓ α‖ then ‖centeredSum N α‖ ^ 2 else 0)
        (0 : ℝ) 1 MeasureTheory.volume ≤ (1 / 5000 : ℝ) * (N : ℝ) := by
    simpa [ℓ] using hOut_eps N hN1 hEven
  obtain ⟨hgg, hfg, hpair⟩ := hMod_eps N hN2 hEven
  have hsplit := R3_bilinear_split N ℓ
  have hff_eq := S_ff_eq_centered_integral N ℓ hℓ_ge1 h3pow
  have hcent := centered_integral_split_bound N ℓ hℓ_ge1
  have hSff_abs : |S_ff N ℓ| ≤
      ((ℓ : ℝ) ^ 3) * ((5901 / 10000 : ℝ) * ((1463 / 1000 + 1 / 5000 : ℝ) * (2 * (N : ℝ)))
        + (1 / 5000 : ℝ) * (N : ℝ)) := by
    rw [hff_eq, abs_mul, abs_of_pos hℓ3_pos]
    refine mul_le_mul_of_nonneg_left ?_ hℓ3_pos.le
    have hstep1 :
        (5901 / 10000 : ℝ) *
          intervalIntegral (fun α : ℝ => ‖centeredSum N α‖ ^ 2 * ‖dyadicMean ℓ α‖ ^ 2)
            (0 : ℝ) 1 MeasureTheory.volume
        ≤ (5901 / 10000 : ℝ) * ((1463 / 1000 + 1 / 5000 : ℝ) * (2 * (N : ℝ))) :=
      mul_le_mul_of_nonneg_left hpair (by norm_num)
    exact le_trans hcent (add_le_add hstep1 hout)
  have hfg_lb : -(1 / 5000 : ℝ) * (2 * (N : ℝ) * (ℓ : ℝ) ^ 3) ≤ S_fg N ℓ := by
    have := (abs_le.mp hfg).1
    linarith only [this]
  have hff_lb :
      -((ℓ : ℝ) ^ 3) * ((5901 / 10000 : ℝ) * ((1463 / 1000 + 1 / 5000 : ℝ) * (2 * (N : ℝ)))
        + (1 / 5000 : ℝ) * (N : ℝ)) ≤ S_ff N ℓ := by
    have := (abs_le.mp hSff_abs).1
    linarith only [this]
  have hR3_lb : ((3 / 100 : ℝ) + 1 / 1000) * (N : ℝ) * (ℓ : ℝ) ^ 3 ≤ R3_vonMangoldt N ℓ := by
    have hslack := Constants.assembly_eps_slack
    have hcoeff :
        ((3 / 100 : ℝ) + 1 / 1000)
        ≤ 2 * (881 / 1000 - 1 / 5000) - 4 * (1 / 5000)
          - 2 * ((5901 / 10000 : ℝ) * (1463 / 1000 + 1 / 5000)) - 1 / 5000 := by
      linarith only [hslack]
    have hmul := mul_le_mul_of_nonneg_right hcoeff (mul_nonneg hNpos.le hℓ3_pos.le)
    linarith only [hsplit, hgg, hfg_lb, hff_lb, hmul]
  have hpp_diff : R3_vonMangoldt N ℓ - r3_primes N ℓ ≤ (1 / 1000 : ℝ) * (N : ℝ) * (ℓ : ℝ) ^ 3 := by
    unfold R3_vonMangoldt r3_primes
    simp only [← Finset.sum_sub_distrib]
    have hper : ∀ ν₁ ∈ Finset.Icc 1 ℓ, ∀ ν₂ ∈ Finset.Icc 1 ℓ, ∀ ν₃ ∈ Finset.Icc 1 ℓ,
        let M := N - 2 ^ ν₁ - 2 ^ ν₂ - 2 ^ ν₃
        Finset.sum (Finset.Icc 1 (M - 1)) (fun k =>
          ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (M - k))
        - Finset.sum ((Finset.Icc 1 (M - 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (M - p)))
            (fun p => Real.log (p : ℝ) * Real.log ((M - p : ℕ) : ℝ))
        ≤ (1 / 1000 : ℝ) * (N : ℝ) := by
      intro ν₁ _ ν₂ _ ν₃ _
      have hMleN : N - 2 ^ ν₁ - 2 ^ ν₂ - 2 ^ ν₃ ≤ N :=
        le_trans (Nat.sub_le _ _) (le_trans (Nat.sub_le _ _) (Nat.sub_le _ _))
      exact le_trans (prime_power_removal_single N _ hN4 hMleN) hsq_small
    calc
      Finset.sum (Finset.Icc 1 ℓ) (fun ν₁ =>
        Finset.sum (Finset.Icc 1 ℓ) (fun ν₂ =>
          Finset.sum (Finset.Icc 1 ℓ) (fun ν₃ =>
            let M := N - 2 ^ ν₁ - 2 ^ ν₂ - 2 ^ ν₃
            Finset.sum (Finset.Icc 1 (M - 1)) (fun k =>
              ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (M - k))
            - Finset.sum ((Finset.Icc 1 (M - 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (M - p)))
                (fun p => Real.log (p : ℝ) * Real.log ((M - p : ℕ) : ℝ)))))
          ≤ Finset.sum (Finset.Icc 1 ℓ) (fun _ =>
              Finset.sum (Finset.Icc 1 ℓ) (fun _ =>
                Finset.sum (Finset.Icc 1 ℓ) (fun _ => (1 / 1000 : ℝ) * (N : ℝ)))) := by
            refine Finset.sum_le_sum fun ν₁ hν₁ =>
              Finset.sum_le_sum fun ν₂ hν₂ =>
                Finset.sum_le_sum fun ν₃ hν₃ => hper ν₁ hν₁ ν₂ hν₂ ν₃ hν₃
      _ = (1 / 1000 : ℝ) * (N : ℝ) * (ℓ : ℝ) ^ 3 := by
            simp
            ring
  have hr3_lb : (3 / 100 : ℝ) * (N : ℝ) * (ℓ : ℝ) ^ 3 ≤ r3_primes N ℓ := by
    linarith only [hR3_lb, hpp_diff]
  have hr3_pos : 0 < r3_primes N ℓ := by
    have : 0 < (3 / 100 : ℝ) * (N : ℝ) * (ℓ : ℝ) ^ 3 := by positivity
    linarith only [hr3_lb, this]
  have hr3_ne : r3_primes N ℓ ≠ 0 := ne_of_gt hr3_pos
  unfold r3_primes at hr3_ne
  obtain ⟨ν₁, hν₁, hne1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hr3_ne
  obtain ⟨ν₂, hν₂, hne2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne1
  obtain ⟨ν₃, hν₃, hne3⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne2
  obtain ⟨p₁, hp₁, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne3
  have hp_filt := Finset.mem_filter.mp hp₁
  have hp_icc := Finset.mem_Icc.mp hp_filt.1
  have hle1 : 2 ^ ν₁ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) (Finset.mem_Icc.mp hν₁).2
  have hle2 : 2 ^ ν₂ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) (Finset.mem_Icc.mp hν₂).2
  have hle3 : 2 ^ ν₃ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) (Finset.mem_Icc.mp hν₃).2
  set M := N - 2 ^ ν₁ - 2 ^ ν₂ - 2 ^ ν₃
  have hsum_pow : 2 ^ ν₁ + 2 ^ ν₂ + 2 ^ ν₃ < N := by
    have : 2 ^ ν₁ + 2 ^ ν₂ + 2 ^ ν₃ ≤ 3 * 2 ^ ℓ := by omega
    exact lt_of_le_of_lt this h3pow
  have hM_def : M + 2 ^ ν₁ + 2 ^ ν₂ + 2 ^ ν₃ = N := by
    dsimp [M]
    omega
  have hp1_le_M : p₁ ≤ M := by
    have : p₁ ≤ M - 1 := hp_icc.2
    omega
  have hsum_eq : p₁ + (M - p₁) + 2 ^ ν₁ + 2 ^ ν₂ + 2 ^ ν₃ = N := by
    rw [Nat.add_sub_of_le hp1_le_M]
    exact hM_def
  refine ⟨hr3_lb, ⟨p₁, M - p₁, ν₁, ν₂, ν₃, hp_filt.2.1, hp_filt.2.2,
    (Finset.mem_Icc.mp hν₁).1, (Finset.mem_Icc.mp hν₂).1, (Finset.mem_Icc.mp hν₃).1, hsum_eq⟩⟩

end LinnikK3
