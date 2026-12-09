import Mathlib


namespace Conjectures.Goldbach.LinnikK3ThreePowersGrhEh.BundledOutside

open Filter MeasureTheory
open scoped BigOperators Interval

namespace LinnikK3Outside

def GRH : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

noncomputable def e (t : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

noncomputable def R₁ (N : ℕ) : ℕ := ⌊(N : ℝ) ^ (1 / 3 : ℝ)⌋₊

noncomputable def R₂ (N : ℕ) : ℕ := ⌊((N / 2 : ℕ) : ℝ) ^ (4999 / 10000 : ℝ)⌋₊

noncomputable def Q (N : ℕ) : ℕ := ⌈4 * (N : ℝ) ^ (2 / 3 + 1 / 10000 : ℝ)⌉₊

noncomputable def cRam (q n : ℕ) : ℤ :=
  ∑ d ∈ (Nat.gcd q n).divisors, (d : ℤ) * (ArithmeticFunction.moebius (q / d) : ℤ)

noncomputable def coefficient (q : ℕ) : ℝ :=
  ((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ)

noncomputable def g (R n : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 R, coefficient q * (cRam q n : ℝ)

noncomputable def S (N : ℕ) (f : ℕ → ℝ) (α : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, (f n : ℂ) * e ((n : ℝ) * α)

noncomputable def D (N : ℕ) (α : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, e ((n : ℝ) * α)

noncomputable def F (N R : ℕ) (α : ℝ) : ℂ :=
  S N (fun n => ArithmeticFunction.vonMangoldt n - g R n) α

noncomputable def ell (N : ℕ) : ℕ :=
  ⌊Real.log ((N : ℝ) / (16 * (Real.log (N : ℝ)) ^ 2)) / Real.log 2⌋₊

noncomputable def z (N : ℕ) (α : ℝ) : ℂ :=
  ((ell N : ℝ) : ℂ)⁻¹ * ∑ ν ∈ Finset.Icc 1 (ell N), e (((2 ^ ν : ℕ) : ℝ) * α)

def bad (N : ℕ) : Set ℝ := {α | (5901 / 10000 : ℝ) < ‖z N α‖}

def major (N : ℕ) : Set ℝ :=
  {α | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ R₁ N ∧ a ≤ q ∧ Nat.Coprime a q ∧
    |α - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * (Q N : ℝ))}

noncomputable def mass (A : Set ℝ) : ℝ :=
  ∫ α in (0 : ℝ)..1, A.indicator (fun _ => (1 : ℝ)) α

noncomputable def energy (A : Set ℝ) (f : ℝ → ℂ) : ℝ :=
  ∫ α in (0 : ℝ)..1, A.indicator (fun α => ‖f α‖ ^ 2) α

def Small (u : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → u N ≤ ε * (N : ℝ)

def MajorBudget : Prop :=
  GRH → Small (fun N => energy (bad N ∩ major N) (F N (R₁ N)))

def MinorBudget : Prop :=
  Small (fun N => energy (bad N \ major N) (F N (R₁ N)))

theorem continuous_e : Continuous e := by
  unfold e
  fun_prop

theorem continuous_S (N : ℕ) (f : ℕ → ℝ) : Continuous (S N f) := by
  unfold S
  exact continuous_finsetSum _ fun _ _ =>
    continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))

theorem continuous_F (N R : ℕ) : Continuous (F N R) :=
  continuous_S _ _

theorem continuous_z (N : ℕ) : Continuous (z N) := by
  unfold z
  exact continuous_const.mul (continuous_finsetSum _ fun _ _ =>
    continuous_e.comp (continuous_const.mul continuous_id))

theorem measurableSet_bad (N : ℕ) : MeasurableSet (bad N) := by
  exact isOpen_lt continuous_const (continuous_z N).norm |>.measurableSet

theorem measurableSet_major (N : ℕ) : MeasurableSet (major N) := by
  simp only [major, Set.ofPred_exists]
  refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a => ?_
  by_cases h : 1 ≤ q ∧ q ≤ R₁ N ∧ a ≤ q ∧ Nat.Coprime a q
  · have hs : {x : ℝ | 1 ≤ q ∧ q ≤ R₁ N ∧ a ≤ q ∧ Nat.Coprime a q ∧
          |x - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * (Q N : ℝ))} =
        {x : ℝ | |x - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * (Q N : ℝ))} := by
      ext x
      constructor
      · exact fun hx => hx.2.2.2.2
      · exact fun hx => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, hx⟩
    rw [hs]
    exact (isClosed_le ((continuous_id.sub continuous_const).abs) continuous_const).measurableSet
  · have hs : {x : ℝ | 1 ≤ q ∧ q ≤ R₁ N ∧ a ≤ q ∧ Nat.Coprime a q ∧
          |x - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * (Q N : ℝ))} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact h ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1⟩
    rw [hs]
    exact MeasurableSet.empty

theorem F_sub (N R T : ℕ) (α : ℝ) :
    F N R α - F N T α = S N (fun n => g T n - g R n) α := by
  simp only [F, S, ← Finset.sum_sub_distrib, ← sub_mul, Complex.ofReal_sub]
  apply Finset.sum_congr rfl
  intro n _
  ring

theorem intervalIntegrable_indicator {A : Set ℝ} (hA : MeasurableSet A)
    {f : ℝ → ℝ} (hf : Continuous f) :
    IntervalIntegrable (A.indicator f) volume (0 : ℝ) 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp
    (hf.intervalIntegrable (μ := volume) 0 1)).indicator hA

theorem energy_split {B U : Set ℝ} (hB : MeasurableSet B) (hU : MeasurableSet U)
    {f : ℝ → ℂ} (hf : Continuous f) :
    energy B f = energy (B ∩ U) f + energy (B \ U) f := by
  unfold energy
  rw [← intervalIntegral.integral_add
    (intervalIntegrable_indicator (hB.inter hU) (f := fun x => ‖f x‖ ^ 2) (hf.norm.pow 2))
    (intervalIntegrable_indicator (hB.diff hU) (f := fun x => ‖f x‖ ^ 2) (hf.norm.pow 2))]
  apply intervalIntegral.integral_congr
  intro x _
  by_cases hxb : x ∈ B <;> by_cases hxu : x ∈ U <;> simp [Set.indicator, hxb, hxu]

theorem small_add {u v : ℕ → ℝ} (hu : Small u) (hv : Small v) :
    Small (fun N => u N + v N) := by
  intro ε hε
  obtain ⟨N₁, h₁⟩ := hu (ε / 2) (by positivity)
  obtain ⟨N₂, h₂⟩ := hv (ε / 2) (by positivity)
  refine ⟨max N₁ N₂, fun N hN hEven => ?_⟩
  have ha := h₁ N ((le_max_left _ _).trans hN) hEven
  have hb := h₂ N ((le_max_right _ _).trans hN) hEven
  linarith

theorem small_of_eventually_le {u v : ℕ → ℝ} (h : ∀ᶠ N in atTop, u N ≤ v N)
    (hv : Small v) : Small u := by
  intro ε hε
  obtain ⟨N₁, h₁⟩ := eventually_atTop.mp h
  obtain ⟨N₂, h₂⟩ := hv ε hε
  exact ⟨max N₁ N₂, fun N hN hEven =>
    (h₁ N ((le_max_left _ _).trans hN)).trans (h₂ N ((le_max_right _ _).trans hN) hEven)⟩

theorem small_const_mul {u : ℕ → ℝ} (hu : Small u) {C : ℝ} (hC : 0 < C) :
    Small (fun N => C * u N) := by
  intro ε hε
  obtain ⟨N₀, h⟩ := hu (ε / C) (by positivity)
  refine ⟨N₀, fun N hN hEven => ?_⟩
  calc
    _ ≤ C * (ε / C * N) := mul_le_mul_of_nonneg_left (h N hN hEven) hC.le
    _ = ε * N := by field_simp

end LinnikK3Outside
