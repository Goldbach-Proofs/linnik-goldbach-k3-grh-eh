import Conjectures.Goldbach.LinnikK3ThreePowersGrhEh.MajorAssembly
import Conjectures.Goldbach.LinnikK3ThreePowersGrhEh.MinorAssembly


namespace Conjectures.Goldbach.LinnikK3ThreePowersGrhEh.BundledOutside

open LinnikK3Outside
open MeasureTheory

theorem LinnikK3Outside.frozen_of_minor
    (hMinor : GRH → MinorBudget) : (by
  classical
  exact (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 64 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N → let e : ℝ → ℂ := fun t => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I); let R₂ : ℕ := ⌊((N / 2 : ℕ) : ℝ) ^ (4999 / 10000 : ℝ)⌋₊; let c_ram : ℕ → ℕ → ℤ := fun q n => Finset.sum (Nat.divisors (Nat.gcd q n)) (fun d => (d : ℤ) * (ArithmeticFunction.moebius (q / d) : ℤ)); let g₂ : ℕ → ℝ := fun n => Finset.sum (Finset.Icc 1 R₂) (fun q => ((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) * (c_ram q n : ℝ)); let F₂ : ℝ → ℂ := fun α => Finset.sum (Finset.Icc 1 N) (fun n => ((ArithmeticFunction.vonMangoldt n - g₂ n : ℝ) : ℂ) * e ((n : ℝ) * α)); let ℓ : ℕ := ⌊Real.log ((N : ℝ) / (16 * (Real.log (N : ℝ)) ^ 2)) / Real.log 2⌋₊; let z : ℝ → ℂ := fun α => ((ℓ : ℝ) : ℂ)⁻¹ * Finset.sum (Finset.Icc 1 ℓ) (fun ν => e (((2 ^ ν : ℕ) : ℝ) * α)); intervalIntegral (fun α : ℝ => if (5901 / 10000 : ℝ) < ‖z α‖ then ‖F₂ α‖ ^ 2 else 0) (0 : ℝ) 1 MeasureTheory.volume ≤ ε * (N : ℝ)) := by
  intro hGRH ε hε
  have hOne : Small (fun N => energy (bad N) (F N (R₁ N))) := by
    have hs := small_add (major_budget hGRH) (hMinor hGRH)
    apply small_of_eventually_le (v := fun N =>
      energy (bad N ∩ major N) (F N (R₁ N)) + energy (bad N \ major N) (F N (R₁ N))) _ hs
    exact Filter.Eventually.of_forall fun N =>
      (energy_split (measurableSet_bad N) (measurableSet_major N) (continuous_F N (R₁ N))).le
  obtain ⟨n₀, h₀⟩ := cutoff_transfer mass_bound cutoff_bound hOne ε hε
  refine ⟨max 64 n₀, le_max_left _ _, ?_⟩
  intro N hN hEven
  have h := h₀ N ((le_max_right _ _).trans hN) hEven
  simpa only [energy, bad, Set.indicator, Set.mem_ofPred, z, ell, F, S, g, R₂, coefficient, cRam, e] using h

theorem main_outside_l2_mass : (by
  classical
  exact (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 64 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N → let e : ℝ → ℂ := fun t => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I); let R₂ : ℕ := ⌊((N / 2 : ℕ) : ℝ) ^ (4999 / 10000 : ℝ)⌋₊; let c_ram : ℕ → ℕ → ℤ := fun q n => Finset.sum (Nat.divisors (Nat.gcd q n)) (fun d => (d : ℤ) * (ArithmeticFunction.moebius (q / d) : ℤ)); let g₂ : ℕ → ℝ := fun n => Finset.sum (Finset.Icc 1 R₂) (fun q => ((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) * (c_ram q n : ℝ)); let F₂ : ℝ → ℂ := fun α => Finset.sum (Finset.Icc 1 N) (fun n => ((ArithmeticFunction.vonMangoldt n - g₂ n : ℝ) : ℂ) * e ((n : ℝ) * α)); let ℓ : ℕ := ⌊Real.log ((N : ℝ) / (16 * (Real.log (N : ℝ)) ^ 2)) / Real.log 2⌋₊; let z : ℝ → ℂ := fun α => ((ℓ : ℝ) : ℂ)⁻¹ * Finset.sum (Finset.Icc 1 ℓ) (fun ν => e (((2 ^ ν : ℕ) : ℝ) * α)); intervalIntegral (fun α : ℝ => if (5901 / 10000 : ℝ) < ‖z α‖ then ‖F₂ α‖ ^ 2 else 0) (0 : ℝ) 1 MeasureTheory.volume ≤ ε * (N : ℝ)) := by
  exact LinnikK3Outside.frozen_of_minor LinnikK3Outside.MinorAssembly.grh_minor_budget
