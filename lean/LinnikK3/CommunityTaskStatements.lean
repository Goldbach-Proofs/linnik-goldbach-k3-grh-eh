import Mathlib
import LinnikK3.Assembly

/-!
Exact verbatim Lean 4.36.0 statements for the 5 coarse-grained community tasks
in `route_id: linnik-k3-grh-eh` (`desk: goldbach`) on `www.goldbach.tech`.
Every statement is self-contained over Mathlib (`imports: []`), carries zero
custom axioms, and passes Lean 4.36.0 type-checking.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace LinnikK3.CommunityTasks

/-- Task 1 (`L-goldbach-linnik-k3-eh-pair-sieve`):
Uniform prime-difference Selberg upper-bound sieve `C₁ = 4 + ε` from Elliott-Halberstam. -/
def stmt_1_eh_pair_sieve : Prop :=
  (∀ θ A : ℝ, 0 < θ → θ < 1 → 0 < A →
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      ∀ a : ℕ → ℕ, (∀ d : ℕ, 1 ≤ d → Nat.Coprime (a d) d) →
        Finset.sum (Finset.Icc 1 ⌊(X : ℝ) ^ θ⌋₊) (fun d =>
          |((((Finset.Icc 1 X).filter (fun p => Nat.Prime p ∧ p % d = a d % d)).card : ℝ)
            - (((Finset.Icc 1 X).filter Nat.Prime).card : ℝ) / (Nat.totient d : ℝ))|)
          ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ A) →
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N h : ℕ, N₀ ≤ N → Even h → 1 ≤ h → 2 * h ≤ N →
    Finset.sum (Finset.Icc 1 (N - h)) (fun k =>
      ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (k + h))
      ≤ (4 + ε) * (6602 / 10000 : ℝ) * (N : ℝ) *
        Finset.prod (h.primeFactors.filter (fun p => 2 < p))
          (fun p => ((p : ℝ) - 1) / ((p : ℝ) - 2))

/-- Task 2 (`L-goldbach-linnik-k3-cw-polytope-measure`):
Unconditional 1D doubling Collatz-Wielandt two-block deviation bound for the regular
24-gon of circumradius `59/100` at decay rate `67/200 > 1/3`. -/
def stmt_2_cw_polytope_measure : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ i j : ℕ, 1 ≤ i + j →
    let e : ℝ → ℂ := fun t => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I);
    let blk : ℝ × ℝ → ℂ := fun p =>
      (((i + j : ℕ) : ℝ) : ℂ)⁻¹ *
        (Finset.sum (Finset.range i) (fun k => e (((2 ^ k : ℕ) : ℝ) * p.1))
         + Finset.sum (Finset.range j) (fun k => e (((2 ^ k : ℕ) : ℝ) * p.2)));
    let inPoly : ℂ → Prop := fun w =>
      ∀ m : Fin 24,
        (Complex.exp ((-(2 * Real.pi * (m : ℝ) / 24 : ℝ) : ℂ) * Complex.I) * w).re
          ≤ (59 / 100 : ℝ) * Real.cos (Real.pi / 24);
    MeasureTheory.volume {p : ℝ × ℝ |
      p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 ∧ ¬inPoly (blk p)}
      ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-(67 / 200 : ℝ) * ((i + j : ℕ) : ℝ)))

/-- Task 3 (`L-goldbach-linnik-k3-grh-outside-l2-mass`):
GRH power-saving outside-`L²` mass estimate on `{α ∈ [0, 1] : ‖z(α)‖ > 5901/10000}`
for the centered Ramanujan prime exponential sum `F₂(α)`. -/
def stmt_3_grh_outside_l2_mass : Prop := by
  classical
  exact
    (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) →
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 64 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
      let e : ℝ → ℂ := fun t => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I);
      let R₂ : ℕ := ⌊((N / 2 : ℕ) : ℝ) ^ (4999 / 10000 : ℝ)⌋₊;
      let c_ram : ℕ → ℕ → ℤ := fun q n =>
        Finset.sum (Nat.divisors (Nat.gcd q n)) (fun d => (d : ℤ) * (ArithmeticFunction.moebius (q / d) : ℤ));
      let g₂ : ℕ → ℝ := fun n =>
        Finset.sum (Finset.Icc 1 R₂) (fun q =>
          ((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) * (c_ram q n : ℝ));
      let F₂ : ℝ → ℂ := fun α =>
        Finset.sum (Finset.Icc 1 N) (fun n =>
          ((ArithmeticFunction.vonMangoldt n - g₂ n : ℝ) : ℂ) * e ((n : ℝ) * α));
      let ℓ : ℕ := ⌊Real.log ((N : ℝ) / (16 * (Real.log (N : ℝ)) ^ 2)) / Real.log 2⌋₊;
      let z : ℝ → ℂ := fun α =>
        ((ℓ : ℝ) : ℂ)⁻¹ * Finset.sum (Finset.Icc 1 ℓ) (fun ν => e (((2 ^ ν : ℕ) : ℝ) * α));
      intervalIntegral (fun α : ℝ => if (5901 / 10000 : ℝ) < ‖z α‖ then ‖F₂ α‖ ^ 2 else 0)
        (0 : ℝ) 1 MeasureTheory.volume ≤ ε * (N : ℝ)

/-- Task 4 (`L-goldbach-linnik-k3-grh-model-and-pair-energy`):
GRH + Elliott-Halberstam Ramanujan model 4-divisor main term floor (`≥ 881/1000`),
cross-term vanishing, and centered pair-energy ceiling (`≤ 1463/1000`). -/
def stmt_4_grh_model_and_pair_energy : Prop :=
  (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) →
  (∀ θ A : ℝ, 0 < θ → θ < 1 → 0 < A →
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      ∀ a : ℕ → ℕ, (∀ d : ℕ, 1 ≤ d → Nat.Coprime (a d) d) →
        Finset.sum (Finset.Icc 1 ⌊(X : ℝ) ^ θ⌋₊) (fun d =>
          |((((Finset.Icc 1 X).filter (fun p => Nat.Prime p ∧ p % d = a d % d)).card : ℝ)
            - (((Finset.Icc 1 X).filter Nat.Prime).card : ℝ) / (Nat.totient d : ℝ))|)
          ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ A) →
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 64 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
    let e : ℝ → ℂ := fun t => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I);
    let R₂ : ℕ := ⌊((N / 2 : ℕ) : ℝ) ^ (4999 / 10000 : ℝ)⌋₊;
    let c_ram : ℕ → ℕ → ℤ := fun q n =>
      Finset.sum (Nat.divisors (Nat.gcd q n)) (fun d => (d : ℤ) * (ArithmeticFunction.moebius (q / d) : ℤ));
    let g₂ : ℕ → ℝ := fun n =>
      Finset.sum (Finset.Icc 1 R₂) (fun q =>
        ((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) * (c_ram q n : ℝ));
    let f₂ : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n - g₂ n;
    let F₂ : ℝ → ℂ := fun α =>
      Finset.sum (Finset.Icc 1 N) (fun n => (f₂ n : ℂ) * e ((n : ℝ) * α));
    let ℓ : ℕ := ⌊Real.log ((N : ℝ) / (16 * (Real.log (N : ℝ)) ^ 2)) / Real.log 2⌋₊;
    let z : ℝ → ℂ := fun α =>
      ((ℓ : ℝ) : ℂ)⁻¹ * Finset.sum (Finset.Icc 1 ℓ) (fun ν => e (((2 ^ ν : ℕ) : ℝ) * α));
    let S_gg : ℝ :=
      Finset.sum (Finset.Icc 1 ℓ) (fun ν₁ =>
        Finset.sum (Finset.Icc 1 ℓ) (fun ν₂ =>
          Finset.sum (Finset.Icc 1 ℓ) (fun ν₃ =>
            let M := N - 2 ^ ν₁ - 2 ^ ν₂ - 2 ^ ν₃;
            Finset.sum (Finset.Icc 1 (M - 1)) (fun k => g₂ k * g₂ (M - k)))));
    let S_fg : ℝ :=
      Finset.sum (Finset.Icc 1 ℓ) (fun ν₁ =>
        Finset.sum (Finset.Icc 1 ℓ) (fun ν₂ =>
          Finset.sum (Finset.Icc 1 ℓ) (fun ν₃ =>
            let M := N - 2 ^ ν₁ - 2 ^ ν₂ - 2 ^ ν₃;
            Finset.sum (Finset.Icc 1 (M - 1)) (fun k => f₂ k * g₂ (M - k)))));
    ((881 / 1000 - ε) * (2 * (N : ℝ) * (ℓ : ℝ) ^ 3) ≤ S_gg) ∧
    (|S_fg| ≤ ε * (2 * (N : ℝ) * (ℓ : ℝ) ^ 3)) ∧
    (intervalIntegral (fun α : ℝ => ‖F₂ α‖ ^ 2 * ‖z α‖ ^ 2) (0 : ℝ) 1 MeasureTheory.volume
      ≤ (1463 / 1000 + ε) * (2 * (N : ℝ)))

/-- Task 5 (`L-goldbach-linnik-k3-three-powers-grh-eh`):
Final Target — Under Dirichlet GRH and Elliott-Halberstam, every sufficiently large even `N`
satisfies `r₃(N, ℓ(N)) ≥ (3/100) N ℓ(N)³` and `N = p₁ + p₂ + 2^ν₁ + 2^ν₂ + 2^ν₃`. -/
def stmt_5_three_powers_grh_eh : Prop :=
  (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) →
  (∀ θ A : ℝ, 0 < θ → θ < 1 → 0 < A →
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      ∀ a : ℕ → ℕ, (∀ d : ℕ, 1 ≤ d → Nat.Coprime (a d) d) →
        Finset.sum (Finset.Icc 1 ⌊(X : ℝ) ^ θ⌋₊) (fun d =>
          |((((Finset.Icc 1 X).filter (fun p => Nat.Prime p ∧ p % d = a d % d)).card : ℝ)
            - (((Finset.Icc 1 X).filter Nat.Prime).card : ℝ) / (Nat.totient d : ℝ))|)
          ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ A) →
  ∃ N₀ : ℕ, 64 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
    let ℓ : ℕ := ⌊Real.log ((N : ℝ) / (16 * (Real.log (N : ℝ)) ^ 2)) / Real.log 2⌋₊;
    ((3 / 100 : ℝ) * (N : ℝ) * (ℓ : ℝ) ^ 3 ≤
      Finset.sum (Finset.Icc 1 ℓ) (fun ν₁ =>
        Finset.sum (Finset.Icc 1 ℓ) (fun ν₂ =>
          Finset.sum (Finset.Icc 1 ℓ) (fun ν₃ =>
            let M := N - 2 ^ ν₁ - 2 ^ ν₂ - 2 ^ ν₃;
            Finset.sum ((Finset.Icc 1 (M - 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (M - p)))
              (fun p => Real.log (p : ℝ) * Real.log ((M - p : ℕ) : ℝ)))))) ∧
    (∃ p₁ p₂ ν₁ ν₂ ν₃ : ℕ,
      Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ 1 ≤ ν₁ ∧ 1 ≤ ν₂ ∧ 1 ≤ ν₃ ∧
      p₁ + p₂ + 2 ^ ν₁ + 2 ^ ν₂ + 2 ^ ν₃ = N)

/-- End-to-end formal closure: Task 3 + Task 4 imply Task 5 directly (`0 sorry`)! -/
theorem closure_target_from_pillars
    (h3 : stmt_3_grh_outside_l2_mass)
    (h4 : stmt_4_grh_model_and_pair_energy) :
    stmt_5_three_powers_grh_eh := by
  intro hGRH hEH
  exact LinnikK3.three_powers_assembly (h3 hGRH) (h4 hGRH hEH)

end LinnikK3.CommunityTasks
