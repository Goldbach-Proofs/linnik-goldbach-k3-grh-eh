import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Arg
import Mathlib.Tactic

/-!
Exact rational constants and arithmetic margin inequalities for:
  Linnik-Goldbach K = 3 under Dirichlet GRH and Elliott-Halberstam.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace LinnikK3.Constants

/-- Four-divisor positive singular-series coefficient:
    `1 + g(3)*(1/4) + g(5)*(3/16) + g(7)*(1/9) = 961/720`. -/
theorem four_divisor_sum_eq :
    (1 : ℚ) + 1 * (1 / 4) + (1 / 3) * (3 / 16) + (1 / 5) * (1 / 9) = 961 / 720 := by
  norm_num

/-- Certified main-term floor from `d ∈ {1, 3, 5, 7}` and `C_0 > 6601/10000`. -/
theorem main_floor_gt :
    (881 / 1000 : ℝ) < (961 / 720 : ℝ) * (6601 / 10000) := by
  norm_num

/-- Certified centered pair-energy ceiling under Elliott-Halberstam (`C_1 = 4`),
    `C_0 < 6602/10000`, `R_0 < 1952/1000`, `β_4 = 4999/10000`, and `log 2 < 694/1000`. -/
theorem pair_energy_ceil_gt :
    (6602 / 10000 : ℝ) * (1952 / 1000)
      + ((1 - (4999 / 10000 : ℝ)) / 2) * (694 / 1000)
      < (1463 / 1000 : ℝ) := by
  norm_num

/-- Dilated 24-gon circumradius `(1 + 10^{-4}) * (59/100)` lies strictly below `5901/10000`. -/
theorem dilated_radius_lt :
    (1 + 1 / 10000 : ℝ) * (59 / 100) < (5901 / 10000 : ℝ) := by
  norm_num

/-- Strictly positive normalized margin `881/1000 - (5901/10000) * (1463/1000) > 15/1000`. -/
theorem net_margin_gt :
    (15 / 1000 : ℝ) < (881 / 1000 : ℝ) - (5901 / 10000 : ℝ) * (1463 / 1000 : ℝ) := by
  norm_num

/-- Quantitative lower-bound constant `3/100` on `r_3(N) / (N * ℓ(N)^3)`. -/
theorem weighted_count_margin :
    (3 / 100 : ℝ) < 2 * ((881 / 1000 : ℝ) - (5901 / 10000 : ℝ) * (1463 / 1000 : ℝ)) := by
  norm_num

/-- Exact slack budget `ε = 1/5000` for assembly closure. -/
theorem assembly_eps_slack :
    (3 / 100 : ℝ) + (1 / 1000 : ℝ)
      < 2 * ((881 / 1000 - 1 / 5000 : ℝ) - 2 * (1 / 5000)
          - (5901 / 10000 : ℝ) * (1463 / 1000 + 1 / 5000)) - 1 / 5000 := by
  norm_num

/-- Geometry of the regular `M`-gon (`M ≥ 3`): if every rotated real projection
    `Re(e^{-2πi j / M} w) ≤ r * cos(π / M)`, then `‖w‖ ≤ r`. -/
theorem regular_polygon_subset_disk {M : ℕ} (hM : 3 ≤ M) {r : ℝ} (hr : 0 ≤ r) (w : ℂ)
    (hpoly : ∀ j : Fin M,
      (Complex.exp ((-(2 * Real.pi * (j : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I) * w).re
        ≤ r * Real.cos (Real.pi / (M : ℝ))) :
    ‖w‖ ≤ r := by
  by_cases hw : w = 0
  · simpa [hw] using hr
  · have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
    have hM3 : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    -- Let θ = Complex.arg w ∈ (-π, π]. Pick opaque nearest integer k to M * θ / (2π).
    obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, w = (‖w‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) :=
      ⟨Complex.arg w, (Complex.norm_mul_exp_arg_mul_I w).symm⟩
    obtain ⟨k, hdiff⟩ : ∃ k : ℤ, |(M : ℝ) * θ / (2 * Real.pi) - (k : ℝ)| ≤ (1 : ℝ) / 2 :=
      ⟨round ((M : ℝ) * θ / (2 * Real.pi)), abs_sub_round _⟩
    have hMint : (0 : ℤ) < (M : ℤ) := by omega
    obtain ⟨q, jNat, hjlt, hkZ⟩ : ∃ (q : ℤ) (jNat : ℕ), jNat < M ∧ k = q * (M : ℤ) + (jNat : ℤ) := by
      refine ⟨k / (M : ℤ), (k % (M : ℤ)).toNat, ?_, ?_⟩
      · have h1 : 0 ≤ k % (M : ℤ) := Int.emod_nonneg k (ne_of_gt hMint)
        have h2 : k % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos k hMint
        omega
      · have hmod : (M : ℤ) * (k / (M : ℤ)) + k % (M : ℤ) = k := Int.mul_ediv_add_emod k (M : ℤ)
        have hjcoe : (((k % (M : ℤ)).toNat : ℕ) : ℤ) = k % (M : ℤ) :=
          Int.toNat_of_nonneg (Int.emod_nonneg k (ne_of_gt hMint))
        linarith
    let j : Fin M := ⟨jNat, hjlt⟩
    have hk_eq : (k : ℝ) = (q : ℝ) * (M : ℝ) + (jNat : ℝ) := by exact_mod_cast hkZ
    -- Compute angle difference δ = θ - 2π k / M with |δ| ≤ π / M
    obtain ⟨δ, hδ_def⟩ : ∃ δ : ℝ, δ = θ - 2 * Real.pi * (k : ℝ) / (M : ℝ) := ⟨_, rfl⟩
    have hδ_le : |δ| ≤ Real.pi / (M : ℝ) := by
      have hMnz : (M : ℝ) ≠ 0 := hMpos.ne'
      have hpinz : Real.pi ≠ 0 := Real.pi_ne_zero
      have hδ_eq : δ = (2 * Real.pi / (M : ℝ)) * ((M : ℝ) * θ / (2 * Real.pi) - (k : ℝ)) := by
        rw [hδ_def]
        field_simp [hMnz, hpinz]
      rw [hδ_eq, abs_mul, abs_of_pos (by positivity)]
      calc
        2 * Real.pi / (M : ℝ) * |(M : ℝ) * θ / (2 * Real.pi) - (k : ℝ)|
            ≤ 2 * Real.pi / (M : ℝ) * (1 / 2) := by gcongr
        _ = Real.pi / (M : ℝ) := by ring
    -- Show Re(e^{-2πi j/M} w) = ‖w‖ * cos δ
    have hre_eq :
        (Complex.exp ((-(2 * Real.pi * (j : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I) * w).re
          = ‖w‖ * Real.cos δ := by
      change (Complex.exp ((-(2 * Real.pi * (jNat : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I) * w).re
          = ‖w‖ * Real.cos δ
      conv_lhs => rw [hθ]
      have hmul :
          Complex.exp ((-(2 * Real.pi * (jNat : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I)
            * ((‖w‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
          = (‖w‖ : ℂ) * Complex.exp (((θ - 2 * Real.pi * (jNat : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I) := by
        rw [mul_left_comm, ← Complex.exp_add]
        congr 2
        push_cast
        ring
      rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.exp_ofReal_mul_I_re]
      have hper : θ - 2 * Real.pi * (jNat : ℝ) / (M : ℝ) = δ + (q : ℝ) * (2 * Real.pi) := by
        have hMnz : (M : ℝ) ≠ 0 := hMpos.ne'
        have hdiv : 2 * Real.pi * (k : ℝ) / (M : ℝ)
            = (q : ℝ) * (2 * Real.pi) + 2 * Real.pi * (jNat : ℝ) / (M : ℝ) := by
          rw [hk_eq, mul_add, add_div]
          congr 1
          field_simp [hMnz]
        linarith only [hδ_def, hdiv]
      rw [hper, Real.cos_add_int_mul_two_pi]
    -- Since |δ| ≤ π / M ≤ π / 3 < π / 2, cos(π / M) ≤ cos δ and 0 < cos(π / M)
    have hpiM_le : Real.pi / (M : ℝ) ≤ Real.pi / 3 :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hM3
    have hpiM_lt_half : Real.pi / (M : ℝ) < Real.pi / 2 := by linarith only [hpiM_le, Real.pi_pos]
    have hpiM_nn : 0 ≤ Real.pi / (M : ℝ) := by positivity
    have hcos_pos : 0 < Real.cos (Real.pi / (M : ℝ)) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith only [hpiM_nn, Real.pi_pos], hpiM_lt_half⟩
    have hcos_le : Real.cos (Real.pi / (M : ℝ)) ≤ Real.cos δ := by
      rw [← Real.cos_abs δ]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨abs_nonneg δ, by linarith only [hδ_le, hpiM_le, Real.pi_pos]⟩
        ⟨hpiM_nn, by linarith only [hpiM_le, Real.pi_pos]⟩
        hδ_le
    have hproj := hpoly j
    rw [hre_eq] at hproj
    have hstep : ‖w‖ * Real.cos (Real.pi / (M : ℝ)) ≤ r * Real.cos (Real.pi / (M : ℝ)) :=
      le_trans (mul_le_mul_of_nonneg_left hcos_le (norm_nonneg w)) hproj
    exact le_of_mul_le_mul_right hstep hcos_pos

end LinnikK3.Constants
