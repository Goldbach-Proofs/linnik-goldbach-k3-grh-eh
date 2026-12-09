import Conjectures.Goldbach.LinnikK3ThreePowersGrhEh.ModelBounds


namespace Conjectures.Goldbach.LinnikK3ThreePowersGrhEh.BundledOutside

open Finset

namespace LinnikK3Outside

theorem conj_e (t : ℝ) : (starRingEnd ℂ) (e t) = e (-t) := by
  unfold e
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_mul, Complex.ofReal_neg]
  ring

theorem D_conj (N : ℕ) (t : ℝ) :
    (starRingEnd ℂ) (D N t) = D N (-t) := by
  unfold D
  simp only [map_sum, conj_e, mul_neg]

theorem S_conj (N : ℕ) (w : ℕ → ℝ) (t : ℝ) :
    (starRingEnd ℂ) (S N w t) = S N w (-t) := by
  unfold S
  simp only [map_sum, map_mul, Complex.conj_ofReal, conj_e, mul_neg]

theorem model_eq_centers_sub (R N : ℕ) (α : ℝ) :
    S N (g R) α =
      ∑ p ∈ centers 0 R, (coefficient p.1 : ℂ) * D N (α - center p) := by
  have hg (n : ℕ) : g 0 n = 0 := by simp [g]
  have h := modelBand_eq_centers (Nat.zero_le R) N (-α)
  simp only [hg, sub_zero] at h
  have he := congrArg (starRingEnd ℂ) h
  simp only [S_conj, neg_neg, map_sum, map_mul, Complex.conj_ofReal, D_conj] at he
  rw [he, sum_centers]
  refine sum_congr rfl fun q _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  congr 2
  dsimp [center]
  ring

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem norm_circle_coe_le (t : ℝ) :
    ‖(t : AddCircle (1 : ℝ))‖ ≤ |t| := by
  rw [AddCircle.norm_eq, inv_one, one_mul, mul_one]
  simpa using round_le t (0 : ℤ)

set_option maxHeartbeats 600000 in
theorem model_major_off_center {R q a N : ℕ} (hq : 0 < q) (hqR : q ≤ R) (ha : a < q)
    (hcop : a.Coprime q) {β : ℝ} (hβ : |β| ≤ 1 / (2 * (R : ℝ) * (q : ℝ))) :
    ‖S N (g R) ((a : ℝ) / (q : ℝ) + β) - (coefficient q : ℂ) * D N β‖ ≤
      2 * (2 * (R : ℝ) ^ 2 + ((R ^ 2 + 1 : ℕ) : ℝ) * (1 + Real.log ((R ^ 2 + 1 : ℕ) : ℝ))) := by
  classical
  let α := (a : ℝ) / (q : ℝ) + β
  let p₀ : ℕ × ℕ := (q, a)
  let fs := fun p : ℕ × ℕ => (coefficient p.1 : ℂ) * D N (α - center p)
  let s := (centers 0 R).erase p₀
  have hp₀ : p₀ ∈ centers 0 R := mem_centers.mpr ⟨hq,hqR,ha,hcop⟩
  have hR : 0 < R := hq.trans_le hqR
  have hsplit : (∑ p ∈ centers 0 R, fs p) =
      (∑ p ∈ s, fs p) + (coefficient q : ℂ) * D N β := by
    calc
      _ = (∑ p ∈ s, fs p) + fs p₀ := (sum_erase_add _ fs hp₀).symm
      _ = _ := by
        have he : α - center p₀ = β := by dsimp [α,center,p₀]; ring
        simp only [fs, he, p₀]
  rw [model_eq_centers_sub R N α]
  change ‖(∑ p ∈ centers 0 R, fs p) - _‖ ≤ _
  rw [hsplit, add_sub_cancel_right]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun p => ‖D N (α - center p)‖) fun p hp => ?_).trans ?_)
  · obtain ⟨hp1, _, _, _⟩ := mem_centers.mp (mem_of_mem_erase hp)
    have hμ : ((|ArithmeticFunction.moebius p.1| : ℤ) : ℝ) ≤ 1 := by
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := p.1))
    have hφ : (1 : ℝ) ≤ p.1.totient := by exact_mod_cast Nat.totient_pos.mpr hp1
    have hc : ‖(coefficient p.1 : ℂ)‖ ≤ 1 := by
      unfold coefficient
      rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (by linarith : (0 : ℝ) < p.1.totient),
        ← Int.cast_abs]
      exact div_le_one (by linarith) |>.mpr (hμ.trans hφ)
    simp only [fs, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hc
  · apply sum_D_of_separated s N (R ^ 2) (by positivity) (fun p => α - center p) (by positivity)
    · intro p hp p' hp' hn
      have hcircle : 1 / ((R ^ 2 : ℕ) : ℝ) ≤ ‖((center p' - center p : ℝ) : AddCircle (1 : ℝ))‖ := by
        obtain ⟨hp1, hpR, hp2, hpc⟩ := mem_centers.mp (mem_of_mem_erase hp)
        obtain ⟨hp1', hpR', hp2', hpc'⟩ := mem_centers.mp (mem_of_mem_erase hp')
        have he := reduced_fraction_separation hp1 hp2 hpc hp1' hp2' hpc' hn
        refine (one_div_le_one_div_of_le (by positivity) ?_).trans he
        push_cast
        rw [pow_two]
        gcongr
      have hc :
          ((Int.fract (α - center p) - Int.fract (α - center p') : ℝ) : AddCircle (1 : ℝ)) =
            ((center p' - center p : ℝ) : AddCircle (1 : ℝ)) := by
        rw [AddCircle.coe_sub, AddCircle.coe_fract, AddCircle.coe_fract, ← AddCircle.coe_sub]
        congr 1
        ring
      rw [← hc] at hcircle
      exact hcircle.trans (norm_circle_coe_le _)
    · intro p hp
      obtain ⟨hp1, hpR, hp2, hpc⟩ := mem_centers.mp (mem_of_mem_erase hp)
      have hpair : p ≠ p₀ := ne_of_mem_erase hp
      have hd := reduced_fraction_separation hp1 hp2 hpc hq ha hcop hpair
      have hc : ((α - center p : ℝ) : AddCircle (1 : ℝ)) - (β : AddCircle (1 : ℝ)) =
          (((a : ℝ) / (q : ℝ) - center p : ℝ) : AddCircle (1 : ℝ)) := by
        rw [← AddCircle.coe_sub]
        congr 1
        dsimp [α]
        ring
      change 1 / ((p.1 : ℝ) * (q : ℝ)) ≤ ‖(((a : ℝ) / (q : ℝ) - center p : ℝ) : AddCircle (1 : ℝ))‖ at hd
      rw [← hc] at hd
      have ht := hd.trans (norm_sub_le _ _)
      have hβ' : |β| ≤ 1 / (2 * (p.1 : ℝ) * (q : ℝ)) := hβ.trans
        (one_div_le_one_div_of_le (by positivity) (by gcongr))
      have hfar : 1 / (2 * (p.1 : ℝ) * (q : ℝ)) ≤ ‖((α - center p : ℝ) : AddCircle (1 : ℝ))‖ := by
        have he : 1 / ((p.1 : ℝ) * q) = 2 * (1 / (2 * (p.1 : ℝ) * (q : ℝ))) := by
          field_simp
        rw [he] at ht
        linarith [norm_circle_coe_le β]
      have hdist : 1 / (2 * (R : ℝ) ^ 2) ≤ min (Int.fract (α - center p)) (1 - Int.fract (α - center p)) := by
        rw [← circle_norm_fract]
        refine (one_div_le_one_div_of_le (by positivity) ?_).trans hfar
        calc
          _ = 2 * ((p.1 : ℝ) * (q : ℝ)) := by ring
          _ ≤ 2 * (R : ℝ) ^ 2 := by
            rw [pow_two]
            gcongr
      have hdistpos := lt_of_lt_of_le (by positivity : 0 < 1 / (2 * (R : ℝ) ^ 2)) hdist
      refine (D_le_inv_fract N (α - center p) hdistpos).trans ?_
      exact (one_div_le_one_div_of_le (by positivity) hdist).trans_eq (by field_simp)

end LinnikK3Outside
