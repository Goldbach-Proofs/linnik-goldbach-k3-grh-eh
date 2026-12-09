import Conjectures.Goldbach.LinnikK3ThreePowersGrhEh.CutoffTransfer
import Conjectures.Goldbach.LinnikK3ThreePowersGrhEh.DoubleParseval
import Conjectures.Goldbach.LinnikK3ThreePowersGrhEh.RamanujanCenters
import Conjectures.Goldbach.LinnikK3ThreePowersGrhEh.TwistedPrefix


namespace Conjectures.Goldbach.LinnikK3ThreePowersGrhEh.BundledOutside

open Finset Filter MeasureTheory
open scoped Interval

namespace LinnikK3Outside

theorem e_lipschitz_step (t β : ℝ) : ‖e (t + β) - e t‖ ≤ 2 * Real.pi * |β| := by
  rw [e_add, ← mul_sub_one, norm_mul, norm_e, one_mul]
  have he : e β = Complex.exp (Complex.I * (2 * Real.pi * β : ℝ)) := by
    rw [e, mul_comm]
  rw [he, Complex.norm_exp_I_mul_ofReal_sub_one]
  have harg : 2 * Real.pi * β / 2 = Real.pi * β := by ring
  rw [harg, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ ≤ 2 * |Real.pi * β| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num)
    _ = _ := by rw [abs_mul, abs_of_pos Real.pi_pos, ← mul_assoc]

theorem abel_phase_bound {N : ℕ} {B : ℝ} (hB : 0 ≤ B) (c : ℕ → ℂ) (β : ℝ)
    (h : ∀ X ≤ N, ‖∑ n ∈ Icc 1 X, c n‖ ≤ B) :
    ‖∑ n ∈ Icc 1 N, c n * e ((n : ℝ) * β)‖ ≤ B * (1 + 2 * Real.pi * (N : ℝ) * |β|) := by
  let a := fun i : ℕ => c (1 + i)
  let w := fun i : ℕ => e (((1 + i : ℕ) : ℝ) * β)
  have hsum {X : ℕ} (f : ℕ → ℂ) :
      (∑ n ∈ Icc 1 X, f n) = ∑ i ∈ range X, f (1 + i) := by
    rw [show Icc 1 X = Ico 1 (X + 1) by
      ext n
      simp only [mem_Icc, mem_Ico]
      omega, sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel]
  rw [hsum]
  change ‖∑ i ∈ range N, a i * w i‖ ≤ _
  have hab := sum_range_by_parts' a w N
  simp only [smul_eq_mul] at hab
  rw [hab]
  have hp (i : ℕ) (hi : i ≤ N) : ‖∑ j ∈ range i, a j‖ ≤ B := by
    rw [← hsum c]
    exact h i hi
  have hstep (i : ℕ) : ‖w (i + 1) - w i‖ ≤ 2 * Real.pi * |β| := by
    dsimp [w]
    rw [show (((1 + (i + 1) : ℕ) : ℝ) * β) = ((1 + i : ℕ) : ℝ) * β + β by push_cast; ring]
    exact e_lipschitz_step _ _
  calc
    _ ≤ ‖(∑ j ∈ range N, a j) * w (N - 1)‖ +
          ‖∑ i ∈ range (N - 1), (∑ j ∈ range (i + 1), a j) * (w (i + 1) - w i)‖ :=
      norm_sub_le _ _
    _ ≤ B + ∑ i ∈ range (N - 1), B * (2 * Real.pi * |β|) := by
      apply add_le_add
      · rw [norm_mul, show ‖w (N - 1)‖ = 1 from norm_e _, mul_one]
        exact hp N le_rfl
      · refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
        rw [norm_mul]
        exact mul_le_mul (hp (i + 1) (by have := mem_range.mp hi; omega)) (hstep i) (norm_nonneg _) hB
    _ ≤ _ := by
      rw [sum_const, card_range, nsmul_eq_mul]
      have hN : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
      have hp := mul_le_mul_of_nonneg_right hN (show 0 ≤ B * (2 * Real.pi * |β|) by positivity)
      linarith only [show B + (N : ℝ) * (B * (2 * Real.pi * |β|)) =
        B * (1 + 2 * Real.pi * (N : ℝ) * |β|) by ring, hp]

theorem major_rate (k : ℕ) :
    Small (fun N => ((N : ℝ) ^ (19997 / 30000 : ℝ) + (N : ℝ) ^ (9997 / 10000 : ℝ)) *
      (Real.log (N : ℝ)) ^ k) := by
  simpa only [add_mul] using small_add
    (small_rpow_log (by norm_num : (19997 / 30000 : ℝ) < 1) k)
    (small_rpow_log (by norm_num : (9997 / 10000 : ℝ) < 1) k)


open scoped Classical in
noncomputable def characterError {q : ℕ} (χ : DirichletCharacter ℂ q) (N : ℕ) (β : ℝ) : ℂ :=
  (∑ n ∈ Icc 1 N, χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) * e ((n : ℝ) * β)) -
    if χ = 1 then D N β else 0

theorem sharp_character_estimate (hGRH : GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (N : ℕ), 2 ≤ N → ∀ β : ℝ,
      ‖characterError χ N β‖ ≤
        C * Real.sqrt (N : ℝ) * (Real.log (2 * (q : ℝ) * (N : ℝ))) ^ 2 *
          (1 + 2 * Real.pi * (N : ℝ) * |β|) := by
  classical
  obtain ⟨C, hC, hest⟩ := twistedPrefix hGRH
  refine ⟨C + 1, by linarith, ?_⟩
  intro q _ χ N hN β
  let c : ℕ → ℂ := fun n => χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) -
    if χ = 1 then 1 else 0
  let L := Real.log (2 * (q : ℝ) * (N : ℝ))
  let B := (C + 1) * Real.sqrt (N : ℝ) * L ^ 2
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hL : 1 ≤ L := by
    have hlog2 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at hlog2
    have hlog4 : 1 ≤ Real.log 4 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith
    exact hlog4.trans (Real.log_le_log (by norm_num) (by nlinarith))
  have hB : 1 ≤ B := by
    have hs : 1 ≤ Real.sqrt (N : ℝ) := by simpa using Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤ N)
    have hL2 : 1 ≤ L ^ 2 := by nlinarith
    unfold B
    calc
      (1 : ℝ) = 1 * 1 * 1 := by norm_num
      _ ≤ _ := by gcongr; linarith
  have hp (X : ℕ) (hXN : X ≤ N) : ‖∑ n ∈ Icc 1 X, c n‖ ≤ B := by
    by_cases hX : 2 ≤ X
    · have hi : insert 0 (Icc 1 X) = range (X + 1) := by
        ext n
        simp only [mem_insert, mem_Icc, mem_range]
        omega
      have hsum :
          (∑ n ∈ Icc 1 X, χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) =
            GoldbachProgression.twistedVonMangoldt χ X := by
        rw [GoldbachProgression.twistedVonMangoldt, ← hi, sum_insert (by simp)]
        simp
      have he : (∑ n ∈ Icc 1 X, c n) =
          GoldbachProgression.twistedVonMangoldt χ X - GoldbachProgression.principalMainTerm χ X := by
        dsimp only [c]
        rw [sum_sub_distrib, hsum]
        by_cases hχ : χ = 1 <;> simp [GoldbachProgression.principalMainTerm, hχ, Nat.card_Icc]
      rw [he]
      refine (hest q χ X hX).trans ?_
      have hXR : (2 : ℝ) ≤ X := by exact_mod_cast hX
      have hXNR : (X : ℝ) ≤ N := by exact_mod_cast hXN
      have hlognn : 0 ≤ Real.log (2 * (q : ℝ) * (X : ℝ)) :=
        Real.log_nonneg (by nlinarith)
      have hlog := Real.log_le_log (by positivity : 0 < 2 * (q : ℝ) * (X : ℝ))
        (mul_le_mul_of_nonneg_left hXNR (by positivity : 0 ≤ 2 * (q : ℝ)))
      unfold B L
      gcongr; linarith
    · have hcases : X = 0 ∨ X = 1 := by omega
      rcases hcases with rfl | rfl
      · simpa using hB.trans' (by norm_num : (0 : ℝ) ≤ 1)
      · have hsingleton : Icc 1 1 = {1} := by simp
        rw [hsingleton, sum_singleton]
        by_cases hχ : χ = 1
        · simpa [c, hχ] using hB
        · simpa [c, hχ] using hB.trans' (by norm_num : (0 : ℝ) ≤ 1)
  have hsum : (∑ n ∈ Icc 1 N, c n * e ((n : ℝ) * β)) = characterError χ N β := by
    simp only [c, sub_mul, sum_sub_distrib, characterError]
    by_cases hχ : χ = 1 <;> simp [hχ, D]
  rw [← hsum]
  exact abel_phase_bound (zero_le_one.trans hB) c β hp


noncomputable def coprimeSharpSum (q N : ℕ) (α : ℝ) : ℂ :=
  ∑ n ∈ (Icc 1 N).filter (fun n => n.Coprime q),
    (ArithmeticFunction.vonMangoldt n : ℂ) * e ((n : ℝ) * α)

theorem coprime_major_row (hGRH : GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (N : ℕ), 2 ≤ N → ∀ β : ℝ,
      (∑ a ∈ (Icc 1 q).filter (fun a => a.Coprime q),
        ‖coprimeSharpSum q N ((a : ℝ) / (q : ℝ) + β) - (coefficient q : ℂ) * D N β‖ ^ 2) ≤
      (q : ℝ) * (C * Real.sqrt (N : ℝ) * (Real.log (2 * (q : ℝ) * (N : ℝ))) ^ 2 *
        (1 + 2 * Real.pi * (N : ℝ) * |β|)) ^ 2 := by
  classical
  obtain ⟨C, hC, hest⟩ := sharp_character_estimate hGRH
  refine ⟨C, hC, ?_⟩
  intro q _ N hN β
  let c : ℕ → ℂ := fun n => if n.Coprime q then
    (ArithmeticFunction.vonMangoldt n : ℂ) * e ((n : ℝ) * β) else 0
  have hc : ∀ n ∈ Icc 1 N, c n ≠ 0 → n.Coprime q := by
    intro n _ hn
    by_contra h
    exact hn (by simp [c, h])
  have hL (a : ℕ) :
      (∑ n ∈ Icc 1 N, c n * e ((n : ℝ) * ((a : ℝ) / (q : ℝ)))) =
        coprimeSharpSum q N ((a : ℝ) / (q : ℝ) + β) := by
    unfold coprimeSharpSum
    rw [sum_filter]
    refine sum_congr rfl fun n _ => ?_
    by_cases h : n.Coprime q
    · have hcn : c n = (ArithmeticFunction.vonMangoldt n : ℂ) * e ((n : ℝ) * β) := by simp [c,h]
      rw [hcn, ite_eq_left h, mul_add, e_add]
      ring
    · simp [c, h]
  have hR (χ : DirichletCharacter ℂ q) :
      (∑ n ∈ Icc 1 N, χ (n : ZMod q) * c n) - (if χ.conductor = 1 then D N β else 0) =
        characterError χ N β := by
    unfold characterError
    have he : (∑ n ∈ Icc 1 N, χ (n : ZMod q) * c n) =
        ∑ n ∈ Icc 1 N, χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) * e ((n : ℝ) * β) := by
      refine sum_congr rfl fun n _ => ?_
      by_cases h : n.Coprime q
      · simp [c, h, mul_assoc]
      · have hz : χ (n : ZMod q) = 0 :=
          MulChar.map_nonunit χ (fun hu => h ((ZMod.isUnit_iff_coprime n q).mp hu))
        simp [hz]
    rw [he]
    by_cases hχ : χ = 1
    · have h1 := (DirichletCharacter.eq_one_iff_conductor_eq_one).mp hχ
      rw [ite_eq_left h1, ite_eq_left hχ]
    · have h' : χ.conductor ≠ 1 := fun h => hχ (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h)
      simp [hχ, h']
  have hparseval := coprime_residue_parseval q N c (D N β) hc
  simp only [hL, hR] at hparseval
  refine hparseval.trans ?_
  let E := C * Real.sqrt (N : ℝ) * (Real.log (2 * (q : ℝ) * (N : ℝ))) ^ 2 *
    (1 + 2 * Real.pi * (N : ℝ) * |β|)
  have hsum : (∑ χ : DirichletCharacter ℂ q, ‖characterError χ N β‖ ^ 2) ≤ (q.totient : ℝ) * E ^ 2 := by
    refine (sum_le_sum fun χ _ => pow_le_pow_left₀ (norm_nonneg _) (hest q χ N hN β) 2).trans_eq ?_
    change (∑ _χ : DirichletCharacter ℂ q, E ^ 2) = (q.totient : ℝ) * E ^ 2
    rw [sum_const, nsmul_eq_mul, card_univ, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q]
  apply (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq
  have hφ : (q.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  change (q : ℝ) / (q.totient : ℝ) * ((q.totient : ℝ) * E ^ 2) = (q : ℝ) * E ^ 2
  field_simp


theorem continuous_coprimeSharpSum (q N : ℕ) : Continuous (coprimeSharpSum q N) := by
  unfold coprimeSharpSum
  exact continuous_finsetSum _ fun _ _ =>
    continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))

theorem continuous_D (N : ℕ) : Continuous (D N) := by
  unfold D
  exact continuous_finsetSum _ fun _ _ => continuous_e.comp (continuous_const.mul continuous_id)

noncomputable def primeRow (q N : ℕ) (β : ℝ) : ℝ :=
  ∑ a ∈ (Icc 1 q).filter (fun a => a.Coprime q),
    ‖coprimeSharpSum q N ((a : ℝ) / (q : ℝ) + β) - (coefficient q : ℂ) * D N β‖ ^ 2

theorem continuous_primeRow (q N : ℕ) : Continuous (primeRow q N) := by
  unfold primeRow
  exact continuous_finsetSum _ fun _ _ =>
    (((continuous_coprimeSharpSum q N).comp (continuous_const.add continuous_id)).sub
      (continuous_const.mul (continuous_D N))).norm.pow 2

theorem integrated_prime_row (hGRH : GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (N : ℕ), 2 ≤ N → ∀ w : ℝ, 0 ≤ w →
      (∫ β in -w..w, primeRow q N β) ≤
        C * (q : ℝ) * (N : ℝ) * (Real.log (2 * (q : ℝ) * (N : ℝ))) ^ 4 *
          (w + (N : ℝ)^2 * w^3) := by
  obtain ⟨C, hC, hrow⟩ := coprime_major_row hGRH
  let K := 4 * C ^ 2 * (1 + (2 * Real.pi) ^ 2)
  refine ⟨K, by positivity, ?_⟩
  intro q _ N hN w hw
  let L := Real.log (2 * (q : ℝ) * (N : ℝ))
  let W := (q : ℝ) * (C * Real.sqrt (N : ℝ) * L ^ 2 * (1 + 2 * Real.pi * (N : ℝ) * w)) ^ 2
  have hww : -w ≤ w := by linarith
  have hwc : (∫ β in -w..w, primeRow q N β) ≤ ∫ _ in -w..w, W := by
    apply intervalIntegral.integral_mono_on hww
      ((continuous_primeRow q N).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
    intro β hβ
    have hβ' : |β| ≤ w := abs_le.mpr ⟨hβ.1,hβ.2⟩
    have h := hrow q N hN β
    have hx := mul_nonneg (by positivity : 0 ≤ 2 * Real.pi * (N : ℝ)) (abs_nonneg β)
    exact h.trans (by unfold W L; gcongr)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hwc
  refine hwc.trans ?_
  have hsq := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) N)
  have heq : (w - -w) * W =
      (2 * (q : ℝ) * C ^ 2 * (N : ℝ) * L ^ 4 * w) * (1 + 2 * Real.pi * (N : ℝ) * w)^2 := by
    unfold W
    rw [mul_pow, mul_pow, mul_pow, hsq]
    ring
  rw [heq]
  have hs : (1 + 2 * Real.pi * (N : ℝ) * w)^2 ≤ 2 * (1 + (2 * Real.pi * (N : ℝ) * w)^2) := by
    nlinarith only [sq_nonneg (1 - 2 * Real.pi * (N : ℝ) * w)]
  have hb : (1 + (2 * Real.pi * (N : ℝ) * w)^2) ≤
      (1 + (2 * Real.pi)^2) * (1 + ((N : ℝ) * w)^2) := by
    nlinarith only [sq_nonneg (2 * Real.pi), sq_nonneg ((N : ℝ) * w)]
  calc
    _ ≤ (2 * (q : ℝ) * C ^ 2 * (N : ℝ) * L ^ 4 * w) *
        (2 * ((1 + (2 * Real.pi)^2) * (1 + ((N : ℝ) * w)^2))) := by
      exact mul_le_mul_of_nonneg_left (hs.trans (mul_le_mul_of_nonneg_left hb (by norm_num))) (by positivity)
    _ = _ := by unfold K L; ring

end LinnikK3Outside
