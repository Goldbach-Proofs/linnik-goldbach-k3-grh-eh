import Conjectures.Goldbach.LinnikK3ThreePowersGrhEh.SharpMajorArc
import Conjectures.Goldbach.LinnikK3ThreePowersGrhEh.MajorModel
import Conjectures.Goldbach.LinnikK3ThreePowersGrhEh.BadMass


namespace Conjectures.Goldbach.LinnikK3ThreePowersGrhEh.BundledOutside

open Finset Filter MeasureTheory
open scoped Interval

namespace LinnikK3Outside

theorem masked_cover_le {ι : Type*} (s : Finset ι) {B A : Set ℝ}
    (hB : MeasurableSet B) (hA : MeasurableSet A) (hBA : B ⊆ A)
    (U : ι → Set ℝ) (hU : ∀ i ∈ s, MeasurableSet (U i))
    (f : ℝ → ℂ) (hf : Continuous f) (v : ι → ℝ → ℂ) (hv : ∀ i ∈ s, Continuous (v i)) (K : ℝ)
    (h : ∀ t ∈ B, ∃ i ∈ s, t ∈ U i ∧ ‖f t‖^2 ≤ 2 * ‖v i t‖^2 + 2 * K^2) :
    energy B f ≤ 2 * (∑ i ∈ s, energy (U i) (v i)) + 2 * K^2 * mass A := by
  classical
  let u : ι → ℝ → ℝ := fun i => (U i).indicator (fun t => ‖v i t‖ ^ 2)
  let w : ℝ → ℝ := A.indicator fun _ => 1
  have hu : ∀ i ∈ s, IntervalIntegrable (u i) volume (0 : ℝ) 1 := by
    intro i hi
    exact intervalIntegrable_indicator (f := fun t => ‖v i t‖ ^ 2) (hU i hi) ((hv i hi).norm.pow 2)
  have hw : IntervalIntegrable w volume (0 : ℝ) 1 := intervalIntegrable_indicator hA continuous_const
  have hus : IntervalIntegrable (fun t => ∑ i ∈ s, u i t) volume (0 : ℝ) 1 := by
    have he : (∑ i ∈ s, u i) = fun t => ∑ i ∈ s, u i t := by
      funext t
      simp only [Finset.sum_apply]
    rw [← he]
    exact IntervalIntegrable.sum s hu
  have henergy : energy B f ≤ ∫ t in (0 : ℝ)..1, 2 * (∑ i ∈ s, u i t) + 2 * K^2 * w t := by
    unfold energy
    apply intervalIntegral.integral_mono_on (by norm_num)
      (intervalIntegrable_indicator (f := fun t => ‖f t‖ ^ 2) hB (hf.norm.pow 2))
      ((hus.const_mul 2).add (hw.const_mul (2 * K^2)))
    intro t _
    have hnn (i : ι) : 0 ≤ u i t := Set.indicator_nonneg (fun _ _ => sq_nonneg _) t
    by_cases ht : t ∈ B
    · obtain ⟨i, hi, htU, he⟩ := h t ht
      rw [Set.indicator_of_mem ht]
      have hl := single_le_sum (f := fun i => u i t) (fun i _ => hnn i) hi
      rw [show u i t = ‖v i t‖ ^ 2 from Set.indicator_of_mem htU _] at hl
      rw [show w t = 1 from Set.indicator_of_mem (hBA ht) _]
      linarith
    · rw [Set.indicator_of_notMem ht]
      have hw0 : 0 ≤ w t := Set.indicator_nonneg (fun _ _ => zero_le_one) t
      exact add_nonneg (mul_nonneg (by norm_num) (sum_nonneg fun i _ => hnn i))
        (mul_nonneg (by positivity) hw0)
  unfold energy mass at *
  refine henergy.trans_eq ?_
  rw [intervalIntegral.integral_add (hus.const_mul 2) (hw.const_mul (2 * K^2)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum hu]

theorem energy_interval_le {a b : ℝ} (hab : a ≤ b) {v : ℝ → ℂ} (hv : Continuous v) :
    energy (Set.Icc a b) v ≤ ∫ t in a..b, ‖v t‖^2 := by
  unfold energy
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    setIntegral_indicator measurableSet_Icc, intervalIntegral.integral_of_le hab]
  rw [MeasureTheory.setIntegral_congr_set (Ioc_ae_eq_Icc (μ := volume) (a := a) (b := b))]
  have hi : IntegrableOn (fun t => ‖v t‖^2) (Set.Icc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp ((hv.norm.pow 2).intervalIntegrable a b)
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Icc a b)] (fun t => ‖v t‖^2) :=
    Eventually.of_forall fun t => sq_nonneg ‖v t‖
  have hsub : Set.Ioc (0 : ℝ) 1 ∩ Set.Icc a b ≤ᵐ[volume] Set.Icc a b :=
    Eventually.of_forall fun _ ht => ht.2
  exact setIntegral_mono_set hi hnn hsub

noncomputable def width (N q : ℕ) : ℝ := 1 / ((q : ℝ) * (Q N : ℝ))

noncomputable def arcError (N q a : ℕ) (α : ℝ) : ℂ :=
  coprimeSharpSum q N α - (coefficient q : ℂ) * D N (α - (a : ℝ) / (q : ℝ))

noncomputable def arc (N q a : ℕ) : Set ℝ :=
  Set.Icc ((a : ℝ) / (q : ℝ) - width N q) ((a : ℝ) / (q : ℝ) + width N q)

noncomputable def arcIndices (N : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 (R₁ N)).sigma fun q => (range (q + 1)).filter fun a => a.Coprime q).image fun p => (p.1,p.2)

theorem mem_arcIndices {N : ℕ} {p : ℕ × ℕ} :
    p ∈ arcIndices N ↔ 1 ≤ p.1 ∧ p.1 ≤ R₁ N ∧ p.2 ≤ p.1 ∧ p.2.Coprime p.1 := by
  constructor
  · intro h
    unfold arcIndices at h
    obtain ⟨⟨q,a⟩, hpair, rfl⟩ := mem_image.mp h
    obtain ⟨hq, ha⟩ := mem_sigma.mp hpair
    exact ⟨(mem_Icc.mp hq).1, (mem_Icc.mp hq).2,
      Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp ha).1), (mem_filter.mp ha).2⟩
  · rintro ⟨hq1,hqR,ha,hcop⟩
    exact mem_image.mpr ⟨⟨p.1,p.2⟩, mem_sigma.mpr ⟨mem_Icc.mpr ⟨hq1,hqR⟩,
      mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr ha), hcop⟩⟩, rfl⟩

theorem sum_arcIndices {A : Type*} [AddCommMonoid A] (N : ℕ) (f : ℕ × ℕ → A) :
    ∑ p ∈ arcIndices N, f p =
      ∑ q ∈ Icc 1 (R₁ N), ∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q), f (q,a) := by
  classical
  unfold arcIndices
  rw [sum_image]
  · exact (sum_sigma' (f := fun (q a : ℕ) => f (q, a)) ..).symm
  · intro a _ b _ h
    cases a
    cases b
    simpa using h

theorem continuous_arcError (N q a : ℕ) : Continuous (arcError N q a) :=
  (continuous_coprimeSharpSum q N).sub
    (continuous_const.mul ((continuous_D N).comp (continuous_id.sub continuous_const)))

theorem arcEnergy_le_local (N q a : ℕ) :
    energy (arc N q a) (arcError N q a) ≤
      ∫ β in -(width N q)..(width N q), ‖arcError N q a ((a : ℝ) / (q : ℝ) + β)‖ ^ 2 := by
  have hw : 0 ≤ width N q := by unfold width; positivity
  refine (energy_interval_le (by linarith) (continuous_arcError N q a)).trans_eq ?_
  simpa only [sub_eq_add_neg, add_comm] using
    (intervalIntegral.integral_comp_add_right (a := -width N q) (b := width N q)
      (fun x => ‖arcError N q a x‖ ^ 2) ((a : ℝ) / (q : ℝ))).symm


theorem R₁_cast_le (N : ℕ) : (R₁ N : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) :=
  Nat.floor_le (by positivity)

theorem Q_cast_lower (N : ℕ) : 4 * (N : ℝ) ^ (2 / 3 + 1 / 10000 : ℝ) ≤ (Q N : ℝ) :=
  Nat.le_ceil _

theorem Q_pos {N : ℕ} (hN : 0 < N) : 0 < (Q N : ℝ) :=
  (by positivity : 0 < 4 * (N : ℝ) ^ (2 / 3 + 1 / 10000 : ℝ)).trans_le (Q_cast_lower N)

theorem two_R₁_le_Q {N : ℕ} (hN : 1 ≤ N) : 2 * (R₁ N : ℝ) ≤ (Q N : ℝ) := by
  have h := (R₁_cast_le N).trans (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hN) (by norm_num : (1 / 3 : ℝ) ≤ 2 / 3 + 1 / 10000))
  linarith [Q_cast_lower N, show 0 ≤ (R₁ N : ℝ) by positivity]

theorem inverse_square_sum (R : ℕ) :
    (∑ q ∈ Icc 1 R, ((q : ℝ)^2)⁻¹) ≤ 2 := by
  have h := sum_Ioo_inv_sq_le (α := ℝ) 0 (R + 1)
  simpa only [← Icc_add_one_left_eq_Ioc, ← Ico_add_one_right_eq_Icc,
    show Ioo 0 (R+1) = Icc 1 R by ext n; simp only [mem_Ioo, mem_Icc]; omega, Nat.cast_zero,
    zero_add, div_one] using h

theorem per_arc_budget (N : ℕ) (hN : 2 ≤ N) :
    (∑ q ∈ Icc 1 (R₁ N), (q : ℝ) * (N : ℝ) * (Real.log (2 * (q : ℝ) * (N : ℝ)))^4 *
      (width N q + (N : ℝ)^2 * (width N q)^3)) ≤
      162 * (((N : ℝ) ^ (19997 / 30000 : ℝ) + (N : ℝ) ^ (9997 / 10000 : ℝ)) * (Real.log (N : ℝ)) ^ 4) := by
  let X : ℝ := N
  let L := Real.log X
  let H : ℝ := Q N
  let b : ℝ := 2 / 3 + 1 / 10000
  let R := R₁ N
  have hX2 : 2 ≤ X := by dsimp [X]; exact_mod_cast hN
  have hX : 0 < X := by linarith
  have hH : 0 < H := Q_pos (by omega)
  have hQ : X ^ b ≤ H := by
    have h := Q_cast_lower N
    dsimp only [H, X, b] at *
    linarith [Real.rpow_nonneg hX.le b]
  have hR : (R : ℝ) ≤ X ^ (1 / 3 : ℝ) := R₁_cast_le N
  have hRX : (R : ℝ) ≤ X := hR.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by linarith : 1 ≤ X) (by norm_num : (1 / 3 : ℝ) ≤ 1))
  have hL : 0 ≤ L := Real.log_nonneg (by linarith)
  let V : ℕ → ℝ := fun q => (q : ℝ) * X * (width N q + X^2 * (width N q)^3)
  have hlogs : ∀ q ∈ Icc 1 R, (Real.log (2 * (q : ℝ) * X)) ^ 4 ≤ 81 * L ^ 4 := by
    intro q hq
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (mem_Icc.mp hq).1
    have hqX : (q : ℝ) ≤ X := (by exact_mod_cast (mem_Icc.mp hq).2 : (q : ℝ) ≤ R).trans hRX
    have hq0 : (0 : ℝ) < q := by linarith
    have hqlog := Real.log_le_log hq0 hqX
    have h2log := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hX2
    have hlog : Real.log (2 * (q : ℝ) * X) ≤ 3 * L := by
      rw [Real.log_mul (by positivity) hX.ne', Real.log_mul (by norm_num) hq0.ne']
      linarith
    have hlog0 := Real.log_nonneg (show 1 ≤ 2 * (q : ℝ) * X by nlinarith)
    exact (pow_le_pow_left₀ hlog0 hlog 4).trans_eq (by ring)
  have hv (q : ℕ) (hq : q ∈ Icc 1 R) :
      V q = X / H + (X^3 / H^3) * ((q : ℝ)^2)⁻¹ := by
    have hq0 : (0 : ℝ) < q := by exact_mod_cast (mem_Icc.mp hq).1
    unfold V width H
    dsimp only [H] at hH
    field_simp
  have hsum : (∑ q ∈ Icc 1 R, V q) ≤ X * (R : ℝ) / H + 2 * (X^3 / H^3) := by
    rw [sum_congr rfl hv, sum_add_distrib, sum_const, Nat.card_Icc, add_tsub_cancel_right,
      nsmul_eq_mul, ← mul_sum]
    have h := mul_le_mul_of_nonneg_left (inverse_square_sum R) (show 0 ≤ X^3 / H^3 by positivity)
    calc
      _ ≤ (R : ℝ) * (X / H) + (X^3 / H^3) * 2 := add_le_add_right h _
      _ = _ := by ring
  have hfirst : X * (R : ℝ) / H ≤ X ^ (19997 / 30000 : ℝ) := by
    calc
      _ ≤ (X * X ^ (1 / 3 : ℝ)) / (X ^ b) := by
        exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hQ).trans
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hR hX.le) (by positivity))
      _ = _ := by
        conv_lhs => enter [1,1]; rw [← Real.rpow_one X]
        rw [← Real.rpow_add hX, ← Real.rpow_sub hX]
        congr 1
        norm_num [b]
  have hsecond : X^3 / H^3 ≤ X ^ (9997 / 10000 : ℝ) := by
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by positivity) hQ 3)).trans_eq ?_
    rw [← Real.rpow_natCast X 3, ← Real.rpow_natCast (X ^ b) 3, ← Real.rpow_mul hX.le,
      ← Real.rpow_sub hX]
    congr 1
    norm_num [b]
  calc
    _ ≤ ∑ q ∈ Icc 1 R, (81 * L^4) * V q := by
      refine sum_le_sum fun q hq => ?_
      have hc := mul_le_mul_of_nonneg_left (hlogs q hq)
        (show 0 ≤ V q by unfold V width; positivity)
      unfold V at hc
      linarith only [hc, show (q : ℝ) * X * (Real.log (2 * (q : ℝ) * X))^4 *
          (width N q + X^2 * (width N q)^3) = (q : ℝ) * X *
            (width N q + X^2 * (width N q)^3) * (Real.log (2 * (q : ℝ) * X))^4 by ring]
    _ ≤ (81 * L^4) * (X * (R : ℝ) / H + 2 * (X^3 / H^3)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ (81 * L^4) * (2 * (X ^ (19997 / 30000 : ℝ) + X ^ (9997 / 10000 : ℝ))) := by
      exact mul_le_mul_of_nonneg_left (by
        linarith [show 0 ≤ X ^ (19997 / 30000 : ℝ) by positivity]) (by positivity)
    _ = _ := by ring


private theorem e_nat_periodic (n : ℕ) (t : ℝ) :
    e ((n : ℝ) * (t + 1)) = e ((n : ℝ) * t) := by
  rw [mul_add, mul_one, e_add, show (n : ℝ) = ((n : ℤ) : ℝ) by simp, e_int, mul_one]

theorem S_periodic (N : ℕ) (w : ℕ → ℝ) : Function.Periodic (S N w) 1 := by
  intro t
  unfold S
  exact sum_congr rfl fun n _ => by rw [e_nat_periodic]

theorem coprimeSharpSum_periodic (q N : ℕ) : Function.Periodic (coprimeSharpSum q N) 1 := by
  intro t
  unfold coprimeSharpSum
  exact sum_congr rfl fun n _ => by rw [e_nat_periodic]

theorem extended_prime_row_le (q N : ℕ) (β : ℝ) :
    (∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q),
      ‖arcError N q a ((a : ℝ) / (q : ℝ) + β)‖ ^ 2) ≤ 2 * primeRow q N β := by
  classical
  have he (a : ℕ) : arcError N q a ((a : ℝ) / (q : ℝ) + β) =
      coprimeSharpSum q N ((a : ℝ) / (q : ℝ) + β) - (coefficient q : ℂ) * D N β := by
    unfold arcError
    rw [add_sub_cancel_left]
  simp only [he]
  by_cases hq : q = 1
  · subst q
    have hs : (range (1 + 1)).filter (fun a => a.Coprime 1) = {0,1} := by decide
    rw [hs]
    have hper : coprimeSharpSum 1 N (1 + β) = coprimeSharpSum 1 N β := by
      rw [add_comm, coprimeSharpSum_periodic 1 N β]
    simp [primeRow, hper, two_mul]
  · have hs : (range (q + 1)).filter (fun a => a.Coprime q) =
        (Icc 1 q).filter (fun a => a.Coprime q) := by
      ext a
      simp only [mem_filter, mem_range, mem_Icc]
      constructor
      · rintro ⟨ha, hc⟩
        refine ⟨⟨?_, Nat.lt_succ_iff.mp ha⟩, hc⟩
        by_contra! hn
        obtain rfl : a = 0 := by omega
        exact hq (by simpa only [Nat.coprime_zero_left] using hc)
      · rintro ⟨ha, hc⟩
        exact ⟨Nat.lt_succ_iff.mpr ha.2, hc⟩
    rw [hs]
    change primeRow q N β ≤ _
    have hp : 0 ≤ primeRow q N β := sum_nonneg fun _ _ => sq_nonneg _
    linarith

theorem integrated_arc_cover (hGRH : GRH) :
    Small (fun N => ∑ p ∈ arcIndices N, energy (arc N p.1 p.2) (arcError N p.1 p.2)) := by
  obtain ⟨C, hC, hrow⟩ := integrated_prime_row hGRH
  have hk : 0 < 324 * C := by positivity
  apply small_of_eventually_le (v := fun N =>
    (324 * C) * (((N : ℝ) ^ (19997 / 30000 : ℝ) + (N : ℝ) ^ (9997 / 10000 : ℝ)) *
      (Real.log (N : ℝ)) ^ 4)) _ (small_const_mul (major_rate 4) hk)
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  rw [sum_arcIndices]
  have hqterm (q : ℕ) (hq : q ∈ Icc 1 (R₁ N)) :
      (∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q),
        energy (arc N q a) (arcError N q a)) ≤
        2 * (C * (q : ℝ) * (N : ℝ) * (Real.log (2 * (q : ℝ) * (N : ℝ))) ^ 4 *
          (width N q + (N : ℝ)^2 * (width N q)^3)) := by
    have hq0 : 0 < q := (mem_Icc.mp hq).1
    let : NeZero q := ⟨hq0.ne'⟩
    let w := width N q
    have hw : 0 ≤ w := by unfold w width; positivity
    have hww : -w ≤ w := by linarith
    have hcont (a : ℕ) : Continuous (fun β : ℝ => ‖arcError N q a ((a : ℝ) / (q : ℝ) + β)‖ ^ 2) :=
      ((continuous_arcError N q a).comp (continuous_const.add continuous_id)).norm.pow 2
    let s := (range (q + 1)).filter (fun a => a.Coprime q)
    calc
      _ ≤ ∑ a ∈ s, ∫ β in -w..w, ‖arcError N q a ((a : ℝ) / (q : ℝ) + β)‖ ^ 2 :=
        sum_le_sum fun a _ => arcEnergy_le_local N q a
      _ = ∫ β in -w..w, ∑ a ∈ s, ‖arcError N q a ((a : ℝ) / (q : ℝ) + β)‖ ^ 2 := by
        rw [intervalIntegral.integral_finsetSum (fun a _ => (hcont a).intervalIntegrable _ _)]
      _ ≤ ∫ β in -w..w, 2 * primeRow q N β := by
        apply intervalIntegral.integral_mono_on hww
          ((continuous_finsetSum s fun a _ => hcont a).intervalIntegrable _ _)
          ((continuous_const.mul (continuous_primeRow q N)).intervalIntegrable _ _)
        intro β _
        exact extended_prime_row_le q N β
      _ ≤ _ := by
        rw [intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hrow q N hN w hw) (by norm_num)
  refine (sum_le_sum hqterm).trans ?_
  have ht (q : ℕ) : 2 * (C * (q : ℝ) * (N : ℝ) * (Real.log (2 * (q : ℝ) * (N : ℝ))) ^ 4 *
          (width N q + (N : ℝ)^2 * (width N q)^3)) =
      (2 * C) * ((q : ℝ) * (N : ℝ) * (Real.log (2 * (q : ℝ) * (N : ℝ))) ^ 4 *
        (width N q + (N : ℝ)^2 * (width N q)^3)) := by ring
  simp only [ht, ← mul_sum]
  have hm := mul_le_mul_of_nonneg_left (per_arc_budget N hN) (by positivity : 0 ≤ 2 * C)
  exact hm.trans_eq (by ring)


theorem F_eq_sub (N R : ℕ) (α : ℝ) :
    F N R α = S N ArithmeticFunction.vonMangoldt α - S N (g R) α := by
  simp only [F, S, Complex.ofReal_sub, sub_mul, sum_sub_distrib]

theorem nonunit_sharp_bound {q N : ℕ} (hq : 0 < q) (hN : 0 < N) (α : ℝ) :
    ‖S N ArithmeticFunction.vonMangoldt α - coprimeSharpSum q N α‖ ≤
      (Real.log (q : ℝ) / Real.log 2) * Real.log (N : ℝ) := by
  classical
  let f : ℕ → ℂ := fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * e ((n : ℝ) * α)
  let t := (Icc 1 N).filter fun n => ¬ n.Coprime q
  have hf : S N ArithmeticFunction.vonMangoldt α - coprimeSharpSum q N α =
      ∑ n ∈ t, f n := by
    have h := sum_filter_add_sum_filter_not (Icc 1 N) (fun n => n.Coprime q) f
    dsimp only [S, coprimeSharpSum, t]
    linear_combination -h
  rw [hf]
  refine (norm_sum_le _ _).trans ?_
  have hn (n : ℕ) : ‖f n‖ = ArithmeticFunction.vonMangoldt n := by
    rw [show f n = (ArithmeticFunction.vonMangoldt n : ℂ) * e ((n : ℝ) * α) from rfl, norm_mul, norm_e,
      mul_one, Complex.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  simp only [hn]
  refine (sum_le_sum_of_subset_of_nonneg (t := (range (N + 1)).filter (fun n => ¬ n.Coprime q)) ?_
    (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)).trans
    (sum_vonMangoldt_not_coprime_le_logs q N hq hN)
  intro n hn
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp (mem_filter.mp hn).1).2),
    (mem_filter.mp hn).2⟩

theorem closed_arc_model_bound {N q a : ℕ} (hN : 1 ≤ N) (hq : 0 < q)
    (hqR : q ≤ R₁ N) (ha : a ≤ q) (hc : a.Coprime q) {β : ℝ} (hβ : |β| ≤ width N q) :
    ‖S N (g (R₁ N)) ((a : ℝ) / (q : ℝ) + β) - (coefficient q : ℂ) * D N β‖ ≤
      2 * (2 * (R₁ N : ℝ) ^ 2 + ((R₁ N ^ 2 + 1 : ℕ) : ℝ) *
        (1 + Real.log ((R₁ N ^ 2 + 1 : ℕ) : ℝ))) := by
  have hw : |β| ≤ 1 / (2 * (R₁ N : ℝ) * (q : ℝ)) := by
    have hp : (0 : ℝ) < (R₁ N : ℝ) := by exact_mod_cast hq.trans_le hqR
    refine hβ.trans (one_div_le_one_div_of_le (by positivity) ?_)
    rw [mul_comm (q : ℝ)]
    exact mul_le_mul_of_nonneg_right (two_R₁_le_Q hN) (by positivity)
  rcases eq_or_lt_of_le ha with he | ha'
  · subst a
    rw [Nat.coprime_self] at hc
    subst q
    have hm := model_major_off_center (N := N) (R := R₁ N) (q := 1) (a := 0)
      (by decide) hqR (by decide) (by decide) hw
    norm_num only [Nat.cast_zero, Nat.cast_one, zero_div, zero_add] at hm
    rw [Nat.cast_one, div_one, add_comm 1 β, S_periodic N (g (R₁ N)) β]
    exact hm
  · exact model_major_off_center hq hqR ha' hc hw

theorem arc_model_remainder (N : ℕ) (hN : 4 ≤ N) {p : ℕ × ℕ} (hp : p ∈ arcIndices N)
    {α : ℝ} (hα : α ∈ arc N p.1 p.2) :
    ‖F N (R₁ N) α - arcError N p.1 p.2 α‖ ≤
      20 * (N : ℝ) ^ (2 / 3 : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
  obtain ⟨hq, hqR, ha, hc⟩ := mem_arcIndices.mp hp
  let X : ℝ := N
  let L := Real.log X
  let P := X ^ (2 / 3 : ℝ)
  let R := R₁ N
  let β := α - (p.2 : ℝ) / (p.1 : ℝ)
  have hβ : |β| ≤ width N p.1 := by
    exact abs_le.mpr ⟨by linarith [hα.1], by linarith [hα.2]⟩
  have hX4 : 4 ≤ X := by dsimp [X]; exact_mod_cast hN
  have hX : 1 ≤ X := by linarith
  have hL : 1 ≤ L := by
    have hlog2 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at hlog2
    have hlog4 : 1 ≤ Real.log 4 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith
    exact hlog4.trans (Real.log_le_log (by norm_num) hX4)
  have hP : 1 ≤ P := Real.one_le_rpow hX (by norm_num)
  have hRP : (R : ℝ)^2 ≤ P := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg R) (R₁_cast_le N) 2
    change (R : ℝ)^2 ≤ (X ^ (1 / 3 : ℝ))^2 at h
    rw [← Real.rpow_natCast (X ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul (by positivity)] at h
    norm_num at h
    exact h
  have hRplus : ((R ^ 2 + 1 : ℕ) : ℝ) ≤ 2 * P := by push_cast; linarith
  have hlogR : Real.log ((R ^ 2 + 1 : ℕ) : ℝ) ≤ 2 * L := by
    have hl := Real.log_le_log (by positivity : 0 < ((R ^ 2 + 1 : ℕ) : ℝ)) hRplus
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity : P ≠ 0)] at hl
    dsimp only [P] at hl
    rw [Real.log_rpow (by positivity)] at hl
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hmodel := closed_arc_model_bound (by omega : 1 ≤ N) hq hqR ha hc hβ
  rw [show (p.2 : ℝ) / (p.1 : ℝ) + β = α by dsimp [β]; ring] at hmodel
  have hb0 :
      2 * (2 * (R : ℝ)^2 + ((R ^ 2 + 1 : ℕ) : ℝ) * (1 + Real.log ((R ^ 2 + 1 : ℕ) : ℝ))) ≤
        16 * P * L := by
    have hs : ((R ^ 2 + 1 : ℕ) : ℝ) * (1 + Real.log ((R ^ 2 + 1 : ℕ) : ℝ)) ≤
        (2 * P) * (1 + 2 * L) :=
      mul_le_mul hRplus (by linarith) (by positivity) (by positivity)
    have hp := mul_le_mul_of_nonneg_left hL (show 0 ≤ P by positivity)
    nlinarith only [hs, hp, hRP]
  have hb : ‖S N (g R) α - (coefficient p.1 : ℂ) * D N β‖ ≤ 16 * P * L :=
    hmodel.trans hb0
  have hqX : (p.1 : ℝ) ≤ X := (show (p.1 : ℝ) ≤ R by exact_mod_cast hqR).trans
    ((R₁_cast_le N).trans (by simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hX (by norm_num : (1 / 3 : ℝ) ≤ 1)))
  have hlogq : Real.log (p.1 : ℝ) ≤ L := Real.log_le_log (by positivity) hqX
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hn : ‖S N ArithmeticFunction.vonMangoldt α - coprimeSharpSum p.1 N α‖ ≤ 2 * L^2 := by
    refine (nonunit_sharp_bound hq (by omega) α).trans ?_
    have hh : Real.log (p.1 : ℝ) / Real.log 2 ≤ 2 * L :=
      (div_le_iff₀ (by positivity)).mpr (by
        nlinarith [mul_le_mul_of_nonneg_right hlog2 (show 0 ≤ 2 * L by positivity)])
    change Real.log (p.1 : ℝ) / Real.log 2 * L ≤ _
    exact (mul_le_mul_of_nonneg_right hh (by positivity)).trans_eq (by ring)
  rw [F_eq_sub, arcError]
  change ‖S N ArithmeticFunction.vonMangoldt α - S N (g R) α -
      (coprimeSharpSum p.1 N α - (coefficient p.1 : ℂ) * D N β)‖ ≤ _
  have he : S N ArithmeticFunction.vonMangoldt α - S N (g R) α -
      (coprimeSharpSum p.1 N α - (coefficient p.1 : ℂ) * D N β) =
      (S N ArithmeticFunction.vonMangoldt α - coprimeSharpSum p.1 N α) -
        (S N (g R) α - (coefficient p.1 : ℂ) * D N β) := by ring
  rw [he]
  have h := (norm_sub_le _ _).trans (add_le_add hn hb)
  change _ ≤ 20 * P * L^2
  refine h.trans ?_
  have hl : 1 ≤ L^2 := by nlinarith
  have hL' : L ≤ L^2 := by nlinarith
  nlinarith only [mul_le_mul_of_nonneg_right hP (sq_nonneg L),
    mul_le_mul_of_nonneg_left hL' (show 0 ≤ P by positivity),
    mul_nonneg (show 0 ≤ P by positivity) (sq_nonneg L)]


theorem major_budget : MajorBudget := by
  intro hGRH
  obtain ⟨C, hC, hm⟩ := mass_bound
  let v : ℕ → ℝ := fun N => ∑ p ∈ arcIndices N, energy (arc N p.1 p.2) (arcError N p.1 p.2)
  have hs : Small v := integrated_arc_cover hGRH
  let w : ℕ → ℝ := fun N =>
    (N : ℝ) ^ (599 / 600 : ℝ) * (Real.log (N : ℝ)) ^ 6
  have hw : Small w := small_rpow_log (by norm_num) 6
  apply small_of_eventually_le (v := fun N => 2 * v N + (800 * C) * w N) _
    (small_add (small_const_mul hs (by norm_num)) (small_const_mul hw (by positivity)))
  filter_upwards [hm, eventually_ge_atTop (4 : ℕ)] with N hmass hN
  let K := 20 * (N : ℝ) ^ (2 / 3 : ℝ) * (Real.log (N : ℝ)) ^ 2
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hineq : energy (bad N ∩ major N) (F N (R₁ N)) ≤
      2 * v N + 2 * K ^ 2 * mass (bad N) := by
    apply masked_cover_le (arcIndices N) ((measurableSet_bad N).inter (measurableSet_major N))
      (measurableSet_bad N) Set.inter_subset_left (fun p => arc N p.1 p.2)
      (fun _ _ => measurableSet_Icc) _ (continuous_F N (R₁ N))
      (fun p => arcError N p.1 p.2) (fun _ _ => continuous_arcError ..) K
    intro α hα
    obtain ⟨q,a,hq1,hqR,ha,hcop,hβ⟩ := hα.2
    have hp : (q,a) ∈ arcIndices N := mem_arcIndices.mpr ⟨hq1,hqR,ha,hcop⟩
    have hB : α ∈ arc N q a := by
      change |α - (a : ℝ) / (q : ℝ)| ≤ width N q at hβ
      obtain ⟨hl,hr⟩ := abs_le.mp hβ
      exact ⟨by linarith, by linarith⟩
    refine ⟨(q,a), hp, hB, ?_⟩
    have h := arc_model_remainder N hN hp hB
    have hnorm := normSquareTransfer (arcError N q a α) (arcError N q a α - F N (R₁ N) α)
    rw [sub_sub_cancel, norm_sub_rev (arcError N q a α)] at hnorm
    have hc := pow_le_pow_left₀ (norm_nonneg _) h 2
    linarith
  refine hineq.trans (add_le_add_right ?_ _)
  calc
    _ ≤ 2 * K ^ 2 * (C * (N : ℝ) ^ (-(67 / 200 : ℝ)) * (Real.log (N : ℝ)) ^ 2) :=
      mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = _ := by
      have hp :
          ((N : ℝ) ^ (2 / 3 : ℝ)) ^ 2 * (N : ℝ) ^ (-(67 / 200 : ℝ)) =
            (N : ℝ) ^ (599 / 600 : ℝ) := by
        rw [← Real.rpow_natCast ((N : ℝ) ^ (2 / 3 : ℝ)) 2, ← Real.rpow_mul hN0.le,
          ← Real.rpow_add hN0]
        congr 1
        norm_num
      dsimp [K,w]
      rw [← hp]
      ring

end LinnikK3Outside
