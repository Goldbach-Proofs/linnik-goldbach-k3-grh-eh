import Conjectures.Goldbach.LinnikK3ThreePowersGrhEh.CutoffTransfer
import Conjectures.Goldbach.LinnikK3ThreePowersGrhEh.MinorDivisorBounds
import Conjectures.Goldbach.LinnikK3ThreePowersGrhEh.Shared
import Conjectures.Goldbach.LinnikK3ThreePowersGrhEh.PolytopeMeasure
import Conjectures.Goldbach.LinnikK3ThreePowersGrhEh.BadMinorArc
import Conjectures.Goldbach.LinnikK3ThreePowersGrhEh.HyperbolicCutoffFourier
import Conjectures.Goldbach.LinnikK3ThreePowersGrhEh.SteppedVariance


namespace Conjectures.Goldbach.LinnikK3ThreePowersGrhEh.BundledOutside

open Finset Filter MeasureTheory
open scoped Interval ENNReal

namespace LinnikK3Outside.Type2BoxAssembly

open BadMinorArc
open HyperbolicCutoffFourier

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private noncomputable def representative (x : T) : ℝ := AddCircle.equivIoc 1 0 x

private theorem representative_mem (x : T) : representative x ∈ Set.Ioc (0 : ℝ) 1 := by
  simpa only [representative, zero_add] using (AddCircle.equivIoc (1 : ℝ) 0 x).property

private theorem representative_coe (x : T) : (representative x : T) = x :=
  AddCircle.coe_equivIoc

private theorem representative_of_real {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    representative (t : T) = t :=
  AddCircle.equivIoc_coe_of_mem (by simpa only [zero_add] using ht)

private noncomputable def circleSet (G : Set ℝ) : Set T := representative ⁻¹' G

private theorem measurable_circleSet {G : Set ℝ} (hG : MeasurableSet G) : MeasurableSet (circleSet G) :=
  (measurable_subtype_coe.comp (AddCircle.measurableEquivIoc (1 : ℝ) 0).measurable) hG

private def pullback (U : Set T) : Set ℝ := (fun t : ℝ => (t : T)) ⁻¹' U

private theorem pullback_circleSet_on {G : Set ℝ} {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    t ∈ pullback (circleSet G) ↔ t ∈ G := by
  change representative (t : T) ∈ G ↔ t ∈ G
  rw [representative_of_real ht]

private theorem intervalIndicator_congr
    {U V : Set ℝ} {w u : ℝ → ℝ}
    (he : ∀ t ∈ Set.Ioc (0 : ℝ) 1, t ∈ U ↔ t ∈ V)
    (hf : ∀ t ∈ Set.Ioc (0 : ℝ) 1, w t = u t) :
    (∫ t in (0 : ℝ)..1, U.indicator w t) = ∫ t in (0 : ℝ)..1, V.indicator u t := by
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  by_cases h : t ∈ U
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((he t ht).mp h), hf t ht]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun hv => h ((he t ht).mpr hv))]

private theorem circle_integral_eq_interval {U : Set T} (hU : MeasurableSet U)
    (w : T → ℝ) :
    (∫ x in U, w x ∂AddCircle.haarAddCircle) =
      ∫ t in (0 : ℝ)..1, (pullback U).indicator (fun t => w (t : T)) t := by
  rw [← integral_indicator hU, AddCircle.integral_haarAddCircle, inv_one, one_smul]
  have h := (AddCircle.intervalIntegral_preimage 1 0 (U.indicator w)).symm
  rw [zero_add] at h
  refine h.trans (intervalIntegral.integral_congr (fun t _ => ?_))
  by_cases ht : (t : T) ∈ U
  · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (show t ∈ pullback U from ht)]
  · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem (show t ∉ pullback U from ht)]

private theorem circle_mass_constant :
    ∃ C : ℝ, 0 < C ∧ ∀ (m i j : ℕ), i + j = m →
      0 < m → volume (outsidePolyReal i j) ≤
        ENNReal.ofReal (C * (2 : ℝ) ^ (-(67 / 200 : ℝ) * (m : ℝ))) := by
  obtain ⟨C, hC, h⟩ := polytopeMeasure
  refine ⟨C, hC, fun m i j hm hm0 => ?_⟩
  have hi : 1 ≤ i + j := by omega
  have hh := h i j hi
  rw [← hm]
  exact hh

noncomputable def hyperBox (N M Z : ℕ) (a b : ℕ → ℂ) (t : ℝ) : ℂ :=
  hyperbolicSum Z M N b a (fun n => e ((n : ℝ) * t))

noncomputable def highRows (M Z l m : ℕ) : Set ℝ :=
  pullback {x | ENNReal.ofReal (savingThreshold l m Z) <
    boxRow M Z (fun y => ENNReal.ofReal (polyMajorant l m y)) x}

theorem measurableSet_highRows (M Z l m : ℕ) : MeasurableSet (highRows M Z l m) := by
  apply AddCircle.measurable_mk'
  exact measurableSet_lt measurable_const
    (boxRow_measurable _ _ _ (polyMajorant_continuous l m).measurable.ennreal_ofReal)

theorem phase_circle_real (j : ℕ) (t : ℝ) :
    fourier (j : ℤ) (t : T) = e ((j : ℝ) * t) := by
  rw [e, fourier_coe_apply, Complex.ofReal_one, div_one]
  congr 1
  push_cast
  ring

private theorem boxSum_eq_boxMode (M Z : ℕ) (a b : ℕ → ℂ) (x : T) :
    boxSum Z M b a (fun n => fourier (n : ℤ) x) = boxMode M Z a b x := by
  unfold boxSum boxMode
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun n _ => ?_
  rw [Nat.mul_comm n k, mul_comm (b n) (a k)]

private theorem continuous_hyperCircle (N M Z : ℕ) (a b : ℕ → ℂ) :
    Continuous (fun x : T => hyperbolicSum Z M N b a (fun n => fourier (n : ℤ) x)) := by
  classical
  unfold hyperbolicSum
  refine continuous_finsetSum _ fun n _ => continuous_finsetSum _ fun k _ => ?_
  split_ifs
  · exact continuous_const.mul (fourier _).continuous
  · exact continuous_const

private theorem continuous_boxCircle (M Z : ℕ) (a b : ℕ → ℂ) :
    Continuous (fun x : T => boxSum Z M b a (fun n => fourier (n : ℤ) x)) := by
  unfold boxSum
  exact continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
    continuous_const.mul (fourier _).continuous

theorem continuous_hyperBox (N M Z : ℕ) (a b : ℕ → ℂ) :
    Continuous (hyperBox N M Z a b) := by
  unfold hyperBox hyperbolicSum
  refine continuous_finsetSum _ fun n _ => continuous_finsetSum _ fun k _ => ?_
  split_ifs
  · exact continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))
  · exact continuous_const

noncomputable def boxLog (M : ℕ) : ℝ := 1 + 2 * Real.log (2 * (M : ℝ))

noncomputable def geometryFactor (C : ℝ) (l : ℕ) : ℝ :=
  256 * (2 : ℝ) ^ (67 / 200 : ℝ) * C * (l : ℝ) + 1

private theorem square_budget_mode {M : ℕ} (a : ℕ → ℂ) (r : ZMod (period M)) :
    (∑ k ∈ Ico M (2*M), ‖rightMode M r a k‖ ^ 2) = ∑ k ∈ Ico M (2*M), ‖a k‖ ^ 2 :=
  sum_congr rfl fun k _ => by rw [norm_rightMode]

private theorem box_coe_energy (N M Z : ℕ) (a b : ℕ → ℂ)
    (U : Set T) (hU : MeasurableSet U) :
    (∫ x in U, ‖hyperbolicSum Z M N b a (fun j => fourier (j : ℤ) x)‖ ^ 2 ∂AddCircle.haarAddCircle) =
      energy (pullback U) (hyperBox N M Z a b) := by
  rw [circle_integral_eq_interval hU]
  unfold energy
  apply intervalIndicator_congr (fun _ _ => Iff.rfl)
  intro t _
  simp only [hyperBox, phase_circle_real]

private theorem SΛ_coe (N : ℕ) (t : ℝ) :
    circleSharp N ArithmeticFunction.vonMangoldt (t : T) = SteppedVariance.SΛ N t := by
  rw [circleSharp_real]
  rfl

private theorem circle_step_from_C {N Z : ℕ} {G : Set ℝ} {Cstep : ℝ}
    (hC : ∀ d : ℕ, 0 < d → d*Z ≤ N →
      (∫ t in (0 : ℝ)..1, G.indicator (fun t =>
        ‖SteppedVariance.SΛ N t‖ ^ 2 * ‖SteppedVariance.B Z ((d : ℝ) * t)‖) t) ≤ Cstep) :
    ∀ d : ℕ, 0 < d → d*Z ≤ N →
      (∫ t in (0 : ℝ)..1, (pullback (circleSet G)).indicator
        (fun t => ‖circleSharp N ArithmeticFunction.vonMangoldt (t : T)‖^2 *
          ‖∑ k ∈ range Z, phase ((k:ℝ)*((d:ℝ)*t))‖) t) ≤ Cstep := by
  intro d hd hdZ
  refine Eq.trans_le (intervalIndicator_congr (fun _ ht => pullback_circleSet_on ht) ?_) (hC d hd hdZ)
  intro t _
  rw [SΛ_coe, SteppedVariance.B_eq_sum]
  rfl

noncomputable def highBudget (C Cs W : ℝ) (N Z : ℕ) : ℝ :=
  512 * Real.sqrt C * W * (ell N : ℝ) * (Cs * (N : ℝ) * SteppedVariance.logScale N ^ 6) *
    (Z : ℝ) ^ (-(3 / 2000) : ℝ)

noncomputable def lowBudget (C A B : ℝ) (N M Z : ℕ) : ℝ :=
  boxLog M ^ 2 * (2 * A * B ^ 2 * geometryFactor C (ell N) * (N : ℝ) *
    (Z : ℝ) ^ (-(1 / 1000) : ℝ))

/-- A row set shared by every Fourier mode of one sharply truncated box. -/
theorem type2_box_high_low (hGRH : GRH) :
    ∃ C Cs : ℝ, 0 < C ∧ 0 < Cs ∧
      ∀ {N M Z : ℕ}, 0 < M → 0 < Z → M * Z ≤ N →
        Nat.log 2 (Z ^ 3) ≤ ell N → 160000 ≤ Nat.log 2 (Z ^ 3) → 4 * 2 ^ ell N ≤ N →
        ∀ {G : Set ℝ}, MeasurableSet G → G ⊆ bad N →
          (∀ d : ℕ, 0 < d → d * Z ≤ N → ∀ t ∈ G,
            ‖SteppedVariance.SΛ N t‖ ≤ 2 * ‖SteppedVariance.E N d t‖) →
          ∀ (W : ℝ), 0 ≤ W →
            (∀ r ∈ polySupport (ell N) (Nat.log 2 (Z ^ 3)), divisorWeight r ≤ W) →
            ∀ (a b : ℕ → ℂ) (A B : ℝ), 0 ≤ A → 0 ≤ B →
              (∑ k ∈ Ico M (2 * M), ‖a k‖ ^ 2) ≤ A * (M : ℝ) →
              (∀ n ∈ Ico Z (2 * Z), ‖b n‖ ≤ B) →
              energy (G ∩ highRows M Z (ell N) (Nat.log 2 (Z ^ 3)))
                (SteppedVariance.SΛ N) ≤ highBudget C Cs W N Z ∧
              energy (G \ highRows M Z (ell N) (Nat.log 2 (Z ^ 3)))
                (hyperBox N M Z a b) ≤ lowBudget C A B N M Z := by
  obtain ⟨C, hC, hmass⟩ := circle_mass_constant
  obtain ⟨Cs, hCs, hvariance⟩ := SteppedVariance.bad_set_weighted_variance hGRH
  refine ⟨C, Cs, hC, hCs, ?_⟩
  intro N M Z hM hZ hbox hml hm hpow G hG hbad hdom W hW hdiv a b A B hA hB ha hb
  let l := ell N
  let m := Nat.log 2 (Z ^ 3)
  let Cstep := Cs * (N : ℝ) * SteppedVariance.logScale N ^ 6
  let H := circleSet G
  let S := circleSharp N ArithmeticFunction.vonMangoldt
  let P := fun x => ENNReal.ofReal (polyMajorant l m x)
  let V := ENNReal.ofReal (savingThreshold l m Z)
  let U := rowCut M Z P V H
  have hH : MeasurableSet H := measurable_circleSet hG
  have hP : Measurable P := (polyMajorant_continuous l m).measurable.ennreal_ofReal
  have hU : MeasurableSet U := rowCut_measurable M Z P V hP hH
  have hS : Continuous S := circleSharp_continuous _ _
  have hsubset : ∀ x ∈ H, 5901 / 10000 < ‖digitMean l x‖ := by
    intro x hx
    have ht := hbad (show representative x ∈ G from hx)
    rw [← representative_coe x, digitMean_eq_frozen]
    exact ht
  have hstep := circle_step_from_C (fun d hd hdZ =>
    hvariance N d Z hd hZ hdZ G hG (hdom d hd hdZ))
  have hrect (a' b' : ℕ → ℂ) (hb' : ∀ n ∈ Ico Z (2 * Z), ‖b' n‖ ≤ B) :=
    rectangle_from_interval_variance hM hZ (rfl : m = Nat.log 2 (Z ^ 3)) hml hm hpow
      hH hsubset S hS C W Cstep hC.le hW (by dsimp [Cstep]; positivity)
      (fun i j hij => hmass m i j hij (by omega)) hdiv a' b' B hB hb' hstep
  constructor
  · let K : Set T := {x | V < boxRow M Z P x}
    have hK : MeasurableSet K := measurableSet_lt measurable_const (boxRow_measurable M Z P hP)
    have he := (hrect a b hb).1
    change (∫⁻ x in H ∩ K, ENNReal.ofReal (‖S x‖ ^ 2) ∂AddCircle.haarAddCircle) ≤
      ENNReal.ofReal (highBudget C Cs W N Z) at he
    rw [circleStep_eq_interval (hH.inter hK) (fun x => ‖S x‖ ^ 2) (hS.norm.pow 2)
      (fun _ => sq_nonneg _)] at he
    have heq :
        (∫ t in (0 : ℝ)..1, (pullback (H ∩ K)).indicator (fun t => ‖S (t : T)‖ ^ 2) t) =
          energy (G ∩ highRows M Z l m) (SteppedVariance.SΛ N) := by
      apply intervalIndicator_congr
      · intro t ht
        change (t ∈ pullback H ∧ (t : T) ∈ K) ↔ (t ∈ G ∧ (t : T) ∈ K)
        rw [pullback_circleSet_on ht]
      · intro t _
        rw [show S (t : T) = SteppedVariance.SΛ N t from SΛ_coe N t]
    change ENNReal.ofReal (∫ t in (0 : ℝ)..1,
      (pullback (H ∩ K)).indicator (fun t => ‖S (t : T)‖ ^ 2) t) ≤ _ at he
    rw [heq] at he
    exact (ENNReal.ofReal_le_ofReal_iff (by unfold highBudget; positivity)).mp he
  · have hK : 0 ≤ geometryFactor C l := by unfold geometryFactor; positivity
    let E := 2 * A * B ^ 2 * geometryFactor C l * (N : ℝ) * (Z : ℝ) ^ (-(1 / 1000) : ℝ)
    have hE : 0 ≤ E := by dsimp [E]; positivity
    let μ := (AddCircle.haarAddCircle : Measure T).restrict U
    have hsharp :
        Integrable (fun x : T => ‖hyperbolicSum Z M N b a (fun n => fourier (n : ℤ) x)‖ ^ 2) μ :=
      (((continuous_hyperCircle N M Z a b).norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).integrableOn
    have hmodes (r : ZMod (period M)) :
        Integrable (fun x : T => ‖boxSum Z M (leftMode M N r b) (rightMode M r a)
          (fun n => fourier (n : ℤ) x)‖ ^ 2) μ :=
      (((continuous_boxCircle M Z _ _).norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).integrableOn
    have hbound (r : ZMod (period M)) :
        (∫ x, ‖boxSum Z M (leftMode M N r b) (rightMode M r a)
          (fun n => fourier (n : ℤ) x)‖ ^ 2 ∂μ) ≤ E := by
      have hb' : ∀ n ∈ Ico Z (2 * Z), ‖leftMode M N r b n‖ ≤ B :=
        fun n hn => (norm_leftMode_le M N r b n).trans (hb n hn)
      simp_rw [boxSum_eq_boxMode]
      exact (hrect (rightMode M r a) (leftMode M N r b) hb').2.trans
        (boxMode_normalized_budget hZ hbox _ hA hK ((square_budget_mode a r).trans_le ha))
    have hh := integral_hyperbolic_sq_le_of_uniform μ Z M N hM b a
      (fun n x => fourier (n : ℤ) x) hE hsharp hmodes hbound
    change (∫ x in U, ‖hyperbolicSum Z M N b a (fun n => fourier (n : ℤ) x)‖ ^ 2
      ∂AddCircle.haarAddCircle) ≤ lowBudget C A B N M Z at hh
    rw [box_coe_energy N M Z a b U hU] at hh
    have heq : energy (pullback U) (hyperBox N M Z a b) =
        energy (G \ highRows M Z l m) (hyperBox N M Z a b) := by
      apply intervalIndicator_congr ?_ (fun _ _ => rfl)
      intro t ht
      change (t ∈ pullback H ∧ boxRow M Z P (t : T) ≤ V) ↔
        (t ∈ G ∧ ¬ V < boxRow M Z P (t : T))
      rw [pullback_circleSet_on ht, not_lt]
    exact heq ▸ hh

/-- The width exponent includes the fixed enlargement from grouping dyadic slots. -/
theorem eventually_box_windows :
    ∀ᶠ N : ℕ in atTop,
      4 * 2 ^ ell N ≤ N ∧ (ell N : ℝ) ≤ 2 * Real.log (N : ℝ) ∧
      ∀ Z : ℕ, (N : ℝ) ^ (1665 / 10000 : ℝ) ≤ (Z : ℝ) →
        (Z : ℝ) ≤ (N : ℝ) ^ (3331 / 10000 : ℝ) →
        0 < Z ∧ 160000 ≤ Nat.log 2 (Z ^ 3) ∧ Nat.log 2 (Z ^ 3) ≤ ell N := by
  have hlog := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0 : ℝ) < 7 / 10000)).def
    (by norm_num : (0 : ℝ) < 1 / 32)
  have hlarge := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 4995 / 10000)).eventually_ge_atTop
    (((2 : ℕ) ^ 160000 : ℕ) : ℝ)
  filter_upwards [hlog.natCast_atTop, hlarge.natCast_atTop, eventually_ge_atTop (4 : ℕ)] with N hlogN hlargeN hN
  let X : ℝ := N
  let L := Real.log X
  let Y := X / (16 * L ^ 2)
  have hX4 : 4 ≤ X := by dsimp [X]; exact_mod_cast hN
  have hX : 0 < X := by positivity
  have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h2p : 0 < Real.log 2 := by linarith
  have hL : 1 ≤ L := by
    have h4 : 1 ≤ Real.log 4 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith
    exact h4.trans (Real.log_le_log (by norm_num) hX4)
  have hLpos : 0 < L := by linarith
  have hY : 0 < Y := by positivity
  change ‖L ^ (2 : ℝ)‖ ≤ (1 / 32 : ℝ) * ‖X ^ (7 / 10000 : ℝ)‖ at hlogN
  rw [show L ^ (2 : ℝ) = L ^ (2 : ℕ) by norm_num, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _), abs_of_nonneg (Real.rpow_nonneg hX.le _)] at hlogN
  have hm : X ^ (9993 / 10000 : ℝ) ≤ Y / 2 := by
    rw [show Y / 2 = X / (32 * L ^ 2) by unfold Y; ring]
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ ≤ X ^ (9993 / 10000 : ℝ) * X ^ (7 / 10000 : ℝ) := by gcongr; linarith
      _ = X := by rw [← Real.rpow_add hX]; norm_num
  have hYtwo : 2 ≤ Y := by
    have h := (Real.one_le_rpow (by linarith : 1 ≤ X) (by norm_num : 0 ≤ (9993 / 10000 : ℝ))).trans hm
    linarith
  have hYsmall : Y ≤ X / 4 := by
    apply div_le_div_of_nonneg_left hX.le (by norm_num)
    nlinarith
  have hYpow : Y = (2 : ℝ) ^ (Real.log Y / Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm (Real.log 2),
      div_mul_cancel₀ _ h2p.ne', Real.exp_log hY]
  have hYupper : (2 : ℝ) ^ (ell N : ℝ) ≤ Y := by
    rw [hYpow]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (Nat.floor_le (div_nonneg (Real.log_nonneg (by linarith)) h2p.le))
  have hYlower : Y / 2 ≤ (2 : ℝ) ^ (ell N : ℝ) := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (Nat.lt_floor_add_one (Real.log Y / Real.log 2)).le
    change (2 : ℝ) ^ (Real.log Y / Real.log 2) ≤ (2 : ℝ) ^ ((ell N : ℝ) + 1) at h
    rwa [← hYpow, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one, ← div_le_iff₀
      (by norm_num : (0 : ℝ) < 2)] at h
  have hLlog : (ell N : ℝ) ≤ 2 * L := by
    calc
      _ ≤ Real.log Y / Real.log 2 := Nat.floor_le (div_nonneg
        (Real.log_nonneg (by linarith)) h2p.le)
      _ ≤ L / Real.log 2 :=
        div_le_div_of_nonneg_right (Real.log_le_log hY (hYsmall.trans (by linarith))) h2p.le
      _ ≤ 2 * L := by
        apply (div_le_iff₀ h2p).mpr
        nlinarith [mul_nonneg hLpos.le (sub_nonneg.mpr h2)]
  refine ⟨?_, hLlog, ?_⟩
  · rw [Real.rpow_natCast] at hYupper
    exact_mod_cast (show (4 : ℝ) * 2 ^ ell N ≤ (N : ℝ) by linarith [hYupper.trans hYsmall])
  intro Z hzlo hzhi
  have hz : 0 < Z := by
    have h := (Real.rpow_pos_of_pos hX (1665 / 10000 : ℝ)).trans_le hzlo
    exact_mod_cast h
  have hpow_eq (r : ℝ) : (X ^ r) ^ (3 : ℕ) = X ^ (r * 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX.le]
    norm_num
  refine ⟨hz, Nat.le_log_of_pow_le (by decide) ?_, ?_⟩
  · change (((2 : ℕ) ^ 160000 : ℕ) : ℝ) ≤ X ^ (4995 / 10000 : ℝ) at hlargeN
    have h := pow_le_pow_left₀ (Real.rpow_nonneg hX.le _) hzlo 3
    rw [hpow_eq, show (1665 / 10000 : ℝ) * 3 = 4995 / 10000 by norm_num] at h
    exact_mod_cast hlargeN.trans h
  · have h := pow_le_pow_left₀ ((Nat.cast_nonneg Z : (0 : ℝ) ≤ (Z : ℝ))) hzhi 3
    rw [hpow_eq, show (3331 / 10000 : ℝ) * 3 = 9993 / 10000 by norm_num] at h
    have hh := h.trans (hm.trans hYlower)
    rw [Real.rpow_natCast] at hh
    have hp : Z ^ 3 ≤ 2 ^ ell N := by exact_mod_cast hh
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
      ((Nat.pow_log_le_self 2 (pow_ne_zero 3 hz.ne')).trans hp)

noncomputable def highUnion {ι : Type*} (s : Finset ι) (H : ι → Set ℝ) : Set ℝ :=
  ⋃ i ∈ s, H i

theorem measurableSet_highUnion {ι : Type*} (s : Finset ι) {H : ι → Set ℝ}
    (hH : ∀ i ∈ s, MeasurableSet (H i)) : MeasurableSet (highUnion s H) := by
  have he : highUnion s H = ⋃ i : {i // i ∈ s}, H i := by
    ext t
    simp [highUnion]
  rw [he]
  exact MeasurableSet.iUnion fun i => hH i i.property

theorem energy_mono {G U : Set ℝ} (hG : MeasurableSet G) (hU : MeasurableSet U)
    (hGU : G ⊆ U) {f : ℝ → ℂ} (hf : Continuous f) : energy G f ≤ energy U f := by
  unfold energy
  apply intervalIntegral.integral_mono_on (by norm_num)
    (intervalIntegrable_indicator hG (hf.norm.pow 2))
    (intervalIntegrable_indicator hU (hf.norm.pow 2))
  intro t _
  classical
  by_cases ht : t ∈ G
  · simp only [Set.indicator_of_mem ht, Set.indicator_of_mem (hGU ht), le_refl]
  · rw [Set.indicator_of_notMem ht]
    exact Set.indicator_nonneg (fun t _ => sq_nonneg ‖f t‖) _

theorem energy_highUnion_le {ι : Type*} (s : Finset ι) {G : Set ℝ} {H : ι → Set ℝ}
    (hG : MeasurableSet G) (hH : ∀ i ∈ s, MeasurableSet (H i))
    {f : ℝ → ℂ} (hf : Continuous f) :
    energy (G ∩ highUnion s H) f ≤ ∑ i ∈ s, energy (G ∩ H i) f := by
  classical
  unfold energy
  let w : ι → ℝ → ℝ := fun i => (G ∩ H i).indicator (fun t => ‖f t‖ ^ 2)
  have hw (i : ι) (hi : i ∈ s) : IntervalIntegrable (w i) volume 0 1 :=
    intervalIntegrable_indicator (hG.inter (hH i hi)) (hf.norm.pow 2)
  rw [← intervalIntegral.integral_finsetSum hw]
  refine intervalIntegral.integral_mono_on (by norm_num)
    (intervalIntegrable_indicator (hG.inter (measurableSet_highUnion s hH)) (hf.norm.pow 2))
    (by simpa only [Finset.sum_fn] using IntervalIntegrable.sum s hw) ?_
  intro t _
  have hwn (i : ι) : 0 ≤ w i t := Set.indicator_nonneg (fun x _ => sq_nonneg ‖f x‖) _
  by_cases ht : t ∈ G ∩ highUnion s H
  · obtain ⟨i, hi, hti⟩ : ∃ i ∈ s, t ∈ H i := by simpa [highUnion] using ht.2
    rw [Set.indicator_of_mem ht]
    have hmem : t ∈ G ∩ H i := ⟨ht.1, hti⟩
    have he : w i t = ‖f t‖ ^ 2 := Set.indicator_of_mem hmem _
    rw [← he]
    exact single_le_sum (fun j _ => hwn j) hi
  · rw [Set.indicator_of_notMem ht]
    exact sum_nonneg fun i _ => hwn i

theorem energy_finset_sum_le {ι : Type*} (s : Finset ι) {U : Set ℝ}
    (hU : MeasurableSet U) {f : ι → ℝ → ℂ} (hf : ∀ i ∈ s, Continuous (f i)) :
    energy U (fun t => ∑ i ∈ s, f i t) ≤ (s.card : ℝ) * ∑ i ∈ s, energy U (f i) := by
  classical
  unfold energy
  let w : ι → ℝ → ℝ := fun i => U.indicator (fun t => ‖f i t‖ ^ 2)
  have hw (i : ι) (hi : i ∈ s) : IntervalIntegrable (w i) volume 0 1 :=
    intervalIntegrable_indicator hU ((hf i hi).norm.pow 2)
  rw [← intervalIntegral.integral_finsetSum hw, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on (by norm_num)
    (intervalIntegrable_indicator hU ((continuous_finsetSum _ hf).norm.pow 2))
    (by simpa only [Finset.sum_apply] using (IntervalIntegrable.sum s hw).const_mul (s.card : ℝ)) ?_
  intro t _
  by_cases ht : t ∈ U
  · rw [Set.indicator_of_mem ht]
    simp only [w, Set.indicator_of_mem ht]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
      (by simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => ‖f i t‖))
  · simp [w, ht]

/-- High rows are charged to the common prime sum, once for each box. The
complement is contained in the low row set of every box. -/
theorem energy_highUnion_and_boxes {ι : Type*} (s : Finset ι)
    {G : Set ℝ} {H : ι → Set ℝ} (hG : MeasurableSet G) (hH : ∀ i ∈ s, MeasurableSet (H i))
    {S : ℝ → ℂ} (hS : Continuous S) {f : ι → ℝ → ℂ} (hf : ∀ i ∈ s, Continuous (f i))
    {D E : ι → ℝ}
    (hbox : ∀ i ∈ s, energy (G ∩ H i) S ≤ D i ∧ energy (G \ H i) (f i) ≤ E i) :
    energy (G ∩ highUnion s H) S ≤ ∑ i ∈ s, D i ∧
    energy (G \ highUnion s H) (fun t => ∑ i ∈ s, f i t) ≤ (s.card : ℝ) * ∑ i ∈ s, E i := by
  have hU := hG.diff (measurableSet_highUnion s hH)
  refine ⟨(energy_highUnion_le s hG hH hS).trans (sum_le_sum fun i hi => (hbox i hi).1),
    (energy_finset_sum_le s hU hf).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))⟩
  refine sum_le_sum fun i hi => (energy_mono hU (hG.diff (hH i hi)) ?_ (hf i hi)).trans (hbox i hi).2
  exact fun _ ht => ⟨ht.1, fun ht' => ht.2 (by
    simp only [highUnion, Set.mem_iUnion]
    exact ⟨i, hi, ht'⟩)⟩

theorem divisor_budget :
    ∃ K : ℝ, 0 < K ∧ ∀ {N l m : ℕ}, m ≤ l → 4 * 2 ^ l ≤ N →
      ∀ r ∈ polySupport l m, divisorWeight r ≤ K * (N : ℝ) ^ (1 / 100000 : ℝ) := by
  obtain ⟨K, hK, h⟩ := MinorDivisorBounds.divisor_card_le_rpow (by norm_num : (0 : ℝ) < 1 / 100000)
  refine ⟨K, hK, ?_⟩
  intro N l m hml hN r hr
  have hrN := (polySupport_size hml hr).trans hN
  unfold divisorWeight
  by_cases hr0 : r.natAbs = 0
  · simp [hr0, mul_nonneg hK.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  refine (h _ (by omega)).trans (mul_le_mul_of_nonneg_left ?_ hK.le)
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hrN) (by norm_num)

theorem scaled_budgets {C Cs K J : ℝ} (hC : 0 < C) (hCs : 0 < Cs) (hK : 0 < K) (hJ : 0 < J) :
    ∃ D : ℝ, 0 < D ∧ ∀ {N M Z : ℕ}, 0 < M → 0 < Z → M * Z ≤ N →
      1 ≤ Real.log (N : ℝ) → (ell N : ℝ) ≤ 2 * Real.log (N : ℝ) →
      (N : ℝ) ^ (1665 / 10000 : ℝ) ≤ (Z : ℝ) →
      highBudget C Cs (K * (N : ℝ) ^ (1 / 100000 : ℝ)) N Z ≤
        D * ((N : ℝ) ^ (9999 / 10000 : ℝ) * Real.log (N : ℝ) ^ 7) ∧
      lowBudget C (J ^ 2 * (N : ℝ) ^ (2 / 100000 : ℝ))
        (J * (N : ℝ) ^ (1 / 100000 : ℝ)) N M Z ≤
        D * ((N : ℝ) ^ (9999 / 10000 : ℝ) * Real.log (N : ℝ) ^ 7) := by
  let Dh := 512 * Real.sqrt C * K * 2 * Cs * (4 : ℝ) ^ 6
  let Dl := (5 : ℝ) ^ 2 * 2 * J ^ 4 * (512 * (2 : ℝ) ^ (67 / 200 : ℝ) * C + 1)
  refine ⟨max Dh Dl, lt_of_lt_of_le (show 0 < Dh by dsimp [Dh]; positivity) (le_max_left _ _), ?_⟩
  intro N M Z hM hZ hbox hL hell hz
  let X : ℝ := N
  let L := Real.log X
  have hN : 0 < N := (Nat.mul_pos hM hZ).trans_le hbox
  have hX : 0 < X := by dsimp [X]; positivity
  have hx1 : 1 ≤ X := by dsimp [X]; exact_mod_cast hN
  have hL0 : 0 ≤ L := by linarith
  have hMle : M ≤ N := (Nat.le_mul_of_pos_right M hZ).trans hbox
  have hlog : SteppedVariance.logScale N ≤ 4 * L := by
    have h := SteppedVariance.logScale_le hN
    linarith
  have hboxlog : 0 ≤ boxLog M ∧ boxLog M ≤ 5 * L := by
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hML : Real.log (M : ℝ) ≤ L := Real.log_le_log (by positivity) (by dsimp [X]; exact_mod_cast hMle)
    unfold boxLog
    rw [Real.log_mul (by norm_num) (by positivity)]
    exact ⟨by linarith [Real.log_nonneg hM1, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)],
      by linarith [Real.log_two_lt_d9]⟩
  obtain ⟨hlogLo, hlogHi⟩ := hboxlog
  have hgeom : geometryFactor C (ell N) ≤ (512 * (2 : ℝ) ^ (67 / 200 : ℝ) * C + 1) * L := by
    unfold geometryFactor
    calc
      _ ≤ 256 * (2 : ℝ) ^ (67 / 200 : ℝ) * C * (2 * L) + L :=
        by exact add_le_add (mul_le_mul_of_nonneg_left hell (by positivity)) hL
      _ = _ := by ring
  have hsave {r : ℝ} (hr : r ≤ 0) : (Z : ℝ) ^ r ≤ X ^ ((1665 / 10000 : ℝ) * r) := by
    rw [Real.rpow_mul hX.le]
    exact Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hX _) hz hr
  have hp (r : ℝ) (hr : r ≤ (9999 / 10000 : ℝ)) :
      X ^ r * L ^ (7 : ℕ) ≤ X ^ (9999 / 10000 : ℝ) * L ^ (7 : ℕ) :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hx1 hr) (by positivity)
  constructor
  · unfold highBudget
    calc
      _ ≤ 512 * Real.sqrt C * (K * X ^ (1 / 100000 : ℝ)) * (2 * L) *
          (Cs * X * (4 * L) ^ (6 : ℕ)) * X ^ ((1665 / 10000 : ℝ) * -(3 / 2000)) := by
        have hs := SteppedVariance.one_le_logScale hN
        gcongr
        exact hsave (by norm_num)
      _ = Dh * (X ^ (1 / 100000 + 1 + 1665 / 10000 * -(3 / 2000) : ℝ) * L ^ (7 : ℕ)) := by
        rw [Real.rpow_add hX, Real.rpow_add hX, Real.rpow_one]
        unfold Dh
        ring
      _ ≤ Dh * (X ^ (9999 / 10000 : ℝ) * L ^ (7 : ℕ)) :=
        mul_le_mul_of_nonneg_left (hp _ (by norm_num)) (by dsimp [Dh]; positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · unfold lowBudget
    calc
      _ ≤ (5 * L) ^ (2 : ℕ) * (2 * (J ^ 2 * X ^ (2 / 100000 : ℝ)) *
          (J * X ^ (1 / 100000 : ℝ)) ^ (2 : ℕ) *
          ((512 * (2 : ℝ) ^ (67 / 200 : ℝ) * C + 1) * L) * X *
          X ^ ((1665 / 10000 : ℝ) * -(1 / 1000))) := by
        have hg : 0 ≤ geometryFactor C (ell N) := by unfold geometryFactor; positivity
        have hs := hsave (r := -(1 / 1000 : ℝ)) (by norm_num)
        gcongr
      _ = Dl * (X ^ (2 / 100000 + 1 / 100000 * 2 + 1 + 1665 / 10000 * -(1 / 1000) : ℝ) *
          L ^ (3 : ℕ)) := by
        rw [Real.rpow_add hX, Real.rpow_add hX, Real.rpow_add hX, Real.rpow_one,
          show X ^ (1 / 100000 * 2 : ℝ) = (X ^ (1 / 100000 : ℝ)) ^ (2 : ℕ) by
            rw [Real.rpow_mul hX.le]; norm_num]
        unfold Dl
        ring
      _ ≤ Dl * (X ^ (9999 / 10000 : ℝ) * L ^ (7 : ℕ)) := by
        apply mul_le_mul_of_nonneg_left _ (by dsimp [Dl]; positivity)
        exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num))
          (pow_le_pow_right₀ hL (by decide : (3 : ℕ) ≤ 7)) (by positivity) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

structure Box where
  M : ℕ
  Z : ℕ
  a : ℕ → ℂ
  b : ℕ → ℂ

def Admissible (N : ℕ) (J : ℝ) (b : Box) : Prop :=
  0 < b.M ∧ b.M * b.Z ≤ N ∧
    (N : ℝ) ^ (1665 / 10000 : ℝ) ≤ b.Z ∧ (b.Z : ℝ) ≤ (N : ℝ) ^ (3331 / 10000 : ℝ) ∧
    (∀ k ∈ Ico b.M (2 * b.M), ‖b.a k‖ ≤ J * (N : ℝ) ^ (1 / 100000 : ℝ)) ∧
    (∀ n ∈ Ico b.Z (2 * b.Z), ‖b.b n‖ ≤ J * (N : ℝ) ^ (1 / 100000 : ℝ))

noncomputable def Box.eval (N : ℕ) (b : Box) : ℝ → ℂ := hyperBox N b.M b.Z b.a b.b

noncomputable def Box.high (N : ℕ) (b : Box) : Set ℝ :=
  highRows b.M b.Z (ell N) (Nat.log 2 (b.Z ^ 3))

noncomputable def exceptionalRows {ι : Type*} (N : ℕ) (s : Finset ι) (box : ι → Box) : Set ℝ :=
  highUnion s (fun i => (box i).high N)

theorem measurableSet_exceptionalRows {ι : Type*} (N : ℕ) (s : Finset ι) (box : ι → Box) :
    MeasurableSet (exceptionalRows N s box) :=
  measurableSet_highUnion s (fun _ _ => measurableSet_highRows _ _ _ _)

private theorem square_budget_of_sup {N M : ℕ} {J : ℝ} (a : ℕ → ℂ)
    (ha : ∀ k ∈ Ico M (2 * M), ‖a k‖ ≤ J * (N : ℝ) ^ (1 / 100000 : ℝ)) :
    (∑ k ∈ Ico M (2 * M), ‖a k‖ ^ 2) ≤ (J ^ 2 * (N : ℝ) ^ (2 / 100000 : ℝ)) * (M : ℝ) := by
  have hc : (Ico M (2 * M)).card = M := by rw [Nat.card_Ico]; omega
  calc
    _ ≤ ∑ _k ∈ Ico M (2 * M), (J * (N : ℝ) ^ (1 / 100000 : ℝ)) ^ 2 :=
      sum_le_sum fun k hk => pow_le_pow_left₀ (norm_nonneg _) (ha k hk) 2
    _ = _ := by
      rw [sum_const, hc, nsmul_eq_mul, mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (1 / 100000 : ℝ)),
        ← Real.rpow_mul (Nat.cast_nonneg N)]
      norm_num
      ring_nf

/-- Uniform high-row and low-row energies for any finite family of sharp boxes. -/
theorem type2_family_budget {ι : Type*} (hGRH : GRH) {J : ℝ} (hJ : 0 < J) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (s : Finset ι) {G : Set ℝ}, MeasurableSet G → G ⊆ bad N →
        (∀ d : ℕ, 0 < d → d ≤ N → ∀ t ∈ G,
          ‖SteppedVariance.SΛ N t‖ ≤ 2 * ‖SteppedVariance.E N d t‖) →
        ∀ (box : ι → Box), (∀ i ∈ s, Admissible N J (box i)) →
          energy (G ∩ exceptionalRows N s box) (SteppedVariance.SΛ N) ≤
            (s.card : ℝ) * (D * ((N : ℝ) ^ (9999 / 10000 : ℝ) * Real.log (N : ℝ) ^ 7)) ∧
          energy (G \ exceptionalRows N s box) (fun t => ∑ i ∈ s, (box i).eval N t) ≤
            (s.card : ℝ) ^ 2 * (D * ((N : ℝ) ^ (9999 / 10000 : ℝ) * Real.log (N : ℝ) ^ 7)) := by
  obtain ⟨C, Cs, hC, hCs, hsingle⟩ := type2_box_high_low hGRH
  obtain ⟨K, hK, hdiv⟩ := divisor_budget
  obtain ⟨D, hD, hscale⟩ := scaled_budgets hC hCs hK hJ
  refine ⟨D, hD, ?_⟩
  have hlog := (Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)).natCast_atTop
  filter_upwards [eventually_box_windows, hlog] with N hwindow hL
  intro s G hG hsub hdom box hadm
  let E := D * ((N : ℝ) ^ (9999 / 10000 : ℝ) * Real.log (N : ℝ) ^ 7)
  have hs (i : ι) (hi : i ∈ s) :
      energy (G ∩ (box i).high N) (SteppedVariance.SΛ N) ≤ E ∧
      energy (G \ (box i).high N) ((box i).eval N) ≤ E := by
    let b := box i
    obtain ⟨hM, hbox, hlo, hhi, ha, hb⟩ := hadm i hi
    obtain ⟨hZ, hm, hml⟩ := hwindow.2.2 b.Z hlo hhi
    have hpoint (d : ℕ) (hd : 0 < d) (hdZ : d * b.Z ≤ N) :=
      hdom d hd ((Nat.le_mul_of_pos_right d hZ).trans hdZ)
    obtain ⟨hH, hU⟩ := hsingle hM hZ hbox hml hm hwindow.1 hG hsub hpoint
      (K * (N : ℝ) ^ (1 / 100000 : ℝ)) (by positivity) (hdiv hml hwindow.1)
      b.a b.b (J ^ 2 * (N : ℝ) ^ (2 / 100000 : ℝ)) (J * (N : ℝ) ^ (1 / 100000 : ℝ))
      (by positivity) (by positivity) (square_budget_of_sup b.a ha) hb
    obtain ⟨hD₁, hD₂⟩ := hscale hM hZ hbox hL hwindow.2.1 hlo
    exact ⟨hH.trans hD₁, hU.trans hD₂⟩
  obtain ⟨hH, hU⟩ := energy_highUnion_and_boxes s hG
    (fun i _ => measurableSet_highRows (box i).M (box i).Z _ _)
    (SteppedVariance.continuous_sharpSum _ _) (fun i _ => continuous_hyperBox N (box i).M (box i).Z _ _) hs
  constructor
  · simpa only [exceptionalRows, Box.high, SteppedVariance.SΛ, sum_const, nsmul_eq_mul, E] using hH
  · simpa only [exceptionalRows, Box.high, Box.eval, sum_const, nsmul_eq_mul, ← mul_assoc, ← pow_two, E] using hU

/-- The power saving absorbs every fixed logarithmic loss from counting boxes. -/
theorem small_box_polylog (k : ℕ) :
    Small (fun N => ((N : ℝ) ^ (9999 / 10000 : ℝ) * Real.log (N : ℝ) ^ 7) *
      Real.log (N : ℝ) ^ k) := by
  simpa only [mul_assoc, ← pow_add] using small_rpow_log
    (by norm_num : (9999 / 10000 : ℝ) < 1) (7 + k)

end LinnikK3Outside.Type2BoxAssembly
