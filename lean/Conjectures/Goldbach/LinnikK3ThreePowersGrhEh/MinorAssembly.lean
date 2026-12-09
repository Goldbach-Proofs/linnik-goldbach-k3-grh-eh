import Conjectures.Goldbach.LinnikK3ThreePowersGrhEh.HeathBrownMinorDecomposition
import Conjectures.Goldbach.LinnikK3ThreePowersGrhEh.MinorModelAndAmplitudeCut
import Conjectures.Goldbach.LinnikK3ThreePowersGrhEh.Type2BoxAssembly
import Conjectures.Goldbach.LinnikK3ThreePowersGrhEh.MinorSlotBoxes
import Conjectures.Goldbach.LinnikK3ThreePowersGrhEh.Type1SlotBound


namespace Conjectures.Goldbach.LinnikK3ThreePowersGrhEh.BundledOutside

open Filter MeasureTheory Finset
open scoped Interval

namespace LinnikK3Outside.MinorAssembly

open HeathBrown Type2BoxAssembly

noncomputable section

def quarticCutoff (N : ℕ) : ℕ := ⌊(N : ℝ) ^ (1 / 4 : ℝ)⌋₊

def slotCount (j : Fin 4) : ℕ := (j.val + 1) + (j.val + 1 - 1) + 1

abbrev Index := (j : Fin 4) × (Fin (slotCount j) → ℕ)

abbrev RectangleIndex := Sigma fun _ : Index => ℕ × ℕ

def boxIndices (N : ℕ) : Finset Index :=
  Finset.univ.sigma fun j => Fintype.piFinset (fun _ : Fin (slotCount j) =>
    Finset.range (Nat.log 2 N + 1))

def hbWeight (j : Fin 4) : ℂ := ![4, -6, 4, -1] j

def boxSum (N : ℕ) (i : Index) (t : ℝ) : ℂ :=
  ∑ x ∈ dyadicBox N i.2,
    (∏ j, (hbSlots (quarticCutoff N) (i.1.val + 1) j (x j) : ℂ)) * e ((∏ j, x j : ℕ) * t)

theorem continuous_boxSum (N : ℕ) (i : Index) : Continuous (boxSum N i) := by
  unfold boxSum
  exact continuous_finsetSum _ fun _ _ =>
    continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))

theorem primeSum_eq_box_sum (N : ℕ) (t : ℝ) :
    primeSum N t = ∑ i ∈ boxIndices N, hbWeight i.1 * boxSum N i t := by
  rw [primeSum, S, sharp_hb_box_expansion (quarticCutoff N) N (quartic_floor_cutoff N)]
  rw [boxIndices]
  rw [← Finset.sum_sigma' (f := fun j b => hbWeight j * boxSum N ⟨j,b⟩ t)]
  simp only [← Finset.mul_sum]
  change _ = ∑ j : Fin 4, hbWeight j * hbBoxTerm (quarticCutoff N) (j.val + 1) N
    (fun n => e ((n : ℝ) * t))
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_succ, Fin.val_zero, hbWeight]
  simp
  ring

theorem boxIndices_card (N : ℕ) : (boxIndices N).card ≤ 4 * (Nat.log 2 N + 1) ^ 8 := by
  rw [boxIndices, Finset.card_sigma]
  calc
    _ ≤ ∑ _i : Fin 4, (Nat.log 2 N + 1) ^ 8 := by
      apply Finset.sum_le_sum
      intro i _
      exact hb_box_count (i.val + 1) N (by have := i.isLt; omega)
    _ = _ := by simp

def shortBox (N : ℕ) (i : Index) : Prop :=
  (∏ j, (2 : ℝ) ^ i.2 j) ≤ (N : ℝ) ^ (6673 / 10000 : ℝ)

theorem short_box_bound (N : ℕ) (hN : 1 ≤ N) {i : Index} (hi : shortBox N i) (t : ℝ) :
    ‖boxSum N i t‖ ≤ (1 + Real.log (N : ℝ)) ^ 8 * (N : ℝ) ^ (6673 / 10000 : ℝ) := by
  exact hb_short_box_bound (quarticCutoff N) (i.1.val + 1) N (by have := i.1.isLt; omega)
    hN i.2 (fun n => e ((n : ℝ) * t)) (fun n => by rw [norm_e]) hi

def targetSet (N : ℕ) : Set ℝ := highMinorSet N ∩ Set.Icc 0 1

theorem measurableSet_targetSet (N : ℕ) : MeasurableSet (targetSet N) :=
  (measurableSet_highMinorSet N).inter measurableSet_Icc

theorem targetSet_subset_bad (N : ℕ) : targetSet N ⊆ bad N :=
  fun _ ht => ht.1.1.1

theorem energy_targetSet (N : ℕ) (f : ℝ → ℂ) :
    energy (targetSet N) f = energy (highMinorSet N) f := by
  unfold energy
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
  have hmem : t ∈ targetSet N ↔ t ∈ highMinorSet N :=
    ⟨fun h => h.1, fun h => ⟨h, ht⟩⟩
  by_cases h : t ∈ highMinorSet N
  · rw [Set.indicator_of_mem (hmem.mpr h), Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem (fun ht => h (hmem.mp ht)), Set.indicator_of_notMem h]

theorem stepped_transfer :
    ∀ᶠ N : ℕ in atTop, ∀ d : ℕ, 0 < d → d ≤ N →
      ∀ t ∈ targetSet N, ‖SteppedVariance.SΛ N t‖ ≤ 2 * ‖SteppedVariance.E N d t‖ := by
  filter_upwards [high_amplitude_minor_transfer] with N hN
  intro d hd hdN t ht
  have he : SteppedVariance.E N d t = primeSum N t - S N (progressionModel d) t := by
    simp only [SteppedVariance.E, SteppedVariance.sharpSum, SteppedVariance.errorCoeff,
      primeSum, S, Finset.sum_sub_distrib, Complex.ofReal_sub, sub_mul]
    rfl
  rw [he]
  exact (hN d hd hdN t ht.2 ht.1.1.2 ht.1.2).2

/-- The Type II interface bounds the true prime sum on the exceptional rows.
Only the rectangle sum enters the estimate on the common complement. -/
def Type2FamilyBudget : Prop :=
  ∀ J : ℝ, 0 < J → ∃ D : ℝ, 0 < D ∧
    ∀ᶠ N : ℕ in atTop, ∀ (s : Finset RectangleIndex) (B : RectangleIndex → Box),
      (∀ j ∈ s, Admissible N J (B j)) →
      ∃ H : Set ℝ, MeasurableSet H ∧
        energy (targetSet N ∩ H) (primeSum N) ≤
          D * s.card * ((N : ℝ) ^ (9999 / 10000 : ℝ) * Real.log (N : ℝ) ^ 7) ∧
        energy (targetSet N \ H) (fun t => ∑ j ∈ s, (B j).eval N t) ≤
          D * (s.card : ℝ) ^ 2 * ((N : ℝ) ^ (9999 / 10000 : ℝ) * Real.log (N : ℝ) ^ 7)

/-- A finite Type II family with all scalar multipliers absorbed into its
coefficients and with a uniform pointwise bound for the other boxes. -/
def HBFamilyDecomposition : Prop :=
  ∃ C J : ℝ, 0 < C ∧ 0 < J ∧
    ∀ᶠ N : ℕ in atTop,
      ∃ (s : Finset RectangleIndex) (B : RectangleIndex → Box) (r : ℝ → ℂ),
        Continuous r ∧ (s.card : ℝ) ≤ C * Real.log (N : ℝ) ^ 8 ∧
        (∀ j ∈ s, Admissible N J (B j)) ∧
        (∀ t ∈ targetSet N,
          ‖r t‖ ≤ C * (N : ℝ) ^ (66745 / 100000 : ℝ) * Real.log (N : ℝ) ^ 20) ∧
        (∀ t, primeSum N t = r t + ∑ j ∈ s, (B j).eval N t)

private theorem energy_add_le {A : Set ℝ} (hA : MeasurableSet A) {f g : ℝ → ℂ}
    (hf : Continuous f) (hg : Continuous g) :
    energy A (fun t => f t + g t) ≤ 2 * energy A f + 2 * energy A g := by
  have hi := intervalIntegrable_indicator (f := fun t => ‖f t‖ ^ 2) hA (hf.norm.pow 2)
  have hj := intervalIntegrable_indicator (f := fun t => ‖g t‖ ^ 2) hA (hg.norm.pow 2)
  have hk := intervalIntegrable_indicator (f := fun t => ‖f t + g t‖ ^ 2) hA ((hf.add hg).norm.pow 2)
  unfold energy
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hi.const_mul 2) (hj.const_mul 2)]
  apply intervalIntegral.integral_mono_on (by norm_num) hk ((hi.const_mul 2).add (hj.const_mul 2))
  intro t _
  by_cases h : t ∈ A
  · simpa only [Set.indicator_of_mem h, sub_neg_eq_add, norm_neg] using normSquareTransfer (f t) (-g t)
  · simp [h]

private theorem energy_le_bad_mass {N : ℕ} {A : Set ℝ} (hA : MeasurableSet A)
    (hsub : A ⊆ bad N) {f : ℝ → ℂ} (hf : Continuous f) {P : ℝ}
    (hP : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∈ A → ‖f t‖ ≤ P) :
    energy A f ≤ P ^ 2 * mass (bad N) := by
  have hI : IntervalIntegrable ((bad N).indicator (fun _ => (1 : ℝ))) volume 0 1 :=
    intervalIntegrable_indicator (measurableSet_bad N) continuous_const
  unfold energy mass
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on (by norm_num)
    (intervalIntegrable_indicator hA (hf.norm.pow 2)) (hI.const_mul _) ?_
  intro t ht
  by_cases ha : t ∈ A
  · simp only [Set.indicator_of_mem ha, Set.indicator_of_mem (hsub ha), mul_one]
    exact pow_le_pow_left₀ (norm_nonneg _) (hP t ht ha) 2
  · simp only [Set.indicator_of_notMem ha]
    exact mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)

private theorem log_one_le {N : ℕ} (hN : 4 ≤ N) : 1 ≤ Real.log (N : ℝ) := by
  have h4 : 1 ≤ Real.log 4 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_gt_d9]
  exact h4.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hN))

theorem high_prime_budget (hHB : HBFamilyDecomposition) (hType2 : Type2FamilyBudget) :
    Small (fun N => energy (highMinorSet N) (primeSum N)) := by
  obtain ⟨C, J, hC, hJ, hBoxes⟩ := hHB
  obtain ⟨D, hD, hDbox⟩ := hType2 J hJ
  obtain ⟨K, hK, hMass⟩ := mass_bound
  let C₁ := D * C + 2 * (C ^ 2 * K) + 2 * (D * C ^ 2)
  have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity
  apply small_of_eventually_le (v := fun N =>
    C₁ * ((N : ℝ) ^ (9999 / 10000 : ℝ) * Real.log (N : ℝ) ^ 42))
  · filter_upwards [hBoxes, hDbox, hMass, eventually_ge_atTop (4 : ℕ)] with N hB hbox hm hN
    obtain ⟨s, B, r, hr, hs, ha, hp, hEq⟩ := hB
    obtain ⟨H, hH, hHigh, hLow⟩ := hbox s B ha
    rw [← energy_targetSet, energy_split (measurableSet_targetSet N) hH (show Continuous (primeSum N) from continuous_S _ _)]
    let G := targetSet N
    let X : ℝ := N
    let L := Real.log X
    let X₁ := X ^ (9999 / 10000 : ℝ)
    let V := X₁ * L ^ 42
    have hX : 0 < X := by dsimp [X]; exact_mod_cast (by omega : 0 < N)
    have hL : 1 ≤ L := log_one_le hN
    have hX₁ : 0 ≤ X₁ := Real.rpow_nonneg hX.le _
    have hV (k : ℕ) (hk : k ≤ 42) : X₁ * L ^ k ≤ V :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL hk) hX₁
    have hHigh' : energy (G ∩ H) (primeSum N) ≤ (D * C) * V := by
      refine hHigh.trans ?_
      calc
        _ ≤ D * (C * L ^ 8) * (X₁ * L ^ 7) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hD.le) (by positivity)
        _ = D * C * (X₁ * L ^ 15) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hV 15 (by decide)) (by positivity)
    have hLow' : energy (G \ H) (fun t => ∑ j ∈ s, (B j).eval N t) ≤ (D * C ^ 2) * V := by
      refine hLow.trans ?_
      calc
        _ ≤ D * (C * L ^ 8) ^ 2 * (X₁ * L ^ 7) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Nat.cast_nonneg _) hs 2) hD.le) (by positivity)
        _ = D * C ^ 2 * (X₁ * L ^ 23) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hV 23 (by decide)) (by positivity)
    have hR : energy (G \ H) r ≤ (C ^ 2 * K) * V := by
      have h := energy_le_bad_mass ((measurableSet_targetSet N).diff hH)
        (fun _ ht => targetSet_subset_bad N ht.1) hr
        (fun t _ ht => hp t ht.1)
      refine h.trans ((mul_le_mul_of_nonneg_left hm (sq_nonneg _)).trans_eq ?_)
      have hh : (X ^ (66745 / 100000 : ℝ)) ^ (2 : ℕ) * X ^ (-(67 / 200 : ℝ)) = X₁ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hX.le, ← Real.rpow_add hX]
        congr 1
        norm_num
      change (C * X ^ (66745 / 100000 : ℝ) * L ^ 20) ^ 2 *
        (K * X ^ (-(67 / 200 : ℝ)) * L ^ 2) = (C ^ 2 * K) * (X₁ * L ^ 42)
      rw [mul_pow, mul_pow, ← hh]
      ring
    have hSum : Continuous (fun t => ∑ j ∈ s, (B j).eval N t) :=
      continuous_finsetSum _ fun j _ => continuous_hyperBox _ _ _ _ _
    have hLowPrime : energy (G \ H) (primeSum N) ≤
        2 * energy (G \ H) r + 2 * energy (G \ H) (fun t => ∑ j ∈ s, (B j).eval N t) := by
      rw [show primeSum N = _ by funext t; exact hEq t]
      exact energy_add_le ((measurableSet_targetSet N).diff hH) hr hSum
    change energy (G ∩ H) (primeSum N) + energy (G \ H) (primeSum N) ≤ C₁ * V
    dsimp only [C₁]
    linarith only [hHigh', hLow', hR, hLowPrime]
  · exact small_const_mul (small_rpow_log (by norm_num) 42) hC₁

theorem minor_budget (hHB : HBFamilyDecomposition) (hType2 : Type2FamilyBudget) :
    MinorBudget :=
  minor_budget_of_high_prime_energy (high_prime_budget hHB hType2)

theorem type2_budget_from_GRH (hGRH : GRH) : Type2FamilyBudget := by
  intro J hJ
  obtain ⟨D, hD, hBudget⟩ := Type2BoxAssembly.type2_family_budget (ι := RectangleIndex) hGRH hJ
  refine ⟨D, hD, ?_⟩
  filter_upwards [hBudget, stepped_transfer] with N hN hDom
  intro s B hB
  have h := hN s (measurableSet_targetSet N) (targetSet_subset_bad N) hDom B hB
  refine ⟨exceptionalRows N s B, measurableSet_exceptionalRows N s B, ?_⟩
  simpa only [show SteppedVariance.SΛ N = primeSum N from rfl, mul_left_comm, mul_assoc] using h

theorem minor_budget_of_hb (hGRH : GRH) (hHB : HBFamilyDecomposition) : MinorBudget :=
  minor_budget hHB (type2_budget_from_GRH hGRH)

open MinorSlotBoxes
open scoped ArithmeticFunction.zeta

def lowerEndpoint (i : Index) (j : Fin (slotCount i.1)) : ℕ := 2 ^ i.2 j

def slotCoefficient (N : ℕ) (i : Index) (j : Fin (slotCount i.1)) (n : ℕ) : ℂ :=
  hbSlots (quarticCutoff N) (i.1.val + 1) j n

theorem boxSum_eq_slotSum (N : ℕ) (i : Index) (t : ℝ) :
    boxSum N i t = slotSum N (lowerEndpoint i) (slotCoefficient N i) (fun n => e ((n : ℝ) * t)) := by
  unfold boxSum slotSum tupleWeight tupleProduct lowerEndpoint slotCoefficient
  rw [dyadicBox_eq, Finset.sum_filter]
  rfl

theorem slotCoefficient_bound (N : ℕ) (i : Index) (j : Fin (slotCount i.1))
    (n : ℕ) (hn : 1 ≤ n) (hnN : n ≤ N) :
    ‖slotCoefficient N i j n‖ ≤ 1 + Real.log (N : ℝ) :=
  hbSlot_norm_le _ _ _ _ hn hnN j

private theorem hbSlots_at_moebius (U j : ℕ) (k : Fin (j + (j - 1) + 1))
    (hk : k.val < j) : hbSlots U j k = shortMoebius U := by
  unfold hbSlots
  revert hk
  refine Fin.addCases (fun l => ?_) (fun l => ?_) k
  · rw [Fin.append_left]
    refine Fin.addCases (fun m => ?_) (fun m => ?_) l
    · simp
    · intro h
      change j + m.val < j at h
      omega
  · intro h
    change j + (j - 1) + l.val < j at h
    omega

private theorem hbSlots_at_smooth (U j : ℕ) (k : Fin (j + (j - 1) + 1))
    (hk : j ≤ k.val) :
    hbSlots U j k = (ζ : ArithmeticFunction ℝ) ∨ hbSlots U j k = ArithmeticFunction.log := by
  unfold hbSlots
  revert hk
  refine Fin.addCases (fun l => ?_) (fun l => ?_) k
  · rw [Fin.append_left]
    refine Fin.addCases (fun m => ?_) (fun m => ?_) l
    · intro h
      change j ≤ m.val at h
      omega
    · intro _
      exact Or.inl (Fin.append_right _ _ _)
  · intro _
    exact Or.inr (Fin.append_right _ _ _)

theorem boxSum_zero_of_large_moebius (N : ℕ) (i : Index)
    (j : Fin (slotCount i.1)) (hμ : j.val < i.1.val + 1)
    (hj : quarticCutoff N < lowerEndpoint i j) (t : ℝ) : boxSum N i t = 0 := by
  unfold boxSum
  apply Finset.sum_eq_zero
  intro x hx
  have hjx := (Finset.mem_Ico.mp (dyadic_box_mem_band hx j)).1
  have hzero : (hbSlots (quarticCutoff N) (i.1.val + 1) j (x j) : ℂ) = 0 := by
    rw [hbSlots_at_moebius _ _ _ hμ]
    change ((if x j ≤ quarticCutoff N then _ else 0 : ℝ) : ℂ) = 0
    simp [not_le_of_gt (hj.trans_le hjx)]
  have hprod : (∏ l, (hbSlots (quarticCutoff N) (i.1.val + 1) l (x l) : ℂ)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) hzero
  rw [hprod, zero_mul]

private theorem short_slot_group :
    ∀ᶠ N : ℕ in atTop, ∀ i : Index, ¬ shortBox N i →
      (∀ j, (lowerEndpoint i j : ℝ) ≤ (N : ℝ) ^ (3326 / 10000 : ℝ)) →
      ∃ p : Fin (slotCount i.1) → Prop, ∃ _ : DecidablePred p,
        (N : ℝ) ^ (1665 / 10000 : ℝ) ≤ (2 : ℝ) ^ (∑ j : {j // p j}, i.2 j) ∧
        (2 : ℝ) ^ (∑ j : {j // p j}, i.2 j) ≤ (N : ℝ) ^ (3330 / 10000 : ℝ) := by
  filter_upwards [typeII_short_side, eventually_ge_atTop (1 : ℕ)] with N hN hpos
  intro i hshort hslot
  let r := slotCount i.1
  let x := fun j : ℕ => if h : j < r then (lowerEndpoint i ⟨j,h⟩ : ℝ) else 1
  have hr : r ≤ 8 := by unfold r slotCount; have := i.1.isLt; omega
  have hx : ∀ j < r, 1 ≤ x j ∧ x j ≤ (N : ℝ) ^ (3326 / 10000 : ℝ) := by
    intro j hj
    simp only [x, dite_eq_left hj]
    exact ⟨by
      simp only [lowerEndpoint, Nat.cast_pow, Nat.cast_ofNat]
      exact one_le_pow₀ (by norm_num), hslot _⟩
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast hpos
  have hu : (N : ℝ) ^ (6673 / 10000 : ℝ) < ∏ j ∈ range r, 2 * x j := by
    have hbase : (∏ j ∈ range r, x j) = ∏ j : Fin r, (2 : ℝ) ^ i.2 j := by
      rw [← Fin.prod_univ_eq_prod_range]
      apply Finset.prod_congr rfl
      intro j _
      simp only [x, dite_eq_left j.isLt, lowerEndpoint, Nat.cast_pow, Nat.cast_ofNat]
      rfl
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, hbase]
    refine (lt_of_not_ge hshort).trans_le ?_
    exact le_mul_of_one_le_left (Finset.prod_nonneg fun _ _ => by positivity)
      (one_le_pow₀ (by norm_num))
  rcases hN r hr x hx hu with ⟨j,hj,hlo,hhi⟩ | ⟨j,hj,hlo,hhi⟩
  · let k : Fin r := ⟨j,hj⟩
    let p : Fin r → Prop := fun l => l = k
    let dec : DecidablePred p := fun l => inferInstanceAs (Decidable (l = k))
    refine ⟨p, dec, ?_⟩
    let a : {l // p l} := ⟨k, rfl⟩
    let U := @Finset.univ {l // p l} (@Subtype.fintype (Fin r) p dec _)
    have he : (∑ l ∈ U, i.2 l) = i.2 k := by
      have ha : a ∈ U := @Finset.mem_univ {l // p l} (@Subtype.fintype (Fin r) p dec _) a
      apply Finset.sum_eq_single_of_mem (s := U) a ha
      intro l _ hl
      exact (hl (Subtype.ext l.property)).elim
    rw [he]
    simp only [x, dite_eq_left hj, lowerEndpoint, Nat.cast_pow, Nat.cast_ofNat] at hlo hhi
    exact ⟨hlo, hhi.trans (Real.rpow_le_rpow_of_exponent_le hN₁ (by norm_num))⟩
  · let p : Fin r → Prop := fun k => k.val < j + 1
    let dec : DecidablePred p := fun k => inferInstanceAs (Decidable (k.val < j + 1))
    refine ⟨p, dec, ?_⟩
    have he : (2 : ℝ) ^ (∑ l : {l // p l}, i.2 l) = ∏ k ∈ range (j + 1), x k := by
      rw [← Finset.prod_pow_eq_pow_sum]
      apply Finset.prod_bij (fun (l : {l // p l}) _ => l.val.val)
      · intro l _
        exact Finset.mem_range.mpr l.property
      · intro l _ m _ h
        exact Subtype.ext (Fin.ext h)
      · intro m hm
        have hm' := Finset.mem_range.mp hm
        exact ⟨⟨⟨m, by omega⟩, hm'⟩, Finset.mem_univ _, rfl⟩
      · intro l _
        simp only [x, dite_eq_left l.val.isLt, lowerEndpoint, Nat.cast_pow, Nat.cast_ofNat]
        rfl
    exact ⟨he ▸ hlo, he ▸ hhi⟩

theorem slotCount_le (i : Fin 4) : slotCount i ≤ 8 := by
  unfold slotCount
  have := i.isLt
  omega

/-- Each unchanged Heath–Brown box can supply at most 64 admissible
rectangles after both tuple products have been put on dyadic bands. -/
theorem box_rectangles :
    ∃ J : ℝ, 0 < J ∧ ∀ᶠ N : ℕ in atTop, ∀ i : Index, ¬ shortBox N i →
      (∀ j, (lowerEndpoint i j : ℝ) ≤ (N : ℝ) ^ (3326 / 10000 : ℝ)) →
      ∃ (s : Finset (ℕ × ℕ)) (B : (ℕ × ℕ) → Box),
        s.card ≤ 64 ∧ (∀ j ∈ s, Admissible N J (B j)) ∧
        (∀ t, boxSum N i t = ∑ j ∈ s, (B j).eval N t) := by
  obtain ⟨J, hJ, hN⟩ := restricted_coefficient_bound
  refine ⟨J, hJ, ?_⟩
  filter_upwards [hN, short_slot_group, typeII_dyadic_upper] with N hN hgroup hupper
  intro i hshort hslots
  obtain ⟨p, hp, hlo, hhi⟩ := hgroup i hshort hslots
  let u := ∑ j : {j // p j}, i.2 j
  let v := ∑ j : {j // ¬p j}, i.2 j
  let s := rectangleIndices N u v
  let B := splitBox p N i.2 (slotCoefficient N i)
  have hpCard : Fintype.card {j // p j} ≤ 8 :=
    (Fintype.card_subtype_le p).trans (by rw [Fintype.card_fin]; exact slotCount_le _)
  have hpcCard : Fintype.card {j // ¬p j} ≤ 8 :=
    (Fintype.card_subtype_le (fun j => ¬p j)).trans (by rw [Fintype.card_fin]; exact slotCount_le _)
  refine ⟨s, B, rectangleIndices_card N u v, ?_, fun t => ?_⟩
  · intro j hj
    obtain ⟨hj', hprod⟩ := Finset.mem_filter.mp hj
    obtain ⟨hshort, _⟩ := Finset.mem_product.mp hj'
    obtain ⟨hlo', hhi'⟩ := Finset.mem_Ico.mp hshort
    have hZlo : (N : ℝ) ^ (1665 / 10000 : ℝ) ≤ (2 : ℝ) ^ j.1 := by
      exact hlo.trans (pow_le_pow_right₀ (by norm_num) hlo')
    have hZhi : (((2 : ℕ) ^ j.1 : ℕ) : ℝ) ≤ (N : ℝ) ^ (3331 / 10000 : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, show j.1 = u + (j.1 - u) by omega, pow_add]
      exact hupper ((2 : ℝ) ^ u) (by positivity) hhi _ (by omega)
    refine ⟨by dsimp [B, splitBox]; positivity, by simpa [B, splitBox, Nat.mul_comm] using hprod,
      (by simpa only [B, splitBox, Nat.cast_pow, Nat.cast_ofNat] using hZlo), hZhi,
      fun k _ => ?_, fun n _ => ?_⟩
    · exact hN hpcCard _ _ (fun x hx l =>
        slotCoefficient_bound N i l (x l)
          (Finset.mem_Icc.mp (Finset.mem_inter.mp (mem_tuples.mp hx l)).2).1
          (Finset.mem_Icc.mp (Finset.mem_inter.mp (mem_tuples.mp hx l)).2).2) k
    · exact hN hpCard _ _ (fun x hx l =>
        slotCoefficient_bound N i l (x l)
          (Finset.mem_Icc.mp (Finset.mem_inter.mp (mem_tuples.mp hx l)).2).1
          (Finset.mem_Icc.mp (Finset.mem_inter.mp (mem_tuples.mp hx l)).2).2) n
  · rw [boxSum_eq_slotSum]
    exact typeII_slot_identity p hpCard hpcCard N i.2 (slotCoefficient N i) t

theorem quarticCutoff_le_smoothThreshold {N : ℕ} (hN : 1 ≤ N) :
    (quarticCutoff N : ℝ) ≤ (N : ℝ) ^ (3326 / 10000 : ℝ) :=
  (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg N) _)).trans
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by norm_num))

theorem box_typeI_or_small_or_typeII :
    ∃ J : ℝ, 0 < J ∧ ∀ᶠ N : ℕ in atTop, ∀ i : Index,
      shortBox N i ∨ boxSum N i = 0 ∨
      (∃ j : Fin (slotCount i.1), (N : ℝ) ^ (3326 / 10000 : ℝ) ≤ (lowerEndpoint i j : ℝ) ∧
        ((∀ n : ℕ, 0 < n → slotCoefficient N i j n = 1) ∨
          slotCoefficient N i j = (fun n : ℕ => (Real.log (n : ℝ) : ℂ)))) ∨
      (∃ (s : Finset (ℕ × ℕ)) (B : (ℕ × ℕ) → Box),
        s.card ≤ 64 ∧ (∀ j ∈ s, Admissible N J (B j)) ∧
        (∀ t, boxSum N i t = ∑ j ∈ s, (B j).eval N t)) := by
  obtain ⟨J, hJ, hh⟩ := box_rectangles
  refine ⟨J, hJ, ?_⟩
  filter_upwards [hh, eventually_ge_atTop (1 : ℕ)] with N hh hN
  intro i
  classical
  by_cases hs : shortBox N i
  · exact Or.inl hs
  apply Or.inr
  by_cases hz : ∃ j : Fin (slotCount i.1), j.val < i.1.val + 1 ∧
      quarticCutoff N < lowerEndpoint i j
  · obtain ⟨j, hj, hlarge⟩ := hz
    exact Or.inl (funext (boxSum_zero_of_large_moebius N i j hj hlarge))
  apply Or.inr
  by_cases hI : ∃ j : Fin (slotCount i.1), i.1.val + 1 ≤ j.val ∧
      (N : ℝ) ^ (3326 / 10000 : ℝ) ≤ (lowerEndpoint i j : ℝ)
  · obtain ⟨j, hj, hlarge⟩ := hI
    refine Or.inl ⟨j, hlarge, ?_⟩
    rcases hbSlots_at_smooth (quarticCutoff N) (i.1.val + 1) j hj with h | h
    · left
      intro n hn
      simp [slotCoefficient, h, ArithmeticFunction.zeta_apply_ne hn.ne']
    · right
      funext n
      simp [slotCoefficient, h, ArithmeticFunction.log_apply]
  · refine Or.inr (hh i hs ?_)
    intro j
    by_cases hμ : j.val < i.1.val + 1
    · have ht : lowerEndpoint i j ≤ quarticCutoff N := le_of_not_gt (fun h => hz ⟨j, hμ, h⟩)
      exact (show (lowerEndpoint i j : ℝ) ≤ quarticCutoff N by exact_mod_cast ht).trans
        (quarticCutoff_le_smoothThreshold hN)
    · exact le_of_lt (lt_of_not_ge (fun h => hI ⟨j, by omega, h⟩))

private theorem hbWeight_norm_le (j : Fin 4) : ‖hbWeight j‖ ≤ 6 := by
  fin_cases j <;> norm_num [hbWeight, Complex.norm_intCast, Complex.norm_natCast]

private theorem boxIndices_log_bound (N : ℕ) (hN : 4 ≤ N) :
    ((boxIndices N).card : ℝ) ≤ 26244 * Real.log (N : ℝ) ^ 8 := by
  have hL := log_one_le hN
  have hN₀ : N ≠ 0 := by omega
  have hlog := Real.log_le_log (show 0 < (2 : ℝ) ^ Nat.log 2 N by positivity)
    (show (2 : ℝ) ^ Nat.log 2 N ≤ N by exact_mod_cast Nat.pow_log_le_self 2 hN₀)
  rw [Real.log_pow] at hlog
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hL' : (Nat.log 2 N : ℝ) + 1 ≤ 3 * Real.log (N : ℝ) := by
    have hnonneg : (0 : ℝ) ≤ Nat.log 2 N := by positivity
    linarith [mul_le_mul_of_nonneg_left hlog2 hnonneg]
  calc
    _ ≤ 4 * ((Nat.log 2 N : ℝ) + 1) ^ 8 := by exact_mod_cast boxIndices_card N
    _ ≤ 4 * (3 * Real.log (N : ℝ)) ^ 8 := by
      gcongr
    _ = _ := by ring

/-- Each original box either satisfies the scalar bound or is represented by
a finite family of the sharp rectangles. -/
def HBBoxResolution : Prop :=
  ∃ C J : ℝ, 0 < C ∧ 0 < J ∧ ∀ᶠ N : ℕ in atTop, ∀ i ∈ boxIndices N,
    (∀ t ∈ targetSet N, ‖boxSum N i t‖ ≤
      C * (N : ℝ) ^ (66745 / 100000 : ℝ) * Real.log (N : ℝ) ^ 12) ∨
    ∃ (s : Finset (ℕ × ℕ)) (B : (ℕ × ℕ) → Box),
      s.card ≤ 64 ∧ (∀ j ∈ s, Admissible N J (B j)) ∧
      (∀ t, boxSum N i t = ∑ j ∈ s, (B j).eval N t)

private def scaleBox (c : ℂ) (B : Box) : Box :=
  ⟨B.M, B.Z, fun k => c * B.a k, B.b⟩

private theorem scaleBox_eval (N : ℕ) (c : ℂ) (B : Box) (t : ℝ) :
    (scaleBox c B).eval N t = c * B.eval N t := by
  unfold scaleBox Box.eval hyperBox HyperbolicCutoffFourier.hyperbolicSum
  simp only [Finset.mul_sum, mul_ite, mul_zero, mul_assoc, mul_left_comm]

private theorem scaleBox_admissible {N : ℕ} {J : ℝ} {B : Box} {c : ℂ}
    (hJ : 0 ≤ J) (hc : ‖c‖ ≤ 6) (hB : Admissible N J B) :
    Admissible N (6 * J) (scaleBox c B) := by
  obtain ⟨hM, hprod, hlo, hhi, ha, hb⟩ := hB
  refine ⟨hM, hprod, hlo, hhi, fun k hk => ?_, fun n hn => ?_⟩
  · change ‖c * B.a k‖ ≤ _
    rw [norm_mul, mul_assoc]
    exact mul_le_mul hc (ha k hk) (norm_nonneg _) (by norm_num)
  · exact (hb n hn).trans (mul_le_mul_of_nonneg_right
      (by linarith : J ≤ 6 * J) (Real.rpow_nonneg (Nat.cast_nonneg _) _))

theorem family_of_box_resolution (h : HBBoxResolution) : HBFamilyDecomposition := by
  classical
  obtain ⟨C, J, hC, hJ, hh⟩ := h
  let F : ℝ := max (64 * 26244) (6 * C * 26244)
  refine ⟨F, 6 * J, (by dsimp [F]; positivity), by positivity, ?_⟩
  filter_upwards [hh, eventually_ge_atTop (4 : ℕ)] with N hh hN
  let S := boxIndices N
  let X : ℝ := N
  let L := Real.log X
  let P := C * X ^ (66745 / 100000 : ℝ) * L ^ 12
  let good := fun i : Index => ∀ t ∈ targetSet N, ‖boxSum N i t‖ ≤ P
  let defaultBox : Box := ⟨0, 0, fun _ => 0, fun _ => 0⟩
  have hlocal (i : Index) : ∃ (T : Finset (ℕ × ℕ)) (B : (ℕ × ℕ) → Box),
      i ∈ S → T.card ≤ 64 ∧ (∀ j ∈ T, Admissible N J (B j)) ∧
        ∀ t, boxSum N i t = (if good i then boxSum N i t else 0) + ∑ j ∈ T, (B j).eval N t := by
    by_cases hi : i ∈ S
    · by_cases hg : good i
      · exact ⟨∅, fun _ => defaultBox, fun _ => by simp [hg]⟩
      · rcases hh i hi with h' | ⟨T, B, hT, hB, hE⟩
        · exact (hg h').elim
        · exact ⟨T, B, fun _ => ⟨hT, hB, fun t => by simpa [hg] using hE t⟩⟩
    · exact ⟨∅, fun _ => defaultBox, fun h => (hi h).elim⟩
  choose T B hT using hlocal
  let s : Finset RectangleIndex := S.sigma T
  let BoxFamily : RectangleIndex → Box := fun j => scaleBox (hbWeight j.1.1) (B j.1 j.2)
  let r := fun t => ∑ i ∈ S.filter good, hbWeight i.1 * boxSum N i t
  have hs : (s.card : ℝ) ≤ F * L ^ 8 := by
    have hcard : s.card ≤ S.card * 64 := by
      rw [show s.card = _ from Finset.card_sigma _ _]
      calc
        _ ≤ ∑ _i ∈ S, 64 := Finset.sum_le_sum fun i hi => (hT i hi).1
        _ = _ := by simp
    calc
      _ ≤ (S.card : ℝ) * 64 := by exact_mod_cast hcard
      _ ≤ (26244 * L ^ 8) * 64 :=
        mul_le_mul_of_nonneg_right (boxIndices_log_bound N hN) (by norm_num)
      _ = 64 * 26244 * L ^ 8 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  refine ⟨s, BoxFamily, r, continuous_finsetSum _ (fun i _ =>
      continuous_const.mul (continuous_boxSum N i)), hs, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨hi₁, hi₂⟩ := Finset.mem_sigma.mp hi
    exact scaleBox_admissible hJ.le (hbWeight_norm_le _) ((hT _ hi₁).2.1 _ hi₂)
  · intro t ht
    have hL : 1 ≤ L := log_one_le hN
    have hP : 0 ≤ P := by dsimp [P]; positivity
    have hcard : ((S.filter good).card : ℝ) ≤ 26244 * L ^ 8 :=
      (by exact_mod_cast Finset.card_filter_le S good : ((S.filter good).card : ℝ) ≤ S.card).trans
        (boxIndices_log_bound N hN)
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ S.filter good, 6 * P := by
        apply Finset.sum_le_sum
        intro i hi
        rw [norm_mul]
        exact mul_le_mul (hbWeight_norm_le _) ((Finset.mem_filter.mp hi).2 t ht)
          (norm_nonneg _) (by norm_num)
      _ = ((S.filter good).card : ℝ) * (6 * P) := by simp [nsmul_eq_mul]
      _ ≤ (26244 * L ^ 8) * (6 * P) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (6 * C * 26244) * X ^ (66745 / 100000 : ℝ) * L ^ 20 := by dsimp [P]; ring
      _ ≤ _ := by gcongr; exact le_max_right _ _
  · intro t
    rw [primeSum_eq_box_sum]
    change (∑ i ∈ S, _) = _
    calc
      _ = ∑ i ∈ S, hbWeight i.1 *
          ((if good i then boxSum N i t else 0) + ∑ j ∈ T i, (B i j).eval N t) :=
        Finset.sum_congr rfl fun i hi => congrArg _ ((hT i hi).2.2 t)
      _ = _ := by
        simp only [r, Finset.sum_filter, s, BoxFamily]
        rw [← Finset.sum_sigma' (f := fun i j => (scaleBox (hbWeight i.1) (B i j)).eval N t),
          ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        simp only [scaleBox_eval, mul_add, Finset.mul_sum, mul_ite, mul_zero]

def typeICoeff (N : ℕ) (i : Index) (j : Fin (slotCount i.1)) : ℕ → ℂ :=
  restrictedCoefficient N (tuples N (fun l : {l // l ≠ j} => lowerEndpoint i l))
    (fun l : {l // l ≠ j} => slotCoefficient N i l)

open HyperbolicCutoffFourier in
theorem boxSum_eq_typeI (N : ℕ) (i : Index) (j : Fin (slotCount i.1)) (w : ℕ → ℂ)
    (hw : ∀ n : ℕ, 0 < n → slotCoefficient N i j n = w n) (t : ℝ) :
    boxSum N i t = ∑ k ∈ Icc 1 (N / lowerEndpoint i j),
      typeICoeff N i j k * ∑ n ∈ cutoffWindow (lowerEndpoint i j) N k, w n * e (((k * n : ℕ) : ℝ) * t) := by
  rw [boxSum_eq_slotSum, typeI_slot_identity j N _ _ _ (by unfold lowerEndpoint; positivity)]
  apply Finset.sum_congr rfl
  intro k hk
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  have hk0 : 0 < k := (Finset.mem_Icc.mp hk).1
  have hn0 : 0 < n :=
    (show 0 < lowerEndpoint i j by unfold lowerEndpoint; positivity).trans_le
      (Finset.mem_Ico.mp ((mem_cutoffWindow hk0).mp hn).1).1
  rw [hw n hn0]

theorem eventually_typeICoeff_bound :
    ∃ J : ℝ, 0 < J ∧ ∀ᶠ N : ℕ in atTop, ∀ i : Index, ∀ j, ∀ n,
      ‖typeICoeff N i j n‖ ≤ J * (N : ℝ) ^ (1 / 100000 : ℝ) := by
  obtain ⟨J, hJ, h⟩ := restricted_coefficient_bound
  refine ⟨J, hJ, ?_⟩
  filter_upwards [h] with N hh
  intro i j n
  have hcard : Fintype.card {l : Fin (slotCount i.1) // l ≠ j} ≤ 8 :=
    (Fintype.card_subtype_le (fun l => l ≠ j)).trans
      (by rw [Fintype.card_fin]; exact slotCount_le _)
  exact hh hcard _ _ (fun x hx l =>
    slotCoefficient_bound N i l (x l)
      (Finset.mem_Icc.mp (Finset.mem_inter.mp (mem_tuples.mp hx l)).2).1
      (Finset.mem_Icc.mp (Finset.mem_inter.mp (mem_tuples.mp hx l)).2).2) n

open HyperbolicCutoffFourier in
def TypeISlotEstimate : Prop :=
  ∀ (N D : ℕ), 2 ≤ N → (N : ℝ) ^ (3326 / 10000 : ℝ) ≤ D →
    ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∉ major N →
      ∀ (J : ℝ), 0 ≤ J → ∀ (a w : ℕ → ℂ),
        (∀ k ∈ Finset.Icc 1 (N / D), ‖a k‖ ≤ J * (N : ℝ) ^ (1 / 100000 : ℝ)) →
        (w = (fun _ => 1) ∨ w = (fun n : ℕ => (Real.log (n : ℝ) : ℂ))) →
        ‖∑ k ∈ Finset.Icc 1 (N / D), a k *
          ∑ n ∈ cutoffWindow D N k, w n * e (((k * n : ℕ) : ℝ) * t)‖ ≤
          1408 * J * (N : ℝ) ^ (66741 / 100000 : ℝ) * Real.log (N : ℝ) ^ 2

theorem hb_box_resolution_of_typeI (hTypeI : TypeISlotEstimate) : HBBoxResolution := by
  obtain ⟨J, hJ, hJcoeff⟩ := eventually_typeICoeff_bound
  obtain ⟨K, hK, hBox⟩ := box_typeI_or_small_or_typeII
  let C := 256 + 1408 * J
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, K, hC, hK, ?_⟩
  filter_upwards [hJcoeff, hBox, eventually_ge_atTop (4 : ℕ)] with N hJcoeff hBox hN
  intro i _
  let X : ℝ := N
  let L := Real.log X
  let Y := X ^ (66745 / 100000 : ℝ)
  have hx : 1 ≤ X := by dsimp [X]; exact_mod_cast (by omega : 1 ≤ N)
  have hl : 1 ≤ L := log_one_le hN
  have hY : 0 ≤ Y := Real.rpow_nonneg (by linarith) _
  rcases hBox i with hshort | hzero | ⟨j,hj,hw⟩ | hII
  · left
    intro t _
    refine (short_box_bound N (by omega) hshort t).trans ?_
    calc
      (1 + Real.log (N : ℝ)) ^ 8 * (N : ℝ) ^ (6673 / 10000 : ℝ) ≤ (2 * L) ^ 8 * Y :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) 8)
          (Real.rpow_le_rpow_of_exponent_le hx (by norm_num)) (by positivity) (by positivity)
      _ = 256 * Y * L ^ 8 := by ring
      _ ≤ C * Y * L ^ 12 := by
        have hc : (256 : ℝ) ≤ C := by dsimp [C]; linarith
        exact mul_le_mul (mul_le_mul_of_nonneg_right hc hY) (pow_le_pow_right₀ hl (by decide))
          (by positivity) (by positivity)
  · left
    intro t _
    rw [hzero]
    exact norm_zero.trans_le (by positivity)
  · left
    intro t ht
    obtain ⟨w, hw₁, hw₂⟩ : ∃ w : ℕ → ℂ,
        (∀ n : ℕ, 0 < n → slotCoefficient N i j n = w n) ∧
        (w = (fun _ => 1) ∨ w = (fun n : ℕ => (Real.log (n : ℝ) : ℂ))) := by
      rcases hw with h | h
      · exact ⟨fun _ => 1, h, Or.inl rfl⟩
      · exact ⟨fun n => (Real.log (n : ℝ) : ℂ), fun n _ => congrFun h n, Or.inr rfl⟩
    rw [boxSum_eq_typeI N i j w hw₁ t]
    refine (hTypeI N (lowerEndpoint i j) (by omega) hj t ht.2 ht.1.1.2
      J hJ.le (typeICoeff N i j) w (fun k _ => hJcoeff i j k) hw₂).trans ?_
    have hc : 1408 * J ≤ C := by dsimp [C]; linarith
    have hpow : X ^ (66741 / 100000 : ℝ) ≤ Y := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
    exact mul_le_mul (mul_le_mul hc hpow (Real.rpow_nonneg (by linarith) _) hC.le)
      (pow_le_pow_right₀ hl (by decide)) (by positivity) (by positivity)
  · exact Or.inr hII

theorem minor_budget_from_typeI (hTypeI : TypeISlotEstimate) (hGRH : GRH) : MinorBudget :=
  minor_budget_of_hb hGRH (family_of_box_resolution (hb_box_resolution_of_typeI hTypeI))

theorem typeI_slot_estimate : TypeISlotEstimate := by
  intro N D hN hD t ht htminor J hJ a w ha hw
  rcases hw with rfl | rfl
  · exact Type1SlotBound.typeI_slot_bound_of_pos hN hD ht htminor hJ a _ ha (Or.inl fun _ _ => rfl)
  · exact Type1SlotBound.typeI_slot_bound_of_pos hN hD ht htminor hJ a _ ha (Or.inr fun _ _ => rfl)

theorem grh_minor_budget (hGRH : GRH) : MinorBudget :=
  minor_budget_from_typeI typeI_slot_estimate hGRH

end

end LinnikK3Outside.MinorAssembly
