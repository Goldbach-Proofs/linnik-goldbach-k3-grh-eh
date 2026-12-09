import Conjectures.Goldbach.LinnikK3ThreePowersGrhEh.MinorScalarBounds
import Conjectures.Goldbach.LinnikK3ThreePowersGrhEh.MinorDivisorBounds


namespace Conjectures.Goldbach.LinnikK3ThreePowersGrhEh.BundledOutside

open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta ArithmeticFunction.vonMangoldt

namespace LinnikK3Outside.HeathBrown

noncomputable section

/-- The Möbius function restricted to the initial divisor range. -/
def shortMoebius (U : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ U then (μ n : ℝ) else 0, by simp⟩

def remainder (U : ℕ) : ArithmeticFunction ℝ :=
  1 - shortMoebius U * (ζ : ArithmeticFunction ℝ)

theorem remainder_apply_eq_zero {U n : ℕ} (hn : n ≤ U) :
    remainder U n = 0 := by
  have heq : (shortMoebius U * (ζ : ArithmeticFunction ℝ)) n =
      ((μ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) n := by
    rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.coe_mul_zeta_apply]
    apply Finset.sum_congr rfl
    intro d hd
    have hdU := (Nat.divisor_le hd).trans hn
    simp [shortMoebius, hdU, ArithmeticFunction.intCoe_apply]
  simp [remainder, heq, ArithmeticFunction.coe_moebius_mul_coe_zeta]

private theorem convolution_support {f g : ArithmeticFunction ℝ} {A B : ℕ}
    (hf : ∀ n < A, f n = 0) (hg : ∀ n < B, g n = 0) {n : ℕ} (hn : n < A * B) :
    (f * g) n = 0 := by
  rw [ArithmeticFunction.mul_apply]
  apply Finset.sum_eq_zero
  intro p hp
  have hp' := Nat.mem_divisorsAntidiagonal.mp hp
  by_cases ha : p.1 < A
  · rw [hf _ ha, zero_mul]
  · have hb : p.2 < B := by
      by_contra! h
      exact (not_le_of_gt hn) (hp'.1 ▸ Nat.mul_le_mul (le_of_not_gt ha) h)
    rw [hg _ hb, mul_zero]

theorem remainder_pow_support (U j : ℕ) :
    ∀ n < (U + 1) ^ j, (remainder U ^ j) n = 0 := by
  induction j with
  | zero =>
      intro n hn
      have hn0 : n = 0 := by simpa using hn
      simp [hn0]
  | succ j ih =>
      rw [pow_succ, pow_succ]
      exact fun _ hn => convolution_support ih
        (fun _ h => remainder_apply_eq_zero (Nat.le_of_lt_succ h)) hn

/-- The four convolutions have respectively one through four truncated Möbius
slots, the same number of unrestricted slots, and one logarithm. -/
theorem vonMangoldt_expansion {U n : ℕ} (hn : n < (U + 1) ^ 4) :
    (Λ n : ℝ) =
      (4 * (shortMoebius U * ArithmeticFunction.log) -
        6 * (shortMoebius U ^ 2 * (ζ : ArithmeticFunction ℝ) * ArithmeticFunction.log) +
        4 * (shortMoebius U ^ 3 * (ζ : ArithmeticFunction ℝ) ^ 2 * ArithmeticFunction.log) -
        shortMoebius U ^ 4 * (ζ : ArithmeticFunction ℝ) ^ 3 * ArithmeticFunction.log : ArithmeticFunction ℝ) n := by
  let L : ArithmeticFunction ℝ := Λ
  let z : ArithmeticFunction ℝ := ζ
  let m := shortMoebius U
  let t := ArithmeticFunction.log
  have hL : L * z = t := ArithmeticFunction.vonMangoldt_mul_zeta
  have hzero : (remainder U ^ 4 * L) n = 0 :=
    convolution_support (remainder_pow_support U 4) (B := 1) (g := L)
      (fun i hi => by
        have h : i = 0 := by omega
        simp [h, L]) (by simpa using hn)
  have hident : L =
      4 * (m * t) - 6 * (m ^ 2 * z * t) + 4 * (m ^ 3 * z ^ 2 * t) -
        m ^ 4 * z ^ 3 * t + remainder U ^ 4 * L := by
    rw [← hL]
    change L = 4 * (m * (L * z)) - 6 * (m ^ 2 * z * (L * z)) +
        4 * (m ^ 3 * z ^ 2 * (L * z)) - m ^ 4 * z ^ 3 * (L * z) +
        (1 - m * z) ^ 4 * L
    ring
  have h := congrArg (fun f : ArithmeticFunction ℝ => f n) hident
  rw [add_apply, hzero, add_zero] at h
  exact h

/-- A finite tuple has an initial segment whose product reaches a given threshold.
The last factor is the only possible source of overshoot. -/
theorem prefix_product_crossing (x : ℕ → ℝ) (s : ℕ) (T B : ℝ) (hT : 1 < T)
    (hx : ∀ j < s, 0 ≤ x j ∧ x j ≤ B)
    (hprod : T ≤ ∏ j ∈ Finset.range s, x j) :
    ∃ i < s, T ≤ ∏ j ∈ Finset.range (i + 1), x j ∧
      (∏ j ∈ Finset.range (i + 1), x j) ≤ T * B := by
  let P := fun j : ℕ => T ≤ ∏ l ∈ Finset.range j, x l
  classical
  have hex : ∃ j, P j := ⟨s, hprod⟩
  have hjs : Nat.find hex ≤ s := Nat.find_min' hex hprod
  have hj0 : Nat.find hex ≠ 0 := by
    intro h
    have hr := Nat.find_spec hex
    simp [P, h] at hr
    exact (not_le_of_gt hT) hr
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hj0
  have his : i < s := by omega
  refine ⟨i, his, ?_, ?_⟩
  · simpa only [P, hi] using Nat.find_spec hex
  · have hprev : (∏ j ∈ Finset.range i, x j) ≤ T :=
      (lt_of_not_ge (Nat.find_min hex (by omega : i < Nat.find hex))).le
    rw [Finset.prod_range_succ]
    exact mul_le_mul hprev (hx i his).2 (hx i his).1 (by linarith)

/-- Either one factor is already large enough, or the first crossing has
size at most the square of the lower threshold. -/
theorem short_side_prefix_or_slot (x : ℕ → ℝ) (s : ℕ) (T V : ℝ) (hT : 1 < T)
    (hx : ∀ j < s, 0 ≤ x j ∧ x j ≤ V)
    (hprod : T ≤ ∏ j ∈ Finset.range s, x j) :
    (∃ j < s, T ≤ x j ∧ x j ≤ V) ∨
    (∃ i < s, T ≤ ∏ j ∈ Finset.range (i + 1), x j ∧
      (∏ j ∈ Finset.range (i + 1), x j) ≤ T ^ 2) := by
  by_cases h : ∃ j < s, T ≤ x j
  · obtain ⟨j, hj, ht⟩ := h
    exact Or.inl ⟨j, hj, ht, (hx j hj).2⟩
  · apply Or.inr
    simpa only [pow_two] using
      prefix_product_crossing x s T T (hT)
        (fun j hj => ⟨(hx j hj).1, le_of_lt (lt_of_not_ge (fun ht => h ⟨j, hj, ht⟩))⟩) hprod

private theorem norm_weighted_prefix_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℕ → E) (w : ℕ → ℝ) (K : ℕ) (B : ℝ)
    (hw : Monotone w) (hw₀ : ∀ j, 0 ≤ w j) (hB : 0 ≤ B)
    (hprefix : ∀ n ≤ K, ‖∑ j ∈ Finset.range n, a j‖ ≤ B) :
    ‖∑ j ∈ Finset.range K, w j • a j‖ ≤ 2 * w (K-1) * B := by
  have htel (N : ℕ) :
      (∑ j ∈ Finset.range N, (w (j+1) - w j)) = w N - w 0 := by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih]; ring
  have hlead :
      ‖w (K-1) • (∑ j ∈ Finset.range K, a j)‖ ≤ w (K-1) * B := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw₀ _)]
    exact mul_le_mul_of_nonneg_left (hprefix K le_rfl) (hw₀ _)
  have hrest :
      ‖∑ j ∈ Finset.range (K-1), (w (j+1) - w j) • (∑ i ∈ Finset.range (j+1), a i)‖
        ≤ (w (K-1)-w 0) * B := by
    calc
      _ ≤ ∑ j ∈ Finset.range (K-1),
          ‖(w (j+1)-w j) • (∑ i ∈ Finset.range (j+1), a i)‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range (K-1), (w (j+1)-w j)*B := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' : j + 1 ≤ K := by
          have := Finset.mem_range.mp hj
          omega
        have hdiff : 0 ≤ w (j+1)-w j := sub_nonneg.mpr (hw (Nat.le_succ j))
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hdiff]
        exact mul_le_mul_of_nonneg_left (hprefix (j+1) hj') hdiff
      _ = _ := by rw [← Finset.sum_mul, htel]
  rw [Finset.sum_range_by_parts]
  calc
    _ ≤ _ := norm_sub_le _ _
    _ ≤ w (K-1)*B + (w (K-1)-w 0)*B := by exact add_le_add hlead hrest
    _ = (2*w (K-1)-w 0)*B := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (sub_le_self _ (hw₀ 0)) hB

open MinorScalar.RationalPhaseSpacing MinorScalar.RealTypeI in
/-- Type I for a finitely supported outer sequence and arbitrary translated
inner intervals. The weights may be constant or the logarithmic slot's
nonnegative monotone weight. The length cap incorporates the sharp hyperbola. -/
theorem typeI_box_bound
    (α : ℝ) (a : ℤ) (q : ℕ) (hq : 0 < q) (hc : IsCoprime a (q : ℤ))
    (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (N K : ℕ) (C W : ℝ) (hC : 0 ≤ C) (hW : 0 ≤ W)
    (c : ℤ → ℂ) (L : ℤ → ℝ) (m : ℤ → ℕ) (w : ℤ → ℕ → ℝ)
    (h : ∀ d ∈ Finset.Icc 1 (K : ℤ),
      ‖c d‖ ≤ C ∧ (m d : ℝ) ≤ (N : ℝ) / d ∧
        Monotone (w d) ∧ (∀ j, 0 ≤ w d j) ∧ w d (m d - 1) ≤ W) :
    ‖∑ d ∈ Finset.Icc 1 (K : ℤ), c d * ∑ j ∈ Finset.range (m d),
        w d j • MinorScalar.RealPhase.phase ((α * d) * (L d + j))‖ ≤
      (C * (2 * W)) * hyperbolicCost (N : ℝ) K q := by
  let V : ℤ → ℝ := fun d => truncatedInv ((N : ℝ) / d) (intDistance (α * d))
  have hV (d : ℤ) (hd : d ∈ Finset.Icc 1 (K : ℤ)) : 0 ≤ V d := by
    have hd' : (0 : ℝ) < d := by
      exact_mod_cast (show 0 < d from lt_of_lt_of_le Int.zero_lt_one (Finset.mem_Icc.mp hd).1)
    exact truncatedInv_nonneg (div_nonneg (Nat.cast_nonneg _) hd'.le) (intDistance_nonneg _)
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ d ∈ Finset.Icc 1 (K : ℤ), (C * (2 * W)) * V d := by
      apply Finset.sum_le_sum
      intro d hd
      obtain ⟨hdC, hdm, hw, hw0, hwW⟩ := h d hd
      have hpref (J : ℕ) (hJ : J ≤ m d) :
          ‖∑ j ∈ Finset.range J, MinorScalar.RealPhase.phase ((α * d) * (L d + j))‖ ≤ V d := by
        have hp := MinorScalar.RealPhase.norm_sum_shift_phase_le_envelope (α * d) 0 (L d) J
        simp only [add_zero] at hp
        exact hp.trans (geometric_envelope_le_truncated_real _ _ _
          ((by exact_mod_cast hJ : (J : ℝ) ≤ m d).trans hdm))
      have hinner := norm_weighted_prefix_le
        (fun j : ℕ => MinorScalar.RealPhase.phase ((α * d) * (L d + j)))
        (w d) (m d) (V d) hw hw0 (hV d hd) hpref
      rw [norm_mul, mul_assoc]
      exact mul_le_mul hdC (hinner.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hwW (by norm_num)) (hV d hd))) (norm_nonneg _) hC
    _ = (C * (2 * W)) * ∑ d ∈ Finset.Icc 1 (K : ℤ), V d := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_truncatedInv_hyperbolic_le α a q hq hc hα N (Nat.cast_nonneg N) K) (by positivity)

/-- Aggregate all tuples on each side of a split by their product index. -/
def groupedCoefficient {ι : Type*} (A : Finset ι) (idx : ι → ℕ)
    (w : ι → ℂ) (n : ℕ) : ℂ :=
  ∑ i ∈ A.filter (fun i => idx i = n), w i

theorem regroup_bilinear {ι κ : Type*} (A : Finset ι) (B : Finset κ)
    (I J : Finset ℕ) (idx : ι → ℕ) (idy : κ → ℕ)
    (hA : Set.MapsTo idx A I) (hB : Set.MapsTo idy B J)
    (w : ι → ℂ) (v : κ → ℂ) (kernel : ℕ → ℕ → ℂ) :
    (∑ i ∈ A, ∑ j ∈ B, w i * v j * kernel (idx i) (idy j)) =
      ∑ n ∈ I, ∑ k ∈ J, groupedCoefficient A idx w n *
        groupedCoefficient B idy v k * kernel n k := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to hA]
  apply Finset.sum_congr rfl
  intro n _
  have hf (i : ι) (hi : i ∈ A.filter (fun i => idx i = n)) :
      (∑ j ∈ B, w i * v j * kernel (idx i) (idy j)) =
        ∑ k ∈ J, w i * groupedCoefficient B idy v k * kernel n k := by
    rw [(Finset.mem_filter.mp hi).2, ← Finset.sum_fiberwise_of_maps_to hB]
    apply Finset.sum_congr rfl
    intro k _
    simp only [groupedCoefficient, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    rw [(Finset.mem_filter.mp hj).2]
  rw [Finset.sum_congr rfl hf, Finset.sum_comm]
  simp only [groupedCoefficient, Finset.sum_mul]

/-- The dyadic interval covering a product starting at an arbitrary base. -/
theorem dyadic_interval_cover (P x s : ℕ) (hx : P ≤ x)
    (hupper : x < P * 2 ^ s) :
    ∃ j < s, x ∈ Finset.Ico (P * 2 ^ j) (2 * (P * 2 ^ j)) := by
  obtain ⟨j, hj⟩ : ∃ j, x < P * 2 ^ j := ⟨s, hupper⟩
  let H : ℕ → Prop := fun j => x < P * 2 ^ j
  have hH : ∃ j, H j := ⟨j, hj⟩
  have hmax : Nat.find hH ≤ s := Nat.find_min' hH hupper
  have hpos : Nat.find hH ≠ 0 := by
    intro hz
    have h := Nat.find_spec hH
    simp [H, hz, not_lt_of_ge hx] at h
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  refine ⟨i, by omega, Finset.mem_Ico.mpr ⟨?_, ?_⟩⟩
  · exact le_of_not_gt (Nat.find_min hH (by omega : i < Nat.find hH))
  · have h := Nat.find_spec hH
    simpa [H, hi, pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h

/-- Pointwise estimate for a small box, even with a sharp product restriction. -/
theorem short_box_bound {r : ℕ} (lo : Fin r → ℕ) (u : (Fin r → ℕ) → ℂ)
    (A : Finset (Fin r → ℕ)) (hA : A ⊆ Fintype.piFinset (fun i => Finset.Ico (lo i) (2 * lo i)))
    (C : ℝ) (hC : 0 ≤ C) (hu : ∀ x ∈ A, ‖u x‖ ≤ C) :
    ‖∑ x ∈ A, u x‖ ≤ C * ∏ i, (lo i : ℝ) := by
  have hcard := Finset.card_le_card hA
  have hsize : (Fintype.piFinset (fun i => Finset.Ico (lo i) (2 * lo i))).card =
      ∏ i, lo i := by
    rw [Fintype.card_piFinset]
    apply Finset.prod_congr rfl
    intro i _
    rw [Nat.card_Ico]
    omega
  rw [hsize] at hcard
  calc
    _ ≤ ∑ x ∈ A, ‖u x‖ := norm_sum_le _ _
    _ ≤ ∑ _x ∈ A, C := Finset.sum_le_sum hu
    _ = C * (A.card : ℝ) := by simp [mul_comm]
    _ ≤ _ := by
      rw [← Nat.cast_prod]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) hC

/-- Each fiber of the product index injects into the product of divisor sets. -/
theorem grouped_coefficient_le {r : ℕ} (A : Finset (Fin r → ℕ))
    (w : (Fin r → ℕ) → ℂ) (n : ℕ) (hn : 0 < n)
    (C : ℝ) (hC : 0 ≤ C) (hw : ∀ x ∈ A, ‖w x‖ ≤ C) :
    ‖groupedCoefficient A (fun x => ∏ i, x i) w n‖ ≤ C * (n.divisors.card : ℝ) ^ r := by
  let T := A.filter (fun x => ∏ i, x i = n)
  change ‖∑ x ∈ T, w x‖ ≤ _
  have hsub : T ⊆ Fintype.piFinset (fun _ : Fin r => n.divisors) := by
    intro x hx
    have hx' := Finset.mem_filter.mp hx
    apply Fintype.mem_piFinset.mpr
    intro i
    apply Nat.mem_divisors.mpr
    exact ⟨hx'.2 ▸ Finset.dvd_prod_of_mem x (Finset.mem_univ i), hn.ne'⟩
  have hcard : T.card ≤ n.divisors.card ^ r :=
    (Finset.card_le_card hsub).trans_eq (Fintype.card_piFinset_const _ _)
  calc
    _ ≤ ∑ x ∈ T, ‖w x‖ := norm_sum_le _ _
    _ ≤ ∑ _x ∈ T, C := Finset.sum_le_sum (fun x hx => hw x (Finset.mem_filter.mp hx).1)
    _ = C * (T.card : ℝ) := by simp [mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) hC

theorem grouped_coefficient_rpow {r : ℕ} (hr : 1 ≤ r) {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ, 0 < K ∧ ∀ (A : Finset (Fin r → ℕ)) (w : (Fin r → ℕ) → ℂ)
      (n : ℕ), 0 < n → ∀ C : ℝ, 0 ≤ C → (∀ x ∈ A, ‖w x‖ ≤ C) →
      ‖groupedCoefficient A (fun x => ∏ i, x i) w n‖ ≤ C * (K * (n : ℝ) ^ η) := by
  obtain ⟨K, hk, hn⟩ := MinorDivisorBounds.divisor_card_pow_le_rpow hr hη
  exact ⟨K, hk, fun A w n hp C hc hw =>
    (grouped_coefficient_le A w n hp C hc hw).trans
      (mul_le_mul_of_nonneg_left (hn n hp) hc)⟩

/-- A box in which every slot has been restricted to its positive dyadic band
has product between the product of the lower endpoints and a fixed multiple. -/
theorem dyadic_box_product {r : ℕ} (lo x : Fin r → ℕ) (hlo : ∀ i, 0 < lo i)
    (hx : ∀ i, x i ∈ Finset.Ico (lo i) (2 * lo i)) (hr : 0 < r) :
    (∏ i, lo i) ≤ ∏ i, x i ∧ (∏ i, x i) < (∏ i, lo i) * 2 ^ r := by
  constructor
  · exact Finset.prod_le_prod (fun i _ => (Finset.mem_Ico.mp (hx i)).1)
  · have h : (∏ i, x i) < ∏ i, (2 * lo i) := by
      apply Finset.prod_lt_prod_of_nonempty₀
      · intro i _
        exact (hlo i).trans_le (Finset.mem_Ico.mp (hx i)).1
      · intro i _
        exact (Finset.mem_Ico.mp (hx i)).2
      · exact ⟨⟨0, hr⟩, Finset.mem_univ _⟩
    simpa only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, mul_comm] using h

def productFiber {r : ℕ} (N n : ℕ) : Finset (Fin r → ℕ) :=
  (Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 N)).filter (fun x => ∏ i, x i = n)

theorem mem_productFiber {r N n : ℕ} {x : Fin r → ℕ} :
    x ∈ productFiber N n ↔ (∀ i, 1 ≤ x i ∧ x i ≤ N) ∧ (∏ i, x i) = n := by
  simp only [productFiber, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]

/-- The coefficients of a finite convolution can be read as finite tuple sums
at any index within the sharp cutoff. -/
theorem convolution_tuple_sum {r : ℕ} (f : Fin r → ArithmeticFunction ℝ) {N n : ℕ}
    (hn : 0 < n) (hnN : n ≤ N) :
    (∏ i, f i) n = ∑ x ∈ productFiber N n, ∏ i, f i (x i) := by
  classical
  induction r generalizing n with
  | zero =>
      rw [Finset.prod_of_isEmpty, ArithmeticFunction.one_apply]
      by_cases h : n = 1
      · rw [ite_eq_left h]
        have hs : productFiber (r := 0) N n = {fun i => Fin.elim0 i} := by
          ext x
          have hx : x = (fun i => Fin.elim0 i) := by subsingleton
          simp [mem_productFiber, h, hx]
        simp [hs]
      · rw [ite_eq_right h]
        have hs : productFiber (r := 0) N n = ∅ := by
          ext x
          simp [mem_productFiber, eq_comm, h]
        simp [hs]
  | succ r ih =>
      rw [Fin.prod_univ_succ, ArithmeticFunction.mul_apply]
      calc
        _ = ∑ p ∈ n.divisorsAntidiagonal,
            ∑ y ∈ productFiber N p.2, f 0 p.1 * ∏ i : Fin r, f i.succ (y i) := by
          apply Finset.sum_congr rfl
          intro p hp
          have hp0 := Nat.pos_of_ne_zero (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hp)
          have hp' := (Nat.mem_divisorsAntidiagonal.mp hp).1
          have hpN : p.2 ≤ N := dvd_trans (dvd_mul_left p.2 p.1) (hp' ▸ dvd_refl _) |>
            fun h => (Nat.le_of_dvd hn h).trans hnN
          rw [ih (fun i => f i.succ) hp0 hpN, Finset.mul_sum]
        _ = _ := by
          rw [Finset.sum_sigma']
          apply Finset.sum_nbij'
            (fun p : (p : ℕ × ℕ) × (Fin r → ℕ) => Fin.cons p.1.1 p.2)
            (fun x : Fin (r + 1) → ℕ => ⟨(x 0, ∏ i : Fin r, x i.succ), Fin.tail x⟩)
          · intro p hp
            obtain ⟨hp₁, hp₂⟩ := Finset.mem_sigma.mp hp
            obtain ⟨hy, hyprod⟩ := mem_productFiber.mp hp₂
            have hprod := (Nat.mem_divisorsAntidiagonal.mp hp₁).1
            apply mem_productFiber.mpr
            refine ⟨?_, ?_⟩
            · intro i
              refine Fin.cases ?_ (fun j => ?_) i
              · have hdiv : p.1.1 ∣ n := by rw [← hprod]; exact dvd_mul_right _ _
                exact ⟨Nat.pos_of_ne_zero (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hp₁),
                  (Nat.le_of_dvd hn hdiv).trans hnN⟩
              · exact hy j
            · rw [Fin.prod_univ_succ]
              change p.1.1 * (∏ i, p.2 i) = n
              rw [hyprod, hprod]
          · intro x hx
            obtain ⟨hslots, hprod⟩ := mem_productFiber.mp hx
            exact Finset.mem_sigma.mpr
              ⟨Nat.mem_divisorsAntidiagonal.mpr
                ⟨(Fin.prod_univ_succ x).symm.trans hprod, hn.ne'⟩,
                mem_productFiber.mpr ⟨fun i => hslots i.succ, rfl⟩⟩
          · intro p hp
            have h := (mem_productFiber.mp (Finset.mem_sigma.mp hp).2).2
            cases p with
            | mk p y =>
                cases p with
                | mk d j => simp_all
          · intro x _
            exact Fin.cons_self_tail x
          · intro p _
            rw [Fin.prod_univ_succ]
            rfl

def sharpTuples (r N : ℕ) : Finset (Fin r → ℕ) :=
  (Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 N)).filter (fun x => ∏ i, x i ≤ N)

theorem mem_sharpTuples {r N : ℕ} {x : Fin r → ℕ} :
    x ∈ sharpTuples r N ↔ (∀ i, 1 ≤ x i ∧ x i ≤ N) ∧ (∏ i, x i) ≤ N := by
  simp only [sharpTuples, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]

theorem sharp_convolution_tuple_sum {r : ℕ} (f : Fin r → ArithmeticFunction ℝ)
    (N : ℕ) (W : ℕ → ℂ) :
    (∑ n ∈ Finset.Icc 1 N, ((∏ i, f i) n : ℂ) * W n) =
      ∑ x ∈ sharpTuples r N, (∏ i, (f i (x i) : ℂ)) * W (∏ i, x i) := by
  have hmap : Set.MapsTo (fun x : Fin r → ℕ => ∏ i, x i)
      (sharpTuples r N : Set (Fin r → ℕ)) ↑(Finset.Icc 1 N) := by
    intro x hx
    obtain ⟨hi, hp⟩ := mem_sharpTuples.mp hx
    exact Finset.mem_Icc.mpr
      ⟨Nat.succ_le_of_lt (Finset.prod_pos (fun i _ => (hi i).1)), hp⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  apply Finset.sum_congr rfl
  intro n hn
  have hN := Finset.mem_Icc.mp hn
  have h := convolution_tuple_sum f hN.1 hN.2
  simp only [h, Complex.ofReal_sum, Finset.sum_mul, Complex.ofReal_prod]
  have hsets : (sharpTuples r N).filter (fun x => ∏ i, x i = n) = productFiber N n := by
    ext x
    simp only [Finset.mem_filter, mem_sharpTuples, mem_productFiber]
    exact ⟨fun hx => ⟨hx.1.1, hx.2⟩, fun hx => ⟨⟨hx.1, hx.2 ▸ hN.2⟩, hx.2⟩⟩
  rw [hsets]
  apply Finset.sum_congr rfl
  intro x hx
  rw [(mem_productFiber.mp hx).2]

def dyadicBox {r : ℕ} (N : ℕ) (j : Fin r → ℕ) : Finset (Fin r → ℕ) :=
  (sharpTuples r N).filter (fun x => ∀ i, Nat.log 2 (x i) = j i)

theorem sum_over_dyadic_boxes {r : ℕ} (N : ℕ) (u : (Fin r → ℕ) → ℂ) :
    (∑ x ∈ sharpTuples r N, u x) =
      ∑ j ∈ Fintype.piFinset (fun _ : Fin r => Finset.range (Nat.log 2 N + 1)),
        ∑ x ∈ dyadicBox N j, u x := by
  have hmap : Set.MapsTo (fun x : Fin r → ℕ => fun i => Nat.log 2 (x i))
      (sharpTuples r N : Set (Fin r → ℕ))
      ↑(Fintype.piFinset (fun _ : Fin r => Finset.range (Nat.log 2 N + 1))) := by
    intro x hx
    apply Fintype.mem_piFinset.mpr
    intro i
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right ((mem_sharpTuples.mp hx).1 i).2))
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  ext x
  simp only [dyadicBox, Finset.mem_filter, funext_iff]

theorem dyadic_box_mem_band {r N : ℕ} {j x : Fin r → ℕ} (hx : x ∈ dyadicBox N j) (i : Fin r) :
    x i ∈ Finset.Ico (2 ^ j i) (2 * 2 ^ j i) := by
  obtain ⟨hs, hj⟩ := Finset.mem_filter.mp hx
  have hx₀ := (mem_sharpTuples.mp hs).1 i |>.1
  rw [← hj i]
  exact Finset.mem_Ico.mpr ⟨Nat.pow_log_le_self 2 (by omega),
    by simpa only [pow_succ, mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) (x i)⟩

open Filter in
/-- Updated short-side thresholds. A single eligible slot is used whenever
possible. Otherwise the first crossing of the lower endpoint products gives
a base below the square of the lower threshold. -/
theorem typeII_short_side :
    ∀ᶠ N : ℕ in atTop, ∀ (r : ℕ), r ≤ 8 → ∀ lo : ℕ → ℝ,
      (∀ i < r, 1 ≤ lo i ∧ lo i ≤ (N : ℝ) ^ (3326 / 10000 : ℝ)) →
      (N : ℝ) ^ (6673 / 10000 : ℝ) < ∏ i ∈ Finset.range r, (2 * lo i) →
      (∃ j < r, (N : ℝ) ^ (1665 / 10000 : ℝ) ≤ lo j ∧
         lo j ≤ (N : ℝ) ^ (3326 / 10000 : ℝ)) ∨
      (∃ i < r, (N : ℝ) ^ (1665 / 10000 : ℝ) ≤
         ∏ j ∈ Finset.range (i + 1), lo j ∧
         (∏ j ∈ Finset.range (i + 1), lo j) ≤ (N : ℝ) ^ (3330 / 10000 : ℝ)) := by
  have hlim := (tendsto_rpow_atTop (show (0 : ℝ) < 5008 / 10000 by norm_num)).eventually
    (eventually_ge_atTop (256 : ℝ))
  have hlarge : ∀ᶠ x : ℝ in atTop, 256 ≤ x ^ (5008 / 10000 : ℝ) := hlim
  filter_upwards [hlarge.natCast_atTop, eventually_ge_atTop (2 : ℕ)] with N hN hN2
  intro r hr lo hlo hupper
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN2
  let T := (N : ℝ) ^ (1665 / 10000 : ℝ)
  have hT : 1 < T := Real.one_lt_rpow hN1 (by norm_num)
  have hTr : T ≤ ∏ i ∈ Finset.range r, lo i := by
    have hprod_nonneg : 0 ≤ ∏ i ∈ Finset.range r, lo i :=
      Finset.prod_nonneg (fun i hi => le_trans zero_le_one (hlo i (Finset.mem_range.mp hi)).1)
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range] at hupper
    have h256 : (2 : ℝ) ^ r ≤ 256 := by
      exact (pow_le_pow_right₀ (by norm_num) hr).trans (by norm_num)
    have hcompare : 256 * T ≤ (N : ℝ) ^ (6673 / 10000 : ℝ) := by
      refine (mul_le_mul_of_nonneg_right hN (by dsimp [T]; positivity)).trans_eq ?_
      unfold T
      rw [← Real.rpow_add hNpos]
      congr 1
      norm_num
    have hh := (hcompare.trans_lt hupper).le.trans
      (mul_le_mul_of_nonneg_right h256 hprod_nonneg)
    exact le_of_mul_le_mul_left hh (by norm_num)
  have hp := short_side_prefix_or_slot lo r T ((N : ℝ) ^ (3326 / 10000 : ℝ)) hT
    (fun i hi => ⟨by linarith [(hlo i hi).1], (hlo i hi).2⟩) hTr
  have hsq : T ^ 2 = (N : ℝ) ^ (3330 / 10000 : ℝ) := by
    dsimp [T]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
    congr 1
    norm_num
  simpa only [hsq, T] using hp

open MinorScalar.RealTypeI in
/-- With the smooth slot threshold 0.3326, this is the Type I scalar cost
before the weight norms and box count are charged. -/
theorem typeI_scalar_at_cutoff (N K q : ℕ) (hN : 2 ≤ N) (hq : 0 < q)
    (hK : (K : ℝ) ≤ (N : ℝ) ^ (6674 / 10000 : ℝ))
    (hq₁ : (N : ℝ) / q ≤ (N : ℝ) ^ (2 / 3 : ℝ))
    (hq₂ : (q : ℝ) ≤ 5 * (N : ℝ) ^ (2 / 3 + 1 / 10000 : ℝ)) :
    hyperbolicCost (N : ℝ) K q ≤ 352 * (N : ℝ) ^ (6674 / 10000 : ℝ) * Real.log (N : ℝ) := by
  let A := (N : ℝ) ^ (6674 / 10000 : ℝ)
  let L := Real.log (N : ℝ)
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hn2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hA : 1 ≤ A := Real.one_le_rpow hn (by norm_num)
  change (K : ℝ) ≤ A at hK
  have hAN : A ≤ N := by
    simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_le hn
      (show (6674 / 10000 : ℝ) ≤ 1 by norm_num))
  have hL : (1 / 2 : ℝ) ≤ L := by
    dsimp [L]
    linarith [Real.log_two_gt_d9, Real.log_le_log (show (0 : ℝ) < 2 by norm_num) hn2]
  have hL2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hn2
  have hqA : (q : ℝ) ≤ 5 * A := hq₂.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn (by norm_num)) (by norm_num))
  have hnA : (N : ℝ) / q ≤ A := hq₁.trans (Real.rpow_le_rpow_of_exponent_le hn (by norm_num))
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hlogq : 1 + Real.log (2 * (q : ℝ)) ≤ 7 * L := by
    have hle : (2 : ℝ) * q ≤ 16 * N := by linarith
    have hh := Real.log_le_log (by positivity : 0 < 2 * (q : ℝ)) hle
    rw [Real.log_mul (by norm_num) (by positivity : (N : ℝ) ≠ 0),
      show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow] at hh
    change Real.log (2 * (q : ℝ)) ≤ 4 * Real.log 2 + L at hh
    linarith
  have hlogK : 1 + Real.log ((K : ℝ) + 1) ≤ 4 * L := by
    have hh := Real.log_le_log (by positivity : 0 < (K : ℝ) + 1)
      (show (K : ℝ) + 1 ≤ 2 * N by linarith)
    rw [Real.log_mul (by norm_num) (by positivity : (N : ℝ) ≠ 0)] at hh
    change Real.log ((K : ℝ) + 1) ≤ Real.log 2 + L at hh
    linarith
  have h₁ : 8 * ((K : ℝ) + q) * (1 + Real.log (2 * (q : ℝ))) ≤ 8 * (6 * A) * (7 * L) := by
    refine mul_le_mul (by linarith) hlogq ?_ (by positivity)
    have h : (1 : ℝ) ≤ 2 * q := by
      have : (1 : ℝ) ≤ q := by exact_mod_cast hq
      linarith
    linarith [Real.log_nonneg h]
  have h₂ : (4 * (N : ℝ) / q) * (1 + Real.log ((K : ℝ) + 1)) ≤ 4 * A * (4 * L) := by
    have h : (1 : ℝ) ≤ (K : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ K from Nat.cast_nonneg K]
    exact mul_le_mul (by linarith only [show 4 * (N : ℝ) / q = 4 * ((N : ℝ) / q) by ring, hnA])
      hlogK (by linarith [Real.log_nonneg h]) (by positivity)
  change _ ≤ 352 * A * L
  unfold hyperbolicCost
  nlinarith only [h₁, h₂, mul_nonneg (by linarith : 0 ≤ A) (by linarith : 0 ≤ L)]

/-- The slots of the j-th term consist of j short Möbius slots, j-1
unweighted slots, and one logarithmic slot. -/
def hbSlots (U j : ℕ) : Fin (j + (j - 1) + 1) → ArithmeticFunction ℝ :=
  Fin.append (Fin.append (fun _ : Fin j => shortMoebius U)
    (fun _ : Fin (j - 1) => (ζ : ArithmeticFunction ℝ)))
    (fun _ : Fin 1 => ArithmeticFunction.log)

theorem hbSlots_prod (U j : ℕ) :
    (∏ i, hbSlots U j i) =
      shortMoebius U ^ j * (ζ : ArithmeticFunction ℝ) ^ (j - 1) * ArithmeticFunction.log := by
  simp [hbSlots, Fin.prod_univ_add]

def hbBoxTerm (U j N : ℕ) (W : ℕ → ℂ) : ℂ :=
  ∑ b ∈ Fintype.piFinset (fun _ : Fin (j + (j - 1) + 1) =>
      Finset.range (Nat.log 2 N + 1)),
    ∑ x ∈ dyadicBox N b, (∏ i, (hbSlots U j i (x i) : ℂ)) * W (∏ i, x i)

theorem hbBoxTerm_eq_convolution (U j N : ℕ) (W : ℕ → ℂ) :
    (∑ n ∈ Finset.Icc 1 N,
      ((shortMoebius U ^ j * (ζ : ArithmeticFunction ℝ) ^ (j - 1) *
        ArithmeticFunction.log) n : ℂ) * W n) = hbBoxTerm U j N W := by
  simp only [← hbSlots_prod, sharp_convolution_tuple_sum, hbBoxTerm, sum_over_dyadic_boxes]

/-- The entire sharp prime sum is represented by four explicit families of
dyadic boxes. Each box retains the sharp bound on the product. -/
theorem sharp_hb_box_expansion (U N : ℕ) (hU : N < (U + 1) ^ 4) (W : ℕ → ℂ) :
    (∑ n ∈ Finset.Icc 1 N, ((Λ n : ℝ) : ℂ) * W n) =
      4 * hbBoxTerm U 1 N W - 6 * hbBoxTerm U 2 N W +
        4 * hbBoxTerm U 3 N W - hbBoxTerm U 4 N W := by
  rw [← hbBoxTerm_eq_convolution U 1, ← hbBoxTerm_eq_convolution U 2,
    ← hbBoxTerm_eq_convolution U 3, ← hbBoxTerm_eq_convolution U 4]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  rw [vonMangoldt_expansion ((Finset.mem_Icc.mp hn).2.trans_lt hU)]
  simp only [show (1 : ℕ) - 1 = 0 by decide, show (2 : ℕ) - 1 = 1 by decide,
    show (3 : ℕ) - 1 = 2 by decide, show (4 : ℕ) - 1 = 3 by decide,
    pow_zero, pow_one, mul_one, sub_apply, add_apply,
    Complex.ofReal_sub, Complex.ofReal_add]
  have hc (k : ℕ) (g : ArithmeticFunction ℝ) :
      (((k : ArithmeticFunction ℝ) * g) n : ℝ) = (k : ℝ) * g n := by
    rw [← nsmul_eq_mul, ← nsmul_eq_mul]
    induction k with
    | zero => simp
    | succ k ih => simp only [succ_nsmul, add_apply, ih]
  rw [show (4 : ArithmeticFunction ℝ) = ((4 : ℕ) : ArithmeticFunction ℝ) by rfl,
    show (6 : ArithmeticFunction ℝ) = ((6 : ℕ) : ArithmeticFunction ℝ) by rfl]
  simp only [hc, Complex.ofReal_mul, Complex.ofReal_natCast]
  norm_num
  ring

theorem quartic_floor_cutoff (N : ℕ) : N < (⌊(N : ℝ) ^ (1 / 4 : ℝ)⌋₊ + 1) ^ 4 := by
  have h := Nat.lt_floor_add_one ((N : ℝ) ^ (1 / 4 : ℝ))
  have hp := pow_lt_pow_left₀ h (Real.rpow_nonneg (Nat.cast_nonneg N) _) (by decide : 4 ≠ 0)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)] at hp
  norm_num at hp
  exact_mod_cast hp

/-- The sharp product cutoff stays in the kernel of the rectangular Type II
sum. Both grouped coefficients are fixed across all phase frequencies. -/
theorem regroup_hyperbolic_box {r s N Z M : ℕ}
    (A : Finset (Fin r → ℕ)) (B : Finset (Fin s → ℕ))
    (hA : Set.MapsTo (fun x : Fin r → ℕ => ∏ i, x i) A ↑(Finset.Ico Z (2 * Z)))
    (hB : Set.MapsTo (fun y : Fin s → ℕ => ∏ i, y i) B ↑(Finset.Ico M (2 * M)))
    (f : Fin (r + s) → ℕ → ℂ) (W : ℕ → ℂ) :
    (∑ x ∈ A, ∑ y ∈ B, if (∏ i, x i) * (∏ i, y i) ≤ N then
        (∏ i, f i (Fin.append x y i)) * W ((∏ i, x i) * (∏ i, y i)) else 0) =
      ∑ n ∈ Finset.Ico Z (2 * Z), ∑ k ∈ Finset.Ico M (2 * M), if n * k ≤ N then
        groupedCoefficient A (fun x => ∏ i, x i) (fun x => ∏ i, f (Fin.castAdd s i) (x i)) n *
          groupedCoefficient B (fun y => ∏ i, y i) (fun y => ∏ i, f (Fin.natAdd r i) (y i)) k *
          W (n * k) else 0 := by
  have h := regroup_bilinear A B (Finset.Ico Z (2 * Z)) (Finset.Ico M (2 * M))
    (fun x => ∏ i, x i) (fun y => ∏ i, y i) hA hB
    (fun x => ∏ i, f (Fin.castAdd s i) (x i))
    (fun y => ∏ i, f (Fin.natAdd r i) (y i))
    (fun n k => if n * k ≤ N then W (n * k) else 0)
  simpa only [Fin.prod_univ_add, Fin.append_left, Fin.append_right, mul_ite, mul_zero] using h

/-- Up to eight slots still give at most the eighth power of the
number of dyadic levels. -/
theorem hb_box_count (j N : ℕ) (hj : j ≤ 4) :
    (Fintype.piFinset (fun _ : Fin (j + (j - 1) + 1) =>
      Finset.range (Nat.log 2 N + 1))).card ≤ (Nat.log 2 N + 1) ^ 8 := by
  rw [Fintype.card_piFinset_const, Finset.card_range]
  apply pow_le_pow_right₀ (by omega)
  omega

/-- Bounding a smooth slot from below bounds the product of the other slots
through the sharp cutoff. -/
theorem typeI_complement_bound (N D k : ℕ) (hN : 0 < N)
    (hD : (N : ℝ) ^ (3326 / 10000 : ℝ) ≤ D) (hk : D * k ≤ N) :
    (k : ℝ) ≤ (N : ℝ) ^ (6674 / 10000 : ℝ) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have h : (k : ℝ) ≤ (N : ℝ) / (N : ℝ) ^ (3326 / 10000 : ℝ) := by
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hNr _)).mpr
    calc
      _ ≤ (k : ℝ) * D := mul_le_mul_of_nonneg_left hD (by positivity)
      _ = (D : ℝ) * k := mul_comm _ _
      _ ≤ N := by exact_mod_cast hk
  refine h.trans_eq ?_
  calc
    _ = (N : ℝ) ^ (1 : ℝ) / (N : ℝ) ^ (3326 / 10000 : ℝ) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_sub hNr]; congr 1; norm_num

open Filter in
theorem typeII_dyadic_upper :
    ∀ᶠ N : ℕ in atTop, ∀ P : ℝ, 0 ≤ P → P ≤ (N : ℝ) ^ (3330 / 10000 : ℝ) →
      ∀ j : ℕ, j ≤ 8 → P * 2 ^ j ≤ (N : ℝ) ^ (3331 / 10000 : ℝ) := by
  have hlim : ∀ᶠ x : ℝ in atTop, 256 ≤ x ^ (1 / 10000 : ℝ) :=
    (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 10000 by norm_num)).eventually
      (eventually_ge_atTop (256 : ℝ))
  filter_upwards [hlim.natCast_atTop, eventually_ge_atTop (1 : ℕ)] with N hN hpos
  intro P hP hP₁ j hj
  have hpow : (2 : ℝ) ^ j ≤ 256 := (pow_le_pow_right₀ (by norm_num) hj).trans (by norm_num)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hpos
  calc
    _ ≤ (N : ℝ) ^ (3330 / 10000 : ℝ) * (N : ℝ) ^ (1 / 10000 : ℝ) :=
      mul_le_mul hP₁ (hpow.trans hN) (by positivity) (Real.rpow_nonneg hNr.le _)
    _ = _ := by rw [← Real.rpow_add hNr]; congr 1; norm_num

theorem hbSlot_norm_le (U j N n : ℕ) (hn : 1 ≤ n) (hnN : n ≤ N)
    (i : Fin (j + (j - 1) + 1)) :
    ‖(hbSlots U j i n : ℂ)‖ ≤ 1 + Real.log (N : ℝ) := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast hn.trans hnN
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN
  unfold hbSlots
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i
  · rw [Fin.append_left]
    refine Fin.addCases (fun l => ?_) (fun l => ?_) k
    · rw [Fin.append_left]
      change ‖((if n ≤ U then (μ n : ℝ) else 0 : ℝ) : ℂ)‖ ≤ _
      by_cases h : n ≤ U
      · rw [ite_eq_left h, Complex.ofReal_intCast, Complex.norm_intCast, ← Int.cast_abs]
        have hh : ((|μ n| : ℤ) : ℝ) ≤ 1 := by
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
        linarith
      · rw [ite_eq_right h, Complex.ofReal_zero, norm_zero]
        linarith
    · rw [Fin.append_right, ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne (by omega)]
      simp only [Nat.cast_one, Complex.ofReal_one, norm_one]
      linarith
  · rw [Fin.append_right, ArithmeticFunction.log_apply, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hn))]
    have hh := Real.log_le_log (show (0 : ℝ) < n by exact_mod_cast hn) (show (n : ℝ) ≤ N by exact_mod_cast hnN)
    linarith

/-- The actual short-product Heath–Brown boxes, with arbitrary unit-modulus
phases and the hyperbolic restriction still present. -/
theorem hb_short_box_bound (U j N : ℕ) (hj : j ≤ 4) (hN : 1 ≤ N)
    (b : Fin (j + (j - 1) + 1) → ℕ) (W : ℕ → ℂ) (hW : ∀ n, ‖W n‖ ≤ 1)
    (hb : (∏ i, (2 : ℝ) ^ b i) ≤ (N : ℝ) ^ (6673 / 10000 : ℝ)) :
    ‖∑ x ∈ dyadicBox N b, (∏ i, (hbSlots U j i (x i) : ℂ)) * W (∏ i, x i)‖ ≤
      (1 + Real.log (N : ℝ)) ^ 8 * (N : ℝ) ^ (6673 / 10000 : ℝ) := by
  let L := 1 + Real.log (N : ℝ)
  have hL : 1 ≤ L := by
    dsimp [L]
    have h := Real.log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast hN)
    linarith
  refine (short_box_bound (fun i => 2 ^ b i) _ _
    (fun x hx => Fintype.mem_piFinset.mpr (dyadic_box_mem_band hx))
    (L ^ 8) (by positivity) ?_).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  · intro x hx
    obtain ⟨hslots, _⟩ := mem_sharpTuples.mp (Finset.mem_filter.mp hx).1
    rw [norm_mul, Complex.norm_prod]
    have hp : (∏ i, ‖(hbSlots U j i (x i) : ℂ)‖) ≤ L ^ 8 := by
      calc
        _ ≤ ∏ _i : Fin (j + (j - 1) + 1), L := by
          exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
            (fun i _ => hbSlot_norm_le U j N (x i) (hslots i).1 (hslots i).2 i)
        _ ≤ _ := by
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          exact pow_le_pow_right₀ hL (by omega)
    simpa only [mul_one] using mul_le_mul hp (hW _) (norm_nonneg _) (by positivity : 0 ≤ L ^ 8)
  · simpa only [Nat.cast_pow, Nat.cast_ofNat] using hb

end

end LinnikK3Outside.HeathBrown
