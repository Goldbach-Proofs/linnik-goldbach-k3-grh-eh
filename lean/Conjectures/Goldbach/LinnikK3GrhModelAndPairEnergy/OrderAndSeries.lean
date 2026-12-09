import Conjectures.Goldbach.LinnikK3GrhModelAndPairEnergy.OrderCore
import Conjectures.Goldbach.LinnikK3GrhModelAndPairEnergy.OrderTiles0
import Conjectures.Goldbach.LinnikK3GrhModelAndPairEnergy.OrderTiles1
import Conjectures.Goldbach.LinnikK3GrhModelAndPairEnergy.OrderTiles2
import Conjectures.Goldbach.LinnikK3GrhModelAndPairEnergy.OrderTiles3

namespace Conjectures.Goldbach.LinnikK3GrhModelAndPairEnergy.K3OS

section

namespace Goldbach.Linnik

open Finset
open scoped Classical
noncomputable section

set_option maxHeartbeats 4000000 in
private lemma moments_eq (i : ℕ) (hi : i < 64) :
    (orderTile checkedOrderBlocks i).moments (256 * i + 1) =
      checkedOrderMoments[i]?.getD (0, 0) := by
  by_cases h₀ : i < 16
  · exact orderMoments0 i (Nat.zero_le _) h₀
  by_cases h₁ : i < 32
  · exact orderMoments1 i (by omega) h₁
  by_cases h₂ : i < 48
  · exact orderMoments2 i (by omega) h₂
  exact orderMoments3 i (by omega) hi

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem moment_totals :
    (∑ i ∈ range 64, (checkedOrderMoments[i]?.getD (0, 0)).1) = 31726406582170 ∧
    (∑ i ∈ range 64, (checkedOrderMoments[i]?.getD (0, 0)).2) = 259964609693760739 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private lemma sum_order_tiles (f : ℕ → ℝ) :
    (∑ k ∈ Icc 1 16384, f k) =
      ∑ i ∈ range 64, ∑ j ∈ range 256, f (256 * i + 1 + j) := by
  have h (m n : ℕ) :
      (∑ k ∈ range (m * n), f (k + 1)) =
        ∑ i ∈ range n, ∑ j ∈ range m, f (m * i + 1 + j) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, sum_range_add, ih,
        sum_range_succ (fun i => ∑ j ∈ range m, f (m * i + 1 + j)) n]
      have he : (∑ j ∈ range m, f (m * n + j + 1)) =
          ∑ j ∈ range m, f (m * n + 1 + j) :=
        sum_congr rfl fun j _ => by rw [Nat.add_right_comm]
      rw [he]
  have hI (n : ℕ) : (∑ k ∈ Icc 1 n, f k) = ∑ j ∈ range n, f (j + 1) := by
    rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    simp only [Nat.add_comm 1]
  rw [hI, ← show (256 : ℕ) * 64 = 16384 by decide]
  exact h 256 64

set_option maxHeartbeats 4000000 in
theorem order_sample : lk_order_sample := by
  unfold lk_order_sample
  dsimp only
  rw [show (10 : ℝ)^9 = productGrid by norm_num [productGrid],
    show (2 : ℕ)^17 = 131072 by decide, show (2 : ℕ)^14 = 16384 by decide]
  constructor
  · rw [sum_order_tiles, mul_sum]
    calc
      _ ≤ ∑ i ∈ range 64, ((checkedOrderMoments[i]?.getD (0, 0)).1 : ℝ) := by
        apply sum_le_sum
        intro i hi
        rw [← moments_eq i (mem_range.mp hi), Finset.mul_sum]
        simp only [OrderGrid.moments_get, Nat.cast_sum]
        exact sum_le_sum fun j hj => order_tile_upper checkedOrderBlocks_eq (mem_range.mp hi) (mem_range.mp hj)
      _ = _ := by rw [← Nat.cast_sum, moment_totals.1]; norm_num
  · rw [sum_order_tiles, mul_sum]
    calc
      _ ≤ ∑ i ∈ range 64, ((checkedOrderMoments[i]?.getD (0, 0)).2 : ℝ) := by
        apply sum_le_sum
        intro i hi
        rw [← moments_eq i (mem_range.mp hi), Finset.mul_sum]
        simp only [OrderGrid.moments_get, Nat.cast_sum, Nat.cast_mul]
        apply sum_le_sum
        intro j hj
        let k := 256 * i + 1 + j
        change (productGrid : ℝ) * ((k : ℝ) * orderSample 131072 k) ≤
          (k : ℝ) * ((orderTile checkedOrderBlocks i).get j : ℝ)
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left
          (order_tile_upper checkedOrderBlocks_eq (mem_range.mp hi) (mem_range.mp hj)) (Nat.cast_nonneg _)
      _ = _ := by rw [← Nat.cast_sum, moment_totals.2]; norm_num

end
end Goldbach.Linnik

end

section

namespace Goldbach.Linnik

open Finset
open scoped Classical
noncomputable section

set_option maxHeartbeats 4000000 in
private lemma telescope_Ico (g : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    (∑ i ∈ Ico a b, (g i - g (i + 1))) = g a - g b := by
  rw [sum_Ico_eq_sum_range]
  have h := Finset.sum_range_sub (fun i => g (a + i)) (b - a)
  simpa [Nat.add_assoc, Nat.add_sub_of_le hab, neg_sub] using congrArg Neg.neg h

set_option maxHeartbeats 4000000 in
private lemma log_remainder_step {i : ℕ} (hi : 0 < i) :
    Real.log i * ((1 : ℝ) / i - 1 / ((i : ℝ) + 1)) ≤
      (1 + Real.log i) / i - (1 + Real.log ((i : ℝ) + 1)) / ((i : ℝ) + 1) := by
  have hiR : (0 : ℝ) < i := Nat.cast_pos.mpr hi
  have hi1 : 0 < (i : ℝ) + 1 := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos hi1 hiR)
  rw [Real.log_div hi1.ne' hiR.ne'] at h
  have hh : ((i : ℝ) + 1) / (i : ℝ) - 1 = 1 / (i : ℝ) := by field_simp; ring
  rw [hh] at h
  have hmul := (le_div_iff₀ hiR).mp h
  field_simp [hiR, hi1]
  nlinarith

set_option maxHeartbeats 4000000 in
private lemma part_order_remainder (growth : lk_order_growth) (D : Finset ℕ)
    (hD : ∀ d ∈ D, eligible d) (T : ℕ) (hT : 2 ^ 14 ≤ T) :
    (∑ d ∈ D, hWeight d / (max T (ord d) : ℕ)) ≤
      12 * (1 + Real.log T) / T := by
  let m := max T (D.sup ord)
  have hTm : T ≤ m := le_max_left _ _
  have hm (d : ℕ) (hd : d ∈ D) : ord d ≤ m :=
    (le_sup (f := ord) hd).trans (le_max_right _ _)
  have hpref (i : ℕ) (hi : T ≤ i) :
      (∑ d ∈ D.filter (fun d => ord d ≤ i), hWeight d) ≤ 12 * Real.log i := by
    apply le_trans _ (growth i (hT.trans hi))
    unfold orderPref
    apply sum_le_sum_of_subset_of_nonneg
    · intro d hd
      obtain ⟨hd, ho⟩ := mem_filter.mp hd
      exact mem_filter.mpr ⟨mem_Icc.mpr (ord_le_index (hD d hd) ho), hD d hd, ho⟩
    · intro d _ _
      exact hWeight_nonneg d
  have hT0 : 0 < T := by omega
  let g : ℕ → ℝ := fun i => 1 / (i : ℝ)
  let G : ℕ → ℝ := fun i => (1 + Real.log i) / (i : ℝ)
  have he (d : ℕ) (hd : d ∈ D) :
      hWeight d / (max T (ord d) : ℕ) =
        (∑ i ∈ Ico T m, if ord d ≤ i then hWeight d * (g i - g (i + 1)) else 0) +
        hWeight d / (m : ℝ) := by
    have hfilter : (Ico T m).filter (fun i => ord d ≤ i) = Ico (max T (ord d)) m := by
      ext i
      simp only [mem_filter, mem_Ico, max_le_iff]
      tauto
    rw [← sum_filter, hfilter, ← mul_sum, telescope_Ico g (max_le hTm (hm d hd))]
    simp [g, div_eq_mul_inv, mul_sub]
  calc
    _ = ∑ i ∈ Ico T m, (∑ d ∈ D.filter (fun d => ord d ≤ i), hWeight d) *
        (g i - g (i + 1)) + (∑ d ∈ D, hWeight d) / (m : ℝ) := by
      rw [sum_congr rfl he, sum_add_distrib, sum_comm, Finset.sum_div]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [sum_mul, sum_filter]
    _ ≤ (∑ i ∈ Ico T m, 12 * (G i - G (i + 1))) + 12 * G m := by
      apply add_le_add
      · apply sum_le_sum
        intro i hi
        have hTi := (mem_Ico.mp hi).1
        have hi0 := hT0.trans_le hTi
        have hiR : (0 : ℝ) < i := Nat.cast_pos.mpr hi0
        calc
          _ ≤ 12 * Real.log i * (g i - g (i + 1)) := by
            apply mul_le_mul_of_nonneg_right (hpref i hTi)
            dsimp [g]
            push_cast
            exact sub_nonneg.mpr (one_div_le_one_div_of_le hiR (by linarith))
          _ ≤ _ := by
            rw [mul_assoc]
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            simpa [G, g] using log_remainder_step hi0
      · have hfull : D.filter (fun d => ord d ≤ m) = D := filter_true_of_mem hm
        have hmass := hpref m hTm
        rw [hfull] at hmass
        unfold G
        rw [← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        linarith
    _ = _ := by
      rw [← mul_sum, telescope_Ico G hTm]
      dsimp [G]
      ring

set_option maxHeartbeats 4000000 in
private lemma card_Icc_dvd (T o : ℕ) :
    ((Icc 1 T).filter (fun k => o ∣ k)).card = T / o := by
  have he : Icc 1 T = (range (T + 1)).filter (· ≠ 0) := by
    ext k
    simp only [mem_Icc, mem_filter, mem_range]
    omega
  rw [he, filter_filter]
  exact Nat.card_multiples' T o

set_option maxHeartbeats 4000000 in
private lemma order_inverse_le (T o : ℕ) (hT : 0 < T) (ho : 0 < o) :
    (1 : ℝ) / o ≤ ((T / o : ℕ) : ℝ) / T + 1 / (max T o : ℕ) := by
  have hT' : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have ho' : (0 : ℝ) < o := Nat.cast_pos.mpr ho
  by_cases h : o ≤ T
  · rw [max_eq_left h, ← add_div]
    have hd := Nat.div_add_mod T o
    have hr := Nat.mod_lt T ho
    have hle : T ≤ (T / o + 1) * o := by nlinarith
    rw [div_le_div_iff₀ ho' hT', one_mul]
    exact_mod_cast hle
  · rw [max_eq_right (by omega : T ≤ o)]
    exact le_add_of_nonneg_left (by positivity)

set_option maxHeartbeats 4000000 in
private lemma cesaro_le (T : ℕ) (growth : lk_order_growth) (hT : 2 ^ 14 ≤ T)
    (s : Finset ℕ) :
    (∑ d ∈ s, orderTerm d) ≤ (∑ k ∈ Icc 1 T, localMass (2 ^ k - 1)) / T +
      12 * (1 + Real.log T) / T := by
  let D := s.filter eligible
  have hD (d : ℕ) (hd : d ∈ D) : eligible d := (mem_filter.mp hd).2
  have hT0 : 0 < T := by omega
  have hcut : (∑ d ∈ s, orderTerm d) = ∑ d ∈ D, orderTerm d := by
    symm
    apply sum_subset (filter_subset _ _)
    intro d hd hnot
    have he : ¬eligible d := fun h => hnot (mem_filter.mpr ⟨hd, h⟩)
    simp [orderTerm, hWeight, he]
  have hswap : (∑ d ∈ D, hWeight d * ((T / ord d : ℕ) : ℝ)) =
      ∑ k ∈ Icc 1 T, (∑ d ∈ D.filter (fun d => ord d ∣ k), hWeight d) := by
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun d _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, card_Icc_dvd, mul_comm]
  have hterm (k : ℕ) (hk : k ∈ Icc 1 T) :
      (∑ d ∈ D.filter (fun d => ord d ∣ k), hWeight d) ≤ localMass (2 ^ k - 1) := by
    unfold localMass
    apply sum_le_sum_of_subset_of_nonneg _ (fun d _ _ => hWeight_nonneg d)
    intro d hd
    have hpos : 0 < (2 : ℕ) ^ k - 1 :=
      Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) (by have := (mem_Icc.mp hk).1; omega))
    exact Nat.mem_divisors.mpr ⟨ord_dvd_iff.mp (mem_filter.mp hd).2, hpos.ne'⟩
  calc
    _ = ∑ d ∈ D, orderTerm d := hcut
    _ ≤ ∑ d ∈ D, (hWeight d * ((T / ord d : ℕ) : ℝ) / T +
        hWeight d / (max T (ord d) : ℕ)) := by
      apply sum_le_sum
      intro d hd
      have H := mul_le_mul_of_nonneg_left (order_inverse_le T (ord d) hT0 (ord_pos (hD d hd).1))
        (hWeight_nonneg d)
      simpa [orderTerm, mul_add, mul_div_assoc, div_eq_mul_inv, mul_assoc] using H
    _ ≤ _ := by
      rw [sum_add_distrib, ← Finset.sum_div, hswap]
      apply add_le_add
      · exact div_le_div_of_nonneg_right (sum_le_sum hterm) (Nat.cast_nonneg _)
      · exact part_order_remainder growth D hD T hT

set_option maxHeartbeats 4000000 in
private lemma sample_missing_bound (k : ℕ) (hk : 1 ≤ k) (hkT : k ≤ 16384) :
    localMass (2 ^ k - 1) ≤ orderSample 131072 k * (1 + (k : ℝ) / (2228190 - 16384)) := by
  let n := 2 ^ k - 1
  let s := n.primeFactors.filter (2 < ·)
  let small := s.filter (· ≤ 131072)
  let large := s.filter (fun p => ¬p ≤ 131072)
  have hn : 0 < n := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) (by omega))
  have hs : small = (Icc 3 131072).filter (fun p => p.Prime ∧ ord p ∣ k) := by
    ext p
    simp only [small, s, mem_filter, mem_Icc, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨⟨hp, hd, _⟩, h₂⟩, hP⟩
      exact ⟨⟨h₂, hP⟩, hp, ord_dvd_iff.mpr hd⟩
    · rintro ⟨⟨h₃, hP⟩, hp, hd⟩
      exact ⟨⟨⟨hp, ord_dvd_iff.mp hd, hn.ne'⟩, h₃⟩, hP⟩
  have hlarge p (hp : p ∈ large) : p ∈ n.primeFactors ∧ 131072 < p := by
    obtain ⟨hp, hp'⟩ := mem_filter.mp hp
    exact ⟨(mem_filter.mp hp).1, lt_of_not_ge hp'⟩
  have hcard := prime_count_log_le (s := large) hn.ne' (fun p hp => (hlarge p hp).1)
    (show (0 : ℝ) < 131072 by norm_num)
    (fun p hp => by exact_mod_cast (hlarge p hp).2.le)
  have hlog : Real.log n ≤ (k : ℝ) * Real.log 2 := by
    calc
      _ ≤ Real.log (((2 : ℕ) ^ k : ℕ) : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr hn) (by exact_mod_cast Nat.sub_le _ _)
      _ = _ := by simp [Real.log_pow]
  have hlogP : Real.log 131072 = 17 * Real.log 2 := by
    rw [show (131072 : ℝ) = (2 : ℝ) ^ (17 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hcard' : (large.card : ℝ) ≤ (k : ℝ) / 17 := by
    rw [hlogP] at hcard
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 17)).mpr
    have h : (large.card : ℝ) * 17 * Real.log 2 ≤ (k : ℝ) * Real.log 2 := by
      simpa only [mul_assoc] using hcard.trans hlog
    exact le_of_mul_le_mul_right h (Real.log_pos (by norm_num))
  have hl : (∏ p ∈ large, (1 + 1 / ((p : ℝ) - 2))) ≤ Real.exp ((k : ℝ) / 2228190) := by
    refine (prod_one_add_le_exp _ _ ?_).trans (Real.exp_le_exp.mpr ?_)
    · intro p hp
      have hp' : (131072 : ℝ) < p := by exact_mod_cast (hlarge p hp).2
      exact div_nonneg zero_le_one (by linarith)
    · calc
        _ ≤ ∑ _p ∈ large, (1 : ℝ) / 131070 := by
          apply sum_le_sum
          intro p hp
          have hp' : (131072 : ℝ) < p := by exact_mod_cast (hlarge p hp).2
          exact one_div_le_one_div_of_le (by norm_num) (by linarith)
        _ = (large.card : ℝ) * (1 / 131070) := by simp
        _ ≤ (k : ℝ) / 17 * (1 / 131070) :=
          mul_le_mul_of_nonneg_right hcard' (by norm_num)
        _ = _ := by ring
  have hkR : (k : ℝ) ≤ 16384 := by exact_mod_cast hkT
  have hExp : Real.exp ((k : ℝ) / 2228190) ≤ 1 + (k : ℝ) / (2228190 - 16384) := by
    refine (Real.exp_bound_div_one_sub_of_interval (x := (k : ℝ) / 2228190)
      (by positivity) (by linarith)).trans ?_
    have hpos : 0 < (2228190 : ℝ) - k := by linarith
    calc
      _ = 1 + (k : ℝ) / (2228190 - k) := by
        field_simp [show (1 : ℝ) - k / 2228190 ≠ 0 by linarith, hpos.ne']
        ring
      _ ≤ _ := by
        refine add_le_add le_rfl ?_
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg k)
          (by norm_num : (0 : ℝ) < 2228190 - 16384) (by linarith)
  calc
    localMass n = ∏ p ∈ s, (1 + 1 / ((p : ℝ) - 2)) := by
      unfold localMass hWeight
      rw [← sum_filter, sum_squarefree_divisors _ hn.ne']
    _ = (∏ p ∈ small, (1 + 1 / ((p : ℝ) - 2))) *
        ∏ p ∈ large, (1 + 1 / ((p : ℝ) - 2)) :=
      (prod_filter_mul_prod_filter_not s (· ≤ 131072) _).symm
    _ ≤ _ := by
      rw [hs]
      change orderSample 131072 k * _ ≤ _
      apply mul_le_mul_of_nonneg_left (hl.trans hExp)
      unfold orderSample
      apply prod_nonneg
      intro p hp
      have hp' : (3 : ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).1
      exact add_nonneg zero_le_one (div_nonneg zero_le_one (by linarith))

set_option maxHeartbeats 4000000 in
theorem order_sum_of_bounds (growth : lk_order_growth) (sample : lk_order_sample) :
    lk_order_sum := by
  let I := Icc 1 (16384 : ℕ)
  let U := orderSample 131072
  let B : ℝ := 31726406582170 / (10^9 * 16384) +
    259964609693760739 / (10^9 * 16384 * (2228190 - 16384)) +
      12 * (1 + 14 * (694 / 1000)) / 16384
  have hB : B < 1952 / 1000 := by norm_num [B]
  change 10^9 * (∑ k ∈ I, U k) ≤ 31726406582170 ∧
    10^9 * (∑ k ∈ I, (k : ℝ) * U k) ≤ 259964609693760739 at sample
  have hfinite : ∀ s : Finset ℕ, (∑ d ∈ s, orderTerm d) ≤ B := by
    intro s
    refine (cesaro_le 16384 growth (by decide) s).trans ?_
    change (∑ k ∈ I, localMass (2 ^ k - 1)) / (16384 : ℝ) +
      12 * (1 + Real.log (16384 : ℝ)) / 16384 ≤ B
    have hL := sum_le_sum (s := I) fun k hk =>
      sample_missing_bound k (mem_Icc.mp hk).1 (mem_Icc.mp hk).2
    change (∑ k ∈ I, localMass (2 ^ k - 1)) ≤
      ∑ k ∈ I, U k * (1 + (k : ℝ) / (2228190 - 16384)) at hL
    have he (k : ℕ) : U k * (1 + (k : ℝ) / (2228190 - 16384)) =
        U k + (k : ℝ) * U k / (2228190 - 16384) := by ring
    simp only [he, sum_add_distrib, ← Finset.sum_div] at hL
    have hlog : Real.log (16384 : ℝ) = 14 * Real.log 2 := by
      rw [show (16384 : ℝ) = (2 : ℝ) ^ (14 : ℕ) by norm_num, Real.log_pow]
      norm_num
    rw [hlog]
    dsimp only [B]
    apply add_le_add
    · apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 16384)).mpr
      norm_num at sample hL ⊢
      linarith [sample.1, sample.2]
    · linarith [log_two_upper]
  exact ⟨summable_of_sum_le orderTerm_nonneg hfinite,
    (Real.tsum_le_of_sum_le orderTerm_nonneg hfinite).trans_lt hB⟩

end
end Goldbach.Linnik

end


section
namespace Goldbach
open Finset
open scoped Classical
set_option maxHeartbeats 4000000 in
private lemma cube_le_pred_pow_four {p : ℕ} (hp : 5 ≤ p) : p ^ 3 ≤ (p - 1) ^ 4 := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 5 := ⟨p - 5, by omega⟩
  have h : m + 5 - 1 = m + 4 := by omega
  rw [h]
  calc (m + 5) ^ 3 ≤ (m + 5) ^ 3 + (m ^ 4 + 15 * m ^ 3 + 81 * m ^ 2 + 181 * m + 131) :=
        Nat.le_add_right _ _
    _ = (m + 4) ^ 4 := by ring

set_option maxHeartbeats 4000000 in
private lemma cube_le_totient_pow_four_of_coprime_six :
    ∀ m : ℕ, ¬ 2 ∣ m → ¬ 3 ∣ m → m ^ 3 ≤ Nat.totient m ^ 4 := by
  intro m
  induction m using Nat.recOnPrimePow with
  | zero => intro h2 _; exact absurd (dvd_zero 2) h2
  | one => intro _ _; simp
  | prime_pow_mul a p n hp hpa hn ih =>
    intro h2 h3
    have ha2 : ¬ 2 ∣ a := fun h => h2 (dvd_mul_of_dvd_right h _)
    have ha3 : ¬ 3 ∣ a := fun h => h3 (dvd_mul_of_dvd_right h _)
    have hppn : p ∣ p ^ n * a := dvd_mul_of_dvd_left (dvd_pow_self p hn.ne') a
    have hp2 : p ≠ 2 := by rintro rfl; exact h2 hppn
    have hp3 : p ≠ 3 := by rintro rfl; exact h3 hppn
    have hp4 : p ≠ 4 := by rintro rfl; exact absurd hp (by norm_num)
    have hp5 : 5 ≤ p := by
      have h2' := hp.two_le
      omega
    have hcop : Nat.Coprime (p ^ n) a :=
      Nat.Coprime.pow_left n ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpa)
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [Nat.totient_mul hcop, Nat.totient_prime_pow_succ hp]
    have h1 := ih ha2 ha3
    have h5 := cube_le_pred_pow_four hp5
    have hpk : (p ^ (k + 1)) ^ 3 ≤ (p ^ k) ^ 4 * p ^ 3 := by
      have e : (p ^ (k + 1)) ^ 3 = (p ^ k) ^ 3 * p ^ 3 := by ring
      rw [e]
      exact Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (pow_pos hp.pos k) (by norm_num))
    calc (p ^ (k + 1) * a) ^ 3 = (p ^ (k + 1)) ^ 3 * a ^ 3 := by ring
      _ ≤ ((p ^ k) ^ 4 * p ^ 3) * a ^ 3 := Nat.mul_le_mul_right _ hpk
      _ ≤ ((p ^ k) ^ 4 * (p - 1) ^ 4) * Nat.totient a ^ 4 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ h5) h1
      _ = (p ^ k * (p - 1) * Nat.totient a) ^ 4 := by ring

set_option maxHeartbeats 4000000 in
private lemma totient_two_pow (a : ℕ) : (2 ^ a) ^ 3 ≤ 8 * Nat.totient (2 ^ a) ^ 4 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  · obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
    rw [Nat.totient_prime_pow_succ Nat.prime_two]
    have h : (2 ^ k) ^ 3 ≤ (2 ^ k) ^ 4 :=
      Nat.pow_le_pow_right (pow_pos (by norm_num) k) (by norm_num)
    have e : (2 : ℕ) - 1 = 1 := rfl
    rw [e]
    calc (2 ^ (k + 1)) ^ 3 = 8 * (2 ^ k) ^ 3 := by ring
      _ ≤ 8 * (2 ^ k) ^ 4 := Nat.mul_le_mul_left 8 h
      _ = 8 * (2 ^ k * 1) ^ 4 := by ring

set_option maxHeartbeats 4000000 in
private lemma totient_three_pow (b : ℕ) :
    16 * (3 ^ b) ^ 3 ≤ 27 * Nat.totient (3 ^ b) ^ 4 := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  · obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
    rw [Nat.totient_prime_pow_succ Nat.prime_three]
    have h : (3 ^ k) ^ 3 ≤ (3 ^ k) ^ 4 :=
      Nat.pow_le_pow_right (pow_pos (by norm_num) k) (by norm_num)
    have e : (3 : ℕ) - 1 = 2 := rfl
    rw [e]
    calc 16 * (3 ^ (k + 1)) ^ 3 = 432 * (3 ^ k) ^ 3 := by ring
      _ ≤ 432 * (3 ^ k) ^ 4 := Nat.mul_le_mul_left 432 h
      _ = 27 * (3 ^ k * 2) ^ 4 := by ring

set_option maxHeartbeats 4000000 in
private lemma cube_le_totient_pow_four (q : ℕ) (hq : 1 ≤ q) :
    q ^ 3 ≤ 16 * Nat.totient q ^ 4 := by
  obtain ⟨a, q1, hq1, rfl⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (by omega : q ≠ 0) 2 (by norm_num)
  have hq1' : q1 ≠ 0 := by
    rintro rfl
    simp at hq
  obtain ⟨b, m, hm3, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hq1' 3 (by norm_num)
  have hm2 : ¬ 2 ∣ m := fun h => hq1 (dvd_mul_of_dvd_right h _)
  have hc2m : Nat.Coprime 2 m := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hm2
  have hc3m : Nat.Coprime 3 m := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hm3
  have hc23 : Nat.Coprime 2 3 := by norm_num
  have hc1 : Nat.Coprime (2 ^ a) (3 ^ b * m) :=
    Nat.Coprime.pow_left a (Nat.Coprime.mul_right (Nat.Coprime.pow_right b hc23) hc2m)
  have hc2 : Nat.Coprime (3 ^ b) m := Nat.Coprime.pow_left b hc3m
  rw [Nat.totient_mul hc1, Nat.totient_mul hc2]
  have h2 := totient_two_pow a
  have h3 := totient_three_pow b
  have hm := cube_le_totient_pow_four_of_coprime_six m hm2 hm3
  have key : 16 * (2 ^ a * (3 ^ b * m)) ^ 3 ≤
      216 * (Nat.totient (2 ^ a) * (Nat.totient (3 ^ b) * Nat.totient m)) ^ 4 := by
    calc 16 * (2 ^ a * (3 ^ b * m)) ^ 3
        = (2 ^ a) ^ 3 * (16 * (3 ^ b) ^ 3) * m ^ 3 := by ring
      _ ≤ (8 * Nat.totient (2 ^ a) ^ 4) * (27 * Nat.totient (3 ^ b) ^ 4) *
            Nat.totient m ^ 4 := Nat.mul_le_mul (Nat.mul_le_mul h2 h3) hm
      _ = 216 * (Nat.totient (2 ^ a) * (Nat.totient (3 ^ b) * Nat.totient m)) ^ 4 := by ring
  generalize (2 ^ a * (3 ^ b * m)) ^ 3 = X at key ⊢
  generalize (Nat.totient (2 ^ a) * (Nat.totient (3 ^ b) * Nat.totient m)) ^ 4 = Y at key ⊢
  omega

set_option maxHeartbeats 4000000 in
theorem totientLowerBound : TotientLowerBound := by
  intro q hq
  have hnat := cube_le_totient_pow_four q hq
  have hreal : (q : ℝ) ^ 3 ≤ (2 * (Nat.totient q : ℝ)) ^ 4 := by
    have h : ((q ^ 3 : ℕ) : ℝ) ≤ ((16 * Nat.totient q ^ 4 : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    push_cast at h
    calc (q : ℝ) ^ 3 ≤ 16 * (Nat.totient q : ℝ) ^ 4 := h
      _ = (2 * (Nat.totient q : ℝ)) ^ 4 := by ring
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have h34 : ((q : ℝ) ^ (3 / 4 : ℝ)) ^ 4 = (q : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0, ← Real.rpow_natCast]
    congr 1
    norm_num
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
  rw [h34]
  exact hreal

end Goldbach
end


section

namespace Goldbach.Linnik

open Finset
open scoped Classical ArithmeticFunction.Moebius
noncomputable section

set_option maxHeartbeats 4000000 in
def singularCoeff (n q : ℕ) : ℝ :=
  ((μ q : ℤ) : ℝ)^2 * (ramanujanInt q n : ℝ) / (q.totient : ℝ)^2

set_option maxHeartbeats 4000000 in
@[simp] lemma singularCoeff_zero (n : ℕ) : singularCoeff n 0 = 0 := by
  simp [singularCoeff]

set_option maxHeartbeats 4000000 in
@[simp] lemma singularCoeff_one (n : ℕ) : singularCoeff n 1 = 1 := by
  simp [singularCoeff, ramanujanInt]

set_option maxHeartbeats 4000000 in
private lemma singularCoeff_of_not_squarefree {n q : ℕ} (hq : ¬Squarefree q) :
    singularCoeff n q = 0 := by
  simp [singularCoeff, hq]


set_option maxHeartbeats 4000000 in
private lemma totient_eq_prime_prod_aux {q : ℕ} (hq : Squarefree q) :
    (q.totient : ℝ) = ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) := by
  have h1 : q.totient = ∏ p ∈ q.primeFactors, (p - 1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hq,
      Nat.div_self (Nat.pos_of_ne_zero hq.ne_zero), one_mul]
  rw [h1, Nat.cast_prod]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]

set_option maxHeartbeats 4000000 in
private lemma singularCoeff_gcd {n q : ℕ} (hq : Squarefree q) :
    let d := q.gcd n
    let r := q / d
    singularCoeff n q =
      (d.totient : ℝ)⁻¹ * (((μ r : ℤ) : ℝ) * ((r.totient : ℝ)^2)⁻¹) := by
  dsimp only
  set d := q.gcd n
  set r := q / d
  have hq' : d * r = q := Nat.mul_div_cancel' (Nat.gcd_dvd_left q n)
  have hsq : Squarefree (d * r) := hq' ▸ hq
  obtain ⟨hcop, hdsq, hrsq⟩ := Nat.squarefree_mul_iff.mp hsq
  have hrd : Nat.Coprime r n := Nat.coprime_div_gcd_of_squarefree hq
  have hd (p : ℕ) (hp : p ∈ d.primeFactors) : p ∣ n :=
    (Nat.dvd_of_mem_primeFactors hp).trans (Nat.gcd_dvd_right q n)
  have hr (p : ℕ) (hp : p ∈ r.primeFactors) : ¬p ∣ n := by
    have hcop' := hrd.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp)
    exact (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mp hcop'
  have hram : (ramanujanInt q n : ℝ) = (d.totient : ℝ) * ((μ r : ℤ) : ℝ) := by
    have hcr : ramanujanInt q n = Conjectures.Goldbach.LinnikK3GrhModelAndPairEnergy.cRam q n := rfl
    rw [hcr, Conjectures.Goldbach.LinnikK3GrhModelAndPairEnergy.cRam_eq_prod_of_squarefree hq n, Int.cast_prod]
    have hpf := hcop.primeFactors_mul
    rw [hq'] at hpf
    rw [hpf, Finset.prod_union hcop.disjoint_primeFactors]
    congr 1
    · rw [totient_eq_prime_prod_aux hdsq]
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [if_pos (hd p hp)]
      push_cast
      rfl
    · rw [← ArithmeticFunction.isMultiplicative_moebius.prod_primeFactors hrsq, Int.cast_prod]
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [if_neg (hr p hp), ArithmeticFunction.moebius_apply_prime (Nat.prime_of_mem_primeFactors hp)]
  unfold singularCoeff
  have hmq : ((μ q : ℤ) : ℝ) ^ 2 = 1 := by
    rw [ArithmeticFunction.moebius_apply_of_squarefree hq]
    push_cast
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have htotq : (q.totient : ℝ) = (d.totient : ℝ) * (r.totient : ℝ) := by
    rw [← hq', Nat.totient_mul hcop, Nat.cast_mul]
  have hd0 : (d.totient : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hdsq.ne_zero)).ne'
  have hr0 : (r.totient : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hrsq.ne_zero)).ne'
  rw [hmq, one_mul, hram, htotq]
  field_simp [hd0, hr0]


set_option maxHeartbeats 4000000 in
private def primeCoeff (n p : ℕ) : ℝ :=
  if p ∣ n then (p.totient : ℝ)⁻¹ else -((p.totient : ℝ)^2)⁻¹

set_option maxHeartbeats 4000000 in
private lemma totient_eq_prime_prod {q : ℕ} (hq : Squarefree q) :
    (q.totient : ℝ) = ∏ p ∈ q.primeFactors, (p.totient : ℝ) := by
  rw [← Nat.cast_prod]
  congr 1
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hq,
    Nat.div_self (Nat.pos_of_ne_zero hq.ne_zero), one_mul]
  exact prod_congr rfl fun p hp => (Nat.totient_prime (Nat.prime_of_mem_primeFactors hp)).symm

set_option maxHeartbeats 4000000 in
private lemma singularCoeff_prime_prod {n q : ℕ} (hn : n ≠ 0) (hq : Squarefree q) :
    singularCoeff n q = ∏ p ∈ q.primeFactors, primeCoeff n p := by
  let d := q.gcd n
  let r := q / d
  have hq' : d * r = q := Nat.mul_div_cancel' (Nat.gcd_dvd_left q n)
  have hsq : Squarefree (d * r) := hq' ▸ hq
  obtain ⟨hcop, hdsq, hrsq⟩ := Nat.squarefree_mul_iff.mp hsq
  have hrd : Nat.Coprime r n := Nat.coprime_div_gcd_of_squarefree hq
  have hd (p : ℕ) (hp : p ∈ d.primeFactors) : p ∣ n :=
    (Nat.dvd_of_mem_primeFactors hp).trans (Nat.gcd_dvd_right q n)
  have hr (p : ℕ) (hp : p ∈ r.primeFactors) : ¬p ∣ n := by
    have hcop' := hrd.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp)
    exact (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mp hcop'
  rw [singularCoeff_gcd hq]
  change (d.totient : ℝ)⁻¹ * (((μ r : ℤ) : ℝ) * ((r.totient : ℝ)^2)⁻¹) = _
  have hpf := hcop.primeFactors_mul
  rw [hq'] at hpf
  rw [hpf, prod_union hcop.disjoint_primeFactors]
  have hdprod : (∏ p ∈ d.primeFactors, primeCoeff n p) = (d.totient : ℝ)⁻¹ := by
    rw [totient_eq_prime_prod hdsq, ← prod_inv_distrib]
    exact prod_congr rfl fun p hp => if_pos (hd p hp)
  have hrprod : (∏ p ∈ r.primeFactors, primeCoeff n p) =
      ((μ r : ℤ) : ℝ) * ((r.totient : ℝ)^2)⁻¹ := by
    rw [← ArithmeticFunction.isMultiplicative_moebius.prod_primeFactors hrsq, Int.cast_prod,
      totient_eq_prime_prod hrsq, ← prod_pow, ← prod_inv_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun p hp => ?_
    rw [primeCoeff, if_neg (hr p hp),
      ArithmeticFunction.moebius_apply_prime (Nat.prime_of_mem_primeFactors hp)]
    simp
  rw [hdprod, hrprod]

set_option maxHeartbeats 4000000 in
private lemma singularCoeff_mul {n a b : ℕ} (hn : n ≠ 0) (h : a.Coprime b) :
    singularCoeff n (a * b) = singularCoeff n a * singularCoeff n b := by
  by_cases ha : Squarefree a
  · by_cases hb : Squarefree b
    · have hab := Nat.squarefree_mul_iff.mpr ⟨h, ha, hb⟩
      rw [singularCoeff_prime_prod hn hab, singularCoeff_prime_prod hn ha,
        singularCoeff_prime_prod hn hb, h.primeFactors_mul, prod_union h.disjoint_primeFactors]
    · have hab : ¬Squarefree (a * b) := fun hh => hb (Nat.squarefree_mul_iff.mp hh).2.2
      simp [singularCoeff_of_not_squarefree hab, singularCoeff_of_not_squarefree hb]
  · have hab : ¬Squarefree (a * b) := fun hh => ha (Nat.squarefree_mul_iff.mp hh).2.1
    simp [singularCoeff_of_not_squarefree hab, singularCoeff_of_not_squarefree ha]

set_option maxHeartbeats 4000000 in
private lemma singularCoeff_prime {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) :
    singularCoeff n p = primeCoeff n p := by
  rw [singularCoeff_prime_prod hn hp.squarefree, hp.primeFactors, prod_singleton]

set_option maxHeartbeats 4000000 in
private lemma primePower_sum {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) :
    (∑' j : ℕ, singularCoeff n (p ^ j)) = 1 + primeCoeff n p := by
  calc
    _ = ∑ j ∈ ({0, 1} : Finset ℕ), singularCoeff n (p ^ j) := by
      apply tsum_eq_sum
      intro j hj
      have hj' : 1 < j := by simp at hj; omega
      apply singularCoeff_of_not_squarefree
      rw [Nat.squarefree_pow_iff hp.ne_one (by omega : j ≠ 0)]
      omega
    _ = _ := by simp [singularCoeff_prime hn hp]

set_option maxHeartbeats 4000000 in
private def finiteCorrection (n p : ℕ) : ℝ :=
  if p ∈ n.primeFactors then
    if p = 2 then 2 else ((p : ℝ) - 1) / ((p : ℝ) - 2)
  else 1

set_option maxHeartbeats 4000000 in
private lemma prod_finiteCorrection {n : ℕ} (hn : n ≠ 0) (he : Even n) :
    (∏ p ∈ n.primeFactors, finiteCorrection n p) = 2 * shiftFactor n := by
  have h2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, he.two_dvd, hn⟩
  rw [← prod_erase_mul _ _ h2, mul_comm]
  have h2prod : finiteCorrection n 2 = 2 := by simp [finiteCorrection, h2]
  rw [h2prod, shiftFactor]
  congr 1
  have heq : n.primeFactors.erase 2 = n.primeFactors.filter (2 < ·) := by
    ext p
    simp only [mem_erase, mem_filter]
    constructor
    · rintro ⟨hp', hp⟩
      exact ⟨hp, lt_of_le_of_ne (Nat.prime_of_mem_primeFactors hp).two_le hp'.symm⟩
    · rintro ⟨hp, hp'⟩
      exact ⟨hp'.ne', hp⟩
  rw [heq]
  exact prod_congr rfl fun p hp => by
    obtain ⟨hmem, hp'⟩ := mem_filter.mp hp
    simp [finiteCorrection, hmem, hp'.ne']

set_option maxHeartbeats 4000000 in
private lemma local_euler_factor {n : ℕ} (hn : n ≠ 0) (he : Even n) (p : ℕ) :
    Set.mulIndicator {p | p.Prime} (fun p => ∑' j : ℕ, singularCoeff n (p ^ j)) p =
      twinFactor p * finiteCorrection n p := by
  by_cases hp : p.Prime
  · rw [Set.mulIndicator_of_mem (show p ∈ {p : ℕ | p.Prime} from hp), primePower_sum hn hp]
    by_cases h2 : p = 2
    · subst p
      have hmem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, he.two_dvd, hn⟩
      norm_num [primeCoeff, twinFactor, finiteCorrection, he.two_dvd, hmem]
    · have hp2 : 2 < p := lt_of_le_of_ne hp.two_le (fun h => h2 h.symm)
      have hpR : (2 : ℝ) < p := by exact_mod_cast hp2
      have hc : (p.totient : ℝ) = (p : ℝ) - 1 := by
        rw [Nat.totient_prime hp, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
      rw [twinFactor, if_pos ⟨hp, hp2⟩, primeCoeff, hc]
      by_cases hd : p ∣ n
      · have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩
        simp only [hd, if_true, finiteCorrection, hmem, if_false, h2]
        field_simp [show (p : ℝ) - 1 ≠ 0 by linarith, show (p : ℝ) - 2 ≠ 0 by linarith]
        ring
      · have hmem : p ∉ n.primeFactors := fun h => hd (Nat.dvd_of_mem_primeFactors h)
        simp [finiteCorrection, hd, hmem, one_div, sub_eq_add_neg]
  · have hmem : p ∉ n.primeFactors := fun h => hp (Nat.prime_of_mem_primeFactors h)
    rw [Set.mulIndicator_of_notMem (s := {p : ℕ | p.Prime}) hp]
    simp [twinFactor, finiteCorrection, hp, hmem]

set_option maxHeartbeats 4000000 in
theorem singularCoeff_tsum_eq_series (twin : lk_twin) {n : ℕ} (hn : 0 < n) (he : Even n)
    (hs : Summable (fun q => ‖singularCoeff n q‖)) :
    (∑' q : ℕ, singularCoeff n q) = series n := by
  have hEuler := EulerProduct.eulerProduct_hasProd_mulIndicator (singularCoeff_one n)
    (fun {_ _} h => singularCoeff_mul hn.ne' h) hs (singularCoeff_zero n)
  have hF : HasProd (finiteCorrection n) (∏ p ∈ n.primeFactors, finiteCorrection n p) :=
    hasProd_prod_of_ne_finset_one (s := n.primeFactors)
    (f := finiteCorrection n) (fun p hp => if_neg hp)
  have hprod : HasProd (fun p => twinFactor p * finiteCorrection n p)
      (C₂ * ∏ p ∈ n.primeFactors, finiteCorrection n p) := twin.1.hasProd.mul hF
  have htarget : C₂ * (∏ p ∈ n.primeFactors, finiteCorrection n p) = series n := by
    rw [prod_finiteCorrection hn.ne' he, series, if_pos ⟨hn, he⟩, localMass_eq_shiftFactor hn.ne']
    ring
  rw [htarget] at hprod
  exact HasProd.unique hEuler (hprod.congr_fun (local_euler_factor hn.ne' he))

set_option maxHeartbeats 4000000 in
private lemma totient_inv_le {q : ℕ} (hq : 0 < q) :
    (q.totient : ℝ)⁻¹ ≤ 2 * (q : ℝ) ^ (-(3 / 4 : ℝ)) := by
  have h := totientLowerBound q hq
  have hφ : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hr : 0 < (q : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hq) _
  rw [Real.rpow_neg (Nat.cast_nonneg q), ← div_eq_mul_inv, inv_eq_one_div]
  apply (div_le_div_iff₀ hφ hr).mpr
  linarith

set_option maxHeartbeats 4000000 in
private lemma weighted_norm_bound {n q : ℕ} (hq : Squarefree q) :
    ‖singularCoeff n q‖ * (q : ℝ) ^ (1 / 4 : ℝ) ≤
      8 * ((q / q.gcd n : ℕ) : ℝ) ^ (-(5 / 4 : ℝ)) := by
  let d := q.gcd n
  let r := q / d
  have hq' : d * r = q := Nat.mul_div_cancel' (Nat.gcd_dvd_left q n)
  have hd : 0 < d := Nat.pos_of_ne_zero (left_ne_zero_of_mul (hq' ▸ hq.ne_zero))
  have hr : 0 < r := Nat.pos_of_ne_zero (right_ne_zero_of_mul (hq' ▸ hq.ne_zero))
  have hdR : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hrR : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hμ : |((μ r : ℤ) : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := r)
  have hrsq : |((μ r : ℤ) : ℝ)| * ((r.totient : ℝ)⁻¹)^2 ≤
      (2 * (r : ℝ) ^ (-(3 / 4 : ℝ))) ^ 2 := by
    refine (mul_le_mul_of_nonneg_right hμ (sq_nonneg _)).trans ?_
    rw [one_mul]
    exact pow_le_pow_left₀ (by positivity) (totient_inv_le hr) 2
  rw [singularCoeff_gcd hq, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (d.totient : ℝ)⁻¹),
    abs_of_nonneg (by positivity : 0 ≤ ((r.totient : ℝ)^2)⁻¹), ← inv_pow]
  change (d.totient : ℝ)⁻¹ * (|((μ r : ℤ) : ℝ)| * ((r.totient : ℝ)⁻¹)^2) *
      (q : ℝ) ^ (1 / 4 : ℝ) ≤ _
  calc
    _ ≤ (2 * (d : ℝ) ^ (-(3 / 4 : ℝ))) * (2 * (r : ℝ) ^ (-(3 / 4 : ℝ)))^2 *
        (q : ℝ) ^ (1 / 4 : ℝ) := by
      gcongr
      · exact totient_inv_le hd
    _ = 8 * (d : ℝ) ^ (-(1 / 2 : ℝ)) * (r : ℝ) ^ (-(5 / 4 : ℝ)) := by
      nth_rw 1 [← hq']
      have hrpow : ((r : ℝ) ^ (-(3 / 4 : ℝ))) ^ (2 : ℕ) = (r : ℝ) ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hrR.le]
        norm_num
      rw [Nat.cast_mul, Real.mul_rpow hdR.le hrR.le, mul_pow, hrpow]
      calc
        _ = 8 * ((d : ℝ) ^ (-(3 / 4 : ℝ)) * (d : ℝ) ^ (1 / 4 : ℝ)) *
            ((r : ℝ) ^ (-(3 / 2 : ℝ)) * (r : ℝ) ^ (1 / 4 : ℝ)) := by ring
        _ = _ := by
          rw [← Real.rpow_add hdR, ← Real.rpow_add hrR]
          norm_num
    _ ≤ _ := by
      have hle : (d : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (1 : ℝ) :=
        Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hd) (by norm_num)
      calc
        _ ≤ 8 * 1 * (r : ℝ) ^ (-(5 / 4 : ℝ)) := by gcongr
        _ = _ := by simp [r, d]

set_option maxHeartbeats 4000000 in
private def seriesTailConstant : ℝ := 8 * ∑' j : ℕ, (j : ℝ) ^ (-(5 / 4 : ℝ))

set_option maxHeartbeats 4000000 in
private lemma tailConstant_nonneg : 0 ≤ seriesTailConstant :=
  mul_nonneg (by norm_num) (tsum_nonneg fun j => Real.rpow_nonneg (Nat.cast_nonneg j) _)

set_option maxHeartbeats 4000000 in
private lemma weighted_sums_le {n : ℕ} (hn : 0 < n) (s : Finset ℕ) :
    (∑ q ∈ s, ‖singularCoeff n q‖ * (q : ℝ) ^ (1 / 4 : ℝ)) ≤
      seriesTailConstant * (n.divisors.card : ℝ) := by
  let D := s.filter Squarefree
  let R := D.sup id + 1
  let g : ℕ → ℕ × ℕ := fun q => (q.gcd n, q / q.gcd n)
  let f : ℕ → ℝ := fun r => 8 * (r : ℝ) ^ (-(5 / 4 : ℝ))
  have hg (q : ℕ) : (g q).1 * (g q).2 = q := Nat.mul_div_cancel' (Nat.gcd_dvd_left q n)
  have hsub : D.image g ⊆ n.divisors ×ˢ range R := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hx
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right q n, hn.ne'⟩,
      mem_range.mpr ((Nat.div_le_self _ _).trans_lt (Nat.lt_succ_of_le (le_sup (f := id) hq)))⟩
  have hf (r : ℕ) : 0 ≤ f r := mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hs : Summable f := (Real.summable_nat_rpow.mpr (by norm_num : -(5 / 4 : ℝ) < -1)).mul_left 8
  calc
    _ = ∑ q ∈ D, ‖singularCoeff n q‖ * (q : ℝ) ^ (1 / 4 : ℝ) := by
      symm
      apply sum_subset (filter_subset _ _)
      intro q hq hq'
      have hnq : ¬Squarefree q := fun h => hq' (mem_filter.mpr ⟨hq, h⟩)
      simp [singularCoeff_of_not_squarefree hnq]
    _ ≤ ∑ q ∈ D, f (g q).2 := sum_le_sum fun q hq => weighted_norm_bound (mem_filter.mp hq).2
    _ = ∑ x ∈ D.image g, f x.2 := by
      rw [sum_image]
      intro q _ q' _ h
      rw [← hg q, ← hg q', h]
    _ ≤ ∑ x ∈ n.divisors ×ˢ range R, f x.2 :=
      sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hf p.2)
    _ = (n.divisors.card : ℝ) * (∑ r ∈ range R, f r) := by
      rw [sum_product]
      simp only [sum_const, nsmul_eq_mul]
    _ ≤ (n.divisors.card : ℝ) * ∑' r, f r :=
      mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ (fun j _ => hf j)) (Nat.cast_nonneg _)
    _ = _ := by
      rw [seriesTailConstant, show (∑' r, f r) = 8 * ∑' j : ℕ, (j : ℝ) ^ (-(5 / 4 : ℝ)) from
        tsum_mul_left]
      ring

set_option maxHeartbeats 4000000 in
lemma singular_uniform_bound (twin : lk_twin) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n R : ℕ, 0 < n → Even n → 0 < R →
      |singularTrunc R n - series n| ≤ K * (n.divisors.card : ℝ) / (R : ℝ) ^ (1 / 4 : ℝ) := by
  refine ⟨seriesTailConstant, tailConstant_nonneg, fun n R hn he hR => ?_⟩
  let f : ℕ → ℝ := singularCoeff n
  let g : ℕ → ℝ := fun q => ‖f q‖ * (q : ℝ) ^ (1 / 4 : ℝ)
  have hg (q : ℕ) : 0 ≤ g q := mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hgs : Summable g := summable_of_sum_le hg (weighted_sums_le hn)
  have hgB : (∑' q, g q) ≤ seriesTailConstant * (n.divisors.card : ℝ) :=
    hgs.tsum_le_of_sum_le (weighted_sums_le hn)
  have hs : Summable (fun q => ‖f q‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hgs
    intro q
    rcases q.eq_zero_or_pos with rfl | hq
    · simp [f, g]
    · exact le_mul_of_one_le_right (norm_nonneg _)
        (Real.one_le_rpow (by exact_mod_cast hq) (by norm_num))
  have hsum := singularCoeff_tsum_eq_series twin hn he hs
  have htrunc : (∑ q ∈ range (R + 1), f q) = singularTrunc R n := by
    have h := sum_range_add_sum_Ico f (show 1 ≤ R + 1 by omega)
    rw [sum_range_one, show f 0 = 0 from singularCoeff_zero _, zero_add,
      Ico_add_one_right_eq_Icc] at h
    exact h.symm
  have hInject : Function.Injective (fun j : ℕ => j + (R + 1)) :=
    fun _ _ h => Nat.add_right_cancel h
  have htail : Summable (fun j => ‖f (j + (R + 1))‖) :=
    hs.comp_injective hInject
  have hsplit := hs.of_norm.sum_add_tsum_nat_add (R + 1)
  rw [htrunc, hsum] at hsplit
  have hRpow : 0 < (R : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hR) _
  calc
    _ = ‖∑' j : ℕ, f (j + (R + 1))‖ := by
      rw [← hsplit, sub_add_cancel_left, abs_neg, Real.norm_eq_abs]
    _ ≤ ∑' j : ℕ, ‖f (j + (R + 1))‖ := norm_tsum_le_tsum_norm htail
    _ ≤ _ := by
      apply (le_div_iff₀ hRpow).mpr
      rw [← tsum_mul_right]
      have hshift : Summable (fun j : ℕ => g (j + (R + 1))) :=
        hgs.comp_injective hInject
      calc
        _ ≤ ∑' j : ℕ, g (j + (R + 1)) := by
          apply (htail.mul_right _).tsum_le_tsum _ hshift
          intro j
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (show R ≤ j + (R + 1) by omega))
            (by norm_num)
        _ ≤ ∑' j : ℕ, g j := tsum_comp_le_tsum_of_inj hgs hg hInject
        _ ≤ _ := hgB

end
end Goldbach.Linnik

end

section

namespace Goldbach

open Finset Linnik
open scoped Classical

noncomputable section

namespace LinnikPairs

set_option maxHeartbeats 4000000 in
lemma hWeight_nonneg (d : ℕ) : 0 ≤ hWeight d := by
  unfold hWeight
  split_ifs
  · refine prod_nonneg fun p hp => div_nonneg zero_le_one (sub_nonneg.mpr ?_)
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  · exact le_rfl

set_option maxHeartbeats 4000000 in
lemma localMass_nonneg (n : ℕ) : 0 ≤ localMass n :=
  sum_nonneg fun _ _ => hWeight_nonneg _

set_option maxHeartbeats 4000000 in
lemma orderTerm_nonneg (d : ℕ) : 0 ≤ orderTerm d :=
  div_nonneg (hWeight_nonneg _) (Nat.cast_nonneg _)

set_option maxHeartbeats 4000000 in
lemma sigma_nonneg : 0 ≤ sigma := tsum_nonneg orderTerm_nonneg

set_option maxHeartbeats 4000000 in
lemma C₂_nonneg : 0 ≤ C₂ := by
  apply tprod_nonneg
  intro p
  unfold twinFactor
  split_ifs with hp
  · have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp.2
    have hden : 1 ≤ ((p : ℝ) - 1)^2 := by
      nlinarith [sq_nonneg ((p : ℝ) - 2)]
    exact sub_nonneg.mpr (div_le_one (zero_lt_one.trans_le hden) |>.mpr hden)
  · exact zero_le_one

set_option maxHeartbeats 4000000 in
lemma series_nonneg (h : ℕ) : 0 ≤ series h := by
  unfold series
  split_ifs
  · exact mul_nonneg (mul_nonneg (by norm_num) C₂_nonneg) (localMass_nonneg _)
  · exact le_rfl

set_option maxHeartbeats 4000000 in
lemma dist_two_pow_pos {ν μ : ℕ} (h : ν ≠ μ) : 0 < Nat.dist (2^ν) (2^μ) :=
  Nat.pos_of_ne_zero fun heq =>
    h (Nat.pow_right_injective (by decide : (2 : ℕ) ≤ 2) (Nat.eq_of_dist_eq_zero heq))

set_option maxHeartbeats 4000000 in
lemma dist_two_pow_le {ν μ l : ℕ} (hν : ν ≤ l) (hμ : μ ≤ l) :
    Nat.dist (2^ν) (2^μ) ≤ 2^l := by
  have Hν : (2 : ℕ)^ν ≤ 2^l := Nat.pow_le_pow_right (by decide) hν
  have Hμ : (2 : ℕ)^μ ≤ 2^l := Nat.pow_le_pow_right (by decide) hμ
  rcases le_total ((2 : ℕ)^ν) ((2 : ℕ)^μ) with h | h
  · rw [Nat.dist_eq_sub_of_le h]
    exact (Nat.sub_le _ _).trans Hμ
  · rw [Nat.dist_eq_sub_of_le_right h]
    exact (Nat.sub_le _ _).trans Hν

set_option maxHeartbeats 4000000 in
lemma dist_two_pow_even {ν μ : ℕ} (hν : 0 < ν) (hμ : 0 < μ) :
    Even (Nat.dist (2^ν) (2^μ)) := by
  have hν' : 2 ∣ (2 : ℕ)^ν := dvd_pow_self 2 hν.ne'
  have hμ' : 2 ∣ (2 : ℕ)^μ := dvd_pow_self 2 hμ.ne'
  unfold Nat.dist
  exact even_iff_two_dvd.mpr (dvd_add (Nat.dvd_sub hν' hμ') (Nat.dvd_sub hμ' hν'))

set_option maxHeartbeats 4000000 in
private lemma ord_pos {d : ℕ} (hd : Odd d) : 0 < ord d := by
  by_cases hd₁ : d = 1
  · simp [ord, hd₁]
  rw [ord, if_neg hd₁]
  let : NeZero d := ⟨by rintro rfl; simp at hd⟩
  let u := ZMod.unitOfCoprime 2 hd.coprime_two_left
  have h := orderOf_pos u
  rwa [← orderOf_units, ZMod.coe_unitOfCoprime, Nat.cast_two] at h

set_option maxHeartbeats 4000000 in
private lemma dvd_dist_two_pow {d : ℕ} (hd : Odd d) (ν μ : ℕ) :
    d ∣ Nat.dist (2^ν) (2^μ) ↔ ord d ∣ Nat.dist ν μ := by
  wlog h : μ ≤ ν
  · rw [Nat.dist_comm (2^ν) (2^μ), Nat.dist_comm ν μ]
    exact this hd μ ν (by omega)
  by_cases hd₁ : d = 1
  · simp [ord, hd₁]
  have hle : (2 : ℕ)^μ ≤ 2^ν := Nat.pow_le_pow_right (by decide) h
  rw [Nat.dist_eq_sub_of_le_right h, Nat.dist_eq_sub_of_le_right hle,
    ← Nat.modEq_iff_dvd' hle, ← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_two, ord, if_neg hd₁, orderOf_dvd_iff_pow_eq_one]
  have hpow : (2 : ZMod d)^ν = (2 : ZMod d)^(ν - μ) * (2 : ZMod d)^μ := by
    rw [← pow_add, Nat.sub_add_cancel h]
  have hu : IsUnit (2 : ZMod d) := by
    simpa only [ZMod.coe_unitOfCoprime, Nat.cast_two] using
      (ZMod.unitOfCoprime 2 hd.coprime_two_left).isUnit
  constructor
  · intro he
    apply (hu.pow μ).mul_right_cancel
    rw [← hpow, ← he, one_mul]
  · intro he
    rw [hpow, he, one_mul]

set_option maxHeartbeats 4000000 in
private lemma order_row_card (l ν o : ℕ) (hν : ν ∈ Icc 1 l) (ho : 0 < o) :
    (((Icc 1 l).erase ν).filter (fun μ => o ∣ Nat.dist ν μ)).card ≤ (l - 1) / o := by
  let A := ((Icc 1 l).erase ν).filter (fun μ => o ∣ Nat.dist ν μ)
  change A.card ≤ _
  rw [← card_filter_add_card_filter_not (s := A) (fun μ => μ < ν)]
  have hν' := mem_Icc.mp hν
  have h₁ : (A.filter (fun μ => μ < ν)).card ≤ (ν - 1) / o := by
    rw [← Nat.card_multiples']
    refine card_le_card_of_injOn (fun μ => ν - μ) ?_ ?_
    · intro m hm
      obtain ⟨hmA, hlt⟩ := mem_filter.mp hm
      have hm₁ := (mem_Icc.mp (mem_of_mem_erase (mem_filter.mp hmA).1)).1
      have hdvd := (mem_filter.mp hmA).2
      rw [Nat.dist_eq_sub_of_le_right hlt.le] at hdvd
      change ν - m ∈ (range (ν - 1).succ).filter (fun k => k ≠ 0 ∧ o ∣ k)
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), Nat.sub_ne_zero_of_lt hlt, hdvd⟩
    · intro m hm k hk he
      have hmlt := (mem_filter.mp hm).2
      have hklt := (mem_filter.mp hk).2
      change ν - m = ν - k at he
      omega
  have h₂ : (A.filter (fun μ => ¬μ < ν)).card ≤ (l - ν) / o := by
    rw [← Nat.card_multiples']
    refine card_le_card_of_injOn (fun μ => μ - ν) ?_ ?_
    · intro m hm
      obtain ⟨hmA, hle⟩ := mem_filter.mp hm
      have hle' : ν ≤ m := by omega
      obtain ⟨hmS, hdvd⟩ := mem_filter.mp hmA
      obtain ⟨hne, hmI⟩ := mem_erase.mp hmS
      have hm₂ := (mem_Icc.mp hmI).2
      rw [Nat.dist_eq_sub_of_le hle'] at hdvd
      change m - ν ∈ (range (l - ν).succ).filter (fun k => k ≠ 0 ∧ o ∣ k)
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), Nat.sub_ne_zero_of_lt (lt_of_le_of_ne hle' hne.symm),
        hdvd⟩
    · intro m hm k hk he
      have hm' := (mem_filter.mp hm).2
      have hk' := (mem_filter.mp hk).2
      change m - ν = k - ν at he
      omega
  refine (add_le_add h₁ h₂).trans ?_
  apply (Nat.le_div_iff_mul_le ho).2
  rw [add_mul]
  have h₃ := Nat.div_mul_le_self (ν - 1) o
  have h₄ := Nat.div_mul_le_self (l - ν) o
  omega

set_option maxHeartbeats 4000000 in
private lemma order_row_bound (l ν d : ℕ) (hν : ν ∈ Icc 1 l) :
    (∑ μ ∈ (Icc 1 l).erase ν, if d ∣ Nat.dist (2^ν) (2^μ) then hWeight d else 0)
      ≤ (l : ℝ) * orderTerm d := by
  by_cases hd : eligible d
  · simp only [dvd_dist_two_pow hd.1, ← sum_filter, sum_const, nsmul_eq_mul]
    have hpos := ord_pos hd.1
    have hcard := order_row_card l ν (ord d) hν hpos
    have hcast : ((((Icc 1 l).erase ν).filter (fun μ => ord d ∣ Nat.dist ν μ)).card : ℝ) ≤
        (l : ℝ) / (ord d : ℝ) := by
      apply (le_div_iff₀ (Nat.cast_pos.mpr hpos)).2
      exact_mod_cast ((Nat.le_div_iff_mul_le hpos).mp hcard).trans (Nat.sub_le l 1)
    calc
      _ ≤ ((l : ℝ) / ord d) * hWeight d := mul_le_mul_of_nonneg_right hcast (hWeight_nonneg d)
      _ = _ := by unfold orderTerm; ring
  · simp [orderTerm, hWeight, hd]

end LinnikPairs

open LinnikPairs

set_option maxHeartbeats 4000000 in
theorem lk_order_average_of (hsum : lk_order_sum) : lk_order_average := by
  intro l _
  let S := Icc 1 l
  let B := Icc 1 (2^l)
  change (∑ ν ∈ S, ∑ μ ∈ S.erase ν, localMass (Nat.dist (2^ν) (2^μ))) ≤ _
  calc
    (∑ ν ∈ S, ∑ μ ∈ S.erase ν, localMass (Nat.dist (2^ν) (2^μ))) =
        ∑ ν ∈ S, ∑ μ ∈ S.erase ν, ∑ d ∈ B,
        if d ∣ Nat.dist (2^ν) (2^μ) then hWeight d else 0 := by
      refine sum_congr rfl fun ν hν => sum_congr rfl fun μ hμ => ?_
      have hne := (mem_erase.mp hμ).1
      let h := Nat.dist (2^ν) (2^μ)
      have hp : 0 < h := dist_two_pow_pos hne.symm
      have hb : h ≤ 2^l := dist_two_pow_le (mem_Icc.mp hν).2
        (mem_Icc.mp (mem_of_mem_erase hμ)).2
      have hset : h.divisors = B.filter (fun d => d ∣ h) := by
        ext d
        simp only [B, Nat.mem_divisors, mem_filter, mem_Icc]
        constructor
        · rintro ⟨hd, _⟩
          exact ⟨⟨Nat.pos_of_dvd_of_pos hd hp, (Nat.le_of_dvd hp hd).trans hb⟩, hd⟩
        · rintro ⟨_, hd⟩
          exact ⟨hd, hp.ne'⟩
      rw [localMass, hset, sum_filter]
    _ = ∑ ν ∈ S, ∑ d ∈ B, ∑ μ ∈ S.erase ν,
        if d ∣ Nat.dist (2^ν) (2^μ) then hWeight d else 0 :=
      sum_congr rfl fun _ _ => sum_comm
    _ = ∑ d ∈ B, ∑ ν ∈ S, ∑ μ ∈ S.erase ν,
        if d ∣ Nat.dist (2^ν) (2^μ) then hWeight d else 0 := sum_comm
    _ ≤ ∑ d ∈ B, ∑ _ν ∈ S, (l : ℝ) * orderTerm d :=
      sum_le_sum fun d _ => sum_le_sum fun ν hν => order_row_bound l ν d hν
    _ = (l : ℝ)^2 * ∑ d ∈ B, orderTerm d := by
      rw [mul_sum]
      refine sum_congr rfl fun d _ => ?_
      simp [S, Nat.card_Icc, nsmul_eq_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hsum.1.sum_le_tsum B (fun d _ => LinnikPairs.orderTerm_nonneg d))
      (sq_nonneg _)

end
end Goldbach

end


section
namespace Goldbach
open Linnik
theorem lk_twin_of : lk_twin := twin_bounds
theorem lk_order_sum_of : lk_order_sum := order_sum_of_bounds order_growth order_sample
theorem lk_order_avg_of : lk_order_average := lk_order_average_of lk_order_sum_of
end Goldbach
end

end Conjectures.Goldbach.LinnikK3GrhModelAndPairEnergy.K3OS
