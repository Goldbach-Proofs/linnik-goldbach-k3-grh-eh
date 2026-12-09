import Conjectures.Goldbach.LinnikK3GrhModelAndPairEnergy.Ramanujan
import Mathlib.Tactic.IntervalCases

open scoped BigOperators

namespace Conjectures.Goldbach.LinnikK3GrhModelAndPairEnergy

private lemma one_le_prod_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, (1 : ℝ) ≤ f i) : (1 : ℝ) ≤ Finset.prod s f := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx]
    have hx1 : 1 ≤ f x := hf x (Finset.mem_insert_self x s)
    have hs1 : 1 ≤ ∏ i ∈ s, f i := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    nlinarith

private lemma prod_one_add_ge {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    1 + Finset.sum s a ≤ Finset.prod s (fun i => 1 + a i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hax : 0 ≤ a x := ha x (Finset.mem_insert_self x s)
    have ih' : 1 + ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 + a i) :=
      ih (fun i hi => ha i (Finset.mem_insert_of_mem hi))
    have hsum_nn : 0 ≤ ∑ i ∈ s, a i :=
      Finset.sum_nonneg (fun i hi => ha i (Finset.mem_insert_of_mem hi))
    nlinarith

lemma singFactor_ge_three_primes {M : ℕ} (hM : 1 ≤ M) :
    1 + (if 3 ∣ M then (1 : ℝ) else 0) +
      (if 5 ∣ M then (1 / 3 : ℝ) else 0) +
      (if 7 ∣ M then (1 / 5 : ℝ) else 0) ≤ singFactor M := by
  unfold singFactor
  have hS_sub : ({3, 5, 7} : Finset ℕ).filter (fun p => p ∣ M) ⊆
      M.primeFactors.filter (fun p => 2 < p) := by
    intro p hp
    obtain ⟨hp_mem, hp_dvd⟩ := Finset.mem_filter.mp hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp_mem
    refine Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨?_, hp_dvd, by omega⟩, ?_⟩
    · rcases hp_mem with rfl | rfl | rfl <;> decide
    · rcases hp_mem with rfl | rfl | rfl <;> decide
  have hge1 : ∀ p ∈ M.primeFactors.filter (fun p => 2 < p),
      (1 : ℝ) ≤ ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    intro p hp
    have hp2 : 2 < p := (Finset.mem_filter.mp hp).2
    have hden : (0 : ℝ) < (p : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
      linarith
    rw [one_le_div hden]
    linarith
  have hprod_le :
      ∏ p ∈ ({3, 5, 7} : Finset ℕ).filter (fun p => p ∣ M), ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤
      ∏ p ∈ M.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    have hsplit : M.primeFactors.filter (fun p => 2 < p) =
        ({3, 5, 7} : Finset ℕ).filter (fun p => p ∣ M) ∪
          (M.primeFactors.filter (fun p => 2 < p) \ ({3, 5, 7} : Finset ℕ).filter (fun p => p ∣ M)) :=
      (Finset.union_sdiff_of_subset hS_sub).symm
    rw [hsplit, Finset.prod_union Finset.disjoint_sdiff]
    refine le_mul_of_one_le_right ?_ ?_
    · exact Finset.prod_nonneg fun p hp => le_trans zero_le_one (hge1 p (hS_sub hp))
    · exact one_le_prod_real _ _ fun p hp => hge1 p (Finset.mem_sdiff.mp hp).1
  have hrewrite :
      ∏ p ∈ ({3, 5, 7} : Finset ℕ).filter (fun p => p ∣ M), ((p : ℝ) - 1) / ((p : ℝ) - 2) =
      ∏ p ∈ ({3, 5, 7} : Finset ℕ).filter (fun p => p ∣ M), (1 + 1 / ((p : ℝ) - 2)) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp_mem := (Finset.mem_filter.mp hp).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp_mem
    have hne : (p : ℝ) - 2 ≠ 0 := by rcases hp_mem with rfl | rfl | rfl <;> norm_num
    field_simp [hne]
    ring
  have hadd := prod_one_add_ge (({3, 5, 7} : Finset ℕ).filter (fun p => p ∣ M))
    (fun p => 1 / ((p : ℝ) - 2)) (fun p hp => by
      have hp_mem := (Finset.mem_filter.mp hp).1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp_mem
      rcases hp_mem with rfl | rfl | rfl <;> norm_num)
  have hsum_eval :
      ∑ p ∈ ({3, 5, 7} : Finset ℕ).filter (fun p => p ∣ M), (1 / ((p : ℝ) - 2)) =
      (if 3 ∣ M then (1 : ℝ) else 0) + (if 5 ∣ M then (1 / 3 : ℝ) else 0) +
        (if 7 ∣ M then (1 / 5 : ℝ) else 0) := by
    rw [Finset.sum_filter]
    have h35 : (3 : ℕ) ∉ ({5, 7} : Finset ℕ) := by decide
    have h57 : (5 : ℕ) ∉ ({7} : Finset ℕ) := by decide
    rw [Finset.sum_insert h35, Finset.sum_insert h57, Finset.sum_singleton]
    norm_num
    ring
  linarith [hprod_le, hrewrite, hadd, hsum_eval]

private lemma sum_cube_mod_ge (p d cmin N L : ℕ)
    (hp : 1 ≤ p) (hd : 1 ≤ d) (h2d : HMod.hMod (2 ^ d) p = 1)
    (hmin : ∀ r < p, cmin ≤
      (((Finset.Icc 1 d ×ˢ (Finset.Icc 1 d ×ˢ Finset.Icc 1 d)).filter
        (fun x => HMod.hMod (2 ^ x.1 + 2 ^ x.2.1 + 2 ^ x.2.2) p = r)).card))
    (hN : 3 * 2 ^ L < N) (hL : d ≤ L) :
    ((cmin : ℝ) / ((d : ℝ) ^ 3)) * ((L : ℝ) ^ 3) - 3 * (d : ℝ) * ((L : ℝ) ^ 2) ≤
      ∑ ν₁ ∈ Finset.Icc 1 L, ∑ ν₂ ∈ Finset.Icc 1 L, ∑ ν₃ ∈ Finset.Icc 1 L,
        if p ∣ (N - 2 ^ ν₁ - 2 ^ ν₂ - 2 ^ ν₃) then (1 : ℝ) else 0 := by
  set q := L / d
  have hq_pos : 1 ≤ q := Nat.div_pos hL (by omega)
  have hqd_le : q * d ≤ L := Nat.div_mul_le_self L d
  have hpow_period : ∀ j a : ℕ, HMod.hMod (2 ^ (j * d + a)) p = HMod.hMod (2 ^ a) p := by
    intro j a
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 : (j + 1) * d + a = d + (j * d + a) := by ring
      rw [h1, pow_add, Nat.mul_mod, h2d, one_mul, Nat.mod_mod, ih]
  have hsub_le :
      ∑ ν₁ ∈ Finset.Icc 1 (q * d), ∑ ν₂ ∈ Finset.Icc 1 (q * d), ∑ ν₃ ∈ Finset.Icc 1 (q * d),
        (if p ∣ (N - 2 ^ ν₁ - 2 ^ ν₂ - 2 ^ ν₃) then (1 : ℝ) else 0) ≤
      ∑ ν₁ ∈ Finset.Icc 1 L, ∑ ν₂ ∈ Finset.Icc 1 L, ∑ ν₃ ∈ Finset.Icc 1 L,
        (if p ∣ (N - 2 ^ ν₁ - 2 ^ ν₂ - 2 ^ ν₃) then (1 : ℝ) else 0) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hqd_le)
      (fun _ _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) |>.trans ?_
    refine Finset.sum_le_sum fun ν₁ _ => ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hqd_le)
      (fun _ _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) |>.trans ?_
    refine Finset.sum_le_sum fun ν₂ _ => ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hqd_le)
      (fun _ _ _ => by split_ifs <;> norm_num)
  have hblock_split : ∀ f : ℕ → ℝ,
      ∑ ν ∈ Finset.Icc 1 (q * d), f ν =
      ∑ j ∈ Finset.range q, ∑ a ∈ Finset.Icc 1 d, f (j * d + a) := by
    intro f
    induction q with
    | zero => simp
    | succ k ih =>
      have hsplit : Finset.Icc 1 ((k + 1) * d) =
          Finset.Icc 1 (k * d) ∪ Finset.Icc (k * d + 1) (k * d + d) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union]
        have : (k + 1) * d = k * d + d := by ring
        omega
      have hdisj : Disjoint (Finset.Icc 1 (k * d)) (Finset.Icc (k * d + 1) (k * d + d)) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega
      rw [hsplit, Finset.sum_union hdisj, ih, Finset.sum_range_succ]
      congr 1
      refine Finset.sum_bij (fun x _ => x - k * d) ?_ ?_ ?_ ?_
      · intro x hx; have := Finset.mem_Icc.mp hx; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro a ha b hb hab
        have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega
      · intro a ha
        have := Finset.mem_Icc.mp ha
        exact ⟨k * d + a, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro x hx
        have := Finset.mem_Icc.mp hx
        congr 1; omega
  have hblock_eq :
      ∑ ν₁ ∈ Finset.Icc 1 (q * d), ∑ ν₂ ∈ Finset.Icc 1 (q * d), ∑ ν₃ ∈ Finset.Icc 1 (q * d),
        (if p ∣ (N - 2 ^ ν₁ - 2 ^ ν₂ - 2 ^ ν₃) then (1 : ℝ) else 0) =
      ∑ j₁ ∈ Finset.range q, ∑ j₂ ∈ Finset.range q, ∑ j₃ ∈ Finset.range q,
        ∑ a₁ ∈ Finset.Icc 1 d, ∑ a₂ ∈ Finset.Icc 1 d, ∑ a₃ ∈ Finset.Icc 1 d,
          (if p ∣ (N - 2 ^ (j₁ * d + a₁) - 2 ^ (j₂ * d + a₂) - 2 ^ (j₃ * d + a₃)) then (1 : ℝ) else 0) := by
    simp_rw [hblock_split]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j₂ _ => ?_
    calc
      ∑ a₁ ∈ Finset.Icc 1 d, ∑ a₂ ∈ Finset.Icc 1 d, ∑ j₃ ∈ Finset.range q, ∑ a₃ ∈ Finset.Icc 1 d,
          (if p ∣ (N - 2 ^ (j₁ * d + a₁) - 2 ^ (j₂ * d + a₂) - 2 ^ (j₃ * d + a₃)) then (1 : ℝ) else 0)
        = ∑ a₁ ∈ Finset.Icc 1 d, ∑ j₃ ∈ Finset.range q, ∑ a₂ ∈ Finset.Icc 1 d, ∑ a₃ ∈ Finset.Icc 1 d,
            (if p ∣ (N - 2 ^ (j₁ * d + a₁) - 2 ^ (j₂ * d + a₂) - 2 ^ (j₃ * d + a₃)) then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_comm
      _ = ∑ j₃ ∈ Finset.range q, ∑ a₁ ∈ Finset.Icc 1 d, ∑ a₂ ∈ Finset.Icc 1 d, ∑ a₃ ∈ Finset.Icc 1 d,
            (if p ∣ (N - 2 ^ (j₁ * d + a₁) - 2 ^ (j₂ * d + a₂) - 2 ^ (j₃ * d + a₃)) then (1 : ℝ) else 0) :=
          Finset.sum_comm
  have heach_block : ∀ j₁ ∈ Finset.range q, ∀ j₂ ∈ Finset.range q, ∀ j₃ ∈ Finset.range q,
      (cmin : ℝ) ≤
      ∑ a₁ ∈ Finset.Icc 1 d, ∑ a₂ ∈ Finset.Icc 1 d, ∑ a₃ ∈ Finset.Icc 1 d,
        (if p ∣ (N - 2 ^ (j₁ * d + a₁) - 2 ^ (j₂ * d + a₂) - 2 ^ (j₃ * d + a₃)) then (1 : ℝ) else 0) := by
    intro j₁ hj₁ j₂ hj₂ j₃ hj₃
    have hj1lt : j₁ < q := Finset.mem_range.mp hj₁
    have hj2lt : j₂ < q := Finset.mem_range.mp hj₂
    have hj3lt : j₃ < q := Finset.mem_range.mp hj₃
    have heq_inner :
        ∑ a₁ ∈ Finset.Icc 1 d, ∑ a₂ ∈ Finset.Icc 1 d, ∑ a₃ ∈ Finset.Icc 1 d,
          (if p ∣ (N - 2 ^ (j₁ * d + a₁) - 2 ^ (j₂ * d + a₂) - 2 ^ (j₃ * d + a₃)) then (1 : ℝ) else 0) =
        (((Finset.Icc 1 d ×ˢ (Finset.Icc 1 d ×ˢ Finset.Icc 1 d)).filter
          (fun x => HMod.hMod (2 ^ x.1 + 2 ^ x.2.1 + 2 ^ x.2.2) p = HMod.hMod N p)).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum, Finset.sum_product]
      simp_rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun a₁ ha₁ => Finset.sum_congr rfl fun a₂ ha₂ =>
        Finset.sum_congr rfl fun a₃ ha₃ => ?_
      have ha1 : a₁ ≤ d := (Finset.mem_Icc.mp ha₁).2
      have ha2 : a₂ ≤ d := (Finset.mem_Icc.mp ha₂).2
      have ha3 : a₃ ≤ d := (Finset.mem_Icc.mp ha₃).2
      have h1L : j₁ * d + a₁ ≤ L := by nlinarith
      have h2L : j₂ * d + a₂ ≤ L := by nlinarith
      have h3L : j₃ * d + a₃ ≤ L := by nlinarith
      have hpow1 : 2 ^ (j₁ * d + a₁) ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) h1L
      have hpow2 : 2 ^ (j₂ * d + a₂) ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) h2L
      have hpow3 : 2 ^ (j₃ * d + a₃) ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) h3L
      have hsum_le_N : 2 ^ (j₁ * d + a₁) + 2 ^ (j₂ * d + a₂) + 2 ^ (j₃ * d + a₃) ≤ N := by omega
      have hmod_sum : HMod.hMod (2 ^ (j₁ * d + a₁) + 2 ^ (j₂ * d + a₂) + 2 ^ (j₃ * d + a₃)) p =
          HMod.hMod (2 ^ a₁ + 2 ^ a₂ + 2 ^ a₃) p := by
        rw [Nat.add_mod (2 ^ (j₁ * d + a₁) + 2 ^ (j₂ * d + a₂)),
          Nat.add_mod (2 ^ (j₁ * d + a₁)),
          hpow_period j₁ a₁, hpow_period j₂ a₂, hpow_period j₃ a₃,
          ← Nat.add_mod (2 ^ a₁), ← Nat.add_mod (2 ^ a₁ + 2 ^ a₂)]
      have hiff : p ∣ (N - 2 ^ (j₁ * d + a₁) - 2 ^ (j₂ * d + a₂) - 2 ^ (j₃ * d + a₃)) ↔
          HMod.hMod (2 ^ a₁ + 2 ^ a₂ + 2 ^ a₃) p = HMod.hMod N p := by
        set S := 2 ^ (j₁ * d + a₁) + 2 ^ (j₂ * d + a₂) + 2 ^ (j₃ * d + a₃)
        have hsub : N - 2 ^ (j₁ * d + a₁) - 2 ^ (j₂ * d + a₂) - 2 ^ (j₃ * d + a₃) = N - S := by omega
        rw [hsub, ← hmod_sum]
        constructor
        · rintro ⟨t, ht⟩
          have hNeq : N = S + p * t := by omega
          rw [hNeq, Nat.add_mul_mod_self_left]
        · intro hmod
          have hdivN := Nat.div_add_mod N p
          have hdivS := Nat.div_add_mod S p
          rw [hmod] at hdivS
          refine ⟨N / p - S / p, ?_⟩
          have hle : S / p ≤ N / p := Nat.div_le_div_right hsum_le_N
          rw [Nat.mul_sub_left_distrib]
          omega
      by_cases hc : p ∣ (N - 2 ^ (j₁ * d + a₁) - 2 ^ (j₂ * d + a₂) - 2 ^ (j₃ * d + a₃))
      · simp [hc, hiff.mp hc]
      · have hc' : HMod.hMod (2 ^ a₁ + 2 ^ a₂ + 2 ^ a₃) p ≠ HMod.hMod N p := fun h => hc (hiff.mpr h)
        simp [hc, hc']
    rw [heq_inner]
    exact_mod_cast hmin (HMod.hMod N p) (Nat.mod_lt N (by omega))
  have hsum_q3 : ((q : ℝ) ^ 3) * (cmin : ℝ) ≤
      ∑ ν₁ ∈ Finset.Icc 1 (q * d), ∑ ν₂ ∈ Finset.Icc 1 (q * d), ∑ ν₃ ∈ Finset.Icc 1 (q * d),
        (if p ∣ (N - 2 ^ ν₁ - 2 ^ ν₂ - 2 ^ ν₃) then (1 : ℝ) else 0) := by
    rw [hblock_eq]
    calc
      ((q : ℝ) ^ 3) * (cmin : ℝ)
        = ∑ _j₁ ∈ Finset.range q, ∑ _j₂ ∈ Finset.range q, ∑ _j₃ ∈ Finset.range q, (cmin : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum fun j₁ hj₁ => Finset.sum_le_sum fun j₂ hj₂ =>
          Finset.sum_le_sum fun j₃ hj₃ => heach_block j₁ hj₁ j₂ hj₂ j₃ hj₃
  have hcmin_le : (cmin : ℝ) ≤ (d : ℝ) ^ 3 := by
    have h0 := hmin 0 (by omega)
    have hcard_le : ((Finset.Icc 1 d ×ˢ (Finset.Icc 1 d ×ˢ Finset.Icc 1 d)).filter
        (fun x => HMod.hMod (2 ^ x.1 + 2 ^ x.2.1 + 2 ^ x.2.2) p = 0)).card ≤ d ^ 3 := by
      calc _ ≤ (Finset.Icc 1 d ×ˢ (Finset.Icc 1 d ×ˢ Finset.Icc 1 d)).card := Finset.card_filter_le _ _
        _ = d ^ 3 := by simp [Finset.card_product, Nat.card_Icc]; ring
    exact_mod_cast h0.trans hcard_le
  have hq_lower : (L : ℝ) - (d : ℝ) ≤ (q : ℝ) * (d : ℝ) := by
    have h : d * q + HMod.hMod L d = L := Nat.div_add_mod L d
    have hm : HMod.hMod L d < d := Nat.mod_lt L (by omega)
    have h1 : L ≤ q * d + d := by
      rw [Nat.mul_comm] at h
      omega
    have h2 : (L : ℝ) ≤ (q : ℝ) * (d : ℝ) + (d : ℝ) := by exact_mod_cast h1
    linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hL_ge_d : (d : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hqd_cube : (L : ℝ) ^ 3 - 3 * (d : ℝ) * (L : ℝ) ^ 2 ≤ ((q : ℝ) * (d : ℝ)) ^ 3 := by
    have hnn : 0 ≤ (L : ℝ) - (d : ℝ) := by linarith
    have hcube : ((L : ℝ) - (d : ℝ)) ^ 3 ≤ ((q : ℝ) * (d : ℝ)) ^ 3 :=
      pow_le_pow_left₀ hnn hq_lower 3
    have hdiff : ((L : ℝ) - (d : ℝ)) ^ 3 - ((L : ℝ) ^ 3 - 3 * (d : ℝ) * (L : ℝ) ^ 2) =
        (d : ℝ) ^ 2 * (3 * (L : ℝ) - (d : ℝ)) := by ring
    have hpos : 0 ≤ (d : ℝ) ^ 2 * (3 * (L : ℝ) - (d : ℝ)) := by nlinarith
    linarith
  have hrat : ((cmin : ℝ) / (d : ℝ) ^ 3) ≤ 1 := (div_le_one (by positivity)).mpr hcmin_le
  have hfinal :
      ((cmin : ℝ) / ((d : ℝ) ^ 3)) * ((L : ℝ) ^ 3) - 3 * (d : ℝ) * ((L : ℝ) ^ 2) ≤
      ((q : ℝ) ^ 3) * (cmin : ℝ) := by
    have h1 : ((cmin : ℝ) / ((d : ℝ) ^ 3)) * ((L : ℝ) ^ 3 - 3 * (d : ℝ) * (L : ℝ) ^ 2) ≤
        ((cmin : ℝ) / ((d : ℝ) ^ 3)) * ((q : ℝ) * (d : ℝ)) ^ 3 :=
      mul_le_mul_of_nonneg_left hqd_cube (by positivity)
    have h2 : ((cmin : ℝ) / ((d : ℝ) ^ 3)) * ((q : ℝ) * (d : ℝ)) ^ 3 = ((q : ℝ) ^ 3) * (cmin : ℝ) := by
      field_simp [hd_pos.ne']
    have h3 : 3 * (d : ℝ) * (L : ℝ) ^ 2 * ((cmin : ℝ) / ((d : ℝ) ^ 3)) ≤ 3 * (d : ℝ) * (L : ℝ) ^ 2 :=
      mul_le_of_le_one_right (by positivity) hrat
    linarith [h1, h2, h3]
  exact hfinal.trans (hsum_q3.trans hsub_le)

lemma avg_singFactor_three_powers_ge (N L : ℕ) (hL : 4 ≤ L) (hN : 3 * 2 ^ L < N) :
    (961 / 720 : ℝ) - 12 / (L : ℝ) ≤
      (1 / ((L : ℝ) ^ 3)) *
        ∑ ν₁ ∈ Finset.Icc 1 L, ∑ ν₂ ∈ Finset.Icc 1 L, ∑ ν₃ ∈ Finset.Icc 1 L,
          singFactor (N - 2 ^ ν₁ - 2 ^ ν₂ - 2 ^ ν₃) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hcube_pos : (0 : ℝ) < (L : ℝ) ^ 3 := by positivity
  have hmin3 : ∀ r < 3, 2 ≤
      (((Finset.Icc 1 2 ×ˢ (Finset.Icc 1 2 ×ˢ Finset.Icc 1 2)).filter
        (fun x => HMod.hMod (2 ^ x.1 + 2 ^ x.2.1 + 2 ^ x.2.2) 3 = r)).card) := by
    intro r hr
    interval_cases r <;> decide
  have hmin5 : ∀ r < 5, 12 ≤
      (((Finset.Icc 1 4 ×ˢ (Finset.Icc 1 4 ×ˢ Finset.Icc 1 4)).filter
        (fun x => HMod.hMod (2 ^ x.1 + 2 ^ x.2.1 + 2 ^ x.2.2) 5 = r)).card) := by
    intro r hr
    interval_cases r <;> decide
  have hmin7 : ∀ r < 7, 3 ≤
      (((Finset.Icc 1 3 ×ˢ (Finset.Icc 1 3 ×ˢ Finset.Icc 1 3)).filter
        (fun x => HMod.hMod (2 ^ x.1 + 2 ^ x.2.1 + 2 ^ x.2.2) 7 = r)).card) := by
    intro r hr
    interval_cases r <;> decide
  have h3 := sum_cube_mod_ge 3 2 2 N L (by decide) (by decide) (by decide) hmin3 hN (by omega)
  have h5 := sum_cube_mod_ge 5 4 12 N L (by decide) (by decide) (by decide) hmin5 hN (by omega)
  have h7 := sum_cube_mod_ge 7 3 3 N L (by decide) (by decide) (by decide) hmin7 hN (by omega)
  have hsum_ge :
      ∑ ν₁ ∈ Finset.Icc 1 L, ∑ ν₂ ∈ Finset.Icc 1 L, ∑ ν₃ ∈ Finset.Icc 1 L,
        ((1 : ℝ) + (if 3 ∣ (N - 2 ^ ν₁ - 2 ^ ν₂ - 2 ^ ν₃) then (1 : ℝ) else 0) +
          (1 / 3 : ℝ) * (if 5 ∣ (N - 2 ^ ν₁ - 2 ^ ν₂ - 2 ^ ν₃) then (1 : ℝ) else 0) +
          (1 / 5 : ℝ) * (if 7 ∣ (N - 2 ^ ν₁ - 2 ^ ν₂ - 2 ^ ν₃) then (1 : ℝ) else 0)) ≤
      ∑ ν₁ ∈ Finset.Icc 1 L, ∑ ν₂ ∈ Finset.Icc 1 L, ∑ ν₃ ∈ Finset.Icc 1 L,
        singFactor (N - 2 ^ ν₁ - 2 ^ ν₂ - 2 ^ ν₃) := by
    refine Finset.sum_le_sum fun ν₁ h1 => Finset.sum_le_sum fun ν₂ h2 => Finset.sum_le_sum fun ν₃ h3' => ?_
    have h1L : 2 ^ ν₁ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (Finset.mem_Icc.mp h1).2
    have h2L : 2 ^ ν₂ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (Finset.mem_Icc.mp h2).2
    have h3L : 2 ^ ν₃ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (Finset.mem_Icc.mp h3').2
    have hM1 : 1 ≤ N - 2 ^ ν₁ - 2 ^ ν₂ - 2 ^ ν₃ := by omega
    have hpt := singFactor_ge_three_primes hM1
    split_ifs at hpt ⊢ <;> linarith
  have hsplit_sum :
      ∑ ν₁ ∈ Finset.Icc 1 L, ∑ ν₂ ∈ Finset.Icc 1 L, ∑ ν₃ ∈ Finset.Icc 1 L,
        ((1 : ℝ) + (if 3 ∣ (N - 2 ^ ν₁ - 2 ^ ν₂ - 2 ^ ν₃) then (1 : ℝ) else 0) +
          (1 / 3 : ℝ) * (if 5 ∣ (N - 2 ^ ν₁ - 2 ^ ν₂ - 2 ^ ν₃) then (1 : ℝ) else 0) +
          (1 / 5 : ℝ) * (if 7 ∣ (N - 2 ^ ν₁ - 2 ^ ν₂ - 2 ^ ν₃) then (1 : ℝ) else 0)) =
      (L : ℝ) ^ 3 +
      (∑ ν₁ ∈ Finset.Icc 1 L, ∑ ν₂ ∈ Finset.Icc 1 L, ∑ ν₃ ∈ Finset.Icc 1 L,
        if 3 ∣ (N - 2 ^ ν₁ - 2 ^ ν₂ - 2 ^ ν₃) then (1 : ℝ) else 0) +
      (1 / 3 : ℝ) * (∑ ν₁ ∈ Finset.Icc 1 L, ∑ ν₂ ∈ Finset.Icc 1 L, ∑ ν₃ ∈ Finset.Icc 1 L,
        if 5 ∣ (N - 2 ^ ν₁ - 2 ^ ν₂ - 2 ^ ν₃) then (1 : ℝ) else 0) +
      (1 / 5 : ℝ) * (∑ ν₁ ∈ Finset.Icc 1 L, ∑ ν₂ ∈ Finset.Icc 1 L, ∑ ν₃ ∈ Finset.Icc 1 L,
        if 7 ∣ (N - 2 ^ ν₁ - 2 ^ ν₂ - 2 ^ ν₃) then (1 : ℝ) else 0) := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc,
      Nat.add_sub_cancel, nsmul_eq_mul]
    ring
  have hcomb :
      (961 / 720 : ℝ) * (L : ℝ) ^ 3 - 12 * (L : ℝ) ^ 2 ≤
      ∑ ν₁ ∈ Finset.Icc 1 L, ∑ ν₂ ∈ Finset.Icc 1 L, ∑ ν₃ ∈ Finset.Icc 1 L,
        singFactor (N - 2 ^ ν₁ - 2 ^ ν₂ - 2 ^ ν₃) := by
    have hc3 : (((2 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) ^ 3) = 1 / 4 := by norm_num
    have hc5 : (((12 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) ^ 3) = 3 / 16 := by norm_num
    have hc7 : (((3 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) ^ 3) = 1 / 9 := by norm_num
    have hd3 : (3 : ℝ) * ((2 : ℕ) : ℝ) = 6 := by norm_num
    have hd5 : (3 : ℝ) * ((4 : ℕ) : ℝ) = 12 := by norm_num
    have hd7 : (3 : ℝ) * ((3 : ℕ) : ℝ) = 9 := by norm_num
    rw [hc3, hd3] at h3
    rw [hc5, hd5] at h5
    rw [hc7, hd7] at h7
    have hL2nn : 0 ≤ (L : ℝ) ^ 2 := sq_nonneg _
    linarith [hsum_ge, hsplit_sum, h3, h5, h7, hL2nn]
  have hdiv := mul_le_mul_of_nonneg_left hcomb (show 0 ≤ 1 / ((L : ℝ) ^ 3) by positivity)
  have hlhs : (1 / ((L : ℝ) ^ 3)) * ((961 / 720 : ℝ) * (L : ℝ) ^ 3 - 12 * (L : ℝ) ^ 2) =
      (961 / 720 : ℝ) - 12 / (L : ℝ) := by
    field_simp [hLpos.ne']
  linarith

end Conjectures.Goldbach.LinnikK3GrhModelAndPairEnergy
