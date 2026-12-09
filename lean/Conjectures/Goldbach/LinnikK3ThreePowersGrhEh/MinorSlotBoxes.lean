import Conjectures.Goldbach.LinnikK3ThreePowersGrhEh.HeathBrownMinorDecomposition
import Conjectures.Goldbach.LinnikK3ThreePowersGrhEh.MinorModelAndAmplitudeCut
import Conjectures.Goldbach.LinnikK3ThreePowersGrhEh.HyperbolicCutoffFourier
import Conjectures.Goldbach.LinnikK3ThreePowersGrhEh.Type2BoxAssembly


namespace Conjectures.Goldbach.LinnikK3ThreePowersGrhEh.BundledOutside

open Finset Filter

namespace LinnikK3Outside.MinorSlotBoxes

open HeathBrown

noncomputable section

def slotRange (N d : ℕ) : Finset ℕ := Ico d (2 * d) ∩ Icc 1 N

def tuples {ι : Type*} [Fintype ι] (N : ℕ) (lo : ι → ℕ) : Finset (ι → ℕ) := by
  classical
  exact Fintype.piFinset (fun i => slotRange N (lo i))

theorem mem_tuples {ι : Type*} [Fintype ι] {N : ℕ} {lo x : ι → ℕ} :
    x ∈ tuples N lo ↔ ∀ i, x i ∈ slotRange N (lo i) := by
  classical
  unfold tuples
  exact Fintype.mem_piFinset

def tupleProduct {ι : Type*} [Fintype ι] (x : ι → ℕ) : ℕ := ∏ i, x i

def tupleWeight {ι : Type*} [Fintype ι] (f : ι → ℕ → ℂ) (x : ι → ℕ) : ℂ :=
  ∏ i, f i (x i)

def slotSum {ι : Type*} [Fintype ι] (N : ℕ) (lo : ι → ℕ) (f : ι → ℕ → ℂ)
    (W : ℕ → ℂ) : ℂ :=
  ∑ x ∈ tuples N lo, if tupleProduct x ≤ N then tupleWeight f x * W (tupleProduct x) else 0

theorem dyadicBox_eq {r : ℕ} (N : ℕ) (b : Fin r → ℕ) :
    dyadicBox N b = (tuples N (fun i => 2 ^ b i)).filter (fun x => tupleProduct x ≤ N) := by
  ext x
  constructor
  · intro hx
    obtain ⟨hrange, hprod⟩ := mem_sharpTuples.mp (Finset.mem_filter.mp hx).1
    apply Finset.mem_filter.mpr
    exact ⟨mem_tuples.mpr fun i =>
      Finset.mem_inter.mpr ⟨dyadic_box_mem_band hx i, Finset.mem_Icc.mpr (hrange i)⟩, hprod⟩
  · intro hx
    obtain ⟨hmem, hprod⟩ := Finset.mem_filter.mp hx
    have h i := Finset.mem_inter.mp (mem_tuples.mp hmem i)
    apply Finset.mem_filter.mpr
    refine ⟨mem_sharpTuples.mpr ⟨fun i => Finset.mem_Icc.mp (h i).2, hprod⟩, fun i => ?_⟩
    obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp (h i).1
    exact Nat.log_eq_of_pow_le_of_lt_pow hl (by simpa only [pow_succ, Nat.mul_comm] using hu)

theorem slotSum_split {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (N : ℕ) (lo : ι → ℕ) (f : ι → ℕ → ℂ) (W : ℕ → ℂ) :
    slotSum N lo f W =
      ∑ x ∈ tuples N (fun i : {i // p i} => lo i),
        ∑ y ∈ tuples N (fun i : {i // ¬p i} => lo i),
          if tupleProduct x * tupleProduct y ≤ N then
            tupleWeight (fun i : {i // p i} => f i) x * tupleWeight (fun i : {i // ¬p i} => f i) y *
              W (tupleProduct x * tupleProduct y) else 0 := by
  classical
  let E := Equiv.piEquivPiSubtypeProd p (fun _ => ℕ)
  rw [slotSum, ← Finset.sum_product']
  apply Finset.sum_nbij' E E.symm
  · intro x hx
    apply Finset.mem_product.mpr
    exact ⟨mem_tuples.mpr fun i => mem_tuples.mp hx i,
      mem_tuples.mpr fun i => mem_tuples.mp hx i⟩
  · intro x hx
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hx
    apply mem_tuples.mpr
    intro i
    by_cases h : p i
    · simpa only [E, Equiv.piEquivPiSubtypeProd_symm_apply, dite_eq_left h] using
        mem_tuples.mp ha ⟨i,h⟩
    · simpa only [E, Equiv.piEquivPiSubtypeProd_symm_apply, dite_eq_right h] using
        mem_tuples.mp hb ⟨i,h⟩
  · intro x _
    exact E.symm_apply_apply x
  · intro x _
    exact E.apply_symm_apply x
  · intro x _
    have ha : tupleProduct (E x).1 * tupleProduct (E x).2 = tupleProduct x :=
      Fintype.prod_subtype_mul_prod_subtype p x
    have hb : tupleWeight (fun i : {i // p i} => f i) (E x).1 * tupleWeight (fun i : {i // ¬p i} => f i) (E x).2 =
        tupleWeight f x := Fintype.prod_subtype_mul_prod_subtype p (fun i => f i (x i))
    rw [ha, hb]

private theorem prod_singleton_subtype {ι M : Type*} [Fintype ι] [DecidableEq ι] [CommMonoid M]
    (i : ι) (g : ι → M) :
    (∏ j ∈ @Finset.univ {j // j = i} (Subtype.fintype (fun j => j = i)), g j) = g i := by
  let a : {j // j = i} := ⟨i, rfl⟩
  let : Fintype {j // j = i} := Subtype.fintype (fun j => j = i)
  exact Fintype.prod_eq_single a (fun j hj => False.elim (hj (Subtype.ext j.property)))

theorem slotSum_one_slot {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι)
    (N : ℕ) (lo : ι → ℕ) (f : ι → ℕ → ℂ) (W : ℕ → ℂ) :
    slotSum N lo f W =
      ∑ y ∈ tuples N (fun j : {j // j ≠ i} => lo j),
        ∑ x ∈ slotRange N (lo i),
          if tupleProduct y * x ≤ N then tupleWeight (fun j : {j // j ≠ i} => f j) y * f i x *
            W (tupleProduct y * x) else 0 := by
  classical
  let E := Equiv.piSplitAt i (fun _ => ℕ)
  rw [Finset.sum_comm, slotSum, ← Finset.sum_product']
  apply Finset.sum_nbij' E E.symm
  · intro x hx
    apply Finset.mem_product.mpr
    exact ⟨mem_tuples.mp hx i,
      mem_tuples.mpr fun j => mem_tuples.mp hx j⟩
  · intro x hx
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hx
    apply mem_tuples.mpr
    intro j
    by_cases h : j = i
    · subst j
      simpa [E] using ha
    · simpa only [E, Equiv.piSplitAt_symm_apply, dite_eq_right h] using
        mem_tuples.mp hb ⟨j,h⟩
  · intro x _
    exact E.symm_apply_apply x
  · intro x _
    exact E.apply_symm_apply x
  · intro x _
    have hprod : tupleProduct (E x).2 * (E x).1 = tupleProduct x := by
      change (∏ j : {j // j ≠ i}, x j) * x i = ∏ j, x j
      rw [mul_comm, ← prod_singleton_subtype i x]
      exact Fintype.prod_subtype_mul_prod_subtype (fun j => j = i) x
    have hweight : tupleWeight (fun j : {j // j ≠ i} => f j) (E x).2 * f i (E x).1 =
        tupleWeight f x := by
      change (∏ j : {j // j ≠ i}, f j (x j)) * f i (x i) = ∏ j, f j (x j)
      rw [mul_comm, ← prod_singleton_subtype i (fun j => f j (x j))]
      exact Fintype.prod_subtype_mul_prod_subtype (fun j => j = i) (fun j => f j (x j))
    rw [hprod, hweight]

theorem tupleProduct_mem {ι : Type*} [Fintype ι] {N : ℕ} {lo : ι → ℕ} {x : ι → ℕ}
    (hx : x ∈ tuples N lo) :
    0 < tupleProduct x ∧ tupleProduct lo ≤ tupleProduct x ∧
      tupleProduct x < tupleProduct lo * 2 ^ (Fintype.card ι) ∨ IsEmpty ι := by
  classical
  by_cases h : Nonempty ι
  · left
    have hmem (i : ι) := Finset.mem_inter.mp (mem_tuples.mp hx i)
    have hp (i : ι) : 0 < x i := (Finset.mem_Icc.mp (hmem i).2).1
    have hl (i : ι) := (Finset.mem_Ico.mp (hmem i).1).1
    have hu (i : ι) := (Finset.mem_Ico.mp (hmem i).1).2
    refine ⟨Finset.prod_pos (fun i _ => hp i), Finset.prod_le_prod (fun i _ => hl i), ?_⟩
    have := Finset.prod_lt_prod_of_nonempty₀ (s := Finset.univ)
      (fun i _ => hp i) (fun i _ => hu i) Finset.univ_nonempty
    simpa only [tupleProduct, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, mul_comm] using this
  · exact Or.inr (not_nonempty_iff.mp h)

theorem positive_tupleProduct {ι : Type*} [Fintype ι] {N : ℕ} {lo x : ι → ℕ}
    (hx : x ∈ tuples N lo) : 0 < tupleProduct x :=
  Finset.prod_pos fun i _ => (Finset.mem_Icc.mp
    (Finset.mem_inter.mp (mem_tuples.mp hx i)).2).1

theorem bounded_grouped_weight {ι : Type*} [Fintype ι] (hι : Fintype.card ι ≤ 8)
    (A : Finset (ι → ℕ)) (f : ι → ℕ → ℂ) (n : ℕ) (hn : 0 < n)
    (L : ℝ) (hL : 1 ≤ L) (hf : ∀ x ∈ A, ∀ i, ‖f i (x i)‖ ≤ L) :
    ‖groupedCoefficient A tupleProduct (tupleWeight f) n‖ ≤ L ^ 8 * (n.divisors.card : ℝ) ^ 8 := by
  classical
  let T := A.filter (fun x => tupleProduct x = n)
  have hsub : T ⊆ Fintype.piFinset (fun _ : ι => n.divisors) := by
    intro x hx
    have hprod := (Finset.mem_filter.mp hx).2
    apply Fintype.mem_piFinset.mpr
    intro i
    exact Nat.mem_divisors.mpr ⟨hprod ▸ Finset.dvd_prod_of_mem x (Finset.mem_univ i), hn.ne'⟩
  have hcard : T.card ≤ n.divisors.card ^ Fintype.card ι := by
    refine (Finset.card_le_card hsub).trans_eq ?_
    simp only [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ]
  have hcard' : T.card ≤ n.divisors.card ^ 8 := hcard.trans
    (pow_le_pow_right₀ (Finset.card_pos.mpr ⟨n, Nat.mem_divisors_self n hn.ne'⟩) hι)
  have hw (x : ι → ℕ) (hx : x ∈ T) : ‖tupleWeight f x‖ ≤ L ^ 8 := by
    rw [tupleWeight, Complex.norm_prod]
    calc
      _ ≤ ∏ _i : ι, L := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        (fun i _ => hf x (Finset.mem_filter.mp hx).1 i)
      _ ≤ _ := by simp only [Finset.prod_const, Finset.card_univ]; exact pow_le_pow_right₀ hL hι
  change ‖∑ x ∈ T, tupleWeight f x‖ ≤ _
  calc
    _ ≤ ∑ x ∈ T, ‖tupleWeight f x‖ := norm_sum_le _ _
    _ ≤ ∑ _x ∈ T, L ^ 8 := Finset.sum_le_sum hw
    _ = L ^ 8 * (T.card : ℝ) := by simp [mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hcard') (by positivity)

def restrictedCoefficient {ι : Type*} [Fintype ι] (N : ℕ) (A : Finset (ι → ℕ))
    (f : ι → ℕ → ℂ) (n : ℕ) : ℂ :=
  if 0 < n ∧ n ≤ N then groupedCoefficient A tupleProduct (tupleWeight f) n else 0

theorem restricted_coefficient_bound :
    ∃ J : ℝ, 0 < J ∧ ∀ᶠ N : ℕ in atTop,
      ∀ {ι : Type} [Fintype ι], Fintype.card ι ≤ 8 →
      ∀ (A : Finset (ι → ℕ)) (f : ι → ℕ → ℂ),
        (∀ x ∈ A, ∀ i, ‖f i (x i)‖ ≤ 1 + Real.log (N : ℝ)) →
      ∀ n : ℕ, ‖restrictedCoefficient N A f n‖ ≤ J * (N : ℝ) ^ (1 / 100000 : ℝ) := by
  obtain ⟨J, hJ, hdiv⟩ := MinorDivisorBounds.divisor_card_pow_le_rpow (m := 8)
    (by decide) (show (0 : ℝ) < 1 / 200000 by norm_num)
  refine ⟨J, hJ, ?_⟩
  have hlog := (isLittleO_log_rpow_rpow_atTop 8
    (show (0 : ℝ) < 1 / 200000 by norm_num)).def
    (show (0 : ℝ) < 1 / 256 by norm_num)
  have hL := (Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)).natCast_atTop
  filter_upwards [hlog.natCast_atTop, hL, eventually_ge_atTop (1 : ℕ)] with N hLog hL hN
  intro ι hι hcard A f hf n
  let X : ℝ := N
  let L := Real.log X
  have hX : 0 < X := by dsimp [X]; exact_mod_cast hN
  change ‖L ^ (8 : ℝ)‖ ≤ _ at hLog
  rw [show L ^ (8 : ℝ) = L ^ (8 : ℕ) by norm_num, Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ L ^ 8 by positivity),
    Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hX.le _)] at hLog
  have hlog' : (1 + L) ^ (8 : ℕ) ≤ X ^ (1 / 200000 : ℝ) := by
    calc
      _ ≤ (2 * L) ^ (8 : ℕ) := pow_le_pow_left₀ (by positivity) (by linarith) 8
      _ = 256 * L ^ (8 : ℕ) := by rw [mul_pow]; norm_num
      _ ≤ X ^ (1 / 200000 : ℝ) := by linarith only [hLog]
  unfold restrictedCoefficient
  split_ifs with hn
  · have hTau := (hdiv n hn.1).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg n)
        (show (n : ℝ) ≤ X by dsimp [X]; exact_mod_cast hn.2) (by norm_num)) hJ.le)
    refine (bounded_grouped_weight hcard A f n hn.1 (1 + L) (by linarith) hf).trans ?_
    calc
      _ ≤ X ^ (1 / 200000 : ℝ) * (J * X ^ (1 / 200000 : ℝ)) :=
        mul_le_mul hlog' hTau (by positivity) (Real.rpow_nonneg hX.le _)
      _ = _ := by
        rw [mul_left_comm, ← Real.rpow_add hX]
        congr 2
        norm_num
  · exact norm_zero.trans_le (by positivity)

open HyperbolicCutoffFourier in
theorem typeI_slot_identity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (N : ℕ) (lo : ι → ℕ) (f : ι → ℕ → ℂ) (W : ℕ → ℂ)
    (hlo : 0 < lo i) :
    slotSum N lo f W =
      ∑ k ∈ Finset.Icc 1 (N / lo i),
        restrictedCoefficient N (tuples N (fun j : {j // j ≠ i} => lo j))
          (fun j : {j // j ≠ i} => f j) k *
          ∑ n ∈ cutoffWindow (lo i) N k, f i n * W (k * n) := by
  classical
  let A := tuples N (fun j : {j // j ≠ i} => lo j)
  let B := A.filter (fun y => tupleProduct y ≤ N / lo i)
  let u := tupleWeight (fun j : {j // j ≠ i} => f j)
  let g := fun k : ℕ => ∑ n ∈ cutoffWindow (lo i) N k, f i n * W (k * n)
  rw [slotSum_one_slot i]
  have hinner (x : {j // j ≠ i} → ℕ) (hx : x ∈ A) :
      (∑ n ∈ slotRange N (lo i), if tupleProduct x * n ≤ N then
        u x * f i n * W (tupleProduct x * n) else 0) = u x * g (tupleProduct x) := by
    have hx₀ := positive_tupleProduct hx
    rw [← Finset.sum_filter, Finset.mul_sum]
    have hS : (slotRange N (lo i)).filter (fun n => tupleProduct x * n ≤ N) =
        cutoffWindow (lo i) N (tupleProduct x) := by
      ext n
      rw [Finset.mem_filter, slotRange, Finset.mem_inter, mem_cutoffWindow hx₀]
      constructor
      · exact fun h => ⟨h.1.1, h.2⟩
      · intro h
        refine ⟨⟨h.1, Finset.mem_Icc.mpr ⟨hlo.trans_le (Finset.mem_Ico.mp h.1).1, ?_⟩⟩, h.2⟩
        exact (Nat.le_mul_of_pos_left _ hx₀).trans h.2
    change _ = ∑ n ∈ cutoffWindow (lo i) N (tupleProduct x),
      u x * (f i n * W (tupleProduct x * n))
    rw [hS]
    apply Finset.sum_congr rfl
    intro _ _
    rw [mul_assoc]
  change (∑ y ∈ A, _) = _
  rw [Finset.sum_congr rfl hinner]
  have hmap : Set.MapsTo tupleProduct (B : Set ({j // j ≠ i} → ℕ)) ↑(Finset.Icc 1 (N / lo i)) := by
    intro x hx
    obtain ⟨ha, hb⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_Icc.mpr ⟨positive_tupleProduct ha, hb⟩
  calc
    _ = ∑ x ∈ B, u x * g (tupleProduct x) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro x hx hx'
      have hgt : N / lo i < tupleProduct x := by
        exact lt_of_not_ge (fun h => hx' (Finset.mem_filter.mpr ⟨hx,h⟩))
      have hE : cutoffWindow (lo i) N (tupleProduct x) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro n hn
        obtain ⟨hn, hkn⟩ := (mem_cutoffWindow (positive_tupleProduct hx)).mp hn
        have hh := (Nat.mul_le_mul_left (tupleProduct x) (Finset.mem_Ico.mp hn).1).trans hkn
        exact (not_le_of_gt hgt) ((Nat.le_div_iff_mul_le hlo).mpr (by simpa [Nat.mul_comm] using hh))
      simp [g, hE]
    _ = _ := by
      rw [← Finset.sum_fiberwise_of_maps_to hmap]
      apply Finset.sum_congr rfl
      intro k hk
      obtain ⟨hk₀, hkN⟩ := Finset.mem_Icc.mp hk
      have hkn : k ≤ N := hkN.trans (Nat.div_le_self _ _)
      have hh : B.filter (fun x => tupleProduct x = k) =
          A.filter (fun x => tupleProduct x = k) := by
        ext x
        simp only [B, Finset.mem_filter]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ hkN⟩, h.2⟩⟩
      unfold restrictedCoefficient groupedCoefficient
      rw [ite_eq_left ⟨hk₀, hkn⟩, ← hh]
      change (∑ x ∈ B.filter (fun x => tupleProduct x = k), u x * g (tupleProduct x)) = _
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2])

def dyadicProductRange (m : ℕ) : Finset ℕ := Ico (2 ^ m) (2 ^ (m + 8))

theorem tupleProduct_range {ι : Type*} [Fintype ι] (hι : Fintype.card ι ≤ 8)
    {N : ℕ} (b : ι → ℕ) {x : ι → ℕ} (hx : x ∈ tuples N (fun i => 2 ^ b i)) :
    tupleProduct x ∈ dyadicProductRange (∑ i, b i) := by
  have hp : tupleProduct (fun i => 2 ^ b i) = 2 ^ (∑ i, b i) :=
    Finset.prod_pow_eq_pow_sum _ _ _
  rcases tupleProduct_mem hx with h | h
  · exact Finset.mem_Ico.mpr ⟨hp ▸ h.2.1, h.2.2.trans_le (by
      rw [hp, pow_add]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hι))⟩
  · have hEmpty : IsEmpty ι := h
    simp [dyadicProductRange, tupleProduct]

theorem sum_over_product_bands {M : Type*} [AddCommMonoid M]
    (m : ℕ) (g : ℕ → M) :
    ∑ n ∈ dyadicProductRange m, g n =
      ∑ u ∈ Ico m (m + 8), ∑ n ∈ Ico (2 ^ u) (2 * 2 ^ u), g n := by
  have hmap : Set.MapsTo (Nat.log 2) (dyadicProductRange m : Set ℕ) ↑(Ico m (m + 8)) := by
    intro n hn
    obtain ⟨hn₁, hn₂⟩ := Finset.mem_Ico.mp hn
    exact Finset.mem_Ico.mpr ⟨Nat.le_log_of_pow_le (by decide : 1 < (2 : ℕ)) hn₁,
      (Nat.log_lt_iff_lt_pow (by decide : 1 < (2 : ℕ)) ((lt_of_lt_of_le (pow_pos (by decide : 0 < (2 : ℕ)) m) hn₁).ne')).mpr hn₂⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  apply sum_congr rfl
  intro u hu
  congr 1
  ext n
  rw [mem_filter, dyadicProductRange]
  obtain ⟨hu₁, hu₂⟩ := mem_Ico.mp hu
  constructor
  · rintro ⟨hn, hlog⟩
    have hpos : n ≠ 0 := by
      have hn₁ := (mem_Ico.mp hn).1
      exact (lt_of_lt_of_le (pow_pos (by decide : 0 < (2 : ℕ)) _) hn₁).ne'
    rw [← hlog, mem_Ico, mul_comm, ← pow_succ]
    exact ⟨Nat.pow_log_le_self _ hpos, Nat.lt_pow_succ_log_self (by decide) _⟩
  · intro hn
    obtain ⟨hn₁, hn₂⟩ := mem_Ico.mp hn
    have hn' : n < 2 ^ (u + 1) := by simpa [pow_succ, Nat.mul_comm] using hn₂
    exact ⟨mem_Ico.mpr ⟨(Nat.pow_le_pow_right (by decide) hu₁).trans hn₁,
      hn'.trans_le (Nat.pow_le_pow_right (by decide) (by omega))⟩,
      Nat.log_eq_of_pow_le_of_lt_pow hn₁ hn'⟩

def rectangleIndices (N u v : ℕ) : Finset (ℕ × ℕ) :=
  (Ico u (u + 8) ×ˢ Ico v (v + 8)).filter
    (fun j => 2 ^ j.1 * 2 ^ j.2 ≤ N)

theorem rectangleIndices_card (N u v : ℕ) : (rectangleIndices N u v).card ≤ 64 := by
  refine (Finset.card_filter_le _ _).trans_eq ?_
  simp [Nat.card_Ico]

def splitBox {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (N : ℕ) (b : ι → ℕ) (f : ι → ℕ → ℂ) (j : ℕ × ℕ) : Type2BoxAssembly.Box :=
  ⟨2 ^ j.2, 2 ^ j.1,
    restrictedCoefficient N (tuples N (fun i : {i // ¬p i} => 2 ^ b i))
      (fun i : {i // ¬p i} => f i),
    restrictedCoefficient N (tuples N (fun i : {i // p i} => 2 ^ b i))
      (fun i : {i // p i} => f i)⟩

open Type2BoxAssembly HyperbolicCutoffFourier in
theorem typeII_slot_identity {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (hp : Fintype.card {i // p i} ≤ 8) (hpc : Fintype.card {i // ¬ p i} ≤ 8)
    (N : ℕ) (b : ι → ℕ) (f : ι → ℕ → ℂ) (t : ℝ) :
    slotSum N (fun i => 2 ^ b i) f (fun n => e ((n : ℝ) * t)) =
      ∑ j ∈ rectangleIndices N (∑ i : {i // p i}, b i) (∑ i : {i // ¬p i}, b i),
        (splitBox p N b f j).eval N t := by
  classical
  let A := tuples N (fun i : {i // p i} => 2 ^ b i)
  let B := tuples N (fun i : {i // ¬p i} => 2 ^ b i)
  let wa := tupleWeight (fun i : {i // p i} => f i)
  let wb := tupleWeight (fun i : {i // ¬p i} => f i)
  let u := ∑ i : {i // p i}, b i
  let v := ∑ i : {i // ¬p i}, b i
  let W := fun n : ℕ => e ((n : ℝ) * t)
  have hA : Set.MapsTo tupleProduct (A : Set ({i // p i} → ℕ)) ↑(dyadicProductRange u) :=
    fun _ hx => tupleProduct_range hp _ hx
  have hB : Set.MapsTo tupleProduct (B : Set ({i // ¬p i} → ℕ)) ↑(dyadicProductRange v) :=
    fun _ hx => tupleProduct_range hpc _ hx
  rw [slotSum_split p]
  have h := regroup_bilinear A B _ _ tupleProduct tupleProduct hA hB wa wb
    (fun n k => if n*k ≤ N then W (n*k) else 0)
  simp only [mul_ite, mul_zero] at h
  rw [h]
  have hcoeff (n k : ℕ) (hn : 0 < n) (hk : 0 < k) :
      (if n*k ≤ N then groupedCoefficient A tupleProduct wa n *
        groupedCoefficient B tupleProduct wb k * W (n*k) else 0) =
      (if n*k ≤ N then restrictedCoefficient N A (fun i : {i // p i} => f i) n *
        restrictedCoefficient N B (fun i : {i // ¬p i} => f i) k * W (n*k) else 0) := by
    by_cases h : n*k ≤ N
    · have hnN := (Nat.le_mul_of_pos_right _ hk).trans h
      have hkN := (Nat.le_mul_of_pos_left _ hn).trans h
      simp [restrictedCoefficient, h, hn, hk, hnN, hkN, wa, wb]
    · simp [h]
  let R := fun n k => if n*k ≤ N then restrictedCoefficient N A (fun i : {i // p i} => f i) n *
        restrictedCoefficient N B (fun i : {i // ¬p i} => f i) k * W (n*k) else 0
  have he : (∑ n ∈ dyadicProductRange u, ∑ k ∈ dyadicProductRange v,
      if n*k ≤ N then groupedCoefficient A tupleProduct wa n * groupedCoefficient B tupleProduct wb k *
        W (n*k) else 0) = ∑ n ∈ dyadicProductRange u, ∑ k ∈ dyadicProductRange v, R n k := by
    apply Finset.sum_congr rfl
    intro n hn
    apply Finset.sum_congr rfl
    intro k hk
    exact hcoeff n k (lt_of_lt_of_le (by positivity) (Finset.mem_Ico.mp hn).1)
      (lt_of_lt_of_le (by positivity) (Finset.mem_Ico.mp hk).1)
  rw [he, sum_over_product_bands]
  calc
    _ = ∑ u' ∈ Ico u (u + 8), ∑ v' ∈ Ico v (v + 8),
        ∑ n ∈ Ico (2 ^ u') (2 * 2 ^ u'), ∑ k ∈ Ico (2 ^ v') (2 * 2 ^ v'), R n k := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm (s := Ico v (v + 8))]
      apply Finset.sum_congr rfl
      intro n _
      exact sum_over_product_bands v (R n)
    _ = _ := by
      rw [← Finset.sum_product']
      symm
      change (∑ j ∈ rectangleIndices N u v, ∑ n ∈ Ico (2 ^ j.1) (2 * 2 ^ j.1),
        ∑ k ∈ Ico (2 ^ j.2) (2 * 2 ^ j.2), R n k) = _
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro j hj hj'
      have hlarge : N < 2 ^ j.1 * 2 ^ j.2 :=
        lt_of_not_ge fun h => hj' (Finset.mem_filter.mpr ⟨hj,h⟩)
      apply Finset.sum_eq_zero
      intro n hn
      apply Finset.sum_eq_zero
      intro k hk
      exact ite_eq_right (not_le_of_gt (hlarge.trans_le
        (Nat.mul_le_mul (Finset.mem_Ico.mp hn).1 (Finset.mem_Ico.mp hk).1)))

end

end LinnikK3Outside.MinorSlotBoxes
