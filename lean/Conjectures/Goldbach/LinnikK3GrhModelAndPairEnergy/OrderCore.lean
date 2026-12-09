import Mathlib
import Conjectures.Goldbach.LinnikK3GrhModelAndPairEnergy.Ramanujan
import Conjectures.Goldbach.LinnikK3GrhModelAndPairEnergy.OrderCompute

/-
Adapted from Andrew D. Droll and contributors (goldbach-frontier), Copyright 2026.
Source: https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/tree/c4d6a49c122f7540282d9234887f505c7c3e7476
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Modifications: extracted pure-Mathlib order-average and singular-series components, sharded
decidable tile checks into parallel modules, and wrapped in local namespace K3OS.
-/

namespace Conjectures.Goldbach.LinnikK3GrhModelAndPairEnergy.K3OS

section

namespace Goldbach

open Finset

set_option maxHeartbeats 4000000 in
private theorem succ_pow_le_factorial_mul_two_pow (k a : ℕ) :
    (a + 1) ^ k ≤ (k.factorial * 2 ^ k) * 2 ^ a := by
  calc
    (a + 1) ^ k ≤ (a + k).descFactorial k := by
      simpa only [show a + k + 1 - k = a + 1 by omega] using
        (a + k).pow_sub_le_descFactorial k
    _ = k.factorial * (a + k).choose k := Nat.descFactorial_eq_factorial_mul_choose _ _
    _ ≤ k.factorial * 2 ^ (a + k) :=
      Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)
    _ = (k.factorial * 2 ^ k) * 2 ^ a := by rw [pow_add]; ac_rfl

set_option maxHeartbeats 4000000 in
private theorem succ_pow_le_prime_pow {k p : ℕ} (hp : 2 ^ k ≤ p) (a : ℕ) :
    (a + 1) ^ k ≤ p ^ a := by
  calc
    (a + 1) ^ k ≤ (2 ^ a) ^ k := Nat.pow_le_pow_left Nat.lt_two_pow_self k
    _ = (2 ^ k) ^ a := by rw [← pow_mul, Nat.mul_comm a k, pow_mul]
    _ ≤ p ^ a := Nat.pow_le_pow_left hp a

set_option maxHeartbeats 4000000 in
theorem card_divisors_pow_le (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, m ≠ 0 →
    (m.divisors.card : ℝ) ^ k ≤ C * m := by
  let B : ℕ := k.factorial * 2 ^ k
  have hB : 0 < B := Nat.mul_pos k.factorial_pos (pow_pos (by decide) _)
  refine ⟨(B ^ (2 ^ k) : ℕ), Nat.cast_pos.mpr (pow_pos hB _), ?_⟩
  intro m hm
  have hsmall : (m.primeFactors.filter (· < 2 ^ k)).card ≤ 2 ^ k := by
    calc
      _ ≤ (range (2 ^ k)).card :=
        card_le_card fun _ hp ↦ mem_range.mpr (mem_filter.mp hp).2
      _ = 2 ^ k := card_range _
  have hbound : m.divisors.card ^ k ≤ B ^ (2 ^ k) * m := by
    rw [Nat.card_divisors hm, ← Finset.prod_pow]
    calc
      _ ≤ ∏ p ∈ m.primeFactors, (if p < 2 ^ k then B else 1) * p ^ m.factorization p := by
        apply Finset.prod_le_prod'
        intro p hp
        split_ifs with h
        · have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
          exact (succ_pow_le_factorial_mul_two_pow k _).trans
            (Nat.mul_le_mul_left B (Nat.pow_le_pow_left hp2 _))
        · simpa only [one_mul] using succ_pow_le_prime_pow (not_lt.mp h) (m.factorization p)
      _ = B ^ (m.primeFactors.filter (· < 2 ^ k)).card * m := by
        rw [Finset.prod_mul_distrib, ← Finset.prod_filter, Finset.prod_const,
          ← Nat.prod_primeFactors_pow_factorization hm]
      _ ≤ B ^ (2 ^ k) * m := Nat.mul_le_mul_right m (Nat.pow_le_pow_right hB hsmall)
  exact_mod_cast hbound

set_option maxHeartbeats 4000000 in
theorem zeta_pow_apply_le_card_divisors_pow (j m : ℕ) (hj : 1 ≤ j) :
    (ArithmeticFunction.zeta ^ j) m ≤ m.divisors.card ^ (j - 1) := by
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, j = r + 1 := ⟨j - 1, (Nat.sub_add_cancel hj).symm⟩
  clear hj
  simp only [Nat.add_sub_cancel]
  induction r generalizing m with
  | zero => by_cases hm : m = 0 <;> simp [hm]
  | succ r ih =>
    rw [pow_succ, ArithmeticFunction.mul_zeta_apply]
    calc
      _ ≤ ∑ _d ∈ m.divisors, m.divisors.card ^ r := by
        refine sum_le_sum fun d hd ↦ (ih d).trans ?_
        obtain ⟨hdm, hm⟩ := Nat.mem_divisors.mp hd
        exact Nat.pow_le_pow_left (card_le_card (Nat.divisors_subset_of_dvd hm hdm)) r
      _ = _ := by simp [pow_succ']

end Goldbach

end


section

namespace Goldbach

open Finset

set_option maxHeartbeats 4000000 in
def TotientLowerBound : Prop :=
  ∀ q : ℕ, 1 ≤ q → (q : ℝ) ^ (3 / 4 : ℝ) ≤ 2 * (Nat.totient q : ℝ)

set_option maxHeartbeats 4000000 in
def ramanujanInt (q n : ℕ) : ℤ :=
  ∑ d ∈ (Nat.gcd q n).divisors, (d : ℤ) * ArithmeticFunction.moebius (q / d)

set_option maxHeartbeats 4000000 in
noncomputable def singularTrunc (R n : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 R,
    ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * (ramanujanInt q n : ℝ) /
      ((Nat.totient q : ℝ)) ^ 2

namespace Linnik

open scoped Classical
noncomputable section

set_option maxHeartbeats 4000000 in
def twinFactor (p : ℕ) : ℝ :=
  if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1
set_option maxHeartbeats 4000000 in
def C₂ : ℝ := ∏' p : ℕ, twinFactor p
set_option maxHeartbeats 4000000 in
def shiftFactor (h : ℕ) : ℝ :=
  ∏ p ∈ h.primeFactors.filter (2 < ·), ((p : ℝ)-1)/((p : ℝ)-2)
set_option maxHeartbeats 4000000 in
def eligible (d : ℕ) : Prop := Odd d ∧ Squarefree d
set_option maxHeartbeats 4000000 in
def hWeight (d : ℕ) : ℝ :=
  if eligible d then ∏ p ∈ d.primeFactors, (1 / ((p : ℝ)-2)) else 0
set_option maxHeartbeats 4000000 in
def ord (d : ℕ) : ℕ := if d = 1 then 1 else orderOf (2 : ZMod d)
set_option maxHeartbeats 4000000 in
def orderTerm (d : ℕ) : ℝ := hWeight d / (ord d : ℝ)
set_option maxHeartbeats 4000000 in
def sigma : ℝ := ∑' d : ℕ, orderTerm d
set_option maxHeartbeats 4000000 in
def orderPref (t : ℕ) : ℝ :=
  ∑ d ∈ (Icc 1 (2^t)).filter (fun d => eligible d ∧ ord d ≤ t), hWeight d
set_option maxHeartbeats 4000000 in
def orderSample (P k : ℕ) : ℝ :=
  ∏ p ∈ (Icc 3 P).filter (fun p => p.Prime ∧ ord p ∣ k), (1 + 1 / ((p : ℝ)-2))
set_option maxHeartbeats 4000000 in
def localMass (n : ℕ) : ℝ := ∑ d ∈ n.divisors, hWeight d
set_option maxHeartbeats 4000000 in
def series (n : ℕ) : ℝ := if 0 < n ∧ Even n then 2*C₂*localMass n else 0
set_option maxHeartbeats 4000000 in
def lk_order_average : Prop :=
  ∀ l : ℕ, 0 < l → (∑ ν ∈ Icc 1 l, ∑ μ ∈ (Icc 1 l).erase ν,
    localMass (Nat.dist (2^ν) (2^μ))) ≤ (l : ℝ)^2*sigma
set_option maxHeartbeats 4000000 in
def lk_twin : Prop :=
  Multipliable twinFactor ∧ 6601/10000 < C₂ ∧ C₂ < 6602/10000 ∧ Real.log 2 < 694/1000
set_option maxHeartbeats 4000000 in
def lk_order_growth : Prop :=
  ∀ t : ℕ, 2^14 ≤ t → orderPref t ≤ 12*Real.log t
set_option maxHeartbeats 4000000 in
def lk_order_sample : Prop :=
  let U := orderSample (2^17)
  let I := Icc 1 (2^14 : ℕ)
  10^9 * (∑ k ∈ I, U k) ≤ 31726406582170 ∧
    10^9 * (∑ k ∈ I, (k : ℝ)*U k) ≤ 259964609693760739
set_option maxHeartbeats 4000000 in
def lk_order_sum : Prop := Summable orderTerm ∧ sigma < 1952/1000

end
end Linnik
end Goldbach
end


section

namespace Goldbach.Linnik

open Finset
open scoped Classical
noncomputable section

set_option maxHeartbeats 4000000 in
lemma odd_of_dvd_odd {a b : ℕ} (hab : a ∣ b) (hb : Odd b) : Odd a :=
  Nat.not_even_iff_odd.mp fun ha =>
    (Nat.not_even_iff_odd.mpr hb) (even_iff_two_dvd.mpr (ha.two_dvd.trans hab))

set_option maxHeartbeats 4000000 in
lemma prime_gt_two_of_odd {d p : ℕ} (hd : Odd d) (hp : p ∈ d.primeFactors) : 2 < p :=
  (Nat.prime_of_mem_primeFactors hp).odd_iff.mp
    (odd_of_dvd_odd (Nat.dvd_of_mem_primeFactors hp) hd)

set_option maxHeartbeats 4000000 in
lemma hWeight_nonneg (d : ℕ) : 0 ≤ hWeight d := by
  unfold hWeight
  split_ifs with hd
  · apply prod_nonneg
    intro p hp
    have hp' : (2 : ℝ) < p := by exact_mod_cast prime_gt_two_of_odd hd.1 hp
    positivity
  · exact le_rfl

set_option maxHeartbeats 4000000 in
@[simp] lemma hWeight_one : hWeight 1 = 1 := by
  simp [hWeight, eligible]

set_option maxHeartbeats 4000000 in
@[simp] lemma hWeight_zero : hWeight 0 = 0 := by
  simp [hWeight, eligible]

set_option maxHeartbeats 4000000 in
lemma squarefree_prime_prod {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hs p hp) (hs q hq)).mpr hpq)
  · intro p hp
    exact (hs p hp).squarefree

set_option maxHeartbeats 4000000 in
lemma sum_squarefree_divisors (n : ℕ) (hn : n ≠ 0) (f : ℕ → ℝ) :
    (∑ d ∈ n.divisors.filter eligible, ∏ p ∈ d.primeFactors, f p) =
      ∏ p ∈ n.primeFactors.filter (2 < ·), (1 + f p) := by
  rw [prod_one_add]
  refine sum_bij (fun d _ => d.primeFactors) ?_ ?_ ?_ ?_
  · intro d hd
    obtain ⟨hd, hed⟩ := mem_filter.mp hd
    apply mem_powerset.mpr
    intro p hp
    exact mem_filter.mpr
      ⟨Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) hn hp, prime_gt_two_of_odd hed.1 hp⟩
  · intro a ha b hb hab
    rw [← Nat.prod_primeFactors_of_squarefree (mem_filter.mp ha).2.2,
      ← Nat.prod_primeFactors_of_squarefree (mem_filter.mp hb).2.2, hab]
  · intro s hs
    have hsub := mem_powerset.mp hs
    have hprime : ∀ p ∈ s, p.Prime := fun p hp =>
      Nat.prime_of_mem_primeFactors (mem_filter.mp (hsub hp)).1
    have hs' : s ⊆ n.primeFactors := fun p hp => (mem_filter.mp (hsub hp)).1
    have hdvd : (∏ p ∈ s, p) ∣ n :=
      (Finset.prod_dvd_prod_of_subset _ _ _ hs').trans n.prod_primeFactors_dvd
    have hodd : Odd (∏ p ∈ s, p) := by
      apply Nat.coprime_two_left.mp
      rw [Nat.prime_two.coprime_iff_not_dvd]
      intro hv
      obtain ⟨p, hp, hpv⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff _).mp hv
      have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (hprime p hp)).mp hpv
      exact (Nat.ne_of_lt (mem_filter.mp (hsub hp)).2) he
    exact ⟨∏ p ∈ s, p, mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hn⟩,
      hodd, squarefree_prime_prod hprime⟩, Nat.primeFactors_prod hprime⟩
  · intro d _
    rfl

set_option maxHeartbeats 4000000 in
lemma localMass_eq_shiftFactor {n : ℕ} (hn : n ≠ 0) : localMass n = shiftFactor n := by
  unfold localMass hWeight shiftFactor
  rw [← sum_filter, sum_squarefree_divisors n hn]
  apply prod_congr rfl
  intro p hp
  have hp' : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
  field_simp [show (p : ℝ) - 2 ≠ 0 by linarith]
  ring

set_option maxHeartbeats 4000000 in
lemma ord_dvd_iff {d k : ℕ} : ord d ∣ k ↔ d ∣ 2 ^ k - 1 := by
  by_cases hd : d = 1
  · subst d
    simp [ord]
  rw [ord, if_neg hd, orderOf_dvd_iff_pow_eq_one]
  have hpow : (1 : ℕ) ≤ 2 ^ k := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide))
  rw [← Nat.modEq_iff_dvd' hpow, Nat.ModEq.comm, ← ZMod.natCast_eq_natCast_iff]
  push_cast
  rfl

set_option maxHeartbeats 4000000 in
lemma ord_pos {d : ℕ} (hd : Odd d) : 0 < ord d := by
  by_cases h : d = 1
  · simp [h, ord]
  have hd0 : NeZero d := ⟨by rintro rfl; simp at hd⟩
  let u := ZMod.unitOfCoprime 2 hd.coprime_two_left
  have hu : (u : ZMod d) = 2 := by simp [u]
  rw [ord, if_neg h, ← hu, orderOf_units]
  exact orderOf_pos u

set_option maxHeartbeats 4000000 in
lemma ord_le_index {d t : ℕ} (hd : eligible d) (ht : ord d ≤ t) :
    1 ≤ d ∧ d ≤ 2 ^ t := by
  have ho := ord_pos hd.1
  have hpow : 1 < (2 : ℕ) ^ ord d := one_lt_pow₀ (by decide) ho.ne'
  have hv : d ∣ 2 ^ ord d - 1 := ord_dvd_iff.mp dvd_rfl
  exact ⟨Nat.one_le_iff_ne_zero.mpr hd.2.ne_zero,
    (Nat.le_of_dvd (by omega) hv).trans
      ((Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) ht))⟩

set_option maxHeartbeats 4000000 in
lemma orderTerm_nonneg (d : ℕ) : 0 ≤ orderTerm d :=
  div_nonneg (hWeight_nonneg d) (Nat.cast_nonneg _)

set_option maxHeartbeats 4000000 in
lemma prod_one_add_le_exp (s : Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ p ∈ s, 0 ≤ f p) :
    (∏ p ∈ s, (1 + f p)) ≤ Real.exp (∑ p ∈ s, f p) := by
  rw [Real.exp_sum]
  exact prod_le_prod₀ (fun p hp => by linarith [hf p hp])
    (fun p _ => by linarith [Real.add_one_le_exp (f p)])

end
end Goldbach.Linnik

end

section

namespace Goldbach.Linnik

open Finset
open scoped Classical
noncomputable section

set_option maxHeartbeats 4000000 in
lemma sum_telescope_le {s : Finset ℕ} {a : ℕ} {f g : ℕ → ℝ}
    (hs : ∀ j ∈ s, a ≤ j)
    (hf : ∀ j ∈ s, f j ≤ g j - g (j + 1))
    (hg : ∀ j ≥ a, 0 ≤ g j)
    (hg' : ∀ j ≥ a, g (j + 1) ≤ g j) :
    (∑ j ∈ s, f j) ≤ g a := by
  let b := max a (s.sup id + 1)
  have hab : a ≤ b := le_max_left _ _
  have hs' : s ⊆ Ico a b := by
    intro j hj
    have hle : j ≤ s.sup id := le_sup (f := id) hj
    exact mem_Ico.mpr ⟨hs j hj, (Nat.lt_succ_of_le hle).trans_le (le_max_right _ _)⟩
  calc
    (∑ j ∈ s, f j) ≤ ∑ j ∈ s, (g j - g (j + 1)) := sum_le_sum hf
    _ ≤ ∑ j ∈ Ico a b, (g j - g (j + 1)) :=
      sum_le_sum_of_subset_of_nonneg hs' fun j hj _ => sub_nonneg.mpr (hg' j (mem_Ico.mp hj).1)
    _ = g a - g b := by
      rw [sum_Ico_eq_sum_range]
      have h := Finset.sum_range_sub (fun i => g (a + i)) (b - a)
      have h' : a + (b - a) = b := by omega
      simpa [Nat.add_assoc, h', neg_sub] using congrArg Neg.neg h
    _ ≤ g a := sub_le_self _ (hg b hab)

set_option maxHeartbeats 4000000 in
lemma sum_over_odd_le {s : Finset ℕ} {a : ℕ} {f g : ℕ → ℝ}
    (hs : ∀ p ∈ s, Odd p ∧ 2 * a + 1 ≤ p)
    (hf : ∀ j ≥ a, f (2 * j + 1) ≤ g j - g (j + 1))
    (hg : ∀ j ≥ a, 0 ≤ g j)
    (hg' : ∀ j ≥ a, g (j + 1) ≤ g j) :
    (∑ p ∈ s, f p) ≤ g a := by
  have hodd (p : ℕ) (hp : p ∈ s) : 2 * (p / 2) + 1 = p := by
    have := Nat.odd_iff.mp (hs p hp).1
    omega
  calc
    (∑ p ∈ s, f p) = ∑ j ∈ s.image (· / 2), f (2 * j + 1) := by
      rw [sum_image]
      · exact sum_congr rfl fun p hp => by rw [hodd p hp]
      · intro p hp q hq h
        change p / 2 = q / 2 at h
        have := hodd p hp
        have := hodd q hq
        omega
    _ ≤ g a := by
      have ha : ∀ j ∈ s.image (· / 2), a ≤ j := by
        intro j hj
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hj
        have := (hs p hp).2
        omega
      exact sum_telescope_le ha (fun j hj => hf j (ha j hj)) hg hg'

set_option maxHeartbeats 4000000 in
lemma sum_odd_reciprocal_gap {s : Finset ℕ} (hs : ∀ p ∈ s, Odd p ∧ 2 < p) :
    (∑ p ∈ s, 1 / ((p : ℝ) * ((p : ℝ) - 2))) ≤ 1 / 2 := by
  let g : ℕ → ℝ := fun j => 1 / (2 * (2 * (j : ℝ) - 1))
  have h := sum_over_odd_le (a := 1) (f := fun p => 1 / ((p : ℝ) * ((p : ℝ) - 2)))
    (g := g) (fun p hp => ⟨(hs p hp).1, by have := (hs p hp).2; omega⟩) ?_ ?_ ?_
  · convert h using 1 <;> norm_num [g]
  · intro j hj
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    dsimp [g]
    push_cast
    have hne' : 2 * ((j : ℝ) + 1) - 1 = 2 * (j : ℝ) + 1 := by ring
    rw [hne', show 2 * (j : ℝ) + 1 - 2 = 2 * (j : ℝ) - 1 by ring]
    have hpos : 0 < 2 * (j : ℝ) - 1 := by linarith
    have hne : 2 * (j : ℝ) + 1 ≠ 0 := by positivity
    apply le_of_eq
    field_simp [hpos.ne', hne] <;> ring
  · intro j hj
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    dsimp [g]
    exact div_nonneg zero_le_one (by linarith)
  · intro j hj
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    dsimp [g]
    push_cast
    exact one_div_le_one_div_of_le (by linarith) (by linarith)

set_option maxHeartbeats 4000000 in
lemma log_two_upper : Real.log 2 < 694 / 1000 :=
  Real.log_two_lt_d9.trans (by norm_num)

set_option maxHeartbeats 4000000 in
lemma log_two_lower : (69 : ℝ) / 100 < Real.log 2 :=
  (by norm_num : (69 : ℝ) / 100 < 0.6931471803).trans Real.log_two_gt_d9

set_option maxHeartbeats 4000000 in
lemma log_prime_product_le {s : Finset ℕ} {n : ℕ} (hn : n ≠ 0)
    (hs : s ⊆ n.primeFactors) :
    (∑ p ∈ s, Real.log p) ≤ Real.log n := by
  have hp (p : ℕ) (hp : p ∈ s) : 0 < p := (Nat.prime_of_mem_primeFactors (hs hp)).pos
  have h : (∏ p ∈ s, p) ≤ n :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hn)
      ((Finset.prod_dvd_prod_of_subset _ _ _ hs).trans n.prod_primeFactors_dvd)
  rw [← Real.log_prod (fun p hp' => Nat.cast_ne_zero.mpr (hp p hp').ne'), ← Nat.cast_prod]
  exact Real.log_le_log (by exact_mod_cast Finset.prod_pos hp) (by exact_mod_cast h)

set_option maxHeartbeats 4000000 in
lemma prime_count_log_le {s : Finset ℕ} {n : ℕ} {w : ℝ} (hn : n ≠ 0)
    (hs : s ⊆ n.primeFactors) (hw : 0 < w) (hsw : ∀ p ∈ s, w ≤ (p : ℝ)) :
    (s.card : ℝ) * Real.log w ≤ Real.log n := by
  calc
    _ = ∑ _p ∈ s, Real.log w := by simp
    _ ≤ ∑ p ∈ s, Real.log p :=
      sum_le_sum fun p hp => Real.log_le_log hw (hsw p hp)
    _ ≤ _ := log_prime_product_le hn hs

end
end Goldbach.Linnik

end

section

namespace Goldbach.Linnik

open Finset MeasureTheory
open scoped Classical
noncomputable section

set_option maxHeartbeats 4000000 in
private lemma log_over_prime_le {s : Finset ℕ} {w : ℕ} (hw : 1 ≤ w)
    (hs : ∀ p ∈ s, p.Prime ∧ p ≤ w) :
    (∑ p ∈ s, Real.log p / (p : ℝ)) ≤ 2 * Real.log w := by
  have hw' : (0 : ℝ) < w := Nat.cast_pos.mpr hw
  have hsub : s ⊆ w.factorial.primeFactors := by
    intro p hp
    obtain ⟨hprime, hle⟩ := hs p hp
    exact Nat.mem_primeFactors.mpr ⟨hprime, Nat.dvd_factorial hprime.pos hle,
      Nat.factorial_ne_zero w⟩
  have hd (p : ℕ) (hp : p ∈ s) :
      (w : ℝ) * (Real.log p / (p : ℝ)) ≤
        2 * ((w.factorial.factorization p : ℕ) : ℝ) * Real.log p := by
    obtain ⟨hprime, hpw⟩ := hs p hp
    have hpf : w / p ≤ w.factorial.factorization p := by
      rw [Nat.factorization_factorial hprime (b := Nat.log p w + 2) (by omega)]
      have hmem : 1 ∈ Ico 1 (Nat.log p w + 2) := mem_Ico.mpr ⟨le_rfl, by omega⟩
      simpa using (single_le_sum (f := fun i => w / p ^ i) (fun i _ => Nat.zero_le _) hmem)
    have hwp : w ≤ 2 * (w / p) * p := by
      have hquot := Nat.div_pos hpw hprime.pos
      have hm := Nat.div_add_mod w p
      have hmod := Nat.mod_lt w hprime.pos
      have hge : p ≤ (w / p) * p := by
        simpa using Nat.mul_le_mul_right p hquot
      nlinarith
    have hwp' : (w : ℝ) / (p : ℝ) ≤ 2 * ((w / p : ℕ) : ℝ) := by
      apply (div_le_iff₀ (Nat.cast_pos.mpr hprime.pos)).mpr
      exact_mod_cast hwp
    have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hprime.one_lt.le)
    calc
      _ = ((w : ℝ) / (p : ℝ)) * Real.log p := by ring
      _ ≤ (2 * ((w / p : ℕ) : ℝ)) * Real.log p := mul_le_mul_of_nonneg_right hwp' hlog
      _ ≤ _ := by gcongr
  have hfac : Real.log (w.factorial : ℝ) =
      ∑ p ∈ w.factorial.primeFactors, (w.factorial.factorization p : ℝ) * Real.log p := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization (Nat.factorial_ne_zero w)]
    rw [Nat.cast_prod, Real.log_prod]
    · simp only [Nat.cast_pow, Real.log_pow]
    · intro p hp
      exact Nat.cast_ne_zero.mpr (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)
  have hlogfac : Real.log (w.factorial : ℝ) ≤ (w : ℝ) * Real.log w := by
    rw [← Finset.prod_range_add_one_eq_factorial, Nat.cast_prod, Real.log_prod]
    · calc
        _ ≤ ∑ _j ∈ range w, Real.log w := by
          apply sum_le_sum fun j hj => Real.log_le_log (by positivity) ?_
          exact_mod_cast (show j + 1 ≤ w from mem_range.mp hj)
        _ = _ := by simp
    · intro j _
      positivity
  have hnon (p : ℕ) (hp : p ∈ w.factorial.primeFactors) :
      0 ≤ (w.factorial.factorization p : ℝ) * Real.log p :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg
      (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le))
  calc
    _ ≤ 2 * Real.log (w.factorial : ℝ) / (w : ℝ) := by
      apply (le_div_iff₀ hw').mpr
      rw [mul_comm _ (w : ℝ), mul_sum, hfac, mul_sum]
      refine (sum_le_sum fun p hp => ?_).trans
        (sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => mul_nonneg (by norm_num) (hnon p hp))
      rw [← mul_assoc]
      exact hd p hp
    _ ≤ _ := (div_le_iff₀ hw').mpr (by nlinarith)

set_option maxHeartbeats 4000000 in
private lemma log_over_gap_le {s : Finset ℕ} {w : ℕ} (hw : 1 ≤ w)
    (hs : ∀ p ∈ s, p.Prime ∧ p ≤ w) :
    (∑ p ∈ s, Real.log p / ((p : ℝ) - 1)) ≤ 2 * Real.log w + 2 := by
  let g : ℕ → ℝ := fun j => (2 + Real.log j) / (j : ℝ)
  have hstep (j : ℕ) (hj : 1 ≤ j) :
      Real.log (j + 1 : ℕ) / (((j + 1 : ℕ) : ℝ) * (j : ℝ)) ≤ g j - g (j + 1) := by
    have hpos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have he := Real.log_le_sub_one_of_pos (div_pos (show 0 < (j : ℝ) + 1 by positivity) hpos)
    rw [Real.log_div (by positivity : (j : ℝ) + 1 ≠ 0) hpos.ne'] at he
    have ha : Real.log ((j : ℝ) + 1) - Real.log j ≤ 1 / (j : ℝ) := by
      convert he using 1
      field_simp
      ring
    have hb := mul_le_mul_of_nonneg_left ha (show 0 ≤ (j : ℝ) + 1 by positivity)
    have hc : ((j : ℝ) + 1) * (1 / j) ≤ 2 := by
      have hrewrite : ((j : ℝ) + 1) * (1 / j) = 1 + 1 / j := by field_simp
      rw [hrewrite]
      linarith [div_le_one hpos |>.mpr hj']
    dsimp [g]
    push_cast
    field_simp [hpos, show 0 < (j : ℝ) + 1 by positivity]
    nlinarith
  have hsum : (∑ p ∈ s, Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) ≤ 2 := by
    have hge (p : ℕ) (hp : p ∈ s) : 2 ≤ p := (hs p hp).1.two_le
    calc
      _ = ∑ j ∈ s.image (· - 1),
          Real.log (j + 1 : ℕ) / (((j + 1 : ℕ) : ℝ) * (j : ℝ)) := by
        rw [sum_image]
        · refine sum_congr rfl fun p hp => ?_
          rw [Nat.sub_add_cancel (show 1 ≤ p by have := hge p hp; omega),
            Nat.cast_sub (show 1 ≤ p by have := hge p hp; omega), Nat.cast_one]
        · intro p hp q hq h
          change p - 1 = q - 1 at h
          have := hge p hp
          have := hge q hq
          omega
      _ ≤ g 1 := by
        apply sum_telescope_le (g := g)
        · intro j hj
          obtain ⟨p, hp, rfl⟩ := mem_image.mp hj
          have := hge p hp
          omega
        · intro j hj
          obtain ⟨p, hp, rfl⟩ := mem_image.mp hj
          exact hstep _ (by have := hge p hp; omega)
        · intro j hj
          exact div_nonneg (by linarith [Real.log_nonneg (by exact_mod_cast hj : (1 : ℝ) ≤ j)])
            (Nat.cast_nonneg _)
        · intro j hj
          have hpos : 0 ≤ Real.log (j + 1 : ℕ) / (((j + 1 : ℕ) : ℝ) * (j : ℝ)) :=
            div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ j + 1 by omega))) (by positivity)
          exact sub_nonneg.mp (hpos.trans (hstep j hj))
      _ = 2 := by simp [g]
  have he (p : ℕ) (hp : p ∈ s) :
      Real.log p / ((p : ℝ) - 1) = Real.log p / (p : ℝ) +
        Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) := by
    have hp' : (1 : ℝ) < p := by exact_mod_cast (hs p hp).1.one_lt
    field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
    ring
  rw [sum_congr rfl he, sum_add_distrib]
  exact add_le_add (log_over_prime_le hw hs) hsum

set_option maxHeartbeats 4000000 in
private lemma rpow_series_le (η : ℝ) (hη : 0 < η) :
    (∑' n : ℕ, (n : ℝ) ^ (-1 - η)) ≤ 1 + 1 / η := by
  have hα : (-1 - η : ℝ) < -1 := by linarith
  have hs : Summable (fun n : ℕ => (n : ℝ) ^ (-1 - η)) := Real.summable_nat_rpow.mpr hα
  have hi := AntitoneOn.tsum_comp_add_le_integral (f := fun x : ℝ => x ^ (-1 - η)) 1
    (fun a ha b _ hab => Real.rpow_le_rpow_of_nonpos
      (show 0 < a by exact zero_lt_one.trans_le (by simpa using ha)) hab (by linarith))
    (integrableOn_Ioi_rpow_of_lt hα (by norm_num : (0 : ℝ) < (1 : ℕ)))
    (fun x hx => by
      have h : (1 : ℝ) < x := by simpa using hx
      exact Real.rpow_nonneg (zero_le_one.trans h.le) _)
  rw [integral_Ioi_rpow_of_lt hα (by norm_num : (0 : ℝ) < (1 : ℕ))] at hi
  have ht : (∑' n : ℕ, ((n + 1 + 1 : ℕ) : ℝ) ^ (-1 - η)) ≤ 1 / η := by
    simpa only [Nat.cast_one, Real.one_rpow, show (-1 - η + 1) = -η by ring,
      div_neg, neg_div, neg_neg] using hi
  have htail : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-1 - η)) :=
    hs.comp_injective Nat.succ_injective
  rw [hs.tsum_eq_zero_add, htail.tsum_eq_zero_add]
  simpa [Real.zero_rpow (show -1 - η ≠ 0 by linarith)] using add_le_add_left ht 1

set_option maxHeartbeats 4000000 in
private lemma finite_zeta_le {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime)
    {η : ℝ} (hη : 0 < η) :
    (∏ p ∈ s, (1 - (p : ℝ) ^ (-1 - η))⁻¹) ≤ 1 + 1 / η := by
  let f : ℕ →* ℝ := {
    toFun := fun n => (n : ℝ) ^ (-1 - η)
    map_one' := by simp
    map_mul' := fun a b => by
      simp only [Nat.cast_mul]
      exact Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b) }
  have hsf : Summable f := Real.summable_nat_rpow.mpr (by linarith)
  have he := EulerProduct.prod_filter_prime_geometric_eq_tsum_factoredNumbers hsf s
  rw [filter_true_of_mem hs] at he
  change (∏ p ∈ s, (1 - f p)⁻¹) ≤ _
  rw [he]
  exact (tsum_comp_le_tsum_of_inj hsf (fun _ => by exact Real.rpow_nonneg (Nat.cast_nonneg _) _)
    Subtype.val_injective).trans (rpow_series_le _ hη)

set_option maxHeartbeats 4000000 in
private lemma inverse_factor_le {p η : ℝ} (hp : 1 < p) (hη : 0 < η) :
    (1 - 1 / p)⁻¹ ≤ (1 - p ^ (-1 - η))⁻¹ * Real.exp (η * Real.log p / (p - 1)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have ha : 0 < 1 - 1 / p := sub_pos.mpr ((div_lt_one hp0).mpr hp)
  have hb : 0 < 1 - p ^ (-1 - η) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hp (by linarith))
  have he : p ^ (-1 - η) = p⁻¹ * Real.exp (-(η * Real.log p)) := by
    rw [sub_eq_add_neg, Real.rpow_add hp0, Real.rpow_neg_one, Real.rpow_def_of_pos hp0]
    ring_nf
  have hfrac : (1 - p ^ (-1 - η)) / (1 - 1 / p) =
      1 + (1 - Real.exp (-(η * Real.log p))) / (p - 1) := by
    rw [he]
    field_simp [hp0.ne', (sub_pos.mpr hp).ne', ha.ne']
    <;> ring
  calc
    _ = (1 - p ^ (-1 - η))⁻¹ * ((1 - p ^ (-1 - η)) / (1 - 1 / p)) := by
      field_simp [hb.ne', ha.ne']
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hb.le)
      rw [hfrac]
      have h := div_le_div_of_nonneg_right
        (show 1 - Real.exp (-(η * Real.log p)) ≤ η * Real.log p by
          linarith [Real.add_one_le_exp (-(η * Real.log p))]) (sub_nonneg.mpr hp.le)
      linarith [Real.add_one_le_exp (η * Real.log p / (p - 1))]

set_option maxHeartbeats 4000000 in
private lemma exp_five_thirds_lt : Real.exp ((5 : ℝ) / 3) < 11 / 2 := by
  have h : Real.exp ((5 : ℝ) / 3) ^ 3 < ((11 : ℝ) / 2) ^ 3 := by
    rw [← Real.exp_nat_mul]
    have he : Real.exp ((↑(3 : ℕ) : ℝ) * (5 / 3)) = Real.exp 1 ^ 5 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [he]
    exact (pow_lt_pow_left₀ Real.exp_one_lt_d9 (by positivity) (by decide : 5 ≠ 0)).trans
      (by norm_num)
  exact (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp h

set_option maxHeartbeats 4000000 in
private lemma small_prime_product {w : ℕ} {s : Finset ℕ}
    (hw : 2 ≤ w) (ht : 19 < Real.log w)
    (hs : ∀ p ∈ s, p.Prime ∧ 2 < p ∧ p ≤ w) :
    (∏ p ∈ s, (1 + 1 / ((p : ℝ) - 2))) ≤
      (51 / 100 : ℝ) * (1 + 2 * Real.log w) * Real.exp (3 / 2 + 1 / Real.log w) := by
  let t := Real.log (w : ℝ)
  let η := 1 / (2 * t)
  have ht0 : 0 < t := by linarith
  have hη : 0 < η := by positivity
  have hsum := log_over_gap_le (w := w) (by omega)
    (fun p hp => ⟨(hs p hp).1, (hs p hp).2.2⟩)
  have hcorr : (∏ p ∈ s, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2)))) ≤ Real.exp (1 / 2) :=
    (prod_one_add_le_exp _ _ (fun p hp => by
      have hp' : (2 : ℝ) < p := by exact_mod_cast (hs p hp).2.1
      positivity)).trans (Real.exp_le_exp.mpr (sum_odd_reciprocal_gap
        (fun p hp => ⟨(hs p hp).1.odd_iff.mpr (hs p hp).2.1, (hs p hp).2.1⟩)))
  have h2 : 2 ∉ s := fun h => by have := (hs 2 h).2.1; omega
  have hF : 0 < 1 - (2 : ℝ) ^ (-1 - η) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  have hz := finite_zeta_le (s := insert 2 s)
    (by intro p hp; rcases mem_insert.mp hp with rfl | hp <;> first | exact Nat.prime_two | exact (hs p hp).1)
    hη
  rw [prod_insert h2] at hz
  simp only [Nat.cast_ofNat] at hz
  have hz' := (inv_mul_le_iff₀ hF).mp hz
  have hη' : η ≤ 1 / 38 := by
    exact one_div_le_one_div_of_le (by norm_num) (by dsimp [t]; linarith)
  have hfzero : 1 - (2 : ℝ) ^ (-1 - η) ≤ 51 / 100 := by
    have he : (2 : ℝ) ^ (-1 - η) = 1 / 2 * Real.exp (-(η * Real.log 2)) := by
      rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_neg_one,
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), one_div]
      ring_nf
    have hηlog : η * Real.log 2 ≤ (694 / 1000) / 38 := by
      calc
        _ ≤ (1 / 38 : ℝ) * (694 / 1000) :=
          mul_le_mul hη' log_two_upper.le (Real.log_nonneg (by norm_num)) (by norm_num)
        _ = _ := by ring
    rw [he]
    linarith [Real.add_one_le_exp (-(η * Real.log 2))]
  have hsum' : η * (∑ p ∈ s, Real.log p / ((p : ℝ) - 1)) ≤ 1 + 1 / t := by
    refine (mul_le_mul_of_nonneg_left hsum hη.le).trans_eq ?_
    dsimp [η, t]
    field_simp [show Real.log (w : ℝ) ≠ 0 from ht0.ne']
  have heta : 1 + 1 / η = 1 + 2 * t := by dsimp [η]; field_simp
  have hval (p : ℕ) (hp : p ∈ s) :
      1 + 1 / ((p : ℝ) - 2) =
        (1 - 1 / (p : ℝ))⁻¹ * (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) := by
    have hp' : (2 : ℝ) < p := by exact_mod_cast (hs p hp).2.1
    field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 2 ≠ 0 by linarith,
      show (p : ℝ) - 1 ≠ 0 by linarith]
    <;> ring
  calc
    _ = (∏ p ∈ s, (1 - 1 / (p : ℝ))⁻¹) *
        (∏ p ∈ s, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2)))) := by
          rw [prod_congr rfl hval, prod_mul_distrib]
    _ ≤ ((51 / 100) * (1 + 2 * t) * Real.exp (1 + 1 / t)) * Real.exp (1 / 2) := by
      refine mul_le_mul ?_ hcorr ?_ ?_
      · calc
          _ ≤ ∏ p ∈ s, ((1 - (p : ℝ) ^ (-1 - η))⁻¹ *
              Real.exp (η * Real.log p / ((p : ℝ) - 1))) := by
            apply prod_le_prod₀
            · intro p hp
              have hp' : (1 : ℝ) < p := by exact_mod_cast (hs p hp).1.one_lt
              exact inv_nonneg.mpr (sub_nonneg.mpr ((div_le_one (by positivity)).mpr hp'.le))
            · intro p hp
              exact inverse_factor_le (by exact_mod_cast (hs p hp).1.one_lt) hη
          _ = (∏ p ∈ s, (1 - (p : ℝ) ^ (-1 - η))⁻¹) *
              Real.exp (η * (∑ p ∈ s, Real.log p / ((p : ℝ) - 1))) := by
            rw [prod_mul_distrib, ← Real.exp_sum, mul_sum]
            simp_rw [mul_div_assoc]
          _ ≤ _ := by
            apply mul_le_mul (hz'.trans ?_) (Real.exp_le_exp.mpr hsum') (by positivity)
              (by positivity)
            rw [heta]
            exact mul_le_mul_of_nonneg_right hfzero (by positivity)
      · exact prod_nonneg fun p hp => by
          have hp' : (2 : ℝ) < p := by exact_mod_cast (hs p hp).2.1
          positivity
      · positivity
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2 <;> ring

set_option maxHeartbeats 4000000 in
private def orderModulus (t : ℕ) : ℕ := ∏ k ∈ Icc 1 t, (2 ^ k - 1)

set_option maxHeartbeats 4000000 in
private lemma pow_sub_one_pos {k : ℕ} (hk : 1 ≤ k) : 0 < (2 : ℕ) ^ k - 1 :=
  Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) (by omega))

set_option maxHeartbeats 4000000 in
private lemma orderModulus_pos (t : ℕ) : 0 < orderModulus t :=
  prod_pos fun k hk => pow_sub_one_pos (mem_Icc.mp hk).1

set_option maxHeartbeats 4000000 in
private lemma orderPref_le_localMass (t : ℕ) : orderPref t ≤ localMass (orderModulus t) := by
  unfold orderPref localMass
  apply sum_le_sum_of_subset_of_nonneg
  · intro d hd
    obtain ⟨_, he, ho⟩ := mem_filter.mp hd
    have hmem : ord d ∈ Icc 1 t := mem_Icc.mpr ⟨ord_pos he.1, ho⟩
    exact Nat.mem_divisors.mpr ⟨(ord_dvd_iff.mp dvd_rfl).trans (dvd_prod_of_mem _ hmem),
      (orderModulus_pos t).ne'⟩
  · intro d _ _
    exact hWeight_nonneg d

set_option maxHeartbeats 4000000 in
private lemma log_orderModulus_le (t : ℕ) : Real.log (orderModulus t) ≤ (t : ℝ)^2 := by
  unfold orderModulus
  rw [Nat.cast_prod, Real.log_prod]
  · calc
      _ ≤ ∑ _k ∈ Icc 1 t, (t : ℝ) := by
        apply sum_le_sum
        intro k hk
        have hpos := pow_sub_one_pos (mem_Icc.mp hk).1
        calc
          _ ≤ Real.log (((2 : ℕ) ^ k : ℕ) : ℝ) :=
            Real.log_le_log (Nat.cast_pos.mpr hpos) (by exact_mod_cast Nat.sub_le _ _)
          _ = (k : ℝ) * Real.log 2 := by simp [Real.log_pow]
          _ ≤ _ := by
            have h := mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 1 by
              linarith [log_two_upper]) (Nat.cast_nonneg k)
            rw [mul_one] at h
            exact h.trans (by exact_mod_cast (mem_Icc.mp hk).2)
      _ = _ := by simp [Nat.card_Icc, pow_two]
  · intro k hk
    exact Nat.cast_ne_zero.mpr (pow_sub_one_pos (mem_Icc.mp hk).1).ne'

set_option maxHeartbeats 4000000 in
theorem order_growth : lk_order_growth := by
  intro t ht
  let n := orderModulus t
  let w := t ^ 2
  have hw : 2 ≤ w := by
    dsimp [w]
    have : 2 ≤ t := by omega
    nlinarith
  have hwlog : Real.log w = 2 * Real.log t := by
    simp [w, Real.log_pow]
  have h19 : 19 < Real.log w := by
    have h := Real.log_le_log (show (0 : ℝ) < ((2 : ℕ) ^ 14 : ℕ) by norm_num)
      (show (((2 : ℕ) ^ 14 : ℕ) : ℝ) ≤ t by exact_mod_cast ht)
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_ofNat] at h
    rw [hwlog]
    linarith [log_two_lower]
  have hn : n ≠ 0 := (orderModulus_pos t).ne'
  have hnlog : Real.log n ≤ (w : ℝ) := by simpa [w, n] using log_orderModulus_le t
  let s := n.primeFactors.filter (2 < ·)
  let small := s.filter (· ≤ w)
  let large := s.filter (fun p => ¬p ≤ w)
  have hsmall : ∀ p ∈ small, p.Prime ∧ 2 < p ∧ p ≤ w := by
    intro p hp
    obtain ⟨hp, hpw⟩ := mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1, (mem_filter.mp hp).2, hpw⟩
  have hlarge' (p : ℕ) (hp : p ∈ large) : p ∈ n.primeFactors ∧ w < p ∧ 2 < p := by
    obtain ⟨hp, hpw⟩ := mem_filter.mp hp
    exact ⟨(mem_filter.mp hp).1, lt_of_not_ge hpw, (mem_filter.mp hp).2⟩
  have hcard := prime_count_log_le (s := large) hn (fun p hp => (hlarge' p hp).1)
    (show (0 : ℝ) < w by positivity)
    (fun p hp => by exact_mod_cast (hlarge' p hp).2.1.le)
  have hw4 : (4 : ℝ) ≤ w := by
    have h2 : 2 ≤ t := by omega
    exact_mod_cast (show 4 ≤ w by dsimp [w]; nlinarith)
  have hlarge : (∏ p ∈ large, (1 + 1 / ((p : ℝ) - 2))) ≤ Real.exp (2 / Real.log w) := by
    refine (prod_one_add_le_exp _ _ ?_).trans (Real.exp_le_exp.mpr ?_)
    · intro p hp
      exact div_nonneg zero_le_one
        (sub_nonneg.mpr (by exact_mod_cast (hlarge' p hp).2.2.le))
    · calc
        _ ≤ ∑ _p ∈ large, 2 / (w : ℝ) := by
          apply sum_le_sum
          intro p hp
          have hpw : (w : ℝ) ≤ p := by exact_mod_cast (hlarge' p hp).2.1.le
          rw [show (2 : ℝ) / w = 1 / ((w : ℝ) / 2) by ring]
          exact one_div_le_one_div_of_le (by linarith) (by linarith)
        _ = (large.card : ℝ) * (2 / (w : ℝ)) := by simp
        _ ≤ _ := by
          rw [← mul_div_assoc, div_le_div_iff₀ (by linarith : (0 : ℝ) < w) (by linarith : 0 < Real.log w)]
          nlinarith [hcard.trans hnlog]
  have hbound := small_prime_product hw h19 hsmall
  have hlargeExp : Real.exp (3 / 2 + 3 / Real.log w) < 11 / 2 := by
    refine (Real.exp_lt_exp.mpr ?_).trans exp_five_thirds_lt
    have hh : (3 : ℝ) / Real.log w < 3 / 19 :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) h19
    linarith
  calc
    orderPref t ≤ localMass n := orderPref_le_localMass _
    _ = ∏ p ∈ s, (1 + 1 / ((p : ℝ) - 2)) := by
      unfold localMass hWeight
      rw [← sum_filter, sum_squarefree_divisors _ hn]
    _ = (∏ p ∈ small, (1 + 1 / ((p : ℝ) - 2))) *
        ∏ p ∈ large, (1 + 1 / ((p : ℝ) - 2)) :=
      (prod_filter_mul_prod_filter_not s (· ≤ w) _).symm
    _ ≤ ((51 / 100 : ℝ) * (1 + 2 * Real.log w) * Real.exp (3 / 2 + 1 / Real.log w)) *
        Real.exp (2 / Real.log w) := by
      apply mul_le_mul hbound hlarge
      · exact prod_nonneg fun p hp => by
          have hp' : (2 : ℝ) < p := by exact_mod_cast (hlarge' p hp).2.2
          positivity
      · positivity
    _ = (51 / 100 : ℝ) * (1 + 2 * Real.log w) * Real.exp (3 / 2 + 3 / Real.log w) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ (51 / 100 : ℝ) * (1 + 2 * Real.log w) * (11 / 2) :=
      mul_le_mul_of_nonneg_left hlargeExp.le (by positivity)
    _ ≤ 12 * Real.log t := by
      rw [show 12 * Real.log t = 6 * Real.log w by rw [hwlog]; ring]
      linarith

end
end Goldbach.Linnik

end

section

namespace Goldbach.Linnik

open Finset


set_option maxHeartbeats 4000000 in
lemma le_roundUp_mul (a b : ℕ) (hb : 0 < b) : a ≤ roundUp a b * b := by
  have h := Nat.div_add_mod (a + b - 1) b
  have hm := Nat.mod_lt (a + b - 1) hb
  rw [Nat.mul_comm b] at h
  unfold roundUp
  omega


set_option maxHeartbeats 4000000 in
private lemma trialFactor_eq (n k fuel : ℕ) (h : n < (k + 2 * fuel) ^ 2) :
    trialFactor n k fuel = Nat.minFacAux n k := by
  induction fuel generalizing k with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero, pow_two] at h
    rw [trialFactor, Nat.minFacAux, if_pos h]
  | succ fuel ih =>
    rw [trialFactor, Nat.minFacAux]
    simp only [Nat.dvd_iff_mod_eq_zero]
    split_ifs
    · rfl
    · rfl
    · apply ih
      convert h using 2 <;> omega


set_option maxHeartbeats 4000000 in
private lemma leastFactor_eq (n : ℕ) : leastFactor n = Nat.minFac n := by
  by_cases h : n ≤ 131072
  · rw [leastFactor, if_pos h, Nat.minFac]
    simp only [Nat.dvd_iff_mod_eq_zero]
    split_ifs
    · rfl
    · apply trialFactor_eq
      norm_num
      omega
  · exact if_neg h


set_option maxHeartbeats 4000000 in
lemma primeTest_eq (n : ℕ) : primeTest n = true ↔ n.Prime := by
  simp [primeTest, leastFactor_eq, Nat.prime_def_minFac]


set_option maxHeartbeats 4000000 in
private lemma factorList_eq (n fuel : ℕ) (h : n ≤ 2 ^ fuel) :
    factorList n fuel = n.primeFactorsList := by
  induction fuel generalizing n with
  | zero =>
    have : n ≤ 1 := by simpa using h
    interval_cases n <;> simp [factorList]
  | succ fuel ih =>
    rw [factorList]
    split_ifs with hs
    · exact ((Nat.primeFactorsList_eq_nil n).mpr (by omega)).symm
    · rw [leastFactor_eq]
      have hn : n = (n - 2) + 2 := by omega
      have hfac : n.primeFactorsList = n.minFac :: (n / n.minFac).primeFactorsList := by
        convert Nat.primeFactorsList_add_two (n - 2) using 1 <;> rw [← hn]
      rw [hfac]
      dsimp only
      rw [ih]
      have hq : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
      apply (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr
      rw [pow_succ] at h
      nlinarith


set_option maxHeartbeats 4000000 in
lemma powTwoMod_eq (p k : ℕ) : powTwoMod p k = HMod.hMod (2 ^ k) p := by
  unfold powTwoMod
  induction k using Nat.binaryRec with
  | zero => rfl
  | bit b k ih =>
    have hz : HMod.hMod (HMod.hMod 1 p * HMod.hMod 1 p) p = HMod.hMod 1 p := by
      rw [← Nat.mul_mod, one_mul]
    rw [Nat.binaryRec_eq b k (Or.inl hz), ih]
    have hm := Nat.mod_modEq (2 ^ k) p
    cases b
    · simpa [Nat.bit, two_mul, pow_add, Nat.ModEq] using hm.mul hm
    · change HMod.hMod (2 * HMod.hMod (2 ^ k) p * HMod.hMod (2 ^ k) p) p = HMod.hMod (2 ^ (2 * k + 1)) p
      rw [pow_succ, two_mul k, pow_add]
      simpa [Nat.ModEq, mul_assoc, mul_left_comm, mul_comm] using
        ((Nat.ModEq.refl 2).mul hm).mul hm


set_option maxHeartbeats 4000000 in
private lemma stripOrder_eq {p : ℕ} (hp : 2 < p) (ho : 0 < ord p) (qs : List ℕ)
    (hqs : ∀ q ∈ qs, q.Prime) (r : ℕ) (hr : r ∣ qs.prod) :
    stripOrder p qs (ord p * r) = ord p := by
  have htest (m : ℕ) : powTwoMod p m = 1 ↔ ord p ∣ m := by
    rw [powTwoMod_eq, ord_dvd_iff, ← Nat.modEq_iff_dvd'
       (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide)) : 1 ≤ 2 ^ m),
       Nat.ModEq, Nat.mod_eq_of_lt (show 1 < p by omega), eq_comm]
  induction qs generalizing r with
  | nil =>
    have h : r = 1 := Nat.dvd_one.mp hr
    simp [stripOrder, h]
  | cons q qs ih =>
    have hq := hqs q (by simp)
    have htail : ∀ a ∈ qs, Nat.Prime a := fun a ha => hqs a (by simp [ha])
    simp only [List.prod_cons] at hr
    have hdiv (hd : q ∣ ord p * r) :
        ord p ∣ ord p * r / q ↔ q ∣ r := by
      rw [Nat.dvd_div_iff_mul_dvd hd, mul_comm q (ord p), Nat.mul_dvd_mul_iff_left ho]
    by_cases hd : q ∣ r
    · have hmul : q ∣ ord p * r := dvd_mul_of_dvd_right hd _
      have hquot : ord p * r / q = ord p * (r / q) := by
        calc
          _ = ord p * (r / q * q) / q := by rw [Nat.div_mul_cancel hd]
          _ = ord p * (r / q) := by rw [← mul_assoc, Nat.mul_div_cancel _ hq.pos]
      rw [stripOrder, if_pos ⟨Nat.dvd_iff_mod_eq_zero.mp hmul, (htest _).mpr ((hdiv hmul).mpr hd)⟩,
        hquot]
      apply ih htail
      exact (Nat.mul_dvd_mul_iff_left hq.pos).mp (by rwa [Nat.mul_div_cancel' hd])
    · rw [stripOrder, if_neg (fun h =>
        hd ((hdiv (Nat.dvd_iff_mod_eq_zero.mpr h.1)).mp ((htest _).mp h.2)))]
      exact ih htail r ((hq.coprime_iff_not_dvd.mpr hd).symm.dvd_of_dvd_mul_left hr)

set_option maxHeartbeats 4000000 in
lemma primeOrder_eq {p : ℕ} (hp : p.Prime) (hp₂ : 2 < p) : primeOrder p = ord p := by
  have ho := ord_pos (hp.odd_iff.mpr hp₂)
  have hd : ord p ∣ p - 1 := by
    rw [ord_dvd_iff, Nat.dvd_iff_mod_eq_zero]
    exact Nat.pow_card_sub_one_sub_one_mod_card (n := 2) hp
      ((hp.odd_iff.mpr hp₂).coprime_two_left)
  obtain ⟨r, hr⟩ := hd
  have hfac : (if p - 1 ≤ 131072 then factorList (p - 1) 17 else (p - 1).primeFactorsList) =
      (p - 1).primeFactorsList := by
    split_ifs with h
    · exact factorList_eq _ _ h
    · rfl
  change stripOrder p _ (p - 1) = ord p
  rw [hfac]
  have he : stripOrder p (p - 1).primeFactorsList (p - 1) =
      stripOrder p (p - 1).primeFactorsList (ord p * r) :=
    congrArg (stripOrder p (p - 1).primeFactorsList) hr
  rw [he]
  refine stripOrder_eq hp₂ ho _ (fun _ h => Nat.prime_of_mem_primeFactorsList h) r ?_
  rw [Nat.prod_primeFactorsList (by omega), hr]
  exact dvd_mul_left r (ord p)


set_option maxRecDepth 8192 in
set_option maxHeartbeats 32000000 in
theorem twinGridValues : twinGridValue false = 660169406 ∧ twinGridValue true = 660170430 := by
  decide +kernel

end Goldbach.Linnik

end

section

namespace Goldbach.Linnik

open Finset Filter
open scoped Classical Topology
noncomputable section

set_option maxHeartbeats 4000000 in
lemma prod_odds_eq (B : ℕ) (f : ℕ → ℝ) (hf : ∀ p, ¬Odd p → f p = 1) :
    (∏ i ∈ range B, f (2 * i + 1)) = ∏ p ∈ range (2 * B + 1), f p := by
  have hsub : (range B).image (fun i => 2 * i + 1) ⊆ range (2 * B + 1) := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    exact mem_range.mpr (by have := mem_range.mp hi; omega)
  rw [← prod_subset hsub]
  · rw [prod_image]
    intro i _ j _ h
    change 2 * i + 1 = 2 * j + 1 at h
    omega
  · intro p hp hnot
    apply hf
    intro ho
    obtain ⟨i, rfl⟩ := ho.exists_bit1
    exact hnot (mem_image.mpr ⟨i, mem_range.mpr (by have := mem_range.mp hp; omega), rfl⟩)

set_option maxHeartbeats 4000000 in
lemma foldOdds_correct {α : Type} (step : α → ℕ → α) (f : ℕ → ℝ) (R : α → ℝ → Prop)
    (hstep : ∀ a p z, R a z → R (step a p) (z * f p))
    (d i : ℕ) (a : α) (z : ℝ) (h : R a z) :
    R (foldOdds step d i a) (z * ∏ j ∈ Ico i (i + 2 ^ d), f (2 * j + 1)) := by
  induction d generalizing i a z with
  | zero => simpa [foldOdds] using hstep a (2 * i + 1) z h
  | succ d ih =>
    rw [foldOdds, pow_succ]
    have he : i + 2 ^ d * 2 = i + 2 ^ d + 2 ^ d := by omega
    rw [he, ← prod_Ico_consecutive _ (Nat.le_add_right i _) (Nat.le_add_right (i + 2 ^ d) _),
      ← mul_assoc]
    exact ih _ _ _ (ih _ _ _ h)

set_option maxHeartbeats 4000000 in
private lemma twinFactor_nonneg (p : ℕ) : 0 ≤ twinFactor p := by
  unfold twinFactor
  split_ifs with h
  · have hp : (2 : ℝ) < p := by exact_mod_cast h.2
    apply sub_nonneg.mpr
    apply div_le_one (pow_pos (by linarith) _) |>.mpr
    nlinarith
  · norm_num

set_option maxHeartbeats 4000000 in
private lemma twinFactor_le_one (p : ℕ) : twinFactor p ≤ 1 := by
  unfold twinFactor
  split_ifs
  · exact sub_le_self _ (by positivity)
  · rfl

set_option maxHeartbeats 4000000 in
private lemma twinStep_bounds (u p : ℕ) :
    (twinStep false u p : ℝ) ≤ (u : ℝ) * twinFactor p ∧
      (u : ℝ) * twinFactor p ≤ (twinStep true u p : ℝ) := by
  by_cases hp : p.Prime ∧ 2 < p
  · have htest : 2 < p ∧ primeTest p = true := ⟨hp.2, (primeTest_eq p).mpr hp.1⟩
    simp only [twinStep, twinFactor, if_pos htest, if_pos hp,
      Bool.false_eq_true, if_false, if_true]
    set b := (p - 1) ^ 2 with hbdef
    have hb : 0 < b := by rw [hbdef]; exact pow_pos (by omega) _
    have hp' : 1 ≤ p := by omega
    have hbcast : (b : ℝ) = ((p : ℝ) - 1) ^ 2 := by
      rw [hbdef, Nat.cast_pow, Nat.cast_sub hp']; norm_num
    have hreal : ((u * (b - 1) : ℕ) : ℝ) / (b : ℝ) =
        (u : ℝ) * (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
      push_cast [Nat.cast_sub (Nat.succ_le_of_lt hb), ← hbcast]
      field_simp [Nat.cast_ne_zero.mpr hb.ne']
    rw [← hreal]
    exact ⟨(le_div_iff₀ (Nat.cast_pos.mpr hb)).mpr (by exact_mod_cast Nat.div_mul_le_self _ _),
      (div_le_iff₀ (Nat.cast_pos.mpr hb)).mpr (by exact_mod_cast le_roundUp_mul _ _ hb)⟩
  · have htest : ¬(2 < p ∧ primeTest p = true) :=
      fun h => hp ⟨(primeTest_eq p).mp h.2, h.1⟩
    simp [twinStep, twinFactor, htest, hp]

set_option maxHeartbeats 4000000 in
private lemma twin_pref :
    (660169406 : ℝ) / productGrid ≤ ∏ p ∈ range 8193, twinFactor p ∧
    (∏ p ∈ range 8193, twinFactor p) ≤ (660170430 : ℝ) / productGrid := by
  have hodd : ∀ p, ¬Odd p → twinFactor p = 1 := by
    intro p h
    exact if_neg fun hp => h (hp.1.odd_iff.mpr hp.2)
  have he := prod_odds_eq 4096 twinFactor hodd
  have hstepLo (a p : ℕ) (z : ℝ) (h : (a : ℝ) ≤ z) :
      (twinStep false a p : ℝ) ≤ z * twinFactor p :=
    (twinStep_bounds a p).1.trans (mul_le_mul_of_nonneg_right h (twinFactor_nonneg p))
  have hstepHi (a p : ℕ) (z : ℝ) (h : z ≤ (a : ℝ)) :
      z * twinFactor p ≤ (twinStep true a p : ℝ) :=
    (mul_le_mul_of_nonneg_right h (twinFactor_nonneg p)).trans (twinStep_bounds a p).2
  have hlo := foldOdds_correct (twinStep false) twinFactor (fun (a : ℕ) z => (a : ℝ) ≤ z)
    hstepLo 12 0 productGrid productGrid le_rfl
  have hhi := foldOdds_correct (twinStep true) twinFactor (fun (a : ℕ) z => z ≤ (a : ℝ))
    hstepHi 12 0 productGrid productGrid le_rfl
  change (twinGridValue false : ℝ) ≤ (productGrid : ℝ) *
    (∏ j ∈ Ico 0 4096, twinFactor (2 * j + 1)) at hlo
  change (productGrid : ℝ) * (∏ j ∈ Ico 0 4096, twinFactor (2 * j + 1)) ≤
    (twinGridValue true : ℝ) at hhi
  rw [Nat.Ico_zero_eq_range, he, twinGridValues.1] at hlo
  rw [Nat.Ico_zero_eq_range, he, twinGridValues.2] at hhi
  exact ⟨(div_le_iff₀ (by norm_num [productGrid])).mpr (by simpa [mul_comm] using hlo),
    (le_div_iff₀ (by norm_num [productGrid])).mpr (by simpa [mul_comm] using hhi)⟩

set_option maxHeartbeats 4000000 in
private def twinLoss (p : ℕ) : ℝ :=
  if p.Prime ∧ 2 < p then 1 / ((p : ℝ) - 1) ^ 2 else 0

set_option maxHeartbeats 4000000 in
private lemma twinFactor_eq (p : ℕ) : twinFactor p = 1 - twinLoss p := by
  unfold twinFactor twinLoss
  split_ifs <;> simp

set_option maxHeartbeats 4000000 in
private lemma twinLoss_nonneg (p : ℕ) : 0 ≤ twinLoss p := by
  unfold twinLoss
  split_ifs <;> positivity

set_option maxHeartbeats 4000000 in
private lemma twinLoss_summable : Summable twinLoss := by
  have h : Summable (fun p : ℕ => (1 : ℝ) / (p : ℝ) ^ (2 : ℕ)) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  refine Summable.of_nonneg_of_le twinLoss_nonneg (fun p => ?_) (h.mul_left 4)
  unfold twinLoss
  split_ifs with h
  · have hp : (2 : ℝ) < p := by exact_mod_cast h.2
    have h₁ : 0 < ((p : ℝ) - 1) ^ 2 := pow_pos (by linarith) _
    have h₂ : 0 < (p : ℝ) ^ 2 := pow_pos (by linarith) _
    rw [show 4 * (1 / (p : ℝ)^2) = 4 / (p : ℝ)^2 by ring, div_le_div_iff₀ h₁ h₂]
    nlinarith
  · positivity

set_option maxHeartbeats 4000000 in
private lemma twin_tail_sum {s : Finset ℕ} (hs : ∀ p ∈ s, 8193 ≤ p) :
    (∑ p ∈ s, twinLoss p) ≤ 1 / 16380 := by
  unfold twinLoss
  rw [← sum_filter]
  let g : ℕ → ℝ := fun j => 1 / (4 * ((j : ℝ) - 1))
  have h := sum_over_odd_le (a := 4096) (g := g)
    (s := s.filter (fun p => p.Prime ∧ 2 < p))
    (f := fun p => 1 / ((p : ℝ) - 1)^2)
    (fun p hp => ⟨(mem_filter.mp hp).2.1.odd_iff.mpr (mem_filter.mp hp).2.2,
      hs p (mem_filter.mp hp).1⟩) ?_ ?_ ?_
  · convert h using 1 <;> norm_num [g]
  · intro j hj
    have hj' : (4096 : ℝ) ≤ j := by exact_mod_cast hj
    have h0 : 0 < (j : ℝ) := by linarith
    have h1 : 0 < (j : ℝ) - 1 := by linarith
    have h2 : 0 < 2 * (j : ℝ) := by positivity
    dsimp [g]
    push_cast
    rw [show (j : ℝ) + 1 - 1 = j by ring, show 2 * (j : ℝ) + 1 - 1 = 2 * j by ring]
    field_simp [h0.ne', h1.ne', h2.ne']
    nlinarith
  · intro j hj
    have hj' : (4096 : ℝ) ≤ j := by exact_mod_cast hj
    exact div_nonneg zero_le_one (by linarith)
  · intro j hj
    have hj' : (4096 : ℝ) ≤ j := by exact_mod_cast hj
    dsimp [g]
    push_cast
    exact one_div_le_one_div_of_le (by linarith) (by linarith)

set_option maxHeartbeats 4000000 in
private lemma twin_tail_lower {s : Finset ℕ} (hs : ∀ p ∈ s, 8193 ≤ p) :
    (1 : ℝ) - 1 / 16380 ≤ ∏ p ∈ s, twinFactor p := by
  simp_rw [twinFactor_eq]
  rw [prod_one_sub_ordered]
  apply sub_le_sub_left
  calc
    _ ≤ ∑ p ∈ s, twinLoss p := by
      apply sum_le_sum fun p hp => ?_
      apply mul_le_of_le_one_right (twinLoss_nonneg p)
      simp_rw [← twinFactor_eq]
      exact prod_le_one₀ (fun j _ => twinFactor_nonneg j) (fun j _ => twinFactor_le_one j)
    _ ≤ _ := twin_tail_sum hs

set_option maxHeartbeats 4000000 in
theorem twin_bounds : lk_twin := by
  have hmul : Multipliable twinFactor := by
    rw [show twinFactor = fun p => 1 + -twinLoss p from
      funext fun p => by rw [twinFactor_eq, sub_eq_add_neg]]
    exact
      Real.multipliable_one_add_of_summable twinLoss_summable.neg
  have hlim : Tendsto (fun n => ∏ p ∈ range n, twinFactor p) atTop (𝓝 C₂) :=
    hmul.tendsto_prod_tprod_nat
  have hsplit (n : ℕ) (hn : 8193 ≤ n) :
      (∏ p ∈ range n, twinFactor p) =
        (∏ p ∈ range 8193, twinFactor p) * ∏ p ∈ Ico 8193 n, twinFactor p :=
    (prod_range_mul_prod_Ico _ hn).symm
  have hlo : (660169406 : ℝ) / productGrid * (1 - 1 / 16380) ≤ C₂ := by
    apply ge_of_tendsto hlim
    filter_upwards [eventually_ge_atTop 8193] with n hn
    rw [hsplit n hn]
    apply mul_le_mul twin_pref.1 (twin_tail_lower (fun p hp => (mem_Ico.mp hp).1))
    · norm_num
    · exact prod_nonneg fun p _ => twinFactor_nonneg p
  have hhi : C₂ ≤ (660170430 : ℝ) / productGrid := by
    apply le_of_tendsto hlim
    filter_upwards [eventually_ge_atTop 8193] with n hn
    rw [hsplit n hn]
    refine (mul_le_of_le_one_right (prod_nonneg fun p _ => twinFactor_nonneg p) ?_).trans twin_pref.2
    exact prod_le_one₀ (fun p _ => twinFactor_nonneg p) (fun p _ => twinFactor_le_one p)
  exact ⟨hmul, (by norm_num [productGrid] : (6601 : ℝ) / 10000 < _).trans_le hlo,
    hhi.trans_lt (by norm_num [productGrid]), log_two_upper⟩

end
end Goldbach.Linnik

end

section

namespace Goldbach.Linnik

open Finset
open scoped Classical
noncomputable section

namespace OrderGrid

set_option maxHeartbeats 4000000 in
lemma get_constant (d u i : ℕ) : (constant u d).get i = u := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih => simp only [constant, get, ih, ite_self]

set_option maxHeartbeats 4000000 in
private lemma no_multiple {o first len i : ℕ} (ho : 0 < o) (hf : 0 < first) (hi : i < len)
    (h : (first + len - 1) / o = (first - 1) / o) : ¬o ∣ first + i := by
  intro hd
  have ha : (first - 1) / o < (first + i) / o := by
    apply (Nat.div_lt_iff_lt_mul ho).mpr
    rw [Nat.div_mul_cancel hd]
    omega
  have hb : (first + i) / o ≤ (first + len - 1) / o :=
    Nat.div_le_div_right (by omega)
  omega

set_option maxHeartbeats 4000000 in
lemma get_update {d : ℕ} (g : OrderGrid d) {p o first i : ℕ}
    (ho : 0 < o) (hf : 0 < first) (hi : i < 2 ^ d) :
    (g.update p o first).get i =
      if o ∣ first + i then roundUp (g.get i * (p - 1)) (p - 2) else g.get i := by
  induction g generalizing first i with
  | value u =>
    have hi' : i = 0 := by simpa using hi
    subst i
    simp [get, update, Nat.dvd_iff_mod_eq_zero]
  | @halves d l r ihl ihr =>
    simp only [update]
    by_cases h : (first + 2 ^ (d + 1) - 1) / o = (first - 1) / o
    · rw [if_pos h, if_neg (no_multiple ho hf hi h)]
    · rw [if_neg h]
      by_cases h' : i < 2 ^ d
      · simp only [get, if_pos h', ihl hf h']
      · have hi' : i - 2 ^ d < 2 ^ d := by rw [pow_succ] at hi; omega
        have he : first + 2 ^ d + (i - 2 ^ d) = first + i := by omega
        simp only [get, if_neg h']
        rw [ihr (first := first + 2 ^ d) (i := i - 2 ^ d) (by omega) hi', he]

set_option maxHeartbeats 4000000 in
lemma moments_get {d : ℕ} (g : OrderGrid d) (first : ℕ) :
    g.moments first =
      (∑ i ∈ range (2 ^ d), g.get i, ∑ i ∈ range (2 ^ d), (first + i) * g.get i) := by
  induction g generalizing first with
  | value u => simp [moments, get]
  | @halves d l r ihl ihr =>
    simp only [moments, ihl, ihr]
    rw [pow_succ, Nat.mul_two]
    simp only [sum_range_add, Prod.mk.injEq]
    have hleft (i : ℕ) (hi : i ∈ range (2 ^ d)) : (halves l r).get i = l.get i := by
      simp [get, mem_range.mp hi]
    have hright (i : ℕ) : (halves l r).get (2 ^ d + i) = r.get i := by
      simp [get, Nat.not_lt.mpr (show (2 : ℕ) ^ d ≤ 2 ^ d + i by omega)]
    constructor
    · rw [sum_congr rfl hleft]
      simp only [hright]
    · have hweighted : (∑ i ∈ range (2 ^ d), (first + i) * (halves l r).get i) =
          ∑ i ∈ range (2 ^ d), (first + i) * l.get i :=
        sum_congr rfl fun i hi => by rw [hleft i hi]
      rw [hweighted]
      simp only [hright, Nat.add_assoc]

end OrderGrid

set_option maxHeartbeats 4000000 in
private lemma orderEntries_append (a b c : ℕ) :
    orderEntries a b ++ orderEntries (a + b) c = orderEntries a (b + c) := by
  unfold orderEntries
  rw [← List.filterMap_append, List.range'_append_1]

set_option maxHeartbeats 4000000 in
private lemma flatten_blocks (b : ℕ) :
    ((List.range b).map (fun j => orderEntries (512 * j) 512)).flatten =
      orderEntries 0 (512 * b) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.flatten_append,
      List.flatten_cons, List.flatten_nil, List.append_nil, ih, Nat.mul_succ]
    have h := orderEntries_append 0 (512 * b) 512
    simpa using h

set_option maxHeartbeats 4000000 in
private def sampleFactor (k p : ℕ) : ℝ :=
  if 2 < p ∧ p.Prime ∧ ord p ∣ k then 1 + 1 / ((p : ℝ) - 2) else 1

set_option maxHeartbeats 4000000 in
private lemma sampleFactor_prod (k : ℕ) :
    (∏ i ∈ range 65536, sampleFactor k (2 * i + 1)) = orderSample 131072 k := by
  have he : (range (2 * 65536 + 1)).filter (fun p => 2 < p ∧ p.Prime ∧ ord p ∣ k) =
      (Icc 3 131072).filter (fun p => p.Prime ∧ ord p ∣ k) := by
    ext p
    simp only [mem_filter, mem_range, mem_Icc]
    constructor
    · rintro ⟨hp, h₂, hp', ho⟩
      exact ⟨⟨by omega, by omega⟩, hp', ho⟩
    · rintro ⟨⟨h₃, hp⟩, hp', ho⟩
      exact ⟨by omega, by omega, hp', ho⟩
  rw [prod_odds_eq 65536 _]
  · unfold orderSample sampleFactor
    rw [← prod_filter]
    rw [he]
  · intro p hp
    exact if_neg (fun h => hp (h.2.1.odd_iff.mpr h.1))

set_option maxHeartbeats 4000000 in
private lemma step_upper (g : OrderGrid 8) {first i k p : ℕ}
    (hf : 0 < first) (hi : i < 256) (hk : k = first + i)
    (hkT : k ≤ 16384) {z : ℝ} (hz : z ≤ (g.get i : ℝ)) :
    z * sampleFactor k p ≤
      ((Option.elim (sampleEntry p) g (fun qo => g.update qo.1 qo.2 first)).get i : ℝ) := by
  have hk0 : 0 < k := by omega
  by_cases hpp : 2 < p ∧ p.Prime
  · have ho := ord_pos (hpp.2.odd_iff.mpr hpp.1)
    by_cases horder : ord p ≤ 16384
    · have hE : sampleEntry p = some (p, ord p) := by
        simp [sampleEntry, primeTest_eq, hpp, primeOrder_eq hpp.2 hpp.1, horder]
      rw [hE]
      simp only [Option.elim_some]
      rw [OrderGrid.get_update g ho hf hi, ← hk]
      by_cases hd : ord p ∣ k
      · rw [if_pos hd, sampleFactor, if_pos ⟨hpp.1, hpp.2, hd⟩]
        have hp2 : (2 : ℝ) < p := by exact_mod_cast hpp.1
        have hpos : (0 : ℝ) < (p : ℝ) - 2 := by linarith
        have h_up := le_roundUp_mul (g.get i * (p - 1)) (p - 2) (by omega)
        have hr : (g.get i : ℝ) * ((p : ℝ) - 1) ≤
            (roundUp (g.get i * (p - 1)) (p - 2) : ℝ) * ((p : ℝ) - 2) := by
          have h_upR :
              (((g.get i * (p - 1)) : ℕ) : ℝ) ≤
                (((roundUp (g.get i * (p - 1)) (p - 2) * (p - 2)) : ℕ) : ℝ) := by
            exact_mod_cast h_up
          push_cast [Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_sub (show 2 ≤ p by omega)] at h_upR
          exact h_upR
        calc
          _ ≤ (g.get i : ℝ) * (1 + 1 / ((p : ℝ) - 2)) :=
            mul_le_mul_of_nonneg_right hz (by positivity)
          _ = (g.get i : ℝ) * ((p : ℝ) - 1) / ((p : ℝ) - 2) := by field_simp; ring
          _ ≤ _ := (div_le_iff₀ hpos).mpr hr
      · simpa [if_neg hd, sampleFactor, hpp.1, hpp.2, hd] using hz
    · have hd : ¬ord p ∣ k := fun hd =>
        horder ((Nat.le_of_dvd hk0 hd).trans hkT)
      have hE : sampleEntry p = none := by
        simp [sampleEntry, primeTest_eq, hpp, primeOrder_eq hpp.2 hpp.1, horder]
      simpa [hE, sampleFactor, hpp.1, hpp.2, hd] using hz
  · have hE : sampleEntry p = none := by
      simp [sampleEntry, primeTest_eq, hpp]
    have hnot : ¬(2 < p ∧ p.Prime ∧ ord p ∣ k) := fun h => hpp ⟨h.1, h.2.1⟩
    simpa [hE, sampleFactor, hnot] using hz

set_option maxHeartbeats 4000000 in
private lemma fold_upper (l : List ℕ) {first i k : ℕ}
    (hf : 0 < first) (hi : i < 256) (hk : k = first + i) (hkT : k ≤ 16384)
    (g : OrderGrid 8) {z : ℝ} (hz : z ≤ (g.get i : ℝ)) :
    z * (l.map (fun j => sampleFactor k (2 * j + 1))).prod ≤
      (((l.filterMap (fun j => sampleEntry (2 * j + 1))).foldl
        (fun a (p, o) => a.update p o first) g).get i : ℝ) := by
  induction l generalizing g z with
  | nil => simpa using hz
  | cons j l ih =>
    simp only [List.map_cons, List.prod_cons, List.filterMap_cons, ← mul_assoc]
    have hstep := step_upper (p := 2 * j + 1) g hf hi hk hkT hz
    cases hE : sampleEntry (2 * j + 1) with
    | none =>
      rw [hE] at hstep
      simp only [Option.elim_none] at hstep
      exact ih g hstep
    | some b =>
      obtain ⟨p, o⟩ := b
      rw [hE] at hstep
      simp only [Option.elim_some] at hstep
      exact ih (g.update p o first) hstep

set_option maxHeartbeats 4000000 in
private lemma list_prod_range (f : ℕ → ℝ) (n : ℕ) :
    ((List.range n).map f).prod = ∏ i ∈ range n, f i := by
  rw [← List.prod_toFinset f (l := List.range n) List.nodup_range, List.toFinset_range]

set_option maxHeartbeats 4000000 in
lemma order_tile_upper {blocks : List (List (ℕ × ℕ))}
    (hblocks : blocks = (List.range 128).map (fun j => orderEntries (512 * j) 512))
    {i j : ℕ} (hi : i < 64) (hj : j < 256) :
    (productGrid : ℝ) * orderSample 131072 (256 * i + 1 + j) ≤
      ((orderTile blocks i).get j : ℝ) := by
  unfold orderTile
  rw [← List.foldl_flatten, hblocks, flatten_blocks]
  rw [show (512 : ℕ) * 128 = 65536 by decide]
  unfold orderEntries
  rw [← List.range_eq_range']
  have hu := fold_upper (List.range 65536) (first := 256 * i + 1) (i := j)
    (k := 256 * i + 1 + j) (by omega) hj rfl (by omega)
    (OrderGrid.constant productGrid 8) (z := productGrid) (by rw [OrderGrid.get_constant])
  rw [list_prod_range, sampleFactor_prod] at hu
  exact hu

end
end Goldbach.Linnik

end

end Conjectures.Goldbach.LinnikK3GrhModelAndPairEnergy.K3OS
