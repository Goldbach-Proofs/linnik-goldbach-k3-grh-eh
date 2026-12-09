import Mathlib

/-!
# Explicit lower bound for the 1D Selberg sieve function G1(z)

For odd squarefree d, let w(d) = 1 / prod_{p | d} (p - 2) and h(d) = w(d) / d.
We prove a purely finite lower bound: for any finite set S of odd squarefree integers
below z,
  sum_{d in S} h(d) * sum_{j < K(z, d)} 1 / (2j + 1) <= G1(z),
where K(z, d) = (z + d - 1) / (2d) satisfies (2j + 1) * d < z for all j < K(z, d)
and z <= (2 * K(z, d) + 1) * d.

Choosing S to consist of products a * b where a divides 3 * 5 * 7 * 11 and b is either 1,
a prime in [13, 4493], or a product of two distinct primes in [13, 179], every d in S
satisfies d < 10^8 <= z, the Euler-like factor sum_{d in S} h(d) exceeds 20000 / 13204,
and the elementary odd-harmonic lower bound with N0 = 1 yields a strictly positive net
constant term, closing log z <= (13204 / 10000) * G1(z) for all z >= 10^8.
-/

namespace SelbergTwinG1LowerAux

open Finset

private def SqfOdd (n : ℕ) : Prop :=
  Nat.mod n 2 = 1 ∧ ∏ p ∈ n.primeFactors, p = n

private def rad (m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors, p

private noncomputable def w (d : ℕ) : ℝ :=
  (1 : ℝ) / ∏ p ∈ d.primeFactors, ((p : ℝ) - 2)

private noncomputable def h (d : ℕ) : ℝ :=
  w d / (d : ℝ)

private def Kstep (z d : ℕ) : ℕ :=
  (z + d - 1) / (2 * d)

private def OddLt (z : ℕ) : Finset ℕ :=
  (Finset.range z).filter (fun m => Nat.mod m 2 = 1)

private def SqfOddLt (z : ℕ) : Finset ℕ :=
  (Finset.range z).filter (fun k => Nat.mod k 2 = 1 ∧ ∏ p ∈ k.primeFactors, p = k)

/-! ## Elementary parity and radical lemmas -/

private lemma mod2_odd_iff (n : ℕ) : Nat.mod n 2 = 1 ↔ Odd n := by
  rw [Nat.odd_iff]
  rfl

private lemma ne_zero_of_mod2_eq_one {n : ℕ} (hn : Nat.mod n 2 = 1) : n ≠ 0 := by
  intro h0
  subst h0
  simp at hn

private lemma mod2_mul_eq_one {a b : ℕ} (ha : Nat.mod a 2 = 1) (hb : Nat.mod b 2 = 1) :
    Nat.mod (a * b) 2 = 1 :=
  (mod2_odd_iff _).mpr (((mod2_odd_iff _).mp ha).mul ((mod2_odd_iff _).mp hb))

private lemma mod2_of_dvd {a b : ℕ} (hdvd : a ∣ b) (hb : Nat.mod b 2 = 1) :
    Nat.mod a 2 = 1 := by
  rw [mod2_odd_iff] at hb ⊢
  rcases Nat.even_or_odd a with ha | ha
  · exfalso
    have h2 : Even b := ha.trans_dvd hdvd
    exact Nat.not_even_iff_odd.mpr hb h2
  · exact ha

private lemma mod2_two_mul_add_one (j : ℕ) : Nat.mod (2 * j + 1) 2 = 1 :=
  (mod2_odd_iff _).mpr ⟨j, rfl⟩

private lemma prime_ge_three_of_mem_pf {n p : ℕ} (hn : Nat.mod n 2 = 1)
    (hp : p ∈ n.primeFactors) : 3 ≤ p := by
  have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  have hp2 : 2 ≤ p := hp_prime.two_le
  have hne2 : p ≠ 2 := by
    intro h2
    subst h2
    have hodd : Odd n := (mod2_odd_iff n).mp hn
    have hev : Even n := even_iff_two_dvd.mpr hp_dvd
    exact Nat.not_even_iff_odd.mpr hodd hev
  omega

private lemma prime_dvd_finset_prod {p : ℕ} (hp : Nat.Prime p) (s : Finset ℕ) :
    p ∣ ∏ q ∈ s, q → ∃ q ∈ s, p ∣ q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro h
    simp only [Finset.prod_empty] at h
    exact absurd (Nat.le_of_dvd (by norm_num) h) (by have := hp.two_le; omega)
  | insert a t hat ih =>
    intro h
    rw [Finset.prod_insert hat] at h
    rcases hp.dvd_mul.mp h with ha | ht
    · exact ⟨a, Finset.mem_insert_self a t, ha⟩
    · rcases ih ht with ⟨q, hqt, hpq⟩
      exact ⟨q, Finset.mem_insert_of_mem hqt, hpq⟩

private lemma prod_primes_dvd_of_all_dvd {m : ℕ} (s : Finset ℕ)
    (hpr : ∀ p ∈ s, Nat.Prime p) (hdvd : ∀ p ∈ s, p ∣ m) :
    (∏ p ∈ s, p) ∣ m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat]
    have ha_pr : Nat.Prime a := hpr a (Finset.mem_insert_self a t)
    have ha_dvd : a ∣ m := hdvd a (Finset.mem_insert_self a t)
    have ht_dvd : (∏ p ∈ t, p) ∣ m :=
      ih (fun p hp => hpr p (Finset.mem_insert_of_mem hp))
        (fun p hp => hdvd p (Finset.mem_insert_of_mem hp))
    have hcop : Nat.Coprime a (∏ p ∈ t, p) := by
      refine Nat.Coprime.prod_right (fun q hq => ?_)
      have hq_pr : Nat.Prime q := hpr q (Finset.mem_insert_of_mem hq)
      have hne : a ≠ q := fun heq => hat (heq ▸ hq)
      exact (Nat.coprime_primes ha_pr hq_pr).mpr hne
    exact hcop.mul_dvd_of_dvd_of_dvd ha_dvd ht_dvd

private lemma prod_le_prod_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hnn : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    have hf_nn : 0 ≤ ∏ i ∈ t, f i :=
      Finset.prod_nonneg (fun i hi => hnn i (Finset.mem_insert_of_mem hi))
    have hga : 0 ≤ g a := le_trans (hnn a (Finset.mem_insert_self a t)) (hle a (Finset.mem_insert_self a t))
    exact mul_le_mul (hle a (Finset.mem_insert_self a t))
      (ih (fun i hi => hnn i (Finset.mem_insert_of_mem hi))
        (fun i hi => hle i (Finset.mem_insert_of_mem hi)))
      hf_nn hga

private lemma w_eq_prod (d : ℕ) :
    w d = ∏ p ∈ d.primeFactors, ((1 : ℝ) / ((p : ℝ) - 2)) := by
  unfold w
  rw [Finset.prod_div_distrib, Finset.prod_const_one]

private lemma w_nonneg {d : ℕ} (hd : Nat.mod d 2 = 1) : 0 ≤ w d := by
  rw [w_eq_prod]
  refine Finset.prod_nonneg (fun p hp => ?_)
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast prime_ge_three_of_mem_pf hd hp
  have hpos : (0 : ℝ) < (p : ℝ) - 2 := by linarith
  exact div_nonneg zero_le_one hpos.le

private lemma h_nonneg {d : ℕ} (hd : Nat.mod d 2 = 1) : 0 ≤ h d :=
  div_nonneg (w_nonneg hd) (Nat.cast_nonneg d)

private lemma rad_ne_zero (m : ℕ) : rad m ≠ 0 := by
  unfold rad
  rw [Finset.prod_ne_zero_iff]
  intro p hp
  exact (Nat.prime_of_mem_primeFactors hp).ne_zero

private lemma rad_dvd {m : ℕ} : rad m ∣ m :=
  prod_primes_dvd_of_all_dvd m.primeFactors
    (fun _ hp => Nat.prime_of_mem_primeFactors hp)
    (fun _ hp => Nat.dvd_of_mem_primeFactors hp)

private lemma rad_primeFactors (m : ℕ) : (rad m).primeFactors = m.primeFactors := by
  ext p
  simp only [Nat.mem_primeFactors, ne_eq, rad_ne_zero, not_false_eq_true, and_true]
  constructor
  · rintro ⟨hp, hdvd⟩
    rcases prime_dvd_finset_prod hp m.primeFactors hdvd with ⟨q, hq, hpq⟩
    have hq_prime : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hpq
    subst heq
    exact Nat.mem_primeFactors.mp hq
  · rintro ⟨hp, hdvd, hm0⟩
    have hmem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd, hm0⟩
    exact ⟨hp, Finset.dvd_prod_of_mem _ hmem⟩

private lemma rad_mem_sqfOddLt {m z : ℕ} (hm : m ∈ OddLt z) : rad m ∈ SqfOddLt z := by
  simp only [OddLt, Finset.mem_filter, Finset.mem_range] at hm
  have hm0 : m ≠ 0 := ne_zero_of_mod2_eq_one hm.2
  have hdvd : rad m ∣ m := rad_dvd
  have hle : rad m ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdvd
  simp only [SqfOddLt, Finset.mem_filter, Finset.mem_range]
  refine ⟨lt_of_le_of_lt hle hm.1, mod2_of_dvd hdvd hm.2, ?_⟩
  rw [rad_primeFactors]
  rfl

private lemma kstep_ge_one {z d : ℕ} (hd0 : 0 < d) (hdz : d < z) : 1 ≤ Kstep z d := by
  unfold Kstep
  exact Nat.div_pos (by omega) (by omega)

private lemma kstep_mul_lt {z d j : ℕ} (hd0 : 0 < d) (hj : j < Kstep z d) :
    d * (2 * j + 1) < z := by
  unfold Kstep at hj
  have h1 : j + 1 ≤ (z + d - 1) / (2 * d) := hj
  have h2 : 2 * d * (j + 1) ≤ 2 * d * ((z + d - 1) / (2 * d)) := Nat.mul_le_mul_left _ h1
  have h3 : 2 * d * ((z + d - 1) / (2 * d)) ≤ z + d - 1 := Nat.mul_div_le _ _
  have h4 : 2 * d * (j + 1) = d * (2 * j + 1) + d := by ring
  omega

private lemma kstep_le_mul {z d : ℕ} (hd0 : 0 < d) :
    z ≤ d * (2 * Kstep z d + 1) := by
  unfold Kstep
  have hlt : z + d - 1 < (z + d - 1) / (2 * d) * (2 * d) + 2 * d :=
    Nat.lt_div_mul_add (by omega : 0 < 2 * d)
  have h4 : (z + d - 1) / (2 * d) * (2 * d) + 2 * d =
      d * (2 * ((z + d - 1) / (2 * d)) + 1) + d := by ring
  omega

/-! ## Finite geometric bound on radical fibers -/

private lemma geom_sum_one_div_le {p : ℕ} (hp : 3 ≤ p) (z : ℕ) :
    ∑ e ∈ Finset.Icc 1 z, ((1 : ℝ) / (p : ℝ)) ^ e ≤ (1 : ℝ) / ((p : ℝ) - 1) := by
  have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hmap : Finset.Icc 1 z = (Finset.range z).map ⟨Nat.succ, Nat.succ_injective⟩ := by
    ext e
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    constructor
    · intro ⟨h1, h2⟩
      exact ⟨e - 1, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      omega
  rw [hmap, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, Nat.succ_eq_add_one, pow_succ']
  rw [← Finset.mul_sum]
  have hrne : (1 : ℝ) / (p : ℝ) ≠ 1 := by
    intro heq
    rw [div_eq_iff hp0, one_mul] at heq
    linarith
  rw [geom_sum_eq hrne]
  have hpow_nn : (0 : ℝ) ≤ ((1 : ℝ) / (p : ℝ)) ^ z := by positivity
  have h1mr : (1 : ℝ) / (p : ℝ) - 1 = -(((p : ℝ) - 1) / (p : ℝ)) := by
    field_simp [hp0]
    ring
  have hval : ((1 : ℝ) / (p : ℝ)) * ((((1 : ℝ) / (p : ℝ)) ^ z - 1) / ((1 : ℝ) / (p : ℝ) - 1)) =
      (1 - ((1 : ℝ) / (p : ℝ)) ^ z) / ((p : ℝ) - 1) := by
    rw [h1mr]
    field_simp [hp0, hpm1.ne']
    ring
  rw [hval]
  exact div_le_div_of_nonneg_right (by linarith) hpm1.le

private lemma prod_factorization_eq {m : ℕ} (hm : m ≠ 0) :
    (∏ p ∈ m.primeFactors, p ^ (m.factorization p)) = m := by
  have h := Nat.prod_factorization_pow_eq_self hm
  simpa only [Finsupp.prod, Nat.support_factorization] using h

private lemma sum_inv_rad_fiber_le {z k : ℕ} (hk : k ∈ SqfOddLt z) :
    ∑ m ∈ (OddLt z).filter (fun m => rad m = k), (1 : ℝ) / (m : ℝ) ≤
      ∏ p ∈ k.primeFactors, ((1 : ℝ) / ((p : ℝ) - 1)) := by
  simp only [SqfOddLt, Finset.mem_filter, Finset.mem_range] at hk
  set T : Finset ℕ := k.primeFactors
  set F : Finset ℕ := (OddLt z).filter (fun m => rad m = k)
  let Phi : ℕ → (T → ℕ) := fun m p => m.factorization p.1
  let Box : Finset (T → ℕ) := Fintype.piFinset (fun _ : T => Finset.Icc 1 z)
  let term : (T → ℕ) → ℝ := fun e => ∏ p : T, ((1 : ℝ) / (p.1 : ℝ)) ^ (e p)
  have hpf_eq : ∀ m ∈ F, m.primeFactors = T := by
    intro m hm
    have hrad : rad m = k := (Finset.mem_filter.mp hm).2
    rw [← rad_primeFactors m, hrad]
  have hm_ne : ∀ m ∈ F, m ≠ 0 := by
    intro m hm
    have hodd : Nat.mod m 2 = 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2
    exact ne_zero_of_mod2_eq_one hodd
  have hprod_m : ∀ m ∈ F, m = ∏ p : T, p.1 ^ (Phi m p) := by
    intro m hm
    have h1 := prod_factorization_eq (hm_ne m hm)
    rw [hpf_eq m hm] at h1
    conv_lhs => rw [← h1]
    exact (Finset.prod_coe_sort T (fun p => p ^ m.factorization p)).symm
  have hmaps : ∀ m ∈ F, Phi m ∈ Box := by
    intro m hm
    rw [Fintype.mem_piFinset]
    intro p
    rw [Finset.mem_Icc]
    change 1 ≤ m.factorization p.1 ∧ m.factorization p.1 ≤ z
    have hp_mem : p.1 ∈ m.primeFactors := by rw [hpf_eq m hm]; exact p.2
    have hp_prime : Nat.Prime p.1 := Nat.prime_of_mem_primeFactors hp_mem
    have hp_dvd : p.1 ∣ m := Nat.dvd_of_mem_primeFactors hp_mem
    have hpos : 1 ≤ m.factorization p.1 :=
      Nat.Prime.factorization_pos_of_dvd hp_prime (hm_ne m hm) hp_dvd
    have hmz : m < z := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1
    have hord : p.1 ^ (m.factorization p.1) ≤ m := Nat.ordProj_le p.1 (hm_ne m hm)
    have h2le : 2 ^ (m.factorization p.1) ≤ p.1 ^ (m.factorization p.1) :=
      Nat.pow_le_pow_left hp_prime.two_le _
    have hlt2 : m.factorization p.1 < 2 ^ (m.factorization p.1) := Nat.lt_two_pow_self
    exact ⟨hpos, by omega⟩
  have hinj : Set.InjOn Phi (F : Set ℕ) := by
    intro m1 hm1 m2 hm2 heq
    rw [hprod_m m1 hm1, hprod_m m2 hm2, heq]
  have hterm_eq : ∀ m ∈ F, (1 : ℝ) / (m : ℝ) = term (Phi m) := by
    intro m hm
    have h1 : (m : ℝ) = ∏ p : T, ((p.1 : ℝ) ^ (Phi m p)) := by
      conv_lhs => rw [hprod_m m hm]
      push_cast
      rfl
    rw [h1]
    unfold term
    simp only [one_div, Finset.prod_inv_distrib, inv_pow]
  have hsum_img : ∑ m ∈ F, (1 : ℝ) / (m : ℝ) = ∑ e ∈ F.image Phi, term e := by
    rw [Finset.sum_image hinj]
    exact Finset.sum_congr rfl hterm_eq
  have hsub : F.image Phi ⊆ Box := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨m, hm, rfl⟩
    exact hmaps m hm
  have hle_box : ∑ e ∈ F.image Phi, term e ≤ ∑ e ∈ Box, term e := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
    intro e _ _
    unfold term
    refine Finset.prod_nonneg (fun p _ => by positivity)
  have hbox_prod : ∑ e ∈ Box, term e = ∏ p : T, ∑ j ∈ Finset.Icc 1 z, ((1 : ℝ) / (p.1 : ℝ)) ^ j := by
    unfold Box term
    exact (Finset.prod_univ_sum (fun _ : T => Finset.Icc 1 z)
      (fun (p : T) (j : ℕ) => ((1 : ℝ) / (p.1 : ℝ)) ^ j)).symm
  have hprod_le : ∏ p : T, ∑ j ∈ Finset.Icc 1 z, ((1 : ℝ) / (p.1 : ℝ)) ^ j ≤
      ∏ p : T, ((1 : ℝ) / ((p.1 : ℝ) - 1)) := by
    refine prod_le_prod_real Finset.univ _ _ ?_ ?_
    · intro p _
      exact Finset.sum_nonneg (fun j _ => by positivity)
    · intro p _
      exact geom_sum_one_div_le (prime_ge_three_of_mem_pf hk.2.1 p.2) z
  have hcoe : (∏ p : T, ((1 : ℝ) / ((p.1 : ℝ) - 1))) = ∏ p ∈ T, ((1 : ℝ) / ((p : ℝ) - 1)) :=
    Finset.prod_coe_sort T (fun p => (1 : ℝ) / ((p : ℝ) - 1))
  calc
    ∑ m ∈ F, (1 : ℝ) / (m : ℝ) = ∑ e ∈ F.image Phi, term e := hsum_img
    _ ≤ ∑ e ∈ Box, term e := hle_box
    _ = ∏ p : T, ∑ j ∈ Finset.Icc 1 z, ((1 : ℝ) / (p.1 : ℝ)) ^ j := hbox_prod
    _ ≤ ∏ p : T, ((1 : ℝ) / ((p.1 : ℝ) - 1)) := hprod_le
    _ = ∏ p ∈ T, ((1 : ℝ) / ((p : ℝ) - 1)) := hcoe

/-! ## Main finite combinatorial lower bound on G1(z) -/

private lemma lower_bound_from_set {z : ℕ} {S : Finset ℕ}
    (hS : ∀ d ∈ S, SqfOdd d ∧ d < z) :
    ∑ d ∈ S, h d * ∑ j ∈ Finset.range (Kstep z d), (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ≤
      ∑ k ∈ SqfOddLt z, w k := by
  classical
  set Pairs : Finset (Σ _ : ℕ, ℕ) := S.sigma (fun d => Finset.range (Kstep z d))
  have hstep1 :
      ∑ d ∈ S, h d * ∑ j ∈ Finset.range (Kstep z d), (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) =
        ∑ x ∈ Pairs, h x.1 * ((1 : ℝ) / ((2 * x.2 + 1 : ℕ) : ℝ)) := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_sigma' S (fun d => Finset.range (Kstep z d))
      (fun d j => h d * ((1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ)))
  have hmaps_m : ∀ x ∈ Pairs, x.1 * (2 * x.2 + 1) ∈ OddLt z := by
    intro x hx
    simp only [Pairs, Finset.mem_sigma, Finset.mem_range] at hx
    obtain ⟨hsqf, _⟩ := hS x.1 hx.1
    have hd0 : 0 < x.1 := Nat.pos_of_ne_zero (ne_zero_of_mod2_eq_one hsqf.1)
    simp only [OddLt, Finset.mem_filter, Finset.mem_range]
    exact ⟨kstep_mul_lt hd0 hx.2, mod2_mul_eq_one hsqf.1 (mod2_two_mul_add_one x.2)⟩
  have hstep2 :
      ∑ x ∈ Pairs, h x.1 * ((1 : ℝ) / ((2 * x.2 + 1 : ℕ) : ℝ)) =
        ∑ m ∈ OddLt z,
          ∑ x ∈ Pairs.filter (fun x => x.1 * (2 * x.2 + 1) = m),
            h x.1 * ((1 : ℝ) / ((2 * x.2 + 1 : ℕ) : ℝ)) := by
    exact (Finset.sum_fiberwise_of_maps_to hmaps_m _).symm
  have hfiber_m : ∀ m ∈ OddLt z,
      ∑ x ∈ Pairs.filter (fun x => x.1 * (2 * x.2 + 1) = m),
        h x.1 * ((1 : ℝ) / ((2 * x.2 + 1 : ℕ) : ℝ)) ≤
      ((1 : ℝ) / (m : ℝ)) * ∏ p ∈ m.primeFactors, (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
    intro m hm
    set Fm := Pairs.filter (fun x => x.1 * (2 * x.2 + 1) = m)
    have hm_odd : Nat.mod m 2 = 1 := (Finset.mem_filter.mp hm).2
    have hm0 : m ≠ 0 := ne_zero_of_mod2_eq_one hm_odd
    have hrew : ∑ x ∈ Fm, h x.1 * ((1 : ℝ) / ((2 * x.2 + 1 : ℕ) : ℝ)) =
        ((1 : ℝ) / (m : ℝ)) * ∑ x ∈ Fm, w x.1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x hx => ?_)
      have hxm : x.1 * (2 * x.2 + 1) = m := (Finset.mem_filter.mp hx).2
      have hmR : (m : ℝ) = (x.1 : ℝ) * ((2 * x.2 + 1 : ℕ) : ℝ) := by exact_mod_cast hxm.symm
      unfold h
      rw [hmR]
      ring
    rw [hrew]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    let psi : (Σ _ : ℕ, ℕ) → Finset ℕ := fun x => x.1.primeFactors
    have hinj : Set.InjOn psi (Fm : Set (Σ _ : ℕ, ℕ)) := by
      intro x1 hx1 x2 hx2 hpeq
      have hx1m := Finset.mem_filter.mp hx1
      have hx2m := Finset.mem_filter.mp hx2
      have hx1S : x1.1 ∈ S := (Finset.mem_sigma.mp hx1m.1).1
      have hx2S : x2.1 ∈ S := (Finset.mem_sigma.mp hx2m.1).1
      have hsq1 := (hS x1.1 hx1S).1
      have hsq2 := (hS x2.1 hx2S).1
      have hd_eq : x1.1 = x2.1 := by
        rw [← hsq1.2, ← hsq2.2]
        exact congrArg (fun s => ∏ p ∈ s, p) hpeq
      have hmul : x1.1 * (2 * x1.2 + 1) = x1.1 * (2 * x2.2 + 1) := by
        rw [hx1m.2, ← hx2m.2, hd_eq]
      have hd0 : x1.1 ≠ 0 := ne_zero_of_mod2_eq_one hsq1.1
      have h2eq : 2 * x1.2 + 1 = 2 * x2.2 + 1 := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd0) hmul
      have hj_eq : x1.2 = x2.2 := by omega
      cases x1; cases x2
      dsimp at hd_eq hj_eq
      subst hd_eq; subst hj_eq
      rfl
    have hsub : Fm.image psi ⊆ m.primeFactors.powerset := by
      intro T hT
      rcases Finset.mem_image.mp hT with ⟨x, hx, rfl⟩
      rw [Finset.mem_powerset]
      have hxm : x.1 * (2 * x.2 + 1) = m := (Finset.mem_filter.mp hx).2
      exact Nat.primeFactors_mono ⟨2 * x.2 + 1, hxm.symm⟩ hm0
    have hsum_img : ∑ x ∈ Fm, w x.1 =
        ∑ T ∈ Fm.image psi, ∏ p ∈ T, ((1 : ℝ) / ((p : ℝ) - 2)) := by
      rw [Finset.sum_image hinj]
      exact Finset.sum_congr rfl (fun x _ => w_eq_prod x.1)
    have hle_pow : ∑ T ∈ Fm.image psi, ∏ p ∈ T, ((1 : ℝ) / ((p : ℝ) - 2)) ≤
        ∑ T ∈ m.primeFactors.powerset, ∏ p ∈ T, ((1 : ℝ) / ((p : ℝ) - 2)) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
      intro T hT _
      rw [Finset.mem_powerset] at hT
      refine Finset.prod_nonneg (fun p hp => ?_)
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast prime_ge_three_of_mem_pf hm_odd (hT hp)
      have hpos : (0 : ℝ) < (p : ℝ) - 2 := by linarith
      exact div_nonneg zero_le_one hpos.le
    have hpow_prod : ∑ T ∈ m.primeFactors.powerset, ∏ p ∈ T, ((1 : ℝ) / ((p : ℝ) - 2)) =
        ∏ p ∈ m.primeFactors, (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
      rw [← Finset.prod_one_add]
      refine Finset.prod_congr rfl (fun p hp => ?_)
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast prime_ge_three_of_mem_pf hm_odd hp
      have hne : (p : ℝ) - 2 ≠ 0 := by linarith
      field_simp [hne]
      ring
    rw [hsum_img]
    exact hle_pow.trans_eq hpow_prod
  have hstep3 :
      ∑ m ∈ OddLt z,
        ((1 : ℝ) / (m : ℝ)) * ∏ p ∈ m.primeFactors, (((p : ℝ) - 1) / ((p : ℝ) - 2)) =
      ∑ k ∈ SqfOddLt z,
        (∏ p ∈ k.primeFactors, (((p : ℝ) - 1) / ((p : ℝ) - 2))) *
          ∑ m ∈ (OddLt z).filter (fun m => rad m = k), (1 : ℝ) / (m : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun m hm => rad_mem_sqfOddLt hm)]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hrad : rad m = k := (Finset.mem_filter.mp hm).2
    rw [← rad_primeFactors m, hrad, mul_comm]
  have hstep4 :
      ∑ k ∈ SqfOddLt z,
        (∏ p ∈ k.primeFactors, (((p : ℝ) - 1) / ((p : ℝ) - 2))) *
          ∑ m ∈ (OddLt z).filter (fun m => rad m = k), (1 : ℝ) / (m : ℝ) ≤
      ∑ k ∈ SqfOddLt z, w k := by
    refine Finset.sum_le_sum (fun k hk => ?_)
    have hk_odd : Nat.mod k 2 = 1 := (Finset.mem_filter.mp hk).2.1
    have hprod_nn : 0 ≤ ∏ p ∈ k.primeFactors, (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
      refine Finset.prod_nonneg (fun p hp => ?_)
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast prime_ge_three_of_mem_pf hk_odd hp
      exact div_nonneg (by linarith) (by linarith)
    have hle := mul_le_mul_of_nonneg_left (sum_inv_rad_fiber_le hk) hprod_nn
    refine hle.trans_eq ?_
    rw [← Finset.prod_mul_distrib, w_eq_prod]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast prime_ge_three_of_mem_pf hk_odd hp
    have hne1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have hne2 : (p : ℝ) - 2 ≠ 0 := by linarith
    field_simp [hne1, hne2]
  calc
    ∑ d ∈ S, h d * ∑ j ∈ Finset.range (Kstep z d), (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ)
        = ∑ m ∈ OddLt z, ∑ x ∈ Pairs.filter (fun x => x.1 * (2 * x.2 + 1) = m),
            h x.1 * ((1 : ℝ) / ((2 * x.2 + 1 : ℕ) : ℝ)) := by rw [hstep1, hstep2]
    _ ≤ ∑ m ∈ OddLt z, ((1 : ℝ) / (m : ℝ)) *
          ∏ p ∈ m.primeFactors, (((p : ℝ) - 1) / ((p : ℝ) - 2)) :=
          Finset.sum_le_sum hfiber_m
    _ = ∑ k ∈ SqfOddLt z, (∏ p ∈ k.primeFactors, (((p : ℝ) - 1) / ((p : ℝ) - 2))) *
          ∑ m ∈ (OddLt z).filter (fun m => rad m = k), (1 : ℝ) / (m : ℝ) := hstep3
    _ ≤ ∑ k ∈ SqfOddLt z, w k := hstep4

/-! ## Elementary odd-harmonic lower bound -/

private lemma odd_harmonic_lower {K : ℕ} (hK : 1 ≤ K) :
    (1 / 2 : ℝ) * Real.log ((2 * K + 1 : ℕ) : ℝ) + (1 - (1 / 2 : ℝ) * Real.log 3) ≤
      ∑ j ∈ Finset.range K, (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) := by
  induction K, hK using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    rw [Finset.sum_range_succ]
    have h2k1 : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
    have h2k3 : (0 : ℝ) < ((2 * (k + 1) + 1 : ℕ) : ℝ) := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos h2k3 h2k1)
    rw [Real.log_div h2k3.ne' h2k1.ne'] at hlog
    have hdiff : ((2 * (k + 1) + 1 : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ) - 1 =
        2 / ((2 * k + 1 : ℕ) : ℝ) := by
      push_cast
      field_simp [show (2 : ℝ) * (k : ℝ) + 1 ≠ 0 by positivity]
      ring
    rw [hdiff] at hlog
    have hhalf : (1 / 2 : ℝ) * (2 / ((2 * k + 1 : ℕ) : ℝ)) = 1 / ((2 * k + 1 : ℕ) : ℝ) := by ring
    linarith

private lemma odd_harmonic_kstep {z d : ℕ} (hd0 : 0 < d) (hdz : d < z) :
    (1 / 2 : ℝ) * Real.log (z : ℝ) - (1 / 2 : ℝ) * Real.log (d : ℝ) +
        (1 - (1 / 2 : ℝ) * Real.log 3) ≤
      ∑ j ∈ Finset.range (Kstep z d), (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) := by
  have hK1 : 1 ≤ Kstep z d := kstep_ge_one hd0 hdz
  have h1 := odd_harmonic_lower hK1
  have hz0 : (0 : ℝ) < (z : ℝ) := by exact_mod_cast lt_trans hd0 hdz
  have hdR0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd0
  have hle : (z : ℝ) / (d : ℝ) ≤ ((2 * Kstep z d + 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ hdR0]
    have hnat : z ≤ d * (2 * Kstep z d + 1) := kstep_le_mul hd0
    have hreal : (z : ℝ) ≤ (d : ℝ) * ((2 * Kstep z d + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hlog_le : Real.log ((z : ℝ) / (d : ℝ)) ≤ Real.log ((2 * Kstep z d + 1 : ℕ) : ℝ) :=
    Real.log_le_log (div_pos hz0 hdR0) hle
  rw [Real.log_div hz0.ne' hdR0.ne'] at hlog_le
  linarith

/-! ## Logarithm bounds from Real.log 2 < 7 / 10 -/

private lemma log_two_lt_seven_tenths : Real.log 2 < (7 / 10 : ℝ) := by
  linarith [Real.log_two_lt_d9]

private lemma log_le_rat_of_pow_lt {n a b : ℕ} (hn : 0 < n) (hb : 0 < b) (hlt : n ^ b ≤ 2 ^ a) :
    Real.log (n : ℝ) ≤ ((a : ℝ) / (b : ℝ)) * Real.log 2 := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hpow : (n : ℝ) ^ b ≤ (2 : ℝ) ^ a := by exact_mod_cast hlt
  have hlog := Real.log_le_log (pow_pos hnR b) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  rw [div_mul_eq_mul_div, le_div_iff₀ hbR]
  linarith

private lemma log_3_le : Real.log (3 : ℝ) ≤ (112 / 100 : ℝ) := by
  have h1 := log_le_rat_of_pow_lt (n := 3) (a := 8) (b := 5) (by norm_num) (by norm_num) (by norm_num)
  have h2 := log_two_lt_seven_tenths
  norm_num at h1
  linarith

private lemma log_5_le : Real.log (5 : ℝ) ≤ (49 / 30 : ℝ) := by
  have h1 := log_le_rat_of_pow_lt (n := 5) (a := 7) (b := 3) (by norm_num) (by norm_num) (by norm_num)
  have h2 := log_two_lt_seven_tenths
  norm_num at h1
  linarith

private lemma log_7_le : Real.log (7 : ℝ) ≤ (21 / 10 : ℝ) := by
  have h1 := log_le_rat_of_pow_lt (n := 7) (a := 3) (b := 1) (by norm_num) (by norm_num) (by norm_num)
  have h2 := log_two_lt_seven_tenths
  norm_num at h1
  linarith

private lemma log_11_le : Real.log (11 : ℝ) ≤ (28 / 10 : ℝ) := by
  have h1 := log_le_rat_of_pow_lt (n := 11) (a := 4) (b := 1) (by norm_num) (by norm_num) (by norm_num)
  have h2 := log_two_lt_seven_tenths
  norm_num at h1
  linarith

private lemma log_4500_le : Real.log (4500 : ℝ) ≤ (91 / 10 : ℝ) := by
  have h1 := log_le_rat_of_pow_lt (n := 4500) (a := 13) (b := 1) (by norm_num) (by norm_num) (by norm_num)
  have h2 := log_two_lt_seven_tenths
  norm_num at h1
  linarith

private lemma log_32400_le : Real.log (32400 : ℝ) ≤ (105 / 10 : ℝ) := by
  have h1 := log_le_rat_of_pow_lt (n := 32400) (a := 15) (b := 1) (by norm_num) (by norm_num) (by norm_num)
  have h2 := log_two_lt_seven_tenths
  norm_num at h1
  linarith

/-! ## Finite prime list and verified integer sums -/

private def p1List : List ℕ := [
  13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
  73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149,
  151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229,
  233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313,
  317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409,
  419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499,
  503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601,
  607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691,
  701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809,
  811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907,
  911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013,
  1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103,
  1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223,
  1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319,
  1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451,
  1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553,
  1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657,
  1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777,
  1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889,
  1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011,
  2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129,
  2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251,
  2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357,
  2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467,
  2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617,
  2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711,
  2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819,
  2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953,
  2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079,
  3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217,
  3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331,
  3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463,
  3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571,
  3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691,
  3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821,
  3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929,
  3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057,
  4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201,
  4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297,
  4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451,
  4457, 4463, 4481, 4483, 4493
]

private def p2List : List ℕ := p1List.take 36

private def noDivLoop (n d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
    if d * d > n then true
    else if Nat.mod n d == 0 then false
    else noDivLoop n (d + 2) fuel

private def isPrimeFast (n : ℕ) : Bool :=
  decide (3 ≤ n) && (Nat.mod n 2 != 0) && noDivLoop n 3 34

private lemma noDivLoop_spec :
    ∀ (fuel n d : ℕ), noDivLoop n d fuel = true →
      ∀ k : ℕ, k < fuel → (d + 2 * k) * (d + 2 * k) ≤ n → Nat.mod n (d + 2 * k) ≠ 0 := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ _ _ hk
    omega
  | succ f ih =>
    intro n d hloop k hk hsq
    unfold noDivLoop at hloop
    by_cases hgt : d * d > n
    · have : d * d ≤ (d + 2 * k) * (d + 2 * k) := Nat.mul_le_mul (by omega) (by omega)
      omega
    · simp only [hgt, ↓reduceIte] at hloop
      by_cases hdiv : Nat.mod n d == 0
      · simp [hdiv] at hloop
      · simp only [hdiv, Bool.false_eq_true, ↓reduceIte] at hloop
        rcases k with _ | k'
        · simp only [mul_zero, add_zero]
          simpa only [beq_iff_eq] using hdiv
        · have hrew : d + 2 * (k' + 1) = (d + 2) + 2 * k' := by omega
          rw [hrew] at hsq ⊢
          exact ih n (d + 2) hloop k' (by omega) hsq

private lemma prime_of_isPrimeFast {n : ℕ} (hn : n ≤ 4500) (hfast : isPrimeFast n = true) :
    Nat.Prime n := by
  unfold isPrimeFast at hfast
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hfast
  rcases hfast with ⟨⟨h3, hodd⟩, hloop⟩
  by_contra hnp
  set p := n.minFac
  have hp_prime : Nat.Prime p := Nat.minFac_prime (by omega)
  have hp_dvd : p ∣ n := Nat.minFac_dvd n
  have hpsq : p * p ≤ n := by
    have := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
    simpa only [sq] using this
  have hp_le : p ≤ 67 := by nlinarith
  have hp_ne2 : p ≠ 2 := by
    intro h2
    rw [h2] at hp_dvd
    exact hodd (Nat.mod_eq_zero_of_dvd hp_dvd)
  have hp_odd : Odd p := hp_prime.odd_of_ne_two hp_ne2
  rcases hp_odd with ⟨j, hj⟩
  have hj1 : 1 ≤ j := by
    have := hp_prime.two_le
    omega
  have hk_lt : j - 1 < 34 := by omega
  have hp_eq : 3 + 2 * (j - 1) = p := by omega
  have hnd := noDivLoop_spec 34 n 3 hloop (j - 1) hk_lt (by rw [hp_eq]; exact hpsq)
  rw [hp_eq] at hnd
  exact hnd (Nat.mod_eq_zero_of_dvd hp_dvd)

private def sumLo (l : List ℕ) : ℕ :=
  l.foldl (fun acc p => acc + 1000000000 / (p * (p - 2))) 0

private def sumHi (l : List ℕ) : ℕ :=
  l.foldl (fun acc p => acc + (1000000000 + p * (p - 2) - 1) / (p * (p - 2))) 0

private def sumSqHi (l : List ℕ) : ℕ :=
  l.foldl (fun acc p => acc + (1000000000 + (p * (p - 2)) ^ 2 - 1) / ((p * (p - 2)) ^ 2)) 0

private lemma p1List_sorted : p1List.Pairwise (· < ·) := by decide +kernel
private lemma p1List_valid :
    (p1List.all (fun p => decide (13 ≤ p ∧ p ≤ 4500) && isPrimeFast p)) = true := by decide +kernel
private lemma p2List_le_180 :
    (p2List.all (fun p => decide (p ≤ 180))) = true := by decide +kernel

private lemma sumLo_p1 : sumLo p1List = 24845906 := by decide +kernel
private lemma sumHi_p1 : sumHi p1List = 24846511 := by decide +kernel
private lemma sumLo_p2 : sumLo p2List = 23981005 := by decide +kernel
private lemma sumHi_p2 : sumHi p2List = 23981041 := by decide +kernel
private lemma sumSqHi_p2 : sumSqHi p2List = 83149 := by decide +kernel

private lemma foldl_add_eq (f : ℕ → ℕ) :
    ∀ (l : List ℕ) (init : ℕ), l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  intro l
  induction l with
  | nil => intro init; simp
  | cons a t ih =>
    intro init
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    omega

private lemma p1List_nodup : p1List.Nodup :=
  p1List_sorted.imp (fun h => ne_of_lt h)

private lemma p2List_nodup : p2List.Nodup :=
  p1List_nodup.take

private lemma mem_p1List_props {p : ℕ} (hp : p ∈ p1List) :
    13 ≤ p ∧ p ≤ 4500 ∧ Nat.Prime p := by
  have h := List.all_eq_true.mp p1List_valid p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, prime_of_isPrimeFast h.1.2 h.2⟩

private lemma mem_p2List_props {p : ℕ} (hp : p ∈ p2List) :
    13 ≤ p ∧ p ≤ 180 ∧ Nat.Prime p := by
  have hp1 : p ∈ p1List := List.mem_of_mem_take hp
  obtain ⟨h13, _, hpr⟩ := mem_p1List_props hp1
  have h180 : p ≤ 180 := by
    have h := List.all_eq_true.mp p2List_le_180 p hp
    simpa only [decide_eq_true_eq] using h
  exact ⟨h13, h180, hpr⟩

private lemma list_sum_toFinset_real {l : List ℕ} (hnodup : l.Nodup) (f : ℕ → ℝ) :
    ∑ p ∈ l.toFinset, f p = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnodup
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using hnodup.1),
      List.map_cons, List.sum_cons, ih hnodup.2]

private lemma cast_list_sum_map (l : List ℕ) (f : ℕ → ℕ) :
    (((l.map f).sum : ℕ) : ℝ) = (l.map (fun p => (f p : ℝ))).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]

private lemma sum_one_div_ge_foldl {l : List ℕ} (hnodup : l.Nodup)
    (hpos : ∀ p ∈ l, 3 ≤ p) :
    ((sumLo l : ℕ) : ℝ) / (1000000000 : ℝ) ≤
      ∑ p ∈ l.toFinset, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 2)) := by
  have hfold : sumLo l = (l.map (fun p => 1000000000 / (p * (p - 2)))).sum := by
    unfold sumLo
    simpa using foldl_add_eq (fun p => 1000000000 / (p * (p - 2))) l 0
  rw [hfold, cast_list_sum_map, ← list_sum_toFinset_real hnodup, Finset.sum_div]
  refine Finset.sum_le_sum (fun p hp => ?_)
  have hp3 : 3 ≤ p := hpos p (List.mem_toFinset.mp hp)
  have hdenR : (0 : ℝ) < (p : ℝ) * ((p : ℝ) - 2) := by
    have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    nlinarith
  have hcast : ((p * (p - 2) : ℕ) : ℝ) = (p : ℝ) * ((p : ℝ) - 2) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ p)]
    norm_num
  have hnat : (1000000000 / (p * (p - 2))) * (p * (p - 2)) ≤ 1000000000 :=
    Nat.div_mul_le_self _ _
  have hreal : ((1000000000 / (p * (p - 2)) : ℕ) : ℝ) * ((p : ℝ) * ((p : ℝ) - 2)) ≤ 1000000000 := by
    rw [← hcast]
    exact_mod_cast hnat
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000) hdenR]
  linarith

private lemma sum_one_div_le_foldl {l : List ℕ} (hnodup : l.Nodup)
    (hpos : ∀ p ∈ l, 3 ≤ p) :
    ∑ p ∈ l.toFinset, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 2)) ≤
      ((sumHi l : ℕ) : ℝ) / (1000000000 : ℝ) := by
  have hfold : sumHi l = (l.map (fun p => (1000000000 + p * (p - 2) - 1) / (p * (p - 2)))).sum := by
    unfold sumHi
    simpa using foldl_add_eq (fun p => (1000000000 + p * (p - 2) - 1) / (p * (p - 2))) l 0
  rw [hfold, cast_list_sum_map, ← list_sum_toFinset_real hnodup, Finset.sum_div]
  refine Finset.sum_le_sum (fun p hp => ?_)
  have hp3 : 3 ≤ p := hpos p (List.mem_toFinset.mp hp)
  have hden_pos : 0 < p * (p - 2) := Nat.mul_pos (by omega) (by omega)
  have hdenR : (0 : ℝ) < (p : ℝ) * ((p : ℝ) - 2) := by
    have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    nlinarith
  have hcast : ((p * (p - 2) : ℕ) : ℝ) = (p : ℝ) * ((p : ℝ) - 2) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ p)]
    norm_num
  have hnat : 1000000000 ≤ ((1000000000 + p * (p - 2) - 1) / (p * (p - 2))) * (p * (p - 2)) := by
    set k := p * (p - 2)
    have hlt := Nat.lt_div_mul_add (a := 1000000000 + k - 1) hden_pos
    omega
  have hreal : (1000000000 : ℝ) ≤
      (((1000000000 + p * (p - 2) - 1) / (p * (p - 2)) : ℕ) : ℝ) * ((p : ℝ) * ((p : ℝ) - 2)) := by
    rw [← hcast]
    exact_mod_cast hnat
  rw [div_le_div_iff₀ hdenR (by norm_num : (0 : ℝ) < 1000000000)]
  linarith

private lemma sum_sq_le_foldl {l : List ℕ} (hnodup : l.Nodup)
    (hpos : ∀ p ∈ l, 3 ≤ p) :
    ∑ p ∈ l.toFinset, ((1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 2))) ^ 2 ≤
      ((sumSqHi l : ℕ) : ℝ) / (1000000000 : ℝ) := by
  have hfold : sumSqHi l = (l.map (fun p => (1000000000 + (p * (p - 2)) ^ 2 - 1) / ((p * (p - 2)) ^ 2))).sum := by
    unfold sumSqHi
    rw [foldl_add_eq (fun p => (1000000000 + (p * (p - 2)) ^ 2 - 1) / ((p * (p - 2)) ^ 2)) l 0]
    simp
  rw [hfold, cast_list_sum_map, ← list_sum_toFinset_real hnodup, Finset.sum_div]
  refine Finset.sum_le_sum (fun p hp => ?_)
  have hp3 : 3 ≤ p := hpos p (List.mem_toFinset.mp hp)
  have hden_pos : 0 < (p * (p - 2)) ^ 2 := pow_pos (Nat.mul_pos (by omega) (by omega)) 2
  have hdenR : (0 : ℝ) < ((p : ℝ) * ((p : ℝ) - 2)) ^ 2 := by
    have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    have : (0 : ℝ) < (p : ℝ) - 2 := by linarith
    positivity
  have hcast : (((p * (p - 2)) ^ 2 : ℕ) : ℝ) = ((p : ℝ) * ((p : ℝ) - 2)) ^ 2 := by
    rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ p)]
    norm_num
  have hnat : 1000000000 ≤
      ((1000000000 + (p * (p - 2)) ^ 2 - 1) / ((p * (p - 2)) ^ 2)) * ((p * (p - 2)) ^ 2) := by
    set k := (p * (p - 2)) ^ 2
    have hlt := Nat.lt_div_mul_add (a := 1000000000 + k - 1) hden_pos
    omega
  have hreal : (1000000000 : ℝ) ≤
      (((1000000000 + (p * (p - 2)) ^ 2 - 1) / ((p * (p - 2)) ^ 2) : ℕ) : ℝ) *
        ((p : ℝ) * ((p : ℝ) - 2)) ^ 2 := by
    rw [← hcast]
    exact_mod_cast hnat
  rw [one_div, inv_pow, ← one_div, div_le_div_iff₀ hdenR (by norm_num : (0 : ℝ) < 1000000000)]
  linarith

/-! ## Factored test set S = smallDivs * BSet -/

private lemma h_coprime_mul {a b : ℕ} (hcop : Nat.Coprime a b) :
    h (a * b) = h a * h b := by
  unfold h w
  rw [Nat.Coprime.primeFactors_mul hcop, Finset.prod_union hcop.disjoint_primeFactors]
  push_cast
  ring

private lemma sqfOdd_coprime_mul {a b : ℕ} (ha : SqfOdd a) (hb : SqfOdd b)
    (hcop : Nat.Coprime a b) : SqfOdd (a * b) := by
  refine ⟨mod2_mul_eq_one ha.1 hb.1, ?_⟩
  rw [Nat.Coprime.primeFactors_mul hcop, Finset.prod_union hcop.disjoint_primeFactors, ha.2, hb.2]

private lemma h_one : h 1 = 1 := by
  simp [h, w]

private lemma h_prime {p : ℕ} (hp : Nat.Prime p) :
    h p = (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 2)) := by
  unfold h w
  rw [hp.primeFactors, Finset.prod_singleton, div_div, mul_comm]

private lemma sqfOdd_one : SqfOdd 1 := by
  refine ⟨by decide, by simp⟩

private lemma sqfOdd_prime {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) : SqfOdd p := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  refine ⟨(mod2_odd_iff p).mpr hodd, ?_⟩
  rw [hp.primeFactors, Finset.prod_singleton]

private def smallPrimes : Finset ℕ := {3, 5, 7, 11}

private def smallDivs : Finset ℕ :=
  smallPrimes.powerset.image (fun T => ∏ p ∈ T, p)

private lemma mem_smallPrimes_prime {p : ℕ} (hp : p ∈ smallPrimes) :
    Nat.Prime p ∧ 3 ≤ p ∧ p ≤ 11 := by
  simp only [smallPrimes, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> refine ⟨by decide, by omega, by omega⟩

private lemma pf_prod_of_sub_small {T : Finset ℕ} (hT : T ⊆ smallPrimes) :
    (∏ p ∈ T, p).primeFactors = T := by
  have hne : (∏ p ∈ T, p) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    exact (mem_smallPrimes_prime (hT hp)).1.ne_zero
  ext p
  simp only [Nat.mem_primeFactors, ne_eq, hne, not_false_eq_true, and_true]
  constructor
  · rintro ⟨hp, hdvd⟩
    rcases prime_dvd_finset_prod hp T hdvd with ⟨q, hq, hpq⟩
    have hq_pr := (mem_smallPrimes_prime (hT hq)).1
    have heq := (Nat.prime_dvd_prime_iff_eq hp hq_pr).mp hpq
    subst heq
    exact hq
  · intro hp
    exact ⟨(mem_smallPrimes_prime (hT hp)).1, Finset.dvd_prod_of_mem _ hp⟩

private lemma smallDivs_props {a : ℕ} (ha : a ∈ smallDivs) :
    SqfOdd a ∧ a ≤ 1155 ∧ a.primeFactors ⊆ smallPrimes := by
  rcases Finset.mem_image.mp ha with ⟨T, hT, rfl⟩
  rw [Finset.mem_powerset] at hT
  have hpf := pf_prod_of_sub_small hT
  have hodd : Nat.mod (∏ p ∈ T, p) 2 = 1 := by
    rw [mod2_odd_iff]
    refine Finset.prod_induction _ Odd (fun _ _ ha hb => ha.mul hb) odd_one ?_
    intro p hp
    obtain ⟨hpr, h3, _⟩ := mem_smallPrimes_prime (hT hp)
    exact hpr.odd_of_ne_two (by omega)
  have hle : ∏ p ∈ T, p ≤ ∏ p ∈ smallPrimes, p := by
    refine Finset.prod_le_prod_of_subset_of_one_le hT ?_
    intro p hp _
    have := (mem_smallPrimes_prime hp).2.1
    omega
  have h1155 : ∏ p ∈ smallPrimes, p = 1155 := by decide
  refine ⟨⟨hodd, by rw [hpf]⟩, by omega, by rw [hpf]; exact hT⟩

private lemma prod_smallPrimes_eval (u : ℕ → ℝ) :
    ∏ p ∈ smallPrimes, u p = u 3 * (u 5 * (u 7 * u 11)) := by
  unfold smallPrimes
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton]

private lemma sum_smallPrimes_eval (u : ℕ → ℝ) :
    ∑ p ∈ smallPrimes, u p = u 3 + (u 5 + (u 7 + u 11)) := by
  unfold smallPrimes
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]

private lemma sum_h_smallDivs : ∑ a ∈ smallDivs, h a = (1024 / 693 : ℝ) := by
  have hinj : Set.InjOn (fun T : Finset ℕ => ∏ p ∈ T, p) (smallPrimes.powerset : Set (Finset ℕ)) := by
    intro T1 hT1 T2 hT2 heq
    dsimp only at heq
    have h1 := pf_prod_of_sub_small (Finset.mem_powerset.mp hT1)
    have h2 := pf_prod_of_sub_small (Finset.mem_powerset.mp hT2)
    rw [← h1, ← h2, heq]
  unfold smallDivs
  rw [Finset.sum_image hinj]
  have hterm : ∀ T ∈ smallPrimes.powerset,
      h (∏ p ∈ T, p) = ∏ p ∈ T, ((1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 2))) := by
    intro T hT
    have hpf := pf_prod_of_sub_small (Finset.mem_powerset.mp hT)
    unfold h w
    rw [hpf, Nat.cast_prod, div_div, ← Finset.prod_mul_distrib, one_div, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl (fun p _ => by rw [one_div, mul_comm])
  rw [Finset.sum_congr rfl hterm, ← Finset.prod_one_add, prod_smallPrimes_eval]
  norm_num

private lemma sum_powerset_prod_mul_sum {ι : Type*} [DecidableEq ι] (U : Finset ι)
    (f g : ι → ℝ) :
    ∑ T ∈ U.powerset, (∏ q ∈ T, f q) * (∑ p ∈ T, g p) =
      ∑ p ∈ U, g p * f p * ∏ q ∈ U.erase p, (1 + f q) := by
  have h1 : ∀ T ∈ U.powerset,
      (∏ q ∈ T, f q) * (∑ p ∈ T, g p) = ∑ p ∈ U, if p ∈ T then g p * (∏ q ∈ T, f q) else 0 := by
    intro T hT
    rw [Finset.mul_sum, ← Finset.sum_filter]
    have hfilt : U.filter (fun p => p ∈ T) = T := by
      ext p
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨Finset.mem_powerset.mp hT h, h⟩⟩
    rw [hfilt]
    exact Finset.sum_congr rfl (fun p _ => by ring)
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  rw [← Finset.sum_filter]
  have hbij : (U.powerset.filter (fun T => p ∈ T)) =
      (U.erase p).powerset.image (fun R => insert p R) := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
    constructor
    · rintro ⟨hTU, hpT⟩
      refine ⟨T.erase p, ?_, Finset.insert_erase hpT⟩
      intro x hx
      rw [Finset.mem_erase] at hx ⊢
      exact ⟨hx.1, hTU hx.2⟩
    · rintro ⟨R, hR, rfl⟩
      refine ⟨?_, Finset.mem_insert_self p R⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxR
      · exact hp
      · exact (Finset.mem_erase.mp (hR hxR)).2
  rw [hbij, Finset.sum_image]
  · have hterm : ∀ R ∈ (U.erase p).powerset,
        g p * (∏ q ∈ insert p R, f q) = g p * f p * (∏ q ∈ R, f q) := by
      intro R hR
      have hpR : p ∉ R := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hR h)).1 rfl
      rw [Finset.prod_insert hpR]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Finset.prod_one_add]
  · intro R1 hR1 R2 hR2 heq
    have hp1 : p ∉ R1 := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hR1 h)).1 rfl
    have hp2 : p ∉ R2 := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hR2 h)).1 rfl
    have h1' := congrArg (fun s => s.erase p) heq
    rwa [Finset.erase_insert hp1, Finset.erase_insert hp2] at h1'

private lemma sum_h_log_smallDivs_le :
    ∑ a ∈ smallDivs, h a * Real.log (a : ℝ) ≤ (1024 / 693 : ℝ) * (499 / 1000 : ℝ) := by
  have hinj : Set.InjOn (fun T : Finset ℕ => ∏ p ∈ T, p) (smallPrimes.powerset : Set (Finset ℕ)) := by
    intro T1 hT1 T2 hT2 heq
    dsimp only at heq
    have h1 := pf_prod_of_sub_small (Finset.mem_powerset.mp hT1)
    have h2 := pf_prod_of_sub_small (Finset.mem_powerset.mp hT2)
    rw [← h1, ← h2, heq]
  unfold smallDivs
  rw [Finset.sum_image hinj]
  let f : ℕ → ℝ := fun p => (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 2))
  let g : ℕ → ℝ := fun p => Real.log (p : ℝ)
  have hterm : ∀ T ∈ smallPrimes.powerset,
      h (∏ p ∈ T, p) * Real.log ((∏ p ∈ T, p : ℕ) : ℝ) =
        (∏ q ∈ T, f q) * (∑ p ∈ T, g p) := by
    intro T hT
    have hpf := pf_prod_of_sub_small (Finset.mem_powerset.mp hT)
    have hh : h (∏ p ∈ T, p) = ∏ q ∈ T, f q := by
      unfold h w f
      rw [hpf, Nat.cast_prod, div_div, ← Finset.prod_mul_distrib, one_div, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl (fun p _ => by rw [one_div, mul_comm])
    have hlog : Real.log ((∏ p ∈ T, p : ℕ) : ℝ) = ∑ p ∈ T, g p := by
      rw [Nat.cast_prod, Real.log_prod]
      intro p hp
      exact_mod_cast (mem_smallPrimes_prime (Finset.mem_powerset.mp hT hp)).1.ne_zero
    rw [hh, hlog]
  rw [Finset.sum_congr rfl hterm, sum_powerset_prod_mul_sum smallPrimes f g]
  have hfactor : ∀ p ∈ smallPrimes,
      g p * f p * ∏ q ∈ smallPrimes.erase p, (1 + f q) =
        (∏ q ∈ smallPrimes, (1 + f q)) * (g p * (f p / (1 + f p))) := by
    intro p hp
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_smallPrimes_prime hp).2.1
    have hfp_nn : 0 ≤ f p := by
      unfold f
      have h1 : (0 : ℝ) < (p : ℝ) := by linarith
      have h2 : (0 : ℝ) < (p : ℝ) - 2 := by linarith
      exact div_nonneg zero_le_one (mul_nonneg h1.le h2.le)
    have hpos : (0 : ℝ) < 1 + f p := by linarith
    rw [← Finset.mul_prod_erase smallPrimes (fun q => 1 + f q) hp]
    field_simp [hpos.ne']
  rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum]
  have hprod_val : ∏ q ∈ smallPrimes, (1 + f q) = (1024 / 693 : ℝ) := by
    rw [prod_smallPrimes_eval (fun q => 1 + f q)]
    dsimp only [f]
    norm_num
  rw [hprod_val]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [sum_smallPrimes_eval (fun p => g p * (f p / (1 + f p)))]
  dsimp only [f, g]
  have h3 := log_3_le
  have h5 := log_5_le
  have h7 := log_7_le
  have h11 := log_11_le
  norm_num
  linarith

/-! ## The BSet = {1} ∪ P1Set ∪ P2PairsSet -/

private def P1Set : Finset ℕ := p1List.toFinset
private def P2Set : Finset ℕ := p2List.toFinset
private def P2PairsIdx : Finset (ℕ × ℕ) := (P2Set ×ˢ P2Set).filter (fun x => x.1 < x.2)
private def P2PairsSet : Finset ℕ := P2PairsIdx.image (fun x => x.1 * x.2)
private def BSet : Finset ℕ := insert 1 (P1Set ∪ P2PairsSet)
private def TestSet : Finset ℕ := (smallDivs ×ˢ BSet).image (fun x => x.1 * x.2)

private lemma mem_P1Set_props {p : ℕ} (hp : p ∈ P1Set) : 13 ≤ p ∧ p ≤ 4500 ∧ Nat.Prime p :=
  mem_p1List_props (List.mem_toFinset.mp hp)

private lemma mem_P2Set_props {p : ℕ} (hp : p ∈ P2Set) : 13 ≤ p ∧ p ≤ 180 ∧ Nat.Prime p :=
  mem_p2List_props (List.mem_toFinset.mp hp)

private lemma P2Pairs_inj : Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2) (P2PairsIdx : Set (ℕ × ℕ)) := by
  rintro ⟨p1, q1⟩ h1 ⟨p2, q2⟩ h2 heq
  simp only [Finset.mem_coe, P2PairsIdx, Finset.mem_filter, Finset.mem_product] at h1 h2
  have hp1 := (mem_P2Set_props h1.1.1).2.2
  have hq1 := (mem_P2Set_props h1.1.2).2.2
  have hp2 := (mem_P2Set_props h2.1.1).2.2
  have hq2 := (mem_P2Set_props h2.1.2).2.2
  have hdvd : p1 ∣ p2 * q2 := ⟨q1, heq.symm⟩
  rcases hp1.dvd_mul.mp hdvd with h | h
  · have hp_eq : p1 = p2 := (Nat.prime_dvd_prime_iff_eq hp1 hp2).mp h
    subst hp_eq
    have hq_eq : q1 = q2 := Nat.eq_of_mul_eq_mul_left hp1.pos heq
    subst hq_eq
    rfl
  · exfalso
    have hpq : p1 = q2 := (Nat.prime_dvd_prime_iff_eq hp1 hq2).mp h
    subst hpq
    have hq_eq : q1 = p2 := by
      have : p1 * q1 = p1 * p2 := by linarith
      exact Nat.eq_of_mul_eq_mul_left hp1.pos this
    omega

private lemma mem_P2PairsSet_props {b : ℕ} (hb : b ∈ P2PairsSet) :
    SqfOdd b ∧ b ≤ 32400 ∧ b.primeFactors.card = 2 ∧ ∀ p ∈ b.primeFactors, 13 ≤ p := by
  rcases Finset.mem_image.mp hb with ⟨⟨p, q⟩, hx, rfl⟩
  simp only [P2PairsIdx, Finset.mem_filter, Finset.mem_product] at hx
  obtain ⟨hp13, hp180, hp_pr⟩ := mem_P2Set_props hx.1.1
  obtain ⟨hq13, hq180, hq_pr⟩ := mem_P2Set_props hx.1.2
  have hne : p ≠ q := ne_of_lt hx.2
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp_pr hq_pr).mpr hne
  have hpf : (p * q).primeFactors = {p, q} := by
    rw [Nat.Coprime.primeFactors_mul hcop, hp_pr.primeFactors, hq_pr.primeFactors]
    ext r
    simp
  refine ⟨sqfOdd_coprime_mul (sqfOdd_prime hp_pr (by omega)) (sqfOdd_prime hq_pr (by omega)) hcop,
    by nlinarith, ?_, ?_⟩
  · rw [hpf, Finset.card_pair hne]
  · intro r hr
    rw [hpf, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> omega

private lemma BSet_disj_parts :
    1 ∉ P1Set ∪ P2PairsSet ∧ Disjoint P1Set P2PairsSet := by
  constructor
  · intro h1
    rcases Finset.mem_union.mp h1 with hp | hpq
    · have := (mem_P1Set_props hp).1
      omega
    · have hc := (mem_P2PairsSet_props hpq).2.2.1
      simp at hc
  · rw [Finset.disjoint_left]
    intro b hb1 hb2
    have hp_pr := (mem_P1Set_props hb1).2.2
    have hc := (mem_P2PairsSet_props hb2).2.2.1
    rw [hp_pr.primeFactors, Finset.card_singleton] at hc
    omega

private lemma mem_BSet_props {b : ℕ} (hb : b ∈ BSet) :
    SqfOdd b ∧ b ≤ 32400 ∧ ∀ p ∈ b.primeFactors, 13 ≤ p := by
  rcases Finset.mem_insert.mp hb with rfl | hrest
  · exact ⟨sqfOdd_one, by omega, by simp⟩
  · rcases Finset.mem_union.mp hrest with hp | hpq
    · obtain ⟨h13, h4500, hpr⟩ := mem_P1Set_props hp
      refine ⟨sqfOdd_prime hpr (by omega), by omega, ?_⟩
      intro r hr
      rw [hpr.primeFactors, Finset.mem_singleton] at hr
      omega
    · obtain ⟨hsq, hle, _, h13⟩ := mem_P2PairsSet_props hpq
      exact ⟨hsq, hle, h13⟩

private lemma coprime_small_B {a b : ℕ} (ha : a ∈ smallDivs) (hb : b ∈ BSet) :
    Nat.Coprime a b := by
  have ha0 : a ≠ 0 := ne_zero_of_mod2_eq_one (smallDivs_props ha).1.1
  have hb0 : b ≠ 0 := ne_zero_of_mod2_eq_one (mem_BSet_props hb).1.1
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  set p := (Nat.gcd a b).minFac
  have hp_pr : Nat.Prime p := Nat.minFac_prime hne
  have hp_dvd : p ∣ Nat.gcd a b := Nat.minFac_dvd _
  have hpa : p ∈ a.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_pr, dvd_trans hp_dvd (Nat.gcd_dvd_left a b), ha0⟩
  have hpb : p ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_pr, dvd_trans hp_dvd (Nat.gcd_dvd_right a b), hb0⟩
  have hle11 : p ≤ 11 := (mem_smallPrimes_prime ((smallDivs_props ha).2.2 hpa)).2.2
  have hge13 : 13 ≤ p := (mem_BSet_props hb).2.2 p hpb
  omega

private lemma TestSet_inj :
    Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2) (↑(smallDivs ×ˢ BSet) : Set (ℕ × ℕ)) := by
  rintro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
  rw [Finset.mem_coe, Finset.mem_product] at h1 h2
  have hc12 : Nat.Coprime a1 b2 := coprime_small_B h1.1 h2.2
  have hc21 : Nat.Coprime a2 b1 := coprime_small_B h2.1 h1.2
  have h12 : a1 ∣ a2 := hc12.dvd_of_dvd_mul_right ⟨b1, by linarith⟩
  have h21 : a2 ∣ a1 := hc21.dvd_of_dvd_mul_right ⟨b2, by linarith⟩
  have ha_eq : a1 = a2 := Nat.dvd_antisymm h12 h21
  subst ha_eq
  have ha0 : 0 < a1 := Nat.pos_of_ne_zero (ne_zero_of_mod2_eq_one (smallDivs_props h1.1).1.1)
  have hb_eq : b1 = b2 := Nat.eq_of_mul_eq_mul_left ha0 heq
  subst hb_eq
  rfl

private lemma mem_TestSet_props {d z : ℕ} (hd : d ∈ TestSet) (hz : 10 ^ 8 ≤ z) :
    SqfOdd d ∧ d < z := by
  rcases Finset.mem_image.mp hd with ⟨⟨a, b⟩, hx, rfl⟩
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hx
  obtain ⟨ha_sq, ha_le, _⟩ := smallDivs_props ha
  obtain ⟨hb_sq, hb_le, _⟩ := mem_BSet_props hb
  have hcop := coprime_small_B ha hb
  exact ⟨sqfOdd_coprime_mul ha_sq hb_sq hcop, by nlinarith⟩

/-! ## Numerical bounds on BSet sums -/

private lemma sum_P2PairsIdx_identity :
    2 * ∑ x ∈ P2PairsIdx, h x.1 * h x.2 =
      (∑ p ∈ P2Set, h p) ^ 2 - ∑ p ∈ P2Set, (h p) ^ 2 := by
  have hsq : (∑ p ∈ P2Set, h p) ^ 2 = ∑ x ∈ P2Set ×ˢ P2Set, h x.1 * h x.2 := by
    rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
  have hsplit1 := (Finset.sum_filter_add_sum_filter_not (P2Set ×ˢ P2Set)
    (fun x : ℕ × ℕ => x.1 < x.2) (fun x => h x.1 * h x.2)).symm
  have hsplit2 := (Finset.sum_filter_add_sum_filter_not
    ((P2Set ×ˢ P2Set).filter (fun x : ℕ × ℕ => ¬ x.1 < x.2))
    (fun x : ℕ × ℕ => x.1 = x.2) (fun x => h x.1 * h x.2)).symm
  have hdiag :
      ∑ x ∈ ((P2Set ×ˢ P2Set).filter (fun x : ℕ × ℕ => ¬ x.1 < x.2)).filter
        (fun x : ℕ × ℕ => x.1 = x.2), h x.1 * h x.2 =
      ∑ p ∈ P2Set, (h p) ^ 2 := by
    refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_product] at hx
      exact hx.1.1.1
    · intro x1 hx1 x2 hx2 heq
      simp only [Finset.mem_filter] at hx1 hx2
      cases x1; cases x2; dsimp at heq hx1 hx2
      exact Prod.ext heq (by rw [← hx1.2, ← hx2.2, heq])
    · intro p hp
      refine ⟨(p, p), ?_, rfl⟩
      simp [hp]
    · intro x hx
      have heq : x.1 = x.2 := (Finset.mem_filter.mp hx).2
      rw [heq, sq]
  have hgt :
      ∑ x ∈ ((P2Set ×ˢ P2Set).filter (fun x : ℕ × ℕ => ¬ x.1 < x.2)).filter
        (fun x : ℕ × ℕ => ¬ x.1 = x.2), h x.1 * h x.2 =
      ∑ x ∈ P2PairsIdx, h x.1 * h x.2 := by
    refine Finset.sum_bij (fun x _ => (x.2, x.1)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_product, P2PairsIdx] at hx ⊢
      exact ⟨⟨hx.1.1.2, hx.1.1.1⟩, by omega⟩
    · intro x1 _ x2 _ heq
      cases x1; cases x2; dsimp at heq
      exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
    · intro y hy
      simp only [P2PairsIdx, Finset.mem_filter, Finset.mem_product] at hy
      refine ⟨(y.2, y.1), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨⟨hy.1.2, hy.1.1⟩, by omega⟩, by omega⟩
    · intro x _
      dsimp
      ring
  change 2 * ∑ x ∈ (P2Set ×ˢ P2Set).filter (fun x : ℕ × ℕ => x.1 < x.2), h x.1 * h x.2 = _
  dsimp only [P2PairsIdx] at hgt
  rw [hsq, hsplit1, hsplit2, hdiag, hgt]
  ring

private lemma sum_h_P2PairsSet_eq :
    ∑ b ∈ P2PairsSet, h b = ∑ x ∈ P2PairsIdx, h x.1 * h x.2 := by
  unfold P2PairsSet
  rw [Finset.sum_image P2Pairs_inj]
  refine Finset.sum_congr rfl (fun x hx => ?_)
  simp only [P2PairsIdx, Finset.mem_filter, Finset.mem_product] at hx
  have hp := (mem_P2Set_props hx.1.1).2.2
  have hq := (mem_P2Set_props hx.1.2).2.2
  have hcop : Nat.Coprime x.1 x.2 := (Nat.coprime_primes hp hq).mpr (ne_of_lt hx.2)
  exact h_coprime_mul hcop

private lemma sum_h_P1Set_bounds :
    (24845906 : ℝ) / 1000000000 ≤ ∑ p ∈ P1Set, h p ∧
      ∑ p ∈ P1Set, h p ≤ (24846511 : ℝ) / 1000000000 := by
  have heq : ∑ p ∈ P1Set, h p = ∑ p ∈ P1Set, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 2)) :=
    Finset.sum_congr rfl (fun p hp => h_prime (mem_P1Set_props hp).2.2)
  rw [heq]
  have h3 : ∀ p ∈ p1List, 3 ≤ p := fun p hp => by have := (mem_p1List_props hp).1; omega
  have hlo := sum_one_div_ge_foldl p1List_nodup h3
  have hhi := sum_one_div_le_foldl p1List_nodup h3
  rw [sumLo_p1] at hlo
  rw [sumHi_p1] at hhi
  exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩

private lemma sum_h_P2Set_bounds :
    (23981005 : ℝ) / 1000000000 ≤ ∑ p ∈ P2Set, h p ∧
      ∑ p ∈ P2Set, h p ≤ (23981041 : ℝ) / 1000000000 ∧
      ∑ p ∈ P2Set, (h p) ^ 2 ≤ (83149 : ℝ) / 1000000000 := by
  have heq1 : ∑ p ∈ P2Set, h p = ∑ p ∈ P2Set, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 2)) :=
    Finset.sum_congr rfl (fun p hp => h_prime (mem_P2Set_props hp).2.2)
  have heq2 : ∑ p ∈ P2Set, (h p) ^ 2 =
      ∑ p ∈ P2Set, ((1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 2))) ^ 2 :=
    Finset.sum_congr rfl (fun p hp => by rw [h_prime (mem_P2Set_props hp).2.2])
  rw [heq1, heq2]
  have h3 : ∀ p ∈ p2List, 3 ≤ p := fun p hp => by have := (mem_p2List_props hp).1; omega
  have hlo := sum_one_div_ge_foldl p2List_nodup h3
  have hhi := sum_one_div_le_foldl p2List_nodup h3
  have hsq := sum_sq_le_foldl p2List_nodup h3
  rw [sumLo_p2] at hlo
  rw [sumHi_p2] at hhi
  rw [sumSqHi_p2] at hsq
  exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi, by exact_mod_cast hsq⟩

private lemma sum_h_P2PairsSet_bounds :
    (245969 / 1000000000 : ℝ) ≤ ∑ b ∈ P2PairsSet, h b ∧
      ∑ b ∈ P2PairsSet, h b ≤ (288000 / 1000000000 : ℝ) := by
  obtain ⟨hlo, hhi, hsq⟩ := sum_h_P2Set_bounds
  rw [sum_h_P2PairsSet_eq]
  have hid := sum_P2PairsIdx_identity
  have hnn : 0 ≤ ∑ p ∈ P2Set, h p := by linarith
  have hsq_lo : ((23981005 : ℝ) / 1000000000) ^ 2 ≤ (∑ p ∈ P2Set, h p) ^ 2 := by nlinarith
  have hsq_hi : (∑ p ∈ P2Set, h p) ^ 2 ≤ ((23981041 : ℝ) / 1000000000) ^ 2 := by nlinarith
  have hdiag_nn : 0 ≤ ∑ p ∈ P2Set, (h p) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  constructor <;> linarith

private lemma sum_h_BSet_bounds :
    (1025091875 / 1000000000 : ℝ) ≤ ∑ b ∈ BSet, h b ∧
      ∑ b ∈ BSet, h b ≤ (1025134511 / 1000000000 : ℝ) := by
  obtain ⟨h1n, hdisj⟩ := BSet_disj_parts
  unfold BSet
  rw [Finset.sum_insert h1n, Finset.sum_union hdisj, h_one]
  obtain ⟨hp1_lo, hp1_hi⟩ := sum_h_P1Set_bounds
  obtain ⟨hp2_lo, hp2_hi⟩ := sum_h_P2PairsSet_bounds
  constructor <;> linarith

private lemma sum_h_log_BSet_le :
    ∑ b ∈ BSet, h b * Real.log (b : ℝ) ≤ (230 / 1000 : ℝ) := by
  obtain ⟨h1n, hdisj⟩ := BSet_disj_parts
  unfold BSet
  rw [Finset.sum_insert h1n, Finset.sum_union hdisj]
  simp only [Nat.cast_one, Real.log_one, mul_zero, zero_add]
  have hp1_le : ∑ p ∈ P1Set, h p * Real.log (p : ℝ) ≤
      (∑ p ∈ P1Set, h p) * (91 / 10 : ℝ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum (fun p hp => ?_)
    obtain ⟨h13, h4500, hpr⟩ := mem_P1Set_props hp
    have hnn : 0 ≤ h p := h_nonneg (sqfOdd_prime hpr (by omega)).1
    have hlog : Real.log (p : ℝ) ≤ (91 / 10 : ℝ) :=
      (Real.log_le_log (by exact_mod_cast hpr.pos) (by exact_mod_cast h4500)).trans log_4500_le
    exact mul_le_mul_of_nonneg_left hlog hnn
  have hp2_le : ∑ b ∈ P2PairsSet, h b * Real.log (b : ℝ) ≤
      (∑ b ∈ P2PairsSet, h b) * (105 / 10 : ℝ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum (fun b hb => ?_)
    obtain ⟨hsq, hle, _, _⟩ := mem_P2PairsSet_props hb
    have hnn : 0 ≤ h b := h_nonneg hsq.1
    have hbpos : (0 : ℝ) < (b : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (ne_zero_of_mod2_eq_one hsq.1)
    have hlog : Real.log (b : ℝ) ≤ (105 / 10 : ℝ) :=
      (Real.log_le_log hbpos (by exact_mod_cast hle)).trans log_32400_le
    exact mul_le_mul_of_nonneg_left hlog hnn
  have hp1_hi := sum_h_P1Set_bounds.2
  have hp2_hi := sum_h_P2PairsSet_bounds.2
  linarith

private lemma sum_h_TestSet_eq :
    ∑ d ∈ TestSet, h d = (∑ a ∈ smallDivs, h a) * (∑ b ∈ BSet, h b) := by
  unfold TestSet
  rw [Finset.sum_image TestSet_inj, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_congr rfl (fun x hx => ?_)
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hx
  exact h_coprime_mul (coprime_small_B ha hb)

private lemma sum_h_log_TestSet_eq :
    ∑ d ∈ TestSet, h d * Real.log (d : ℝ) =
      (∑ a ∈ smallDivs, h a * Real.log (a : ℝ)) * (∑ b ∈ BSet, h b) +
      (∑ a ∈ smallDivs, h a) * (∑ b ∈ BSet, h b * Real.log (b : ℝ)) := by
  unfold TestSet
  rw [Finset.sum_image TestSet_inj]
  have hterm : ∀ x ∈ smallDivs ×ˢ BSet,
      h (x.1 * x.2) * Real.log ((x.1 * x.2 : ℕ) : ℝ) =
        (h x.1 * Real.log (x.1 : ℝ)) * h x.2 + h x.1 * (h x.2 * Real.log (x.2 : ℝ)) := by
    intro x hx
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hx
    have ha0 : x.1 ≠ 0 := ne_zero_of_mod2_eq_one (smallDivs_props ha).1.1
    have hb0 : x.2 ≠ 0 := ne_zero_of_mod2_eq_one (mem_BSet_props hb).1.1
    rw [h_coprime_mul (coprime_small_B ha hb), Nat.cast_mul,
      Real.log_mul (by exact_mod_cast ha0) (by exact_mod_cast hb0)]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_mul_sum, Finset.sum_mul_sum,
    ← Finset.sum_product', ← Finset.sum_product']

private theorem main_theorem (z : ℕ) (hz : 10 ^ 8 ≤ z) :
    Real.log (z : ℝ) ≤ (13204 / 10000 : ℝ) * ∑ d ∈ SqfOddLt z, w d := by
  have hcomb := lower_bound_from_set (z := z) (S := TestSet) (fun d hd => mem_TestSet_props hd hz)
  have hharm :
      ∑ d ∈ TestSet, h d *
        ((1 / 2 : ℝ) * Real.log (z : ℝ) - (1 / 2 : ℝ) * Real.log (d : ℝ) +
          (1 - (1 / 2 : ℝ) * Real.log 3)) ≤
      ∑ d ∈ TestSet, h d * ∑ j ∈ Finset.range (Kstep z d), (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) := by
    refine Finset.sum_le_sum (fun d hd => ?_)
    obtain ⟨hsq, hdz⟩ := mem_TestSet_props hd hz
    have hd0 : 0 < d := Nat.pos_of_ne_zero (ne_zero_of_mod2_eq_one hsq.1)
    exact mul_le_mul_of_nonneg_left (odd_harmonic_kstep hd0 hdz) (h_nonneg hsq.1)
  have hexpand :
      ∑ d ∈ TestSet, h d *
        ((1 / 2 : ℝ) * Real.log (z : ℝ) - (1 / 2 : ℝ) * Real.log (d : ℝ) +
          (1 - (1 / 2 : ℝ) * Real.log 3)) =
      ((1 / 2 : ℝ) * ∑ d ∈ TestSet, h d) * Real.log (z : ℝ) +
        (1 - (1 / 2 : ℝ) * Real.log 3) * (∑ d ∈ TestSet, h d) -
        (1 / 2 : ℝ) * (∑ d ∈ TestSet, h d * Real.log (d : ℝ)) := by
    have hsplit : ∀ d ∈ TestSet,
        h d * ((1 / 2 : ℝ) * Real.log (z : ℝ) - (1 / 2 : ℝ) * Real.log (d : ℝ) +
          (1 - (1 / 2 : ℝ) * Real.log 3)) =
        (1 / 2 : ℝ) * h d * Real.log (z : ℝ) + (1 - (1 / 2 : ℝ) * Real.log 3) * h d -
          (1 / 2 : ℝ) * (h d * Real.log (d : ℝ)) := fun d _ => by ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have hG1 :
      ((1 / 2 : ℝ) * ∑ d ∈ TestSet, h d) * Real.log (z : ℝ) +
        (1 - (1 / 2 : ℝ) * Real.log 3) * (∑ d ∈ TestSet, h d) -
        (1 / 2 : ℝ) * (∑ d ∈ TestSet, h d * Real.log (d : ℝ)) ≤
      ∑ k ∈ SqfOddLt z, w k := by
    rw [← hexpand]
    exact hharm.trans hcomb
  obtain ⟨hB_lo, hB_hi⟩ := sum_h_BSet_bounds
  have hS_val : ∑ a ∈ smallDivs, h a = (1024 / 693 : ℝ) := sum_h_smallDivs
  have hTest_lo : (1024 / 693 : ℝ) * (1025091875 / 1000000000 : ℝ) ≤ ∑ d ∈ TestSet, h d := by
    rw [sum_h_TestSet_eq, hS_val]
    exact mul_le_mul_of_nonneg_left hB_lo (by norm_num)
  have hSlog_le : ∑ a ∈ smallDivs, h a * Real.log (a : ℝ) ≤ (1024 / 693 : ℝ) * (499 / 1000 : ℝ) :=
    sum_h_log_smallDivs_le
  have hBlog_le : ∑ b ∈ BSet, h b * Real.log (b : ℝ) ≤ (230 / 1000 : ℝ) := sum_h_log_BSet_le
  have hSlog_nn : 0 ≤ ∑ a ∈ smallDivs, h a * Real.log (a : ℝ) := by
    refine Finset.sum_nonneg (fun a ha => ?_)
    have hsq := (smallDivs_props ha).1
    have ha1 : (1 : ℝ) ≤ (a : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (ne_zero_of_mod2_eq_one hsq.1)
    exact mul_nonneg (h_nonneg hsq.1) (Real.log_nonneg ha1)
  have hTest_log_le :
      ∑ d ∈ TestSet, h d * Real.log (d : ℝ) ≤
        ((1024 / 693 : ℝ) * (499 / 1000 : ℝ)) * (1025134511 / 1000000000 : ℝ) +
          (1024 / 693 : ℝ) * (230 / 1000 : ℝ) := by
    rw [sum_h_log_TestSet_eq, hS_val]
    have h1 : (∑ a ∈ smallDivs, h a * Real.log (a : ℝ)) * (∑ b ∈ BSet, h b) ≤
        ((1024 / 693 : ℝ) * (499 / 1000 : ℝ)) * (1025134511 / 1000000000 : ℝ) :=
      mul_le_mul hSlog_le hB_hi (by linarith) (by norm_num)
    have h2 : (1024 / 693 : ℝ) * (∑ b ∈ BSet, h b * Real.log (b : ℝ)) ≤
        (1024 / 693 : ℝ) * (230 / 1000 : ℝ) :=
      mul_le_mul_of_nonneg_left hBlog_le (by norm_num)
    linarith
  have hc1 : (44 / 100 : ℝ) ≤ 1 - (1 / 2 : ℝ) * Real.log 3 := by
    linarith [log_3_le]
  have hTest_nn : 0 ≤ ∑ d ∈ TestSet, h d := by linarith
  have hc_term : (44 / 100 : ℝ) * ((1024 / 693 : ℝ) * (1025091875 / 1000000000 : ℝ)) ≤
      (1 - (1 / 2 : ℝ) * Real.log 3) * (∑ d ∈ TestSet, h d) :=
    mul_le_mul hc1 hTest_lo (by norm_num) (by linarith)
  have hnet_nonneg :
      0 ≤ (1 - (1 / 2 : ℝ) * Real.log 3) * (∑ d ∈ TestSet, h d) -
        (1 / 2 : ℝ) * (∑ d ∈ TestSet, h d * Real.log (d : ℝ)) := by
    linarith
  have hlogz_nn : 0 ≤ Real.log (z : ℝ) := by
    refine Real.log_nonneg ?_
    exact_mod_cast (show 1 ≤ z by omega)
  have hcoef : (10000 / 13204 : ℝ) ≤ (1 / 2 : ℝ) * ∑ d ∈ TestSet, h d := by
    linarith
  have hmul_log : (10000 / 13204 : ℝ) * Real.log (z : ℝ) ≤
      ((1 / 2 : ℝ) * ∑ d ∈ TestSet, h d) * Real.log (z : ℝ) :=
    mul_le_mul_of_nonneg_right hcoef hlogz_nn
  linarith

end SelbergTwinG1LowerAux

theorem Conjectures.Goldbach.SelbergTwinG1Lower :
    ∀ z : ℕ, 10 ^ 8 ≤ z → Real.log (z : ℝ) ≤ 13204 / 10000 * ∑ d ∈ (Finset.range z).filter (fun d => Nat.mod d 2 = 1 ∧ ∏ p ∈ d.primeFactors, p = d), (1 : ℝ) / ∏ p ∈ d.primeFactors, ((p : ℝ) - 2) :=
  SelbergTwinG1LowerAux.main_theorem
