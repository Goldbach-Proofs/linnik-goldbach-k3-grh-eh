import Conjectures.Goldbach.LinnikK3GrhModelAndPairEnergy.Ramanujan
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Nat.Dist
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open scoped BigOperators

namespace Conjectures.Goldbach.LinnikK3GrhModelAndPairEnergy

/-! ## Section 1: Diagonal lower bound `singTrunc R 0 ≥ log R` and `∑ Λ² ≤ (log N) ψ(N)` -/

private lemma totient_eq_prod_of_squarefree {q : ℕ} (hq : Squarefree q) :
    (Nat.totient q : ℝ) = Finset.prod q.primeFactors (fun p => (p : ℝ) - 1) := by
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    by_cases hq1 : q = 1
    · subst hq1; simp
    · have hqgt : 1 < q := by have := hq.ne_zero; omega
      obtain ⟨p, r, hp, hpr, hsr, hr0, hrlt, hqeq⟩ := squarefree_peel hq hqgt
      subst hqeq
      have hcop : Nat.Coprime p r := hp.coprime_iff_not_dvd.mpr hpr
      have hpf : (p * r).primeFactors = insert p r.primeFactors := by
        ext x
        simp only [Nat.mem_primeFactors, Finset.mem_insert, mul_ne_zero_iff, ne_eq]
        constructor
        · rintro ⟨hx, hxdvd, _, _⟩
          rcases hx.dvd_mul.mp hxdvd with hxp | hxr
          · left; exact (hp.eq_one_or_self_of_dvd x hxp).resolve_left hx.ne_one
          · right; exact ⟨hx, hxr, hr0⟩
        · rintro (hxp | ⟨hx, hxr, _⟩)
          · rw [hxp]; exact ⟨hp, dvd_mul_right p r, hp.ne_zero, hr0⟩
          · exact ⟨hx, dvd_mul_of_dvd_right hxr p, hp.ne_zero, hr0⟩
      have hpnot : p ∉ r.primeFactors := fun hm => hpr (Nat.mem_primeFactors.mp hm).2.1
      rw [hpf, Finset.prod_insert hpnot, Nat.totient_mul hcop, Nat.totient_prime hp,
        Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one, ih r hrlt hsr]

private lemma prod_primes_primeFactors {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    (Finset.prod s (fun p => p)).primeFactors = s := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert p s hp ih =>
    rw [Finset.prod_insert hp]
    have hprime_p : p.Prime := hs p (Finset.mem_insert_self p s)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have hprod0 : ∏ q ∈ s, q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => (hs' q hq).ne_zero
    ext x
    simp only [Nat.mem_primeFactors, Finset.mem_insert, mul_ne_zero_iff, ne_eq]
    constructor
    · rintro ⟨hx, hxdvd, _, _⟩
      rcases hx.dvd_mul.mp hxdvd with hxp | hxs
      · left; exact (hprime_p.eq_one_or_self_of_dvd x hxp).resolve_left hx.ne_one
      · right
        have hmem : x ∈ (∏ q ∈ s, q).primeFactors := Nat.mem_primeFactors.mpr ⟨hx, hxs, hprod0⟩
        rwa [ih hs'] at hmem
    · rintro (hxp | hxs)
      · rw [hxp]; exact ⟨hprime_p, dvd_mul_right p _, hprime_p.ne_zero, hprod0⟩
      · have hmem : x ∈ (∏ q ∈ s, q).primeFactors := by rwa [ih hs']
        obtain ⟨hx, hxdvd, _⟩ := Nat.mem_primeFactors.mp hmem
        exact ⟨hx, dvd_mul_of_dvd_right hxdvd p, hprime_p.ne_zero, hprod0⟩

private lemma prod_primes_squarefree {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    Squarefree (Finset.prod s (fun p => p)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert p s hp ih =>
    rw [Finset.prod_insert hp]
    have hprime_p : p.Prime := hs p (Finset.mem_insert_self p s)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have hnotdvd : ¬ p ∣ ∏ q ∈ s, q := by
      intro hdvd
      have hprod0 : ∏ q ∈ s, q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => (hs' q hq).ne_zero
      have hmem : p ∈ (∏ q ∈ s, q).primeFactors := Nat.mem_primeFactors.mpr ⟨hprime_p, hdvd, hprod0⟩
      rw [prod_primes_primeFactors hs'] at hmem
      exact hp hmem
    exact (Nat.squarefree_mul (hprime_p.coprime_iff_not_dvd.mpr hnotdvd)).mpr
      ⟨hprime_p.squarefree, ih hs'⟩

private lemma sum_biUnion_le_nonneg {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    Finset.sum (s.biUnion t) f ≤ Finset.sum s (fun a => Finset.sum (t a) f) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : ∑ b ∈ t a ∪ s.biUnion t, f b ≤
        ∑ b ∈ t a, f b + ∑ b ∈ s.biUnion t, f b := by
      have h1 := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have h2 : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg fun b _ => hf b
      linarith
    linarith

private lemma sum_smooth_inv_le (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (R : ℕ) :
    Finset.sum ((Finset.Icc 1 R).filter (fun m => m.primeFactors ⊆ S)) (fun m => (1 : ℝ) / (m : ℝ)) ≤
      Finset.prod S (fun p => (p : ℝ) / ((p : ℝ) - 1)) := by
  classical
  induction S using Finset.induction with
  | empty =>
    have hsub : (Finset.Icc 1 R).filter (fun m => m.primeFactors ⊆ ∅) ⊆ {1} := by
      intro m hm
      obtain ⟨hmicc, hmempty⟩ := Finset.mem_filter.mp hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hmicc).1
      have hpf : m.primeFactors = ∅ := Finset.subset_empty.mp hmempty
      have heq1 : m = 1 := by
        by_contra hne
        have hgt : 1 < m := by omega
        have hp : m.minFac.Prime := Nat.minFac_prime (by omega)
        have hmem : m.minFac ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd m, by omega⟩
        rw [hpf] at hmem
        exact Finset.notMem_empty _ hmem
      simp [heq1]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans (by simp)
  | @insert p S hp ih =>
    have hprime_p : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hp]
    set T_S := (Finset.Icc 1 R).filter (fun m => m.primeFactors ⊆ S)
    set T_pS := (Finset.Icc 1 R).filter (fun m => m.primeFactors ⊆ insert p S)
    have hsub_img : T_pS ⊆ (Finset.range (R + 1) ×ˢ T_S).image (fun x => p ^ x.1 * x.2) := by
      intro m hm
      obtain ⟨hmicc, hmpf⟩ := Finset.mem_filter.mp hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hmicc).1
      have hmR : m ≤ R := (Finset.mem_Icc.mp hmicc).2
      set k := m.factorization p
      set m' := m / p ^ k
      have hpk_dvd : p ^ k ∣ m := Nat.ordProj_dvd m p
      have hmeq : p ^ k * m' = m := Nat.mul_div_cancel' hpk_dvd
      have hm'1 : 1 ≤ m' := Nat.pos_of_ne_zero (by intro h0; rw [h0, mul_zero] at hmeq; omega)
      have hm'R : m' ≤ R := (Nat.le_of_dvd (by omega) ⟨p ^ k, by rw [mul_comm, hmeq]⟩).trans hmR
      have hk_le : k < R + 1 := by
        have h1 : k < 2 ^ k := Nat.lt_two_pow_self
        have h2 : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hprime_p.two_le k
        have h3 : p ^ k ≤ m := Nat.le_of_dvd (by omega) hpk_dvd
        omega
      have hnotp : ¬ p ∣ m' := by
        intro hpd
        have h1 : p ^ (k + 1) ∣ m := by
          rcases hpd with ⟨t, ht⟩
          refine ⟨t, ?_⟩
          rw [pow_succ, mul_assoc, ← ht, hmeq]
        have h2 : k + 1 ≤ m.factorization p :=
          (hprime_p.pow_dvd_iff_le_factorization (by omega)).mp h1
        omega
      have hm'pf : m'.primeFactors ⊆ S := by
        intro q hq
        have hqdvd : q ∣ m := dvd_trans (Nat.dvd_of_mem_primeFactors hq) ⟨p ^ k, by rw [mul_comm, hmeq]⟩
        have hqmem := hmpf (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq, hqdvd, by omega⟩)
        rcases Finset.mem_insert.mp hqmem with rfl | hqS
        · exact (hnotp (Nat.dvd_of_mem_primeFactors hq)).elim
        · exact hqS
      exact Finset.mem_image.mpr ⟨(k, m'), Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr hk_le, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm'1, hm'R⟩, hm'pf⟩⟩, hmeq⟩
    have hgeom : ∑ k ∈ Finset.range (R + 1), (1 : ℝ) / ((p ^ k : ℕ) : ℝ) ≤ (p : ℝ) / ((p : ℝ) - 1) := by
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hprime_p.pos
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hprime_p.two_le
      have hgeom_eq : ∑ k ∈ Finset.range (R + 1), (1 : ℝ) / ((p ^ k : ℕ) : ℝ) =
          ∑ k ∈ Finset.range (R + 1), ((1 : ℝ) / (p : ℝ)) ^ k := by
        refine Finset.sum_congr rfl fun k _ => by rw [Nat.cast_pow, one_div_pow]
      rw [hgeom_eq, geom_sum_eq (by
        have : (1 : ℝ) / (p : ℝ) < 1 := (div_lt_one hp_pos).mpr (by linarith)
        exact this.ne)]
      have hpos_den : (0 : ℝ) < 1 - (1 : ℝ) / (p : ℝ) := by
        have : (1 : ℝ) / (p : ℝ) < 1 := (div_lt_one hp_pos).mpr (by linarith)
        linarith
      have hflip : (((1 : ℝ) / (p : ℝ)) ^ (R + 1) - 1) / ((1 : ℝ) / (p : ℝ) - 1) =
          (1 - ((1 : ℝ) / (p : ℝ)) ^ (R + 1)) / (1 - (1 : ℝ) / (p : ℝ)) := by
        have h1 : (1 : ℝ) / (p : ℝ) - 1 = -(1 - (1 : ℝ) / (p : ℝ)) := by ring
        have h2 : ((1 : ℝ) / (p : ℝ)) ^ (R + 1) - 1 = -(1 - ((1 : ℝ) / (p : ℝ)) ^ (R + 1)) := by ring
        rw [h1, h2, neg_div_neg_eq]
      rw [hflip]
      have hnum_le : 1 - ((1 : ℝ) / (p : ℝ)) ^ (R + 1) ≤ 1 := by
        have : (0 : ℝ) ≤ ((1 : ℝ) / (p : ℝ)) ^ (R + 1) := by positivity
        linarith
      have h1 : (1 - ((1 : ℝ) / (p : ℝ)) ^ (R + 1)) / (1 - (1 : ℝ) / (p : ℝ)) ≤
          1 / (1 - (1 : ℝ) / (p : ℝ)) :=
        div_le_div_of_nonneg_right hnum_le hpos_den.le
      have h2 : 1 / (1 - (1 : ℝ) / (p : ℝ)) = (p : ℝ) / ((p : ℝ) - 1) := by
        have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith
        field_simp [hp_pos.ne', hpm1, hpos_den.ne']
      linarith
    have himg_le :
        ∑ m ∈ (Finset.range (R + 1) ×ˢ T_S).image (fun x : ℕ × ℕ => p ^ x.1 * x.2), (1 : ℝ) / (m : ℝ) ≤
        ∑ x ∈ Finset.range (R + 1) ×ˢ T_S, (1 : ℝ) / ((p ^ x.1 * x.2 : ℕ) : ℝ) :=
      Finset.sum_image_le_of_nonneg (f := fun m : ℕ => (1 : ℝ) / (m : ℝ)) (fun _ _ => by positivity)
    calc
      ∑ m ∈ T_pS, (1 : ℝ) / (m : ℝ)
        ≤ ∑ m ∈ (Finset.range (R + 1) ×ˢ T_S).image (fun x : ℕ × ℕ => p ^ x.1 * x.2), (1 : ℝ) / (m : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_img (fun _ _ _ => by positivity)
      _ ≤ ∑ x ∈ Finset.range (R + 1) ×ˢ T_S, (1 : ℝ) / ((p ^ x.1 * x.2 : ℕ) : ℝ) := himg_le
      _ = (∑ k ∈ Finset.range (R + 1), (1 : ℝ) / ((p ^ k : ℕ) : ℝ)) *
          (∑ m ∈ T_S, (1 : ℝ) / (m : ℝ)) := by
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => by push_cast; ring
      _ ≤ ((p : ℝ) / ((p : ℝ) - 1)) * ∏ q ∈ S, ((q : ℝ) / ((q : ℝ) - 1)) :=
          mul_le_mul hgeom (ih hS') (Finset.sum_nonneg fun _ _ => by positivity) (by
            have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hprime_p.two_le
            have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
            positivity)

lemma log_add_one_le_harmonic_sum (R : ℕ) :
    Real.log ((R : ℝ) + 1) ≤ Finset.sum (Finset.Icc 1 R) (fun n => (1 : ℝ) / (n : ℝ)) := by
  induction R with
  | zero => simp
  | succ R ih =>
    have hsplit : Finset.Icc 1 (R + 1) = insert (R + 1) (Finset.Icc 1 R) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hRp1_pos : (0 : ℝ) < (R : ℝ) + 1 := by positivity
    have hRp2_pos : (0 : ℝ) < (R : ℝ) + 2 := by positivity
    have hexp : ((R : ℝ) + 2) / ((R : ℝ) + 1) ≤ Real.exp (1 / ((R : ℝ) + 1)) := by
      have h := Real.add_one_le_exp (1 / ((R : ℝ) + 1))
      have heq : 1 / ((R : ℝ) + 1) + 1 = ((R : ℝ) + 2) / ((R : ℝ) + 1) := by
        field_simp [hRp1_pos.ne']; ring
      linarith
    have hlog := Real.log_le_log (by positivity) hexp
    rw [Real.log_exp, Real.log_div hRp2_pos.ne' hRp1_pos.ne'] at hlog
    have hcast1 : (((R + 1 : ℕ) : ℝ) + 1) = (R : ℝ) + 2 := by push_cast; ring
    have hcast2 : ((R + 1 : ℕ) : ℝ) = (R : ℝ) + 1 := by push_cast; ring
    rw [hcast1, hcast2]
    linarith

set_option maxHeartbeats 1000000 in
lemma singTrunc_zero_ge_log (R : ℕ) (hR : 1 ≤ R) :
    Real.log (R : ℝ) ≤ singTrunc R 0 := by
  classical
  have hsing_eq : singTrunc R 0 =
      ∑ q ∈ (Finset.Icc 1 R).filter Squarefree, (1 : ℝ) / (Nat.totient q : ℝ) := by
    unfold singTrunc
    have h1 :
        ∑ q ∈ Finset.Icc 1 R,
          (((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ)) ^ 2 * (cRam q 0 : ℝ) =
        ∑ q ∈ (Finset.Icc 1 R).filter Squarefree,
          (((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ)) ^ 2 * (cRam q 0 : ℝ) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun q hq hnot => ?_
      have hnsq : ¬ Squarefree q := fun hsq => hnot (Finset.mem_filter.mpr ⟨hq, hsq⟩)
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]; simp
    rw [h1]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hsq := (Finset.mem_filter.mp hq).2
    have hc0 : (cRam q 0 : ℝ) = (Nat.totient q : ℝ) := by
      rw [cRam_eq_prod_of_squarefree hsq, totient_eq_prod_of_squarefree hsq, Int.cast_prod]
      refine Finset.prod_congr rfl fun p _ => by simp
    have hmob1 : (((ArithmeticFunction.moebius q : ℤ) : ℝ)) ^ 2 = 1 := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
      push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have htot_ne : (Nat.totient q : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hsq.ne_zero)).ne'
    rw [hc0, div_pow, hmob1]
    field_simp [htot_ne]
  rw [hsing_eq]
  have hlog_le : Real.log (R : ℝ) ≤ ∑ n ∈ Finset.Icc 1 R, (1 : ℝ) / (n : ℝ) := by
    have h1 := Real.log_le_log (by exact_mod_cast (by omega : 0 < R)) (show (R : ℝ) ≤ (R : ℝ) + 1 by linarith)
    exact h1.trans (log_add_one_le_harmonic_sum R)
  refine hlog_le.trans ?_
  have hrad_sub : Finset.Icc 1 R ⊆
      ((Finset.Icc 1 R).filter Squarefree).biUnion (fun q =>
        ((Finset.Icc 1 R).filter (fun m => m.primeFactors ⊆ q.primeFactors)).image (fun m => q * m)) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnR : n ≤ R := (Finset.mem_Icc.mp hn).2
    set q := Finset.prod n.primeFactors (fun p => p)
    have hq_sq : Squarefree q := prod_primes_squarefree (fun p hp => Nat.prime_of_mem_primeFactors hp)
    have hq_dvd : q ∣ n := Nat.prod_primeFactors_dvd n
    have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq_sq.ne_zero
    have hqR : q ≤ R := (Nat.le_of_dvd (by omega) hq_dvd).trans hnR
    set m := n / q
    have hqm : q * m = n := Nat.mul_div_cancel' hq_dvd
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (by intro h0; rw [h0, mul_zero] at hqm; omega)
    have hmR : m ≤ R := (Nat.le_of_dvd (by omega) ⟨q, by rw [mul_comm, hqm]⟩).trans hnR
    have hmpf : m.primeFactors ⊆ q.primeFactors := by
      rw [prod_primes_primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)]
      intro p hp
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
        dvd_trans (Nat.dvd_of_mem_primeFactors hp) ⟨q, by rw [mul_comm, hqm]⟩, by omega⟩
    exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq1, hqR⟩, hq_sq⟩,
      Finset.mem_image.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hmR⟩, hmpf⟩, hqm⟩⟩
  calc
    ∑ n ∈ Finset.Icc 1 R, (1 : ℝ) / (n : ℝ)
      ≤ ∑ n ∈ ((Finset.Icc 1 R).filter Squarefree).biUnion (fun q =>
          ((Finset.Icc 1 R).filter (fun m => m.primeFactors ⊆ q.primeFactors)).image (fun m => q * m)),
          (1 : ℝ) / (n : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hrad_sub (fun _ _ _ => by positivity)
    _ ≤ ∑ q ∈ (Finset.Icc 1 R).filter Squarefree,
          ∑ n ∈ ((Finset.Icc 1 R).filter (fun m => m.primeFactors ⊆ q.primeFactors)).image (fun m => q * m),
            (1 : ℝ) / (n : ℝ) :=
        sum_biUnion_le_nonneg _ _ (fun n : ℕ => (1 : ℝ) / (n : ℝ))
          (fun n : ℕ => div_nonneg zero_le_one (Nat.cast_nonneg n))
    _ ≤ ∑ q ∈ (Finset.Icc 1 R).filter Squarefree, (1 : ℝ) / (Nat.totient q : ℝ) := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hsq := (Finset.mem_filter.mp hq).2
        have hqpos : 0 < q := Nat.pos_of_ne_zero hsq.ne_zero
        have hq_r_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
        have himg_eq :
            ∑ n ∈ ((Finset.Icc 1 R).filter (fun m => m.primeFactors ⊆ q.primeFactors)).image (fun m => q * m),
              (1 : ℝ) / (n : ℝ) =
            (1 / (q : ℝ)) * ∑ m ∈ (Finset.Icc 1 R).filter (fun m => m.primeFactors ⊆ q.primeFactors),
              (1 : ℝ) / (m : ℝ) := by
          rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hqpos h), Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => by push_cast; ring
        rw [himg_eq]
        have hsmooth := sum_smooth_inv_le q.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp) R
        have hprod_eq : ∏ p ∈ q.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) = (q : ℝ) / (Nat.totient q : ℝ) := by
          rw [Finset.prod_div_distrib, ← totient_eq_prod_of_squarefree hsq]
          have hqprod : ∏ p ∈ q.primeFactors, (p : ℝ) = (q : ℝ) := by
            rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
          rw [hqprod]
        rw [hprod_eq] at hsmooth
        calc
          (1 / (q : ℝ)) * ∑ m ∈ (Finset.Icc 1 R).filter (fun m => m.primeFactors ⊆ q.primeFactors),
              (1 : ℝ) / (m : ℝ)
            ≤ (1 / (q : ℝ)) * ((q : ℝ) / (Nat.totient q : ℝ)) :=
              mul_le_mul_of_nonneg_left hsmooth (by positivity)
          _ = (1 : ℝ) / (Nat.totient q : ℝ) := by field_simp [hq_r_pos.ne']

lemma sum_vonMangoldt_sq_le (N : ℕ) :
    Finset.sum (Finset.Icc 1 N) (fun n => (ArithmeticFunction.vonMangoldt n) ^ 2) ≤
      Real.log (N : ℝ) * Finset.sum (Finset.Icc 1 N) ArithmeticFunction.vonMangoldt := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn => ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
  have hle_log : ArithmeticFunction.vonMangoldt n ≤ Real.log (N : ℝ) :=
    ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast hnN))
  rw [sq]
  exact mul_le_mul_of_nonneg_right hle_log ArithmeticFunction.vonMangoldt_nonneg

/-! ## Section 2: Parseval identity for `∫_0^1 ‖F α‖² ‖z α‖² dα` -/

private lemma integral_exp_two_pi_int (k : ℤ) :
    intervalIntegral (fun α : ℝ => Complex.exp (((2 * Real.pi * ((k : ℝ) * α) : ℝ) : ℂ) * Complex.I))
      (0 : ℝ) 1 MeasureTheory.volume = if k = 0 then (1 : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp
  · rw [if_neg hk]
    set c : ℂ := ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I
    have hc : c ≠ 0 := by
      dsimp only [c]
      have h2pi : (2 * Real.pi * (k : ℝ)) ≠ 0 := by
        have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        exact mul_ne_zero (mul_ne_zero two_ne_zero hpi) hkR
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr h2pi) Complex.I_ne_zero
    have hfun : (fun α : ℝ => Complex.exp (((2 * Real.pi * ((k : ℝ) * α) : ℝ) : ℂ) * Complex.I)) =
        (fun α : ℝ => Complex.exp (c * (α : ℂ))) := by
      funext α
      dsimp only [c]
      congr 1
      push_cast
      ring
    rw [hfun, integral_exp_mul_complex hc]
    have h1 : Complex.exp (c * (1 : ℂ)) = 1 := by
      dsimp only [c]
      have harg : ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I * 1 = (k : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [Complex.ofReal_one, Complex.ofReal_zero, h1, mul_zero, Complex.exp_zero, sub_self, zero_div]

private lemma cont_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => Finset.sum s (fun i => f i x)) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | @insert x s hx ih =>
    have hfx : Continuous (f x) := hf x (Finset.mem_insert_self x s)
    have hfs : Continuous (fun t => ∑ i ∈ s, f i t) :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have heq : (fun t => ∑ i ∈ insert x s, f i t) = (fun t => f x t + ∑ i ∈ s, f i t) := by
      funext t; exact Finset.sum_insert hx
    rw [heq]
    exact hfx.add hfs

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) (a b : ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    intervalIntegral (fun x => Finset.sum s (fun i => f i x)) a b MeasureTheory.volume =
      Finset.sum s (fun i => intervalIntegral (f i) a b MeasureTheory.volume) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    have hfx : IntervalIntegrable (f x) MeasureTheory.volume a b :=
      (hf x (Finset.mem_insert_self x s)).intervalIntegrable a b
    have hfs : IntervalIntegrable (fun t => ∑ i ∈ s, f i t) MeasureTheory.volume a b :=
      (cont_finset_sum s f fun i hi => hf i (Finset.mem_insert_of_mem hi)).intervalIntegrable a b
    simp_rw [Finset.sum_insert hx]
    rw [intervalIntegral.integral_add hfx hfs, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

lemma parseval_pair_energy (N L : ℕ) (hL : 1 ≤ L) (f : ℕ → ℝ) :
    intervalIntegral (fun α : ℝ =>
      ‖Finset.sum (Finset.Icc 1 N) (fun n => (f n : ℂ) *
        Complex.exp (((2 * Real.pi * ((n : ℝ) * α) : ℝ) : ℂ) * Complex.I))‖ ^ 2 *
      ‖((L : ℝ) : ℂ)⁻¹ * Finset.sum (Finset.Icc 1 L) (fun ν =>
        Complex.exp (((2 * Real.pi * (((2 ^ ν : ℕ) : ℝ) * α) : ℝ) : ℂ) * Complex.I))‖ ^ 2)
      (0 : ℝ) 1 MeasureTheory.volume =
    (1 / ((L : ℝ) ^ 2)) *
      Finset.sum (Finset.Icc 1 L) (fun ν₁ => Finset.sum (Finset.Icc 1 L) (fun ν₂ =>
        if ν₁ = ν₂ then Finset.sum (Finset.Icc 1 N) (fun k => (f k) ^ 2)
        else Finset.sum (Finset.Icc 1 (N - Nat.dist (2 ^ ν₁) (2 ^ ν₂)))
          (fun k => f k * f (k + Nat.dist (2 ^ ν₁) (2 ^ ν₂))))) := by
  classical
  let e : ℝ → ℂ := fun t => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
  let F : ℝ → ℂ := fun α => Finset.sum (Finset.Icc 1 N) (fun n => (f n : ℂ) * e ((n : ℝ) * α))
  let Z : ℝ → ℂ := fun α => Finset.sum (Finset.Icc 1 L) (fun ν => e (((2 ^ ν : ℕ) : ℝ) * α))
  have hconj_e : ∀ t : ℝ, starRingEnd ℂ (e t) = e (-t) := by
    intro t
    dsimp only [e]
    rw [← Complex.exp_conj]
    congr 1
    rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  have hmul_e : ∀ s t : ℝ, e s * e t = e (s + t) := by
    intro s t
    dsimp only [e]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hnorm_z : ∀ α : ℝ,
      ‖((L : ℝ) : ℂ)⁻¹ * Z α‖ ^ 2 = (1 / ((L : ℝ) ^ 2)) * ‖Z α‖ ^ 2 := by
    intro α
    rw [norm_mul, mul_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hLpos,
      inv_pow, one_div]
  have hint_expand : ∀ α : ℝ,
      ((‖F α‖ ^ 2 * ‖((L : ℝ) : ℂ)⁻¹ * Z α‖ ^ 2 : ℝ) : ℂ) =
      ((1 / ((L : ℝ) ^ 2) : ℝ) : ℂ) *
        ∑ ν₁ ∈ Finset.Icc 1 L, ∑ ν₂ ∈ Finset.Icc 1 L,
          ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
            ((f n * f m : ℝ) : ℂ) *
              e (((((n : ℤ) - (m : ℤ) + ((2 ^ ν₁ : ℕ) : ℤ) - ((2 ^ ν₂ : ℕ) : ℤ)) : ℤ) : ℝ) * α) := by
    intro α
    rw [hnorm_z α]
    have hFsq : ((‖F α‖ ^ 2 : ℝ) : ℂ) = F α * starRingEnd ℂ (F α) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hZsq : ((‖Z α‖ ^ 2 : ℝ) : ℂ) = Z α * starRingEnd ℂ (Z α) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rw [show (‖F α‖ : ℂ) ^ 2 * (1 / (L : ℂ) ^ 2 * (‖Z α‖ : ℂ) ^ 2) =
        1 / (L : ℂ) ^ 2 * (((‖F α‖ ^ 2 : ℝ) : ℂ) * ((‖Z α‖ ^ 2 : ℝ) : ℂ)) by push_cast; ring]
    rw [hFsq, hZsq]
    congr 1
    have hFexp : F α * starRingEnd ℂ (F α) =
        ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
          ((f n * f m : ℝ) : ℂ) * e ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * α) := by
      dsimp only [F]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_mul, Complex.conj_ofReal, hconj_e]
      have harg : (n : ℝ) * α + -((m : ℝ) * α) = ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * α) := by
        push_cast; ring
      calc
        (f n : ℂ) * e ((n : ℝ) * α) * ((f m : ℂ) * e (-((m : ℝ) * α)))
          = ((f n * f m : ℝ) : ℂ) * (e ((n : ℝ) * α) * e (-((m : ℝ) * α))) := by push_cast; ring
        _ = ((f n * f m : ℝ) : ℂ) * e ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * α) := by rw [hmul_e, harg]
    have hZexp : Z α * starRingEnd ℂ (Z α) =
        ∑ ν₁ ∈ Finset.Icc 1 L, ∑ ν₂ ∈ Finset.Icc 1 L,
          e (((((2 ^ ν₁ : ℕ) : ℤ) - ((2 ^ ν₂ : ℕ) : ℤ) : ℤ) : ℝ) * α) := by
      dsimp only [Z]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ν₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ν₂ _ => ?_
      rw [hconj_e, hmul_e]
      congr 1
      push_cast
      ring
    rw [hFexp, hZexp, mul_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ν₁ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ν₂ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have harg : (((((2 ^ ν₁ : ℕ) : ℤ) - ((2 ^ ν₂ : ℕ) : ℤ) : ℤ) : ℝ) * α) +
        ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * α) =
        (((((n : ℤ) - (m : ℤ) + ((2 ^ ν₁ : ℕ) : ℤ) - ((2 ^ ν₂ : ℕ) : ℤ)) : ℤ) : ℝ) * α) := by
      push_cast; ring
    calc
      e (((((2 ^ ν₁ : ℕ) : ℤ) - ((2 ^ ν₂ : ℕ) : ℤ) : ℤ) : ℝ) * α) *
          (((f n * f m : ℝ) : ℂ) * e ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * α))
        = ((f n * f m : ℝ) : ℂ) *
            (e (((((2 ^ ν₁ : ℕ) : ℤ) - ((2 ^ ν₂ : ℕ) : ℤ) : ℤ) : ℝ) * α) *
             e ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * α)) := by ring
      _ = _ := by rw [hmul_e, harg]; push_cast; rfl
  have hcont_c : ∀ k : ℤ, Continuous (fun α : ℝ => e ((k : ℝ) * α)) := by
    intro k
    dsimp only [e]
    exact Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_const.mul continuous_id))).mul continuous_const)
  have hcomplex_eq :
      ((intervalIntegral (fun α : ℝ => ‖F α‖ ^ 2 * ‖((L : ℝ) : ℂ)⁻¹ * Z α‖ ^ 2)
        (0 : ℝ) 1 MeasureTheory.volume : ℝ) : ℂ) =
      ((1 / ((L : ℝ) ^ 2) : ℝ) : ℂ) *
        ∑ ν₁ ∈ Finset.Icc 1 L, ∑ ν₂ ∈ Finset.Icc 1 L,
          ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
            ((f n * f m : ℝ) : ℂ) *
              (if ((n : ℤ) - (m : ℤ) + ((2 ^ ν₁ : ℕ) : ℤ) - ((2 ^ ν₂ : ℕ) : ℤ)) = 0 then (1 : ℂ) else 0) := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [hint_expand]
    rw [intervalIntegral.integral_const_mul]
    congr 1
    rw [intervalIntegral_finset_sum]
    · refine Finset.sum_congr rfl fun ν₁ _ => ?_
      rw [intervalIntegral_finset_sum]
      · refine Finset.sum_congr rfl fun ν₂ _ => ?_
        rw [intervalIntegral_finset_sum]
        · refine Finset.sum_congr rfl fun n _ => ?_
          rw [intervalIntegral_finset_sum]
          · refine Finset.sum_congr rfl fun m _ => ?_
            rw [intervalIntegral.integral_const_mul, integral_exp_two_pi_int]
          · intro m _; exact continuous_const.mul (hcont_c _)
        · intro n _; exact cont_finset_sum _ _ fun m _ => continuous_const.mul (hcont_c _)
      · intro ν₂ _; exact cont_finset_sum _ _ fun n _ =>
          cont_finset_sum _ _ fun m _ => continuous_const.mul (hcont_c _)
    · intro ν₁ _; exact cont_finset_sum _ _ fun ν₂ _ =>
        cont_finset_sum _ _ fun n _ =>
          cont_finset_sum _ _ fun m _ => continuous_const.mul (hcont_c _)
  have hre := congrArg Complex.re hcomplex_eq
  rw [Complex.ofReal_re] at hre
  have hrhs_re :
      (((1 / ((L : ℝ) ^ 2) : ℝ) : ℂ) *
        ∑ ν₁ ∈ Finset.Icc 1 L, ∑ ν₂ ∈ Finset.Icc 1 L,
          ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
            ((f n * f m : ℝ) : ℂ) *
              (if ((n : ℤ) - (m : ℤ) + ((2 ^ ν₁ : ℕ) : ℤ) - ((2 ^ ν₂ : ℕ) : ℤ)) = 0 then (1 : ℂ) else 0)).re =
      (1 / ((L : ℝ) ^ 2)) *
        ∑ ν₁ ∈ Finset.Icc 1 L, ∑ ν₂ ∈ Finset.Icc 1 L,
          ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
            if ((n : ℤ) - (m : ℤ) + ((2 ^ ν₁ : ℕ) : ℤ) - ((2 ^ ν₂ : ℕ) : ℤ)) = 0 then f n * f m else 0 := by
    rw [Complex.re_ofReal_mul]
    congr 1
    simp only [Complex.re_sum]
    refine Finset.sum_congr rfl fun ν₁ _ => Finset.sum_congr rfl fun ν₂ _ =>
      Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
    split_ifs <;> simp
  rw [hrhs_re] at hre
  rw [hre]
  congr 1
  refine Finset.sum_congr rfl fun ν₁ _ => Finset.sum_congr rfl fun ν₂ _ => ?_
  by_cases heq : ν₁ = ν₂
  · rw [if_pos heq]
    subst heq
    refine Finset.sum_congr rfl fun n hn => ?_
    have hinner : ∑ m ∈ Finset.Icc 1 N,
        (if ((n : ℤ) - (m : ℤ) + ((2 ^ ν₁ : ℕ) : ℤ) - ((2 ^ ν₁ : ℕ) : ℤ)) = 0 then f n * f m else 0) =
        ∑ m ∈ Finset.Icc 1 N, (if m = n then f n * f m else 0) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      have hiff : ((n : ℤ) - (m : ℤ) + ((2 ^ ν₁ : ℕ) : ℤ) - ((2 ^ ν₁ : ℕ) : ℤ)) = 0 ↔ m = n := by omega
      by_cases h : m = n
      · rw [if_pos (hiff.mpr h), if_pos h]
      · rw [if_neg (fun hc => h (hiff.mp hc)), if_neg h]
    rw [hinner, Finset.sum_ite_eq' _ _ _, if_pos hn, sq]
  · rw [if_neg heq]
    rcases lt_or_gt_of_ne heq with hlt | hgt
    · have hpow_le : 2 ^ ν₁ ≤ 2 ^ ν₂ := Nat.pow_le_pow_right (by decide) hlt.le
      have hdist : Nat.dist (2 ^ ν₁) (2 ^ ν₂) = 2 ^ ν₂ - 2 ^ ν₁ := by
        rw [Nat.dist_eq_sub_of_le hpow_le]
      rw [hdist]
      set h := 2 ^ ν₂ - 2 ^ ν₁
      rw [Finset.sum_comm]
      have hstep : ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          (if ((n : ℤ) - (m : ℤ) + ((2 ^ ν₁ : ℕ) : ℤ) - ((2 ^ ν₂ : ℕ) : ℤ)) = 0 then f n * f m else 0) =
          ∑ m ∈ Finset.Icc 1 N, if m + h ∈ Finset.Icc 1 N then f (m + h) * f m else 0 := by
        refine Finset.sum_congr rfl fun m _ => ?_
        have hinner : ∑ n ∈ Finset.Icc 1 N,
            (if ((n : ℤ) - (m : ℤ) + ((2 ^ ν₁ : ℕ) : ℤ) - ((2 ^ ν₂ : ℕ) : ℤ)) = 0 then f n * f m else 0) =
            ∑ n ∈ Finset.Icc 1 N, if n = m + h then f n * f m else 0 := by
          refine Finset.sum_congr rfl fun n _ => ?_
          have hiff : ((n : ℤ) - (m : ℤ) + ((2 ^ ν₁ : ℕ) : ℤ) - ((2 ^ ν₂ : ℕ) : ℤ)) = 0 ↔ n = m + h := by
            omega
          by_cases hc : n = m + h
          · rw [if_pos (hiff.mpr hc), if_pos hc]
          · rw [if_neg (fun hx => hc (hiff.mp hx)), if_neg hc]
        rw [hinner, Finset.sum_ite_eq']
      rw [hstep, ← Finset.sum_filter]
      have hfilt : (Finset.Icc 1 N).filter (fun m => m + h ∈ Finset.Icc 1 N) = Finset.Icc 1 (N - h) := by
        ext m; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [hfilt]
      refine Finset.sum_congr rfl fun m _ => mul_comm _ _
    · have hpow_le : 2 ^ ν₂ ≤ 2 ^ ν₁ := Nat.pow_le_pow_right (by decide) hgt.le
      have hdist : Nat.dist (2 ^ ν₁) (2 ^ ν₂) = 2 ^ ν₁ - 2 ^ ν₂ := by
        rw [Nat.dist_eq_sub_of_le_right hpow_le]
      rw [hdist]
      set h := 2 ^ ν₁ - 2 ^ ν₂
      have hstep : ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
          (if ((n : ℤ) - (m : ℤ) + ((2 ^ ν₁ : ℕ) : ℤ) - ((2 ^ ν₂ : ℕ) : ℤ)) = 0 then f n * f m else 0) =
          ∑ n ∈ Finset.Icc 1 N, if n + h ∈ Finset.Icc 1 N then f n * f (n + h) else 0 := by
        refine Finset.sum_congr rfl fun n _ => ?_
        have hinner : ∑ m ∈ Finset.Icc 1 N,
            (if ((n : ℤ) - (m : ℤ) + ((2 ^ ν₁ : ℕ) : ℤ) - ((2 ^ ν₂ : ℕ) : ℤ)) = 0 then f n * f m else 0) =
            ∑ m ∈ Finset.Icc 1 N, if m = n + h then f n * f m else 0 := by
          refine Finset.sum_congr rfl fun m _ => ?_
          have hiff : ((n : ℤ) - (m : ℤ) + ((2 ^ ν₁ : ℕ) : ℤ) - ((2 ^ ν₂ : ℕ) : ℤ)) = 0 ↔ m = n + h := by
            omega
          by_cases hc : m = n + h
          · rw [if_pos (hiff.mpr hc), if_pos hc]
          · rw [if_neg (fun hx => hc (hiff.mp hx)), if_neg hc]
        rw [hinner, Finset.sum_ite_eq']
      rw [hstep, ← Finset.sum_filter]
      have hfilt : (Finset.Icc 1 N).filter (fun n => n + h ∈ Finset.Icc 1 N) = Finset.Icc 1 (N - h) := by
        ext n; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [hfilt]

end Conjectures.Goldbach.LinnikK3GrhModelAndPairEnergy
