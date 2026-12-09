import Mathlib
import Conjectures.Goldbach.SelbergTwinG1Lower

open scoped BigOperators
open Finset Filter

namespace Conjectures.Goldbach.LinnikK3EhPairSieveAux

/-! ### Section 1: Odd squarefree numbers and Selberg multiplicative functions -/

def oddSqfree (d : ℕ) : Prop :=
  d % 2 = 1 ∧ Squarefree d

noncomputable def fSel (d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors, ((p : ℝ) - 2)

noncomputable def singFactor (h : ℕ) : ℝ :=
  ∏ p ∈ h.primeFactors.filter (fun p => 2 < p), (((p : ℝ) - 1) / ((p : ℝ) - 2))

lemma oddSqfree_ne_zero {d : ℕ} (hd : oddSqfree d) : d ≠ 0 := by
  intro h0; have := hd.1; rw [h0] at this; omega

lemma oddSqfree_pos {d : ℕ} (hd : oddSqfree d) : 1 ≤ d := by
  have := oddSqfree_ne_zero hd; omega

lemma oddSqfree_prime_ge_three {d p : ℕ} (hd : oddSqfree d) (hp : p ∈ d.primeFactors) :
    3 ≤ p := by
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hdvd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
  have h2 : p ≠ 2 := by
    intro h2; subst h2
    obtain ⟨k, hk⟩ := hdvd
    have := hd.1; omega
  have := hpr.two_le; omega

lemma oddSqfree_of_dvd {d m : ℕ} (hm : oddSqfree m) (hd : d ∣ m) : oddSqfree d := by
  refine ⟨?_, hm.2.squarefree_of_dvd hd⟩
  rcases hd with ⟨k, rfl⟩
  have h1 := hm.1
  rw [Nat.mul_mod] at h1
  rcases Nat.mod_two_eq_zero_or_one d with h0 | h1'
  · rw [h0, zero_mul, Nat.zero_mod] at h1; omega
  · exact h1'

lemma oddSqfree_one : oddSqfree 1 := ⟨by decide, squarefree_one⟩

lemma oddSqfree_mul_of_coprime {a b : ℕ} (ha : oddSqfree a) (hb : oddSqfree b)
    (hcop : Nat.Coprime a b) : oddSqfree (a * b) := by
  refine ⟨?_, ?_⟩
  · have h1 := ha.1; have h2 := hb.1
    rw [Nat.mul_mod, h1, h2]
  · exact (Nat.squarefree_mul hcop).mpr ⟨ha.2, hb.2⟩

lemma oddSqfree_iff_prod_primeFactors {d : ℕ} (hodd : d % 2 = 1) :
    Squarefree d ↔ ∏ p ∈ d.primeFactors, p = d := by
  have hd0 : d ≠ 0 := by intro h; subst h; omega
  constructor
  · intro hsq
    exact Nat.prod_primeFactors_of_squarefree hsq
  · intro hprod
    rw [← hprod]
    exact Nat.squarefree_prod_primeFactors d

lemma fSel_one : fSel 1 = 1 := by
  simp [fSel]

lemma fSel_pos {d : ℕ} (hd : oddSqfree d) : 0 < fSel d := by
  dsimp [fSel]
  refine Finset.prod_pos fun p hp => ?_
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast oddSqfree_prime_ge_three hd hp
  linarith

lemma fSel_mul_of_coprime {a b : ℕ} (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hcop : Nat.Coprime a b) :
    fSel (a * b) = fSel a * fSel b := by
  dsimp [fSel]
  rw [Nat.primeFactors_mul ha0 hb0, Finset.prod_union]
  rw [Finset.disjoint_left]
  intro p hpa hpb
  have h1 : p ∣ a := Nat.dvd_of_mem_primeFactors hpa
  have h2 : p ∣ b := Nat.dvd_of_mem_primeFactors hpb
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hpa
  exact hpr.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h1 h2)

lemma singFactor_ge_one (h : ℕ) : 1 ≤ singFactor h := by
  dsimp [singFactor]
  have hstep : ∀ (s : Finset ℕ), (∀ p ∈ s, 2 < p) →
      (1 : ℝ) ≤ ∏ p ∈ s, (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert p s hp ih =>
      intro hs
      rw [Finset.prod_insert hp]
      have hp2 : 2 < p := hs p (Finset.mem_insert_self p s)
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 3 ≤ p)
      have hterm : (1 : ℝ) ≤ ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
        rw [one_le_div (by linarith)]; linarith
      exact one_le_mul_of_one_le_of_one_le hterm (ih fun q hq => hs q (Finset.mem_insert_of_mem hq))
  exact hstep _ fun p hp => (Finset.mem_filter.mp hp).2

lemma totient_prod_primes {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    (Nat.totient (∏ p ∈ s, p) : ℝ) = ∏ p ∈ s, ((p : ℝ) - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    have hpr : p.Prime := hs p (Finset.mem_insert_self p s)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hqpr : q.Prime := hs' q hq
      exact (hpr.coprime_iff_not_dvd).mpr fun hdvd =>
        hp (((Nat.prime_dvd_prime_iff_eq hpr hqpr).mp hdvd) ▸ hq)
    rw [Finset.prod_insert hp, Nat.totient_mul hcop, Nat.totient_prime hpr]
    rw [Nat.cast_mul, ih hs', Finset.prod_insert hp]
    have hp1 : 1 ≤ p := hpr.one_le
    rw [Nat.cast_sub hp1, Nat.cast_one]

lemma totient_eq_prod_sub_one {d : ℕ} (hsq : Squarefree d) :
    (Nat.totient d : ℝ) = ∏ p ∈ d.primeFactors, ((p : ℝ) - 1) := by
  have hprod : ∏ p ∈ d.primeFactors, p = d := Nat.prod_primeFactors_of_squarefree hsq
  conv_lhs => rw [← hprod]
  exact totient_prod_primes fun p hp => Nat.prime_of_mem_primeFactors hp

lemma primeFactors_prod_primes {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, p).primeFactors = s :=
  Nat.primeFactors_prod hs

lemma prod_primes_divisors_eq_powerset_image {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, p).divisors = s.powerset.image (fun t => ∏ p ∈ t, p) := by
  classical
  have hne : ∏ p ∈ s, p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hs p hp).ne_zero
  ext r
  simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_powerset]
  constructor
  · rintro ⟨hdvd, _⟩
    have hsq : Squarefree (∏ p ∈ s, p) := by
      have : (∏ p ∈ s, p).primeFactors = s := Nat.primeFactors_prod hs
      rw [← this]
      exact Nat.squarefree_prod_primeFactors _
    have hr_sq : Squarefree r := hsq.squarefree_of_dvd hdvd
    refine ⟨r.primeFactors, ?_, Nat.prod_primeFactors_of_squarefree hr_sq⟩
    intro p hp
    have hmem : p ∈ (∏ q ∈ s, q).primeFactors :=
      Nat.primeFactors_mono hdvd hne hp
    rwa [Nat.primeFactors_prod hs] at hmem
  · rintro ⟨t, hts, rfl⟩
    exact ⟨Finset.prod_dvd_prod_of_subset t s id hts, hne⟩

lemma prod_primes_injOn_powerset {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    Set.InjOn (fun t : Finset ℕ => ∏ p ∈ t, p) (s.powerset : Set (Finset ℕ)) := by
  intro t₁ ht₁ t₂ ht₂ heq
  have h1 : ∀ p ∈ t₁, p.Prime := fun p hp => hs p (Finset.mem_powerset.mp ht₁ hp)
  have h2 : ∀ p ∈ t₂, p.Prime := fun p hp => hs p (Finset.mem_powerset.mp ht₂ hp)
  have hp1 := Nat.primeFactors_prod h1
  have hp2 := Nat.primeFactors_prod h2
  dsimp only at heq
  rw [← hp1, ← hp2, heq]

lemma sum_divisors_prod_primes {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) (w : ℕ → ℝ) :
    ∑ r ∈ (∏ p ∈ s, p).divisors, (∏ p ∈ r.primeFactors, w p) =
      ∏ p ∈ s, (1 + w p) := by
  classical
  rw [prod_primes_divisors_eq_powerset_image hs, Finset.sum_image (prod_primes_injOn_powerset hs)]
  have h1 : ∑ t ∈ s.powerset, ∏ p ∈ (∏ q ∈ t, q).primeFactors, w p =
      ∑ t ∈ s.powerset, ∏ p ∈ t, w p := by
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Nat.primeFactors_prod (fun p hp => hs p (Finset.mem_powerset.mp ht hp))]
  have hadd : ∏ p ∈ s, (1 + w p) = ∏ p ∈ s, (w p + 1) :=
    Finset.prod_congr rfl fun _ _ => add_comm _ _
  rw [h1, hadd, Finset.prod_add]
  simp only [Finset.prod_const_one, mul_one]

lemma sum_divisors_fSel_eq_totient {m : ℕ} (hm : oddSqfree m) :
    ∑ r ∈ m.divisors, fSel r = (Nat.totient m : ℝ) := by
  have hprod : ∏ p ∈ m.primeFactors, p = m := Nat.prod_primeFactors_of_squarefree hm.2
  have hpr : ∀ p ∈ m.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  rw [← hprod]
  have h1 := sum_divisors_prod_primes hpr (fun p => (p : ℝ) - 2)
  dsimp [fSel]
  rw [h1, totient_prod_primes hpr]
  refine Finset.prod_congr rfl fun p _ => by ring

lemma sum_divisors_inv_fSel_eq_totient_div {d : ℕ} (hd : oddSqfree d) :
    ∑ a ∈ d.divisors, (1 : ℝ) / fSel a = (Nat.totient d : ℝ) / fSel d := by
  have hprod : ∏ p ∈ d.primeFactors, p = d := Nat.prod_primeFactors_of_squarefree hd.2
  have hpr : ∀ p ∈ d.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hsum : ∑ a ∈ d.divisors, (1 : ℝ) / fSel a =
      ∑ a ∈ (∏ p ∈ d.primeFactors, p).divisors, ∏ p ∈ a.primeFactors, (1 : ℝ) / ((p : ℝ) - 2) := by
    rw [hprod]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp [fSel]
    simp only [one_div, Finset.prod_inv_distrib]
  rw [hsum, sum_divisors_prod_primes hpr (fun p => (1 : ℝ) / ((p : ℝ) - 2)),
      totient_eq_prod_sub_one hd.2]
  dsimp [fSel]
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast oddSqfree_prime_ge_three hd hp
  have hne : (p : ℝ) - 2 ≠ 0 := by linarith
  field_simp [hne]
  ring

lemma totient_lcm_mul_gcd {d₁ d₂ : ℕ} (h1 : Squarefree d₁) (h2 : Squarefree d₂) :
    Nat.totient (Nat.lcm d₁ d₂) * Nat.totient (Nat.gcd d₁ d₂) =
      Nat.totient d₁ * Nat.totient d₂ := by
  set g := Nat.gcd d₁ d₂
  have hg1 : g ∣ d₁ := Nat.gcd_dvd_left d₁ d₂
  have hg2 : g ∣ d₂ := Nat.gcd_dvd_right d₁ d₂
  set u := d₁ / g
  set v := d₂ / g
  have hd1 : d₁ = g * u := (Nat.mul_div_cancel' hg1).symm
  have hd2 : d₂ = g * v := (Nat.mul_div_cancel' hg2).symm
  have hcop_gu : Nat.Coprime g u := by
    rw [hd1] at h1
    exact Nat.coprime_of_squarefree_mul h1
  have hcop_gv : Nat.Coprime g v := by
    rw [hd2] at h2
    exact Nat.coprime_of_squarefree_mul h2
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left d₂ (Nat.pos_of_ne_zero h1.ne_zero)
  have hcop_uv : Nat.Coprime u v := Nat.coprime_div_gcd_div_gcd hgpos
  have hlcm : Nat.lcm d₁ d₂ = g * u * v := by
    have hmul := Nat.gcd_mul_lcm d₁ d₂
    have : g * Nat.lcm d₁ d₂ = g * (g * u * v) := by
      calc g * Nat.lcm d₁ d₂ = d₁ * d₂ := hmul
        _ = (g * u) * (g * v) := by rw [← hd1, ← hd2]
        _ = g * (g * u * v) := by ring
    exact Nat.eq_of_mul_eq_mul_left hgpos this
  rw [hlcm, Nat.totient_mul (hcop_gv.mul_left hcop_uv), Nat.totient_mul hcop_gu]
  rw [hd1, hd2, Nat.totient_mul hcop_gu, Nat.totient_mul hcop_gv]
  ring

lemma inv_totient_lcm_eq_sum {d₁ d₂ : ℕ} (h1 : oddSqfree d₁) (h2 : oddSqfree d₂) :
    (1 : ℝ) / (Nat.totient (Nat.lcm d₁ d₂) : ℝ) =
      ∑ r ∈ (Nat.gcd d₁ d₂).divisors,
        fSel r / ((Nat.totient d₁ : ℝ) * (Nat.totient d₂ : ℝ)) := by
  have hg : oddSqfree (Nat.gcd d₁ d₂) := oddSqfree_of_dvd h1 (Nat.gcd_dvd_left d₁ d₂)
  rw [← Finset.sum_div, sum_divisors_fSel_eq_totient hg]
  have hmul : (Nat.totient (Nat.lcm d₁ d₂) : ℝ) * (Nat.totient (Nat.gcd d₁ d₂) : ℝ) =
      (Nat.totient d₁ : ℝ) * (Nat.totient d₂ : ℝ) := by
    exact_mod_cast totient_lcm_mul_gcd h1.2 h2.2
  have hφ1 : (0 : ℝ) < (Nat.totient d₁ : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (oddSqfree_pos h1)
  have hφ2 : (0 : ℝ) < (Nat.totient d₂ : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (oddSqfree_pos h2)
  have hφl : (0 : ℝ) < (Nat.totient (Nat.lcm d₁ d₂) : ℝ) := by
    have : 0 < Nat.lcm d₁ d₂ := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (oddSqfree_ne_zero h1) (oddSqfree_ne_zero h2))
    exact_mod_cast Nat.totient_pos.mpr this
  rw [div_eq_div_iff hφl.ne' (mul_pos hφ1 hφ2).ne']
  linarith

lemma moebius_sum_divisors_between {m r : ℕ} (hm : Squarefree m) (hr : r ∣ m) :
    ∑ d ∈ m.divisors.filter (fun d => r ∣ d), ((ArithmeticFunction.moebius d : ℤ) : ℝ) =
      if m = r then ((ArithmeticFunction.moebius r : ℤ) : ℝ) else 0 := by
  have hm0 : m ≠ 0 := hm.ne_zero
  set q := m / r
  have hmq : m = r * q := (Nat.mul_div_cancel' hr).symm
  have hcop : Nat.Coprime r q := by
    rw [hmq] at hm
    exact Nat.coprime_of_squarefree_mul hm
  have hr0 : r ≠ 0 := fun h => hm0 (by rw [hmq, h, zero_mul])
  have hq0 : q ≠ 0 := fun h => hm0 (by rw [hmq, h, mul_zero])
  have hfilt : m.divisors.filter (fun d => r ∣ d) = q.divisors.image (fun t => r * t) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image]
    constructor
    · rintro ⟨⟨hdm, _⟩, ⟨t, rfl⟩⟩
      refine ⟨t, ⟨?_, hq0⟩, rfl⟩
      rw [hmq] at hdm
      exact (Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero hr0)).mp hdm
    · rintro ⟨t, ⟨htq, _⟩, rfl⟩
      refine ⟨⟨?_, hm0⟩, dvd_mul_right r t⟩
      rw [hmq]
      exact Nat.mul_dvd_mul_left r htq
  rw [hfilt, Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hr0) h)]
  have hterm : ∑ t ∈ q.divisors, ((ArithmeticFunction.moebius (r * t) : ℤ) : ℝ) =
      ((ArithmeticFunction.moebius r : ℤ) : ℝ) *
        ∑ t ∈ q.divisors, ((ArithmeticFunction.moebius t : ℤ) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    have htq : t ∣ q := (Nat.mem_divisors.mp ht).1
    have hcop_rt : Nat.Coprime r t := hcop.coprime_dvd_right htq
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_rt]
    push_cast; rfl
  rw [hterm]
  have hsum_q : ∑ t ∈ q.divisors, ((ArithmeticFunction.moebius t : ℤ) : ℝ) =
      if q = 1 then 1 else 0 := by
    have hz : ∑ t ∈ q.divisors, ArithmeticFunction.moebius t = if q = 1 then 1 else 0 := by
      have h := ArithmeticFunction.moebius_mul_coe_zeta
      have hq := congrArg (fun f => f q) h
      simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.natCoe_apply,
        ArithmeticFunction.zeta_apply, ArithmeticFunction.one_apply,
        Nat.cast_ite, Nat.cast_zero, Nat.cast_one] at hq
      have heq : ∑ x ∈ q.divisorsAntidiagonal,
          ArithmeticFunction.moebius x.1 * (if x.2 = 0 then (0 : ℤ) else 1) =
          ∑ t ∈ q.divisors, ArithmeticFunction.moebius t := by
        rw [Nat.sum_divisorsAntidiagonal (f := fun a b => ArithmeticFunction.moebius a * (if b = 0 then (0 : ℤ) else 1))]
        refine Finset.sum_congr rfl fun t ht => ?_
        have htd : t ∣ q := (Nat.mem_divisors.mp ht).1
        have hqt0 : q / t ≠ 0 := by
          intro h0
          have := Nat.mul_div_cancel' htd
          rw [h0, mul_zero] at this
          exact hq0 this.symm
        simp [hqt0]
      rw [← heq]
      exact hq
    have hcast : ((∑ t ∈ q.divisors, ArithmeticFunction.moebius t : ℤ) : ℝ) =
        ((if q = 1 then (1 : ℤ) else 0 : ℤ) : ℝ) := congrArg (fun x : ℤ => (x : ℝ)) hz
    push_cast at hcast
    by_cases hq1 : q = 1
    · simp [hq1] at hcast ⊢
    · simp [hq1] at hcast ⊢; exact hcast
  rw [hsum_q]
  have hiff : m = r ↔ q = 1 := by
    constructor
    · intro hmr
      have : r * q = r * 1 := by rw [← hmq, hmr, mul_one]
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hr0) this
    · intro hq1; rw [hmq, hq1, mul_one]
  by_cases hmr : m = r
  · simp [hmr, hiff.mp hmr]
  · simp [hmr, mt hiff.mpr hmr]

/-! ### Section 2: Selberg Λ² weights on `D_h(z)` and their three key properties -/

def Dh (h z : ℕ) : Finset ℕ :=
  (Finset.range z).filter (fun d => d % 2 = 1 ∧ Squarefree d ∧ Nat.Coprime d h)

noncomputable def Gsel (h z : ℕ) : ℝ :=
  ∑ r ∈ Dh h z, (1 : ℝ) / fSel r

noncomputable def lamSel (h z d : ℕ) : ℝ :=
  (((ArithmeticFunction.moebius d : ℤ) : ℝ) * (Nat.totient d : ℝ) / Gsel h z) *
    ∑ r ∈ (Dh h z).filter (fun r => d ∣ r), (1 : ℝ) / fSel r

lemma mem_Dh_iff {h z d : ℕ} :
    d ∈ Dh h z ↔ d < z ∧ oddSqfree d ∧ Nat.Coprime d h := by
  simp only [Dh, Finset.mem_filter, Finset.mem_range, oddSqfree, and_assoc]

lemma one_mem_Dh {h z : ℕ} (hz : 2 ≤ z) : 1 ∈ Dh h z := by
  rw [mem_Dh_iff]
  exact ⟨by omega, oddSqfree_one, Nat.coprime_one_left h⟩

lemma Gsel_ge_one {h z : ℕ} (hz : 2 ≤ z) : 1 ≤ Gsel h z := by
  dsimp [Gsel]
  have h1 : (1 : ℝ) / fSel 1 = 1 := by simp [fSel_one]
  conv_lhs => rw [← h1]
  exact Finset.single_le_sum (f := fun r => (1 : ℝ) / fSel r) (fun r hr => by
    have := fSel_pos (mem_Dh_iff.mp hr).2.1; positivity) (one_mem_Dh hz)

lemma Gsel_pos {h z : ℕ} (hz : 2 ≤ z) : 0 < Gsel h z :=
  lt_of_lt_of_le zero_lt_one (Gsel_ge_one hz)

lemma lamSel_one {h z : ℕ} (hz : 2 ≤ z) : lamSel h z 1 = 1 := by
  dsimp [lamSel]
  have hfilt : (Dh h z).filter (fun r => 1 ∣ r) = Dh h z := by
    ext r; simp
  rw [hfilt, ArithmeticFunction.moebius_apply_one]
  have hGne : Gsel h z ≠ 0 := (Gsel_pos hz).ne'
  change (((1 : ℤ) : ℝ) * ((1 : ℕ) : ℝ) / Gsel h z) * Gsel h z = 1
  push_cast
  field_simp [hGne]

lemma selberg_quad_eq_inv_G {h z : ℕ} (hz : 2 ≤ z) :
    ∑ d₁ ∈ Dh h z, ∑ d₂ ∈ Dh h z,
      lamSel h z d₁ * lamSel h z d₂ / (Nat.totient (Nat.lcm d₁ d₂) : ℝ) =
      1 / Gsel h z := by
  have hGne : Gsel h z ≠ 0 := (Gsel_pos hz).ne'
  have hstep1 :
      ∑ d₁ ∈ Dh h z, ∑ d₂ ∈ Dh h z,
        lamSel h z d₁ * lamSel h z d₂ / (Nat.totient (Nat.lcm d₁ d₂) : ℝ) =
      ∑ r ∈ Dh h z, fSel r *
        (∑ d ∈ (Dh h z).filter (fun d => r ∣ d), lamSel h z d / (Nat.totient d : ℝ)) ^ 2 := by
    have hdiag : ∀ d₁ ∈ Dh h z, ∀ d₂ ∈ Dh h z,
        lamSel h z d₁ * lamSel h z d₂ / (Nat.totient (Nat.lcm d₁ d₂) : ℝ) =
        ∑ r ∈ Dh h z,
          if r ∣ d₁ ∧ r ∣ d₂ then
            fSel r * (lamSel h z d₁ / (Nat.totient d₁ : ℝ)) * (lamSel h z d₂ / (Nat.totient d₂ : ℝ))
          else 0 := by
      intro d₁ hd₁ d₂ hd₂
      have h1 := mem_Dh_iff.mp hd₁
      have h2 := mem_Dh_iff.mp hd₂
      have hinv := inv_totient_lcm_eq_sum h1.2.1 h2.2.1
      have hlhs : lamSel h z d₁ * lamSel h z d₂ / (Nat.totient (Nat.lcm d₁ d₂) : ℝ) =
          (lamSel h z d₁ * lamSel h z d₂) * ((1 : ℝ) / (Nat.totient (Nat.lcm d₁ d₂) : ℝ)) := by ring
      rw [hlhs, hinv, Finset.mul_sum]
      have hsub : (Nat.gcd d₁ d₂).divisors ⊆ Dh h z := by
        intro r hr
        have hrd : r ∣ Nat.gcd d₁ d₂ := (Nat.mem_divisors.mp hr).1
        have hrd1 : r ∣ d₁ := dvd_trans hrd (Nat.gcd_dvd_left d₁ d₂)
        rw [mem_Dh_iff]
        refine ⟨lt_of_le_of_lt (Nat.le_of_dvd (oddSqfree_pos h1.2.1) hrd1) h1.1,
                oddSqfree_of_dvd h1.2.1 hrd1, h1.2.2.coprime_dvd_left hrd1⟩
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun r hr => ?_
        have hrd : r ∣ Nat.gcd d₁ d₂ := (Nat.mem_divisors.mp hr).1
        have hboth : r ∣ d₁ ∧ r ∣ d₂ := Nat.dvd_gcd_iff.mp hrd
        simp only [hboth, and_self, ↓reduceIte]
        ring
      · intro r _ hnot
        have hnboth : ¬ (r ∣ d₁ ∧ r ∣ d₂) := by
          intro hboth
          apply hnot
          exact Nat.mem_divisors.mpr ⟨Nat.dvd_gcd hboth.1 hboth.2,
            (Nat.gcd_pos_of_pos_left d₂ (oddSqfree_pos h1.2.1)).ne'⟩
        simp only [hnboth, ↓reduceIte]
    have hsum_eq :
        ∑ d₁ ∈ Dh h z, ∑ d₂ ∈ Dh h z,
          lamSel h z d₁ * lamSel h z d₂ / (Nat.totient (Nat.lcm d₁ d₂) : ℝ) =
        ∑ d₁ ∈ Dh h z, ∑ d₂ ∈ Dh h z, ∑ r ∈ Dh h z,
          if r ∣ d₁ ∧ r ∣ d₂ then
            fSel r * (lamSel h z d₁ / (Nat.totient d₁ : ℝ)) * (lamSel h z d₂ / (Nat.totient d₂ : ℝ))
          else 0 :=
      Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => hdiag d₁ hd₁ d₂ hd₂
    rw [hsum_eq]
    conv_lhs => arg 2; ext d₁; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    simp only [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    by_cases h1 : r ∣ d₁
    · simp only [h1, ↓reduceIte, true_and]
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d₂ _ => ?_
      by_cases h2 : r ∣ d₂ <;> simp [h2]
    · simp only [h1, ↓reduceIte, false_and, Finset.sum_const_zero]
  rw [hstep1]
  have hinner : ∀ r ∈ Dh h z,
      ∑ d ∈ (Dh h z).filter (fun d => r ∣ d), lamSel h z d / (Nat.totient d : ℝ) =
        ((ArithmeticFunction.moebius r : ℤ) : ℝ) / (Gsel h z * fSel r) := by
    intro r hr
    have hterm : ∀ d ∈ (Dh h z).filter (fun d => r ∣ d),
        lamSel h z d / (Nat.totient d : ℝ) =
          ∑ m ∈ Dh h z,
            if d ∣ m then ((ArithmeticFunction.moebius d : ℤ) : ℝ) / (Gsel h z * fSel m) else 0 := by
      intro d hd
      have hd_mem : d ∈ Dh h z := (Finset.mem_filter.mp hd).1
      have hφpos : (Nat.totient d : ℝ) ≠ 0 :=
        (Nat.cast_pos.mpr (Nat.totient_pos.mpr (oddSqfree_pos (mem_Dh_iff.mp hd_mem).2.1))).ne'
      dsimp [lamSel]
      rw [Finset.sum_filter, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hdm : d ∣ m
      · simp only [hdm, ↓reduceIte]; field_simp [hφpos, hGne]
      · simp [hdm]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    have hswap : ∀ m ∈ Dh h z,
        (∑ d ∈ (Dh h z).filter (fun d => r ∣ d),
          if d ∣ m then ((ArithmeticFunction.moebius d : ℤ) : ℝ) / (Gsel h z * fSel m) else 0) =
        if m = r then ((ArithmeticFunction.moebius r : ℤ) : ℝ) / (Gsel h z * fSel r) else 0 := by
      intro m hm
      have hm_info := mem_Dh_iff.mp hm
      by_cases hrm : r ∣ m
      · have hfilt_eq : ((Dh h z).filter (fun d => r ∣ d)).filter (fun d => d ∣ m) =
            m.divisors.filter (fun d => r ∣ d) := by
          ext d
          simp only [Finset.mem_filter, Nat.mem_divisors, mem_Dh_iff]
          constructor
          · rintro ⟨⟨_, hrd⟩, hdm⟩
            exact ⟨⟨hdm, oddSqfree_ne_zero hm_info.2.1⟩, hrd⟩
          · rintro ⟨⟨hdm, _⟩, hrd⟩
            refine ⟨⟨⟨lt_of_le_of_lt (Nat.le_of_dvd (oddSqfree_pos hm_info.2.1) hdm) hm_info.1,
                      oddSqfree_of_dvd hm_info.2.1 hdm,
                      hm_info.2.2.coprime_dvd_left hdm⟩, hrd⟩, hdm⟩
        rw [← Finset.sum_filter, hfilt_eq, ← Finset.sum_div,
            moebius_sum_divisors_between hm_info.2.1.2 hrm]
        by_cases hmr : m = r
        · subst hmr; simp
        · simp [hmr]
      · have hzero : ∀ d ∈ (Dh h z).filter (fun d => r ∣ d), ¬ (d ∣ m) := by
          intro d hd hdm
          exact hrm (dvd_trans (Finset.mem_filter.mp hd).2 hdm)
        have hne : m ≠ r := fun h => hrm (h ▸ dvd_refl r)
        simp only [hne, ↓reduceIte]
        apply Finset.sum_eq_zero
        intro d hd
        simp [hzero d hd]
    rw [Finset.sum_congr rfl hswap, Finset.sum_ite_eq' (Dh h z) r]
    simp [hr]
  rw [Finset.sum_congr rfl fun r hr => by rw [hinner r hr]]
  have hsimp : ∀ r ∈ Dh h z,
      fSel r * (((ArithmeticFunction.moebius r : ℤ) : ℝ) / (Gsel h z * fSel r)) ^ 2 =
        (1 / fSel r) / Gsel h z ^ 2 := by
    intro r hr
    have hsq : Squarefree r := (mem_Dh_iff.mp hr).2.1.2
    have hmu2 : (((ArithmeticFunction.moebius r : ℤ) : ℝ)) ^ 2 = 1 := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
      push_cast
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    have hfne : fSel r ≠ 0 := (fSel_pos (mem_Dh_iff.mp hr).2.1).ne'
    field_simp [hfne, hGne]
    rw [hmu2]
  rw [Finset.sum_congr rfl hsimp, ← Finset.sum_div]
  change Gsel h z / Gsel h z ^ 2 = 1 / Gsel h z
  field_simp [hGne]

lemma abs_lamSel_le_one {h z d : ℕ} (hz : 2 ≤ z) (hd : d ∈ Dh h z) :
    |lamSel h z d| ≤ 1 := by
  have hd_info := mem_Dh_iff.mp hd
  have hGpos : 0 < Gsel h z := Gsel_pos hz
  have hφpos : (0 : ℝ) < (Nat.totient d : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (oddSqfree_pos hd_info.2.1)
  have hfpos : 0 < fSel d := fSel_pos hd_info.2.1
  have hmu_abs : |((ArithmeticFunction.moebius d : ℤ) : ℝ)| = 1 := by
    rw [ArithmeticFunction.moebius_apply_of_squarefree hd_info.2.1.2]
    push_cast; rw [abs_pow, abs_neg, abs_one, one_pow]
  have hsum_nn : 0 ≤ ∑ r ∈ (Dh h z).filter (fun r => d ∣ r), (1 : ℝ) / fSel r :=
    Finset.sum_nonneg fun r hr => by
      have := fSel_pos (mem_Dh_iff.mp (Finset.mem_filter.mp hr).1).2.1; positivity
  have habs : |lamSel h z d| =
      ((Nat.totient d : ℝ) / Gsel h z) * ∑ r ∈ (Dh h z).filter (fun r => d ∣ r), (1 : ℝ) / fSel r := by
    dsimp [lamSel]
    rw [abs_mul, abs_div, abs_mul, hmu_abs, one_mul, abs_of_pos hφpos, abs_of_pos hGpos,
        abs_of_nonneg hsum_nn]
  rw [habs]
  -- Reindex r = d * k
  set K := (Dh h z).filter (fun k => d * k < z ∧ Nat.Coprime k d)
  have hfilt_eq : (Dh h z).filter (fun r => d ∣ r) = K.image (fun k => d * k) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_image, K, mem_Dh_iff]
    constructor
    · rintro ⟨⟨hrz, hr_odd, hr_cop⟩, ⟨k, rfl⟩⟩
      have hd0 := oddSqfree_ne_zero hd_info.2.1
      have hk_odd : oddSqfree k := oddSqfree_of_dvd hr_odd (dvd_mul_left k d)
      have hk_cop_h : Nat.Coprime k h := hr_cop.coprime_dvd_left (dvd_mul_left k d)
      have hk_cop_d : Nat.Coprime k d := (Nat.coprime_of_squarefree_mul hr_odd.2).symm
      have hkz : k < z := lt_of_le_of_lt (Nat.le_mul_of_pos_left k (oddSqfree_pos hd_info.2.1)) hrz
      exact ⟨k, ⟨⟨hkz, hk_odd, hk_cop_h⟩, hrz, hk_cop_d⟩, rfl⟩
    · rintro ⟨k, ⟨⟨_, hk_odd, hk_cop_h⟩, hdkz, hk_cop_d⟩, rfl⟩
      exact ⟨⟨hdkz, oddSqfree_mul_of_coprime hd_info.2.1 hk_odd hk_cop_d.symm,
              hd_info.2.2.mul_left hk_cop_h⟩, dvd_mul_right d k⟩
  have hsum_K : ∑ r ∈ (Dh h z).filter (fun r => d ∣ r), (1 : ℝ) / fSel r =
      (1 / fSel d) * ∑ k ∈ K, (1 : ℝ) / fSel k := by
    rw [hfilt_eq, Finset.sum_image (fun a _ b _ heq =>
      Nat.eq_of_mul_eq_mul_left (oddSqfree_pos hd_info.2.1) heq), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_info := mem_Dh_iff.mp (Finset.mem_filter.mp hk).1
    have hcop_dk : Nat.Coprime d k := (Finset.mem_filter.mp hk).2.2.symm
    rw [fSel_mul_of_coprime (oddSqfree_ne_zero hd_info.2.1) (oddSqfree_ne_zero hk_info.2.1) hcop_dk]
    ring
  rw [hsum_K]
  have hbound : ((Nat.totient d : ℝ) / fSel d) * ∑ k ∈ K, (1 : ℝ) / fSel k ≤ Gsel h z := by
    rw [← sum_divisors_inv_fSel_eq_totient_div hd_info.2.1, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) ((d.divisors ×ˢ K : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      intro p₁ hp₁ p₂ hp₂ heq
      dsimp only at heq
      have h1 := Finset.mem_product.mp hp₁
      have h2 := Finset.mem_product.mp hp₂
      have ha1 : p₁.1 ∣ d := (Nat.mem_divisors.mp h1.1).1
      have ha2 : p₂.1 ∣ d := (Nat.mem_divisors.mp h2.1).1
      have hcop1 : Nat.Coprime p₁.2 d := (Finset.mem_filter.mp h1.2).2.2
      have hcop2 : Nat.Coprime p₂.2 d := (Finset.mem_filter.mp h2.2).2.2
      have hg1 : Nat.gcd (p₁.1 * p₁.2) d = p₁.1 := by
        rw [Nat.Coprime.gcd_mul_right_cancel p₁.1 hcop1, Nat.gcd_eq_left ha1]
      have hg2 : Nat.gcd (p₂.1 * p₂.2) d = p₂.1 := by
        rw [Nat.Coprime.gcd_mul_right_cancel p₂.1 hcop2, Nat.gcd_eq_left ha2]
      have ha_eq : p₁.1 = p₂.1 := by rw [← hg1, ← hg2, heq]
      have ha1_pos : 0 < p₁.1 := Nat.pos_of_ne_zero (fun h0 => by
        rw [h0] at ha1; exact oddSqfree_ne_zero hd_info.2.1 (zero_dvd_iff.mp ha1))
      have hb_eq : p₁.2 = p₂.2 := by
        rw [ha_eq] at heq
        exact Nat.eq_of_mul_eq_mul_left (ha_eq ▸ ha1_pos) heq
      exact Prod.ext ha_eq hb_eq
    have hsub : (d.divisors ×ˢ K).image (fun p : ℕ × ℕ => p.1 * p.2) ⊆ Dh h z := by
      intro m hm
      obtain ⟨⟨a, k⟩, hak, rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨ha, hk⟩ := Finset.mem_product.mp hak
      have had : a ∣ d := (Nat.mem_divisors.mp ha).1
      have hk_mem := Finset.mem_filter.mp hk
      have hk_info := mem_Dh_iff.mp hk_mem.1
      have ha_odd : oddSqfree a := oddSqfree_of_dvd hd_info.2.1 had
      have hcop_ak : Nat.Coprime a k := hk_mem.2.2.symm.coprime_dvd_left had
      have ha_le_d : a ≤ d := Nat.le_of_dvd (oddSqfree_pos hd_info.2.1) had
      have hak_lt : a * k < z := lt_of_le_of_lt (Nat.mul_le_mul_right k ha_le_d) hk_mem.2.1
      rw [mem_Dh_iff]
      exact ⟨hak_lt, oddSqfree_mul_of_coprime ha_odd hk_info.2.1 hcop_ak,
             (hd_info.2.2.coprime_dvd_left had).mul_left hk_info.2.2⟩
    have hterm_eq : ∑ p ∈ d.divisors ×ˢ K, (1 : ℝ) / fSel p.1 * ((1 : ℝ) / fSel p.2) =
        ∑ p ∈ d.divisors ×ˢ K, (1 : ℝ) / fSel (p.1 * p.2) := by
      refine Finset.sum_congr rfl fun ⟨a, k⟩ hak => ?_
      obtain ⟨ha, hk⟩ := Finset.mem_product.mp hak
      have had : a ∣ d := (Nat.mem_divisors.mp ha).1
      have ha_odd : oddSqfree a := oddSqfree_of_dvd hd_info.2.1 had
      have hk_mem := Finset.mem_filter.mp hk
      have hk_info := mem_Dh_iff.mp hk_mem.1
      have hcop_ak : Nat.Coprime a k := hk_mem.2.2.symm.coprime_dvd_left had
      rw [fSel_mul_of_coprime (oddSqfree_ne_zero ha_odd) (oddSqfree_ne_zero hk_info.2.1) hcop_ak]
      ring
    rw [hterm_eq, ← Finset.sum_image (f := fun m => (1 : ℝ) / fSel m) hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun r hr _ => by
      have := fSel_pos (mem_Dh_iff.mp hr).2.1; positivity
  have hrew : ((Nat.totient d : ℝ) / Gsel h z) * ((1 / fSel d) * ∑ k ∈ K, (1 : ℝ) / fSel k) =
      (((Nat.totient d : ℝ) / fSel d) * ∑ k ∈ K, (1 : ℝ) / fSel k) / Gsel h z := by ring
  rw [hrew, div_le_one hGpos]
  exact hbound

lemma singFactor_mul_Gsel_ge_G1 {h z : ℕ} (hh : 1 ≤ h) :
    ∑ n ∈ (Finset.range z).filter (fun d => d % 2 = 1 ∧ ∏ p ∈ d.primeFactors, p = d),
      (1 : ℝ) / fSel n ≤ singFactor h * Gsel h z := by
  set S_h := h.primeFactors.filter (fun p => 2 < p)
  have hSh_pr : ∀ p ∈ S_h, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  set Hodd := ∏ p ∈ S_h, p
  have hHodd_ne0 : Hodd ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hSh_pr p hp).ne_zero
  have hHodd_odd : oddSqfree Hodd := by
    refine ⟨?_, ?_⟩
    · have h2ndvd : ¬ (2 ∣ Hodd) := by
        dsimp [Hodd]
        have hstep : ∀ (s : Finset ℕ), (∀ p ∈ s, p.Prime ∧ 2 < p) → ¬ (2 ∣ ∏ p ∈ s, p) := by
          intro s
          induction s using Finset.induction_on with
          | empty => intro _; simp
          | insert p s hp ih =>
            intro hs hdvd
            rw [Finset.prod_insert hp] at hdvd
            rcases Nat.prime_two.dvd_mul.mp hdvd with h2p | h2s
            · have hp_info := hs p (Finset.mem_insert_self p s)
              have hpeq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp_info.1).mp h2p
              omega
            · exact ih (fun q hq => hs q (Finset.mem_insert_of_mem hq)) h2s
        exact hstep S_h fun p hp => ⟨hSh_pr p hp, (Finset.mem_filter.mp hp).2⟩
      omega
    · dsimp [Hodd]
      rw [← Nat.primeFactors_prod hSh_pr]
      exact Nat.squarefree_prod_primeFactors _
  have hsing_eq : singFactor h = ∑ a ∈ Hodd.divisors, (1 : ℝ) / fSel a := by
    dsimp [singFactor]
    have h1 : ∏ p ∈ S_h, (((p : ℝ) - 1) / ((p : ℝ) - 2)) =
        ∏ p ∈ S_h, (1 + (1 : ℝ) / ((p : ℝ) - 2)) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by have := (Finset.mem_filter.mp hp).2; omega : 3 ≤ p)
      have hne : (p : ℝ) - 2 ≠ 0 := by linarith
      field_simp [hne]; ring
    rw [h1, ← sum_divisors_prod_primes hSh_pr (fun p => (1 : ℝ) / ((p : ℝ) - 2))]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp [fSel]
    simp only [one_div, Finset.prod_inv_distrib]
  rw [hsing_eq, Gsel, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  have hterm : ∀ p ∈ Hodd.divisors ×ˢ Dh h z,
      (1 : ℝ) / fSel p.1 * ((1 : ℝ) / fSel p.2) = (1 : ℝ) / fSel (p.1 * p.2) := by
    intro ⟨a, d⟩ hp
    obtain ⟨ha, hd⟩ := Finset.mem_product.mp hp
    have ha_dvd : a ∣ Hodd := (Nat.mem_divisors.mp ha).1
    have ha_odd : oddSqfree a := oddSqfree_of_dvd hHodd_odd ha_dvd
    have hd_info := mem_Dh_iff.mp hd
    have hcop_ad : Nat.Coprime a d := by
      have hHodd_dvd_h : Hodd ∣ h := by
        have hsub : S_h ⊆ h.primeFactors := Finset.filter_subset _ _
        have h1 : Hodd ∣ ∏ p ∈ h.primeFactors, p := Finset.prod_dvd_prod_of_subset _ _ id hsub
        exact dvd_trans h1 (Nat.prod_primeFactors_dvd h)
      exact hd_info.2.2.symm.coprime_dvd_left (dvd_trans ha_dvd hHodd_dvd_h)
    rw [fSel_mul_of_coprime (oddSqfree_ne_zero ha_odd) (oddSqfree_ne_zero hd_info.2.1) hcop_ad]
    ring
  rw [Finset.sum_congr rfl hterm]
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2)
      ((Hodd.divisors ×ˢ Dh h z : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    dsimp only at heq
    obtain ⟨ha1, hd1⟩ := Finset.mem_product.mp hp₁
    obtain ⟨ha2, hd2⟩ := Finset.mem_product.mp hp₂
    have ha1_dvd : p₁.1 ∣ Hodd := (Nat.mem_divisors.mp ha1).1
    have ha2_dvd : p₂.1 ∣ Hodd := (Nat.mem_divisors.mp ha2).1
    have hHodd_dvd_h : Hodd ∣ h :=
      dvd_trans (Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)) (Nat.prod_primeFactors_dvd h)
    have hcop1 : Nat.Coprime p₁.2 Hodd := (mem_Dh_iff.mp hd1).2.2.coprime_dvd_right hHodd_dvd_h
    have hcop2 : Nat.Coprime p₂.2 Hodd := (mem_Dh_iff.mp hd2).2.2.coprime_dvd_right hHodd_dvd_h
    have hg1 : Nat.gcd (p₁.1 * p₁.2) Hodd = p₁.1 := by
      rw [Nat.Coprime.gcd_mul_right_cancel p₁.1 hcop1, Nat.gcd_eq_left ha1_dvd]
    have hg2 : Nat.gcd (p₂.1 * p₂.2) Hodd = p₂.1 := by
      rw [Nat.Coprime.gcd_mul_right_cancel p₂.1 hcop2, Nat.gcd_eq_left ha2_dvd]
    have ha_eq : p₁.1 = p₂.1 := by rw [← hg1, ← hg2, heq]
    have ha1_pos : 0 < p₁.1 := oddSqfree_pos (oddSqfree_of_dvd hHodd_odd ha1_dvd)
    have hd_eq : p₁.2 = p₂.2 := by
      rw [ha_eq] at heq
      exact Nat.eq_of_mul_eq_mul_left (ha_eq ▸ ha1_pos) heq
    exact Prod.ext ha_eq hd_eq
  rw [← Finset.sum_image (f := fun m => (1 : ℝ) / fSel m) hinj]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun m hm _ => ?_
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn
    obtain ⟨hnz, hodd, hprod⟩ := hn
    have hsq : Squarefree n := (oddSqfree_iff_prod_primeFactors hodd).mpr hprod
    have hn_odd : oddSqfree n := ⟨hodd, hsq⟩
    set a := Nat.gcd n Hodd
    set d := n / a
    have had : a ∣ n := Nat.gcd_dvd_left n Hodd
    have haH : a ∣ Hodd := Nat.gcd_dvd_right n Hodd
    have hmul : a * d = n := Nat.mul_div_cancel' had
    have hd_odd : oddSqfree d := oddSqfree_of_dvd hn_odd ⟨a, by rw [mul_comm, hmul]⟩
    have hd_lt : d < z := lt_of_le_of_lt (Nat.div_le_self n a) hnz
    have hd_cop_h : Nat.Coprime d h := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne1
      set p := (Nat.gcd d h).minFac
      have hpr : p.Prime := Nat.minFac_prime hne1
      have hp_dvd_g : p ∣ Nat.gcd d h := Nat.minFac_dvd _
      have hp_dvd_d : p ∣ d := dvd_trans hp_dvd_g (Nat.gcd_dvd_left d h)
      have hp_dvd_h : p ∣ h := dvd_trans hp_dvd_g (Nat.gcd_dvd_right d h)
      have hp3 : 2 < p := by
        have hmem : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hpr, hp_dvd_d, oddSqfree_ne_zero hd_odd⟩
        have := oddSqfree_prime_ge_three hd_odd hmem; omega
      have hp_mem_Sh : p ∈ S_h := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr, hp_dvd_h, by omega⟩, hp3⟩
      have hp_dvd_Hodd : p ∣ Hodd := Finset.dvd_prod_of_mem id hp_mem_Sh
      have hp_dvd_n : p ∣ n := dvd_trans hp_dvd_d ⟨a, by rw [mul_comm, hmul]⟩
      have hp_dvd_a : p ∣ a := Nat.dvd_gcd hp_dvd_n hp_dvd_Hodd
      have hcop_ad : Nat.Coprime a d := by
        rw [← hmul] at hsq
        exact Nat.coprime_of_squarefree_mul hsq
      exact hpr.not_dvd_one (hcop_ad.gcd_eq_one ▸ Nat.dvd_gcd hp_dvd_a hp_dvd_d)
    exact Finset.mem_image.mpr ⟨(a, d),
      Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨haH, hHodd_ne0⟩,
        mem_Dh_iff.mpr ⟨hd_lt, hd_odd, hd_cop_h⟩⟩, hmul⟩
  · obtain ⟨⟨a, d⟩, hp, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨ha, hd⟩ := Finset.mem_product.mp hp
    have ha_odd := oddSqfree_of_dvd hHodd_odd (Nat.mem_divisors.mp ha).1
    have hd_info := mem_Dh_iff.mp hd
    have hHodd_dvd_h : Hodd ∣ h :=
      dvd_trans (Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)) (Nat.prod_primeFactors_dvd h)
    have hcop_ad : Nat.Coprime a d :=
      hd_info.2.2.symm.coprime_dvd_left (dvd_trans (Nat.mem_divisors.mp ha).1 hHodd_dvd_h)
    have := fSel_pos (oddSqfree_mul_of_coprime ha_odd hd_info.2.1 hcop_ad)
    positivity

lemma inv_Gsel_le {h z : ℕ} (hh : 1 ≤ h) (hz : 10 ^ 8 ≤ z) :
    1 / Gsel h z ≤ (13204 / 10000 : ℝ) * singFactor h / Real.log (z : ℝ) := by
  have hz2 : 2 ≤ z := by omega
  have hGpos : 0 < Gsel h z := Gsel_pos hz2
  have hlogz : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have hG1 := Conjectures.Goldbach.SelbergTwinG1Lower z hz
  have hSG := singFactor_mul_Gsel_ge_G1 (h := h) (z := z) hh
  have h1 : Real.log (z : ℝ) ≤ (13204 / 10000 : ℝ) * (singFactor h * Gsel h z) := by
    have hG1' : Real.log (z : ℝ) ≤ (13204 / 10000 : ℝ) *
        ∑ n ∈ (Finset.range z).filter (fun d => d % 2 = 1 ∧ ∏ p ∈ d.primeFactors, p = d),
          (1 : ℝ) / fSel n := by
      dsimp only [fSel]
      exact hG1
    calc Real.log (z : ℝ)
        ≤ (13204 / 10000 : ℝ) *
            ∑ n ∈ (Finset.range z).filter (fun d => d % 2 = 1 ∧ ∏ p ∈ d.primeFactors, p = d),
              (1 : ℝ) / fSel n := hG1'
      _ ≤ (13204 / 10000 : ℝ) * (singFactor h * Gsel h z) :=
            mul_le_mul_of_nonneg_left hSG (by norm_num)
  rw [div_le_div_iff₀ hGpos hlogz]
  linarith

/-! ### Section 3: Elementary divisor-moment & residue-class helpers -/

lemma nat_le_totient_mul_divisors_card : ∀ M : ℕ, 1 ≤ M → M ≤ Nat.totient M * M.divisors.card := by
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro hM
    by_cases hM1 : M = 1
    · subst hM1; norm_num
    · set p := M.minFac
      have hp : p.Prime := Nat.minFac_prime hM1
      set k := M.factorization p
      have hk : 1 ≤ k := by
        have hdvd : p ∣ M := Nat.minFac_dvd M
        have hmem : p ∈ M.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩
        have hne : M.factorization p ≠ 0 := (Finsupp.mem_support_iff.mp (Nat.support_factorization M ▸ hmem))
        omega
      have hpk_dvd : p ^ k ∣ M := Nat.ordProj_dvd M p
      set m := M / p ^ k
      have hM_eq : M = p ^ k * m := (Nat.mul_div_cancel' hpk_dvd).symm
      have hm_pos : 1 ≤ m := by
        by_contra h0
        have : m = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp h0)
        rw [this, mul_zero] at hM_eq; omega
      have hpk_ge2 : 2 ≤ p ^ k := by
        have h1 : 2 ≤ p := hp.two_le
        have h2 : p ≤ p ^ k := le_self_pow₀ (by omega : 1 ≤ p) (by omega)
        omega
      have hm_lt : m < M := by
        calc m = 1 * m := (one_mul m).symm
          _ < p ^ k * m := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
          _ = M := hM_eq.symm
      have hcop : Nat.Coprime (p ^ k) m := by
        apply Nat.Coprime.pow_left
        rw [hp.coprime_iff_not_dvd]
        intro hpm
        have hpk1 : p ^ (k + 1) ∣ M := by
          rw [hM_eq, pow_succ]
          exact Nat.mul_dvd_mul_left (p ^ k) hpm
        have hle : k + 1 ≤ k := (hp.pow_dvd_iff_le_factorization (by omega)).mp hpk1
        omega
      have hpk_bound : p ^ k ≤ Nat.totient (p ^ k) * (p ^ k).divisors.card := by
        rw [Nat.totient_prime_pow hp (by omega), Nat.divisors_prime_pow hp,
            Finset.card_map, Finset.card_range]
        have hp_le : p ≤ 2 * (p - 1) := by have := hp.two_le; omega
        calc p ^ k = p ^ (k - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hk]
          _ ≤ p ^ (k - 1) * (2 * (p - 1)) := Nat.mul_le_mul_left _ hp_le
          _ = p ^ (k - 1) * (p - 1) * 2 := by ring
          _ ≤ p ^ (k - 1) * (p - 1) * (k + 1) := Nat.mul_le_mul_left _ (by omega)
      have hm_bound := ih m hm_lt hm_pos
      have hdiv_mul : (p ^ k * m).divisors.card = (p ^ k).divisors.card * m.divisors.card := by
        rw [Nat.Coprime.divisors_mul hcop, Finset.card_map, Finset.card_attach, Finset.card_product]
      rw [hM_eq, Nat.totient_mul hcop, hdiv_mul]
      calc p ^ k * m ≤ (Nat.totient (p ^ k) * (p ^ k).divisors.card) * (Nat.totient m * m.divisors.card) :=
            Nat.mul_le_mul hpk_bound hm_bound
        _ = Nat.totient (p ^ k) * Nat.totient m * ((p ^ k).divisors.card * m.divisors.card) := by ring

lemma divisors_card_mul_le (a b : ℕ) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  rw [Nat.divisors_mul]
  calc ((a.divisors ×ˢ b.divisors).image (fun p : ℕ × ℕ => p.1 * p.2)).card
      ≤ (a.divisors ×ˢ b.divisors).card := Finset.card_image_le
    _ = a.divisors.card * b.divisors.card := Finset.card_product _ _

lemma sum_divisors_pow_div_le (Q : ℕ) : ∀ k : ℕ,
    ∑ M ∈ Finset.Icc 1 Q, ((M.divisors.card : ℝ) ^ k) / (M : ℝ) ≤
      (∑ n ∈ Finset.Icc 1 Q, (1 : ℝ) / (n : ℝ)) ^ (2 ^ k) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : ∑ M ∈ Finset.Icc 1 Q, ((M.divisors.card : ℝ) ^ (k + 1)) / (M : ℝ) =
        ∑ M ∈ Finset.Icc 1 Q, ∑ a ∈ M.divisors, ((M.divisors.card : ℝ) ^ k) / (M : ℝ) := by
      refine Finset.sum_congr rfl fun M _ => ?_
      rw [Finset.sum_const, nsmul_eq_mul, pow_succ']
      ring
    rw [h1, Finset.sum_sigma']
    set S := (Finset.Icc 1 Q).sigma (fun M => M.divisors)
    set φ : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun x => (x.2, x.1 / x.2)
    have hinj : Set.InjOn φ (S : Set (Σ _ : ℕ, ℕ)) := by
      intro x hx y hy heq
      have hx' := Finset.mem_sigma.mp hx
      have hy' := Finset.mem_sigma.mp hy
      have hxa : x.2 ∣ x.1 := (Nat.mem_divisors.mp hx'.2).1
      have hya : y.2 ∣ y.1 := (Nat.mem_divisors.mp hy'.2).1
      have hfst : x.2 = y.2 := congrArg Prod.fst heq
      have hsnd : x.1 / x.2 = y.1 / y.2 := congrArg Prod.snd heq
      have hM : x.1 = y.1 := by
        rw [← Nat.mul_div_cancel' hxa, ← Nat.mul_div_cancel' hya, hsnd, hfst]
      rcases x with ⟨m1, a1⟩; rcases y with ⟨m2, a2⟩
      dsimp at hM hfst; subst hM hfst; rfl
    have hsub : S.image φ ⊆ Finset.Icc 1 Q ×ˢ Finset.Icc 1 Q := by
      intro p hp
      obtain ⟨⟨M, a⟩, hMa, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hMQ, haM⟩ := Finset.mem_sigma.mp hMa
      dsimp only at hMQ haM
      obtain ⟨hM1, hMle⟩ := Finset.mem_Icc.mp hMQ
      obtain ⟨ha_dvd, _⟩ := Nat.mem_divisors.mp haM
      have ha1 : 1 ≤ a := Nat.pos_of_ne_zero fun h0 => by rw [h0] at ha_dvd; omega
      have ha_le : a ≤ Q := le_trans (Nat.le_of_dvd (by omega) ha_dvd) hMle
      have hb_le : M / a ≤ Q := le_trans (Nat.div_le_self M a) hMle
      have hb1 : 1 ≤ M / a := by
        by_contra h0
        have hq0 : M / a = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp h0)
        have hmul := Nat.mul_div_cancel' ha_dvd
        rw [hq0, mul_zero] at hmul; omega
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, ha_le⟩, Finset.mem_Icc.mpr ⟨hb1, hb_le⟩⟩
    have hterm : ∑ x ∈ S, ((x.1.divisors.card : ℝ) ^ k) / (x.1 : ℝ) ≤
        ∑ x ∈ S, (((φ x).1.divisors.card : ℝ) ^ k / ((φ x).1 : ℝ)) *
          (((φ x).2.divisors.card : ℝ) ^ k / ((φ x).2 : ℝ)) := by
      refine Finset.sum_le_sum fun ⟨M, a⟩ hMa => ?_
      obtain ⟨hMQ, haM⟩ := Finset.mem_sigma.mp hMa
      have ha_dvd : a ∣ M := (Nat.mem_divisors.mp haM).1
      have hM_eq : a * (M / a) = M := Nat.mul_div_cancel' ha_dvd
      have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hMQ).1
      have hd_le : (M.divisors.card : ℝ) ≤ (a.divisors.card : ℝ) * ((M / a).divisors.card : ℝ) := by
        have h := divisors_card_mul_le a (M / a)
        rw [hM_eq] at h
        exact_mod_cast h
      have hpow : (M.divisors.card : ℝ) ^ k ≤
          (a.divisors.card : ℝ) ^ k * ((M / a).divisors.card : ℝ) ^ k := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) hd_le k
      dsimp [φ]
      have hM_r : (M : ℝ) = (a : ℝ) * ((M / a : ℕ) : ℝ) := by exact_mod_cast hM_eq.symm
      rw [div_mul_div_comm, ← hM_r]
      exact div_le_div_of_nonneg_right hpow hM_pos.le
    have hsum_prod :
        ∑ p ∈ Finset.Icc 1 Q ×ˢ Finset.Icc 1 Q,
          ((p.1.divisors.card : ℝ) ^ k / (p.1 : ℝ)) * ((p.2.divisors.card : ℝ) ^ k / (p.2 : ℝ)) =
        (∑ n ∈ Finset.Icc 1 Q, (n.divisors.card : ℝ) ^ k / (n : ℝ)) ^ 2 := by
      rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
    calc ∑ x ∈ S, ((x.1.divisors.card : ℝ) ^ k) / (x.1 : ℝ)
        ≤ ∑ x ∈ S, (((φ x).1.divisors.card : ℝ) ^ k / ((φ x).1 : ℝ)) *
            (((φ x).2.divisors.card : ℝ) ^ k / ((φ x).2 : ℝ)) := hterm
      _ = ∑ p ∈ S.image φ, ((p.1.divisors.card : ℝ) ^ k / (p.1 : ℝ)) *
            ((p.2.divisors.card : ℝ) ^ k / (p.2 : ℝ)) :=
          (Finset.sum_image (f := fun p : ℕ × ℕ =>
            ((p.1.divisors.card : ℝ) ^ k / (p.1 : ℝ)) * ((p.2.divisors.card : ℝ) ^ k / (p.2 : ℝ))) hinj).symm
      _ ≤ ∑ p ∈ Finset.Icc 1 Q ×ˢ Finset.Icc 1 Q,
            ((p.1.divisors.card : ℝ) ^ k / (p.1 : ℝ)) * ((p.2.divisors.card : ℝ) ^ k / (p.2 : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = (∑ n ∈ Finset.Icc 1 Q, (n.divisors.card : ℝ) ^ k / (n : ℝ)) ^ 2 := hsum_prod
      _ ≤ ((∑ n ∈ Finset.Icc 1 Q, (1 : ℝ) / (n : ℝ)) ^ (2 ^ k)) ^ 2 :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) ih 2
      _ = (∑ n ∈ Finset.Icc 1 Q, (1 : ℝ) / (n : ℝ)) ^ (2 ^ (k + 1)) := by
          rw [← pow_mul, pow_succ]

lemma harmonic_sum_le_log_add_one (Q : ℕ) (hQ : 1 ≤ Q) :
    ∑ n ∈ Finset.Icc 1 Q, (1 : ℝ) / (n : ℝ) ≤ Real.log (Q : ℝ) + 1 := by
  induction Q with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp
    · have hm1 : 1 ≤ m := by omega
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hih := ih hm1
      have hlog_step : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
        have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
        have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        rw [← Real.log_div hm1_pos.ne' hm_pos.ne']
        have h1 : (1 : ℝ) - ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) = 1 / ((m + 1 : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        have h2 := Real.one_sub_inv_le_log_of_pos (div_pos hm1_pos hm_pos)
        rw [inv_div, h1] at h2
        exact h2
      linarith

lemma card_filter_mod_le (X M r : ℕ) (_hM : 1 ≤ M) :
    (((Finset.Icc 1 X).filter (fun n => n % M = r % M)).card : ℝ) ≤ (X : ℝ) / (M : ℝ) + 1 := by
  set S := (Finset.Icc 1 X).filter (fun n => n % M = r % M)
  have hinj : Set.InjOn (fun n => n / M) (S : Set ℕ) := by
    intro a ha b hb heq
    dsimp only at heq
    have hma := (Finset.mem_filter.mp ha).2
    have hmb := (Finset.mem_filter.mp hb).2
    have ha_eq := Nat.div_add_mod a M
    have hb_eq := Nat.div_add_mod b M
    rw [heq, hma, ← hmb] at ha_eq
    omega
  have hsub : S.image (fun n => n / M) ⊆ Finset.range (X / M + 1) := by
    intro q hq
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hq
    have hnX : n ≤ X := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hnX))
  have hcard : S.card ≤ X / M + 1 := by
    calc S.card = (S.image (fun n => n / M)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (X / M + 1)).card := Finset.card_le_card hsub
      _ = X / M + 1 := Finset.card_range _
  have hdiv : ((X / M : ℕ) : ℝ) ≤ (X : ℝ) / (M : ℝ) :=
    Nat.cast_div_le
  have hcard_r : (S.card : ℝ) ≤ ((X / M : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
  linarith

lemma residue_neg_h_coprime {h M : ℕ} (hM : 1 ≤ M) (hcop : Nat.Coprime M h) :
    Nat.Coprime ((M - h % M) % M) M := by
  by_cases hM1 : M = 1
  · subst hM1; simp
  · have hmod_pos : 0 < h % M := by
      by_contra h0
      have hdvd : M ∣ h := Nat.dvd_of_mod_eq_zero (by omega)
      have := hcop.gcd_eq_one
      rw [Nat.gcd_eq_left hdvd] at this; omega
    have hmod_lt : h % M < M := Nat.mod_lt h (by omega)
    have heq : (M - h % M) % M = M - h % M := Nat.mod_eq_of_lt (by omega)
    rw [heq, Nat.coprime_iff_gcd_eq_one]
    have hadd : (M - h % M) + h % M = M := by omega
    have hgcd : Nat.gcd (M - h % M) M = Nat.gcd (h % M) M := by
      have h1 : Nat.gcd (M - h % M) ((M - h % M) + h % M) = Nat.gcd (M - h % M) (h % M) := by
        rw [add_comm]; exact Nat.gcd_add_self_right (M - h % M) (h % M)
      have h2 : Nat.gcd (h % M) ((M - h % M) + h % M) = Nat.gcd (h % M) (M - h % M) :=
        Nat.gcd_add_self_right (h % M) (M - h % M)
      rw [hadd] at h1 h2
      rw [h1, h2, Nat.gcd_comm]
    rw [hgcd, ← Nat.gcd_rec M h]
    exact hcop.gcd_eq_one

lemma dvd_add_iff_mod_eq {p h M : ℕ} (hM : 1 ≤ M) :
    M ∣ p + h ↔ p % M = ((M - h % M) % M) % M := by
  rw [Nat.mod_mod]
  by_cases hhm : h % M = 0
  · have h1 : (M - h % M) % M = 0 := by rw [hhm, Nat.sub_zero, Nat.mod_self]
    rw [h1, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hhm, add_zero, Nat.mod_mod]
  · have hmod_lt : h % M < M := Nat.mod_lt h (by omega)
    have h1 : (M - h % M) % M = M - h % M := Nat.mod_eq_of_lt (by omega)
    rw [h1, Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
    have hp_lt : p % M < M := Nat.mod_lt p (by omega)
    constructor
    · intro h0
      have hsum : p % M + h % M = M := by
        have hlt2 : p % M + h % M < 2 * M := by omega
        have hdvd : M ∣ p % M + h % M := Nat.dvd_of_mod_eq_zero h0
        obtain ⟨k, hk⟩ := hdvd
        have hhm_pos : 0 < h % M := by omega
        have hk1 : k = 1 := by
          rcases k with _ | _ | k'
          · simp at hk; omega
          · rfl
          · have : 2 * M ≤ M * (k' + 1 + 1) := by
              calc 2 * M = M * 2 := by ring
                _ ≤ M * (k' + 1 + 1) := Nat.mul_le_mul_left M (by omega)
            omega
        rw [hk1, mul_one] at hk
        exact hk
      omega
    · intro hp_eq
      rw [hp_eq]
      have : M - h % M + h % M = M := by omega
      rw [this, Nat.mod_self]

/-! ### Section 4: Asymptotic prime counting upper bound from Mathlib's PNT -/

lemma eventually_pi_le {η : ℝ} (hη : 0 < η) :
    ∀ᶠ X : ℕ in Filter.atTop,
      (((Finset.Icc 1 X).filter Nat.Prime).card : ℝ) ≤ (1 + η) * (X : ℝ) / Real.log (X : ℝ) := by
  have hθ := Chebyshev.tendsto_theta_div_atTop.comp tendsto_natCast_atTop_atTop
  have hev_θ : ∀ᶠ X : ℕ in Filter.atTop, Chebyshev.theta (X : ℝ) / (X : ℝ) ≤ 1 + η / 4 :=
    (hθ.eventually (Iio_mem_nhds (by linarith : (1 : ℝ) < 1 + η / 4))).mono fun _ h => le_of_lt h
  have hlog_inf : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog : Tendsto (fun X : ℕ => Real.log (Real.log (X : ℝ)) / Real.log (X : ℝ)) atTop (nhds 0) := by
    have h1 : Tendsto (fun t : ℝ => Real.log t / t) atTop (nhds 0) := by
      simpa [Real.rpow_one] using (isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero
    exact h1.comp hlog_inf
  have hinvlog : Tendsto (fun X : ℕ => (1 : ℝ) / Real.log (X : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hlog_inf
  have hε1 : (0 : ℝ) < min (η / 4) (η / (4 * (1 + η))) := by positivity
  filter_upwards [hev_θ,
    hloglog.eventually (gt_mem_nhds (show (0 : ℝ) < min (1 / 4) (η / (16 * (1 + η))) by positivity)),
    hinvlog.eventually (gt_mem_nhds (show (0 : ℝ) < min (1 / 4) (η / 4) by positivity)),
    Filter.eventually_ge_atTop 100] with X hθX hllX hilX hX100
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hθ_bnd : Chebyshev.theta (X : ℝ) ≤ (1 + η / 4) * (X : ℝ) := by
    exact (div_le_iff₀ hXpos).mp hθX
  set Y : ℕ := ⌊(X : ℝ) / (Real.log (X : ℝ)) ^ 2⌋₊
  have hY_le : (Y : ℝ) ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := Nat.floor_le (by positivity)
  have hP_split : ((Finset.Icc 1 X).filter Nat.Prime).card ≤
      Y + ((Finset.Icc (Y + 1) X).filter Nat.Prime).card := by
    have hsub : (Finset.Icc 1 X).filter Nat.Prime ⊆
        Finset.Icc 1 Y ∪ (Finset.Icc (Y + 1) X).filter Nat.Prime := by
      intro p hp
      obtain ⟨hpI, hpr⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, hpX⟩ := Finset.mem_Icc.mp hpI
      by_cases hpY : p ≤ Y
      · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hp1, hpY⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hpX⟩, hpr⟩)
    calc ((Finset.Icc 1 X).filter Nat.Prime).card
        ≤ (Finset.Icc 1 Y ∪ (Finset.Icc (Y + 1) X).filter Nat.Prime).card := Finset.card_le_card hsub
      _ ≤ (Finset.Icc 1 Y).card + ((Finset.Icc (Y + 1) X).filter Nat.Prime).card := Finset.card_union_le _ _
      _ = Y + ((Finset.Icc (Y + 1) X).filter Nat.Prime).card := by simp
  have hlogY_lo : Real.log (X : ℝ) - 2 * Real.log (Real.log (X : ℝ)) ≤
      Real.log ((Y + 1 : ℕ) : ℝ) := by
    have hlt : (X : ℝ) / (Real.log (X : ℝ)) ^ 2 < ((Y + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one _
    calc Real.log (X : ℝ) - 2 * Real.log (Real.log (X : ℝ))
        = Real.log ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
          rw [Real.log_div hXpos.ne' (sq_pos_of_pos hlogX_pos).ne', Real.log_pow]
          push_cast; ring
      _ ≤ Real.log ((Y + 1 : ℕ) : ℝ) := Real.log_le_log (by positivity) hlt.le
  have hll_bnd : Real.log (Real.log (X : ℝ)) ≤ min (1 / 4) (η / (16 * (1 + η))) * Real.log (X : ℝ) :=
    (div_lt_iff₀ hlogX_pos).mp hllX |>.le
  have hlogY_pos : (1 / 2 : ℝ) * Real.log (X : ℝ) ≤ Real.log ((Y + 1 : ℕ) : ℝ) := by
    have h1 : Real.log (Real.log (X : ℝ)) ≤ (1 / 4 : ℝ) * Real.log (X : ℝ) :=
      le_trans hll_bnd (mul_le_mul_of_nonneg_right (min_le_left _ _) hlogX_pos.le)
    linarith
  have htail_mul : (((Finset.Icc (Y + 1) X).filter Nat.Prime).card : ℝ) *
      (Real.log (X : ℝ) - 2 * Real.log (Real.log (X : ℝ))) ≤ Chebyshev.theta (X : ℝ) := by
    rw [Chebyshev.theta, Nat.floor_natCast]
    have hsub : (Finset.Icc (Y + 1) X).filter Nat.Prime ⊆ (Finset.Ioc 0 X).filter Nat.Prime := by
      intro p hp
      obtain ⟨hpI, hpr⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, hpX⟩ := Finset.mem_Icc.mp hpI
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hpX⟩, hpr⟩
    calc (((Finset.Icc (Y + 1) X).filter Nat.Prime).card : ℝ) *
            (Real.log (X : ℝ) - 2 * Real.log (Real.log (X : ℝ)))
        = ∑ _p ∈ (Finset.Icc (Y + 1) X).filter Nat.Prime,
            (Real.log (X : ℝ) - 2 * Real.log (Real.log (X : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ (Finset.Icc (Y + 1) X).filter Nat.Prime, Real.log (p : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp_ge : ((Y + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by
            exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
          exact le_trans hlogY_lo (Real.log_le_log (by positivity) hp_ge)
      _ ≤ ∑ p ∈ (Finset.Ioc 0 X).filter Nat.Prime, Real.log (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
            Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)
  have hden_pos : 0 < Real.log (X : ℝ) - 2 * Real.log (Real.log (X : ℝ)) := by
    have h1 : Real.log (Real.log (X : ℝ)) ≤ (1 / 4 : ℝ) * Real.log (X : ℝ) :=
      le_trans hll_bnd (mul_le_mul_of_nonneg_right (min_le_left _ _) hlogX_pos.le)
    linarith
  have htail_le : (((Finset.Icc (Y + 1) X).filter Nat.Prime).card : ℝ) ≤
      (1 + η / 4) * (X : ℝ) / (Real.log (X : ℝ) - 2 * Real.log (Real.log (X : ℝ))) := by
    rw [le_div_iff₀ hden_pos]
    exact le_trans htail_mul hθ_bnd
  have hY_term : (Y : ℝ) ≤ (η / 4) * ((X : ℝ) / Real.log (X : ℝ)) := by
    have hil : 1 / Real.log (X : ℝ) ≤ η / 4 := le_trans hilX.le (min_le_right _ _)
    calc (Y : ℝ) ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := hY_le
      _ = (1 / Real.log (X : ℝ)) * ((X : ℝ) / Real.log (X : ℝ)) := by ring
      _ ≤ (η / 4) * ((X : ℝ) / Real.log (X : ℝ)) := mul_le_mul_of_nonneg_right hil (by positivity)
  have htail_term : (1 + η / 4) * (X : ℝ) / (Real.log (X : ℝ) - 2 * Real.log (Real.log (X : ℝ))) ≤
      (1 + 3 * η / 4) * ((X : ℝ) / Real.log (X : ℝ)) := by
    rw [div_le_iff₀ hden_pos]
    have hll2 : 2 * Real.log (Real.log (X : ℝ)) ≤ (η / (8 * (1 + η))) * Real.log (X : ℝ) := by
      have h1 := le_trans hll_bnd (mul_le_mul_of_nonneg_right (min_le_right _ _) hlogX_pos.le)
      have h2 : 2 * (η / (16 * (1 + η)) * Real.log (X : ℝ)) = (η / (8 * (1 + η))) * Real.log (X : ℝ) := by
        have hne : (1 + η : ℝ) ≠ 0 := by linarith
        field_simp [hne]; ring
      linarith
    have hcoef : (1 + η / 4) ≤ (1 + 3 * η / 4) * (1 - η / (8 * (1 + η))) := by
      have hpos1 : (0 : ℝ) < 8 * (1 + η) := by positivity
      have h1 : (1 + 3 * η / 4) * (η / (8 * (1 + η))) ≤ η / 4 := by
        rw [mul_div_assoc', div_le_iff₀ hpos1]
        nlinarith
      linarith
    have hfactor : (1 - η / (8 * (1 + η))) * Real.log (X : ℝ) ≤
        Real.log (X : ℝ) - 2 * Real.log (Real.log (X : ℝ)) := by linarith
    have hXdiv_nn : 0 ≤ (X : ℝ) / Real.log (X : ℝ) := by positivity
    calc (1 + η / 4) * (X : ℝ)
        = (1 + η / 4) * ((X : ℝ) / Real.log (X : ℝ)) * Real.log (X : ℝ) := by
          field_simp [hlogX_pos.ne']
      _ ≤ (1 + 3 * η / 4) * (1 - η / (8 * (1 + η))) * ((X : ℝ) / Real.log (X : ℝ)) * Real.log (X : ℝ) := by
          have := mul_le_mul_of_nonneg_right hcoef (mul_nonneg hXdiv_nn hlogX_pos.le)
          linarith
      _ = (1 + 3 * η / 4) * ((X : ℝ) / Real.log (X : ℝ)) * ((1 - η / (8 * (1 + η))) * Real.log (X : ℝ)) := by ring
      _ ≤ (1 + 3 * η / 4) * ((X : ℝ) / Real.log (X : ℝ)) *
            (Real.log (X : ℝ) - 2 * Real.log (Real.log (X : ℝ))) :=
          mul_le_mul_of_nonneg_left hfactor (by positivity)
  have hP_r : (((Finset.Icc 1 X).filter Nat.Prime).card : ℝ) ≤
      (Y : ℝ) + (((Finset.Icc (Y + 1) X).filter Nat.Prime).card : ℝ) := by
    exact_mod_cast hP_split
  calc (((Finset.Icc 1 X).filter Nat.Prime).card : ℝ)
      ≤ (Y : ℝ) + (((Finset.Icc (Y + 1) X).filter Nat.Prime).card : ℝ) := hP_r
    _ ≤ (η / 4) * ((X : ℝ) / Real.log (X : ℝ)) +
          (1 + 3 * η / 4) * ((X : ℝ) / Real.log (X : ℝ)) := by linarith [hY_term, htail_le, htail_term]
    _ = (1 + η) * (X : ℝ) / Real.log (X : ℝ) := by ring

/-! ### Section 5: Proper prime-power removal -/

lemma card_proper_prime_powers_le (N : ℕ) (hN : 4 ≤ N) :
    (((Finset.Icc 1 N).filter (fun m => IsPrimePow m ∧ ¬ m.Prime)).card : ℝ) ≤
      Real.sqrt (N : ℝ) * (Nat.log 2 N + 1 : ℝ) := by
  set PP := (Finset.Icc 1 N).filter (fun m => IsPrimePow m ∧ ¬ m.Prime)
  set Dom := Finset.Icc 1 (Nat.sqrt N) ×ˢ Finset.Icc 2 (Nat.log 2 N + 1)
  have hsub : PP ⊆ Dom.image (fun pe : ℕ × ℕ => pe.1 ^ pe.2) := by
    intro m hm
    obtain ⟨hmI, hpp, hnp⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hmI
    rw [isPrimePow_nat_iff] at hpp
    obtain ⟨p, e, hpr, he_pos, rfl⟩ := hpp
    have he2 : 2 ≤ e := by
      by_contra hlt
      have he1 : e = 1 := by omega
      subst he1
      rw [pow_one] at hnp
      exact hnp hpr
    have hp_le : p ≤ Nat.sqrt N := by
      rw [Nat.le_sqrt]
      calc p * p = p ^ 2 := (sq p).symm
        _ ≤ p ^ e := Nat.pow_le_pow_right hpr.pos he2
        _ ≤ N := hmN
    have he_le : e ≤ Nat.log 2 N := by
      rw [Nat.le_log_iff_pow_le (by norm_num) (by omega)]
      calc 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hpr.two_le e
        _ ≤ N := hmN
    exact Finset.mem_image.mpr ⟨(p, e),
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_le, hp_le⟩,
        Finset.mem_Icc.mpr ⟨he2, by omega⟩⟩, rfl⟩
  have hcard : PP.card ≤ Nat.sqrt N * (Nat.log 2 N + 1) := by
    calc PP.card ≤ (Dom.image (fun pe : ℕ × ℕ => pe.1 ^ pe.2)).card := Finset.card_le_card hsub
      _ ≤ Dom.card := Finset.card_image_le
      _ = (Finset.Icc 1 (Nat.sqrt N)).card * (Finset.Icc 2 (Nat.log 2 N + 1)).card := Finset.card_product _ _
      _ ≤ Nat.sqrt N * (Nat.log 2 N + 1) := by
          simp only [Nat.card_Icc]
          exact Nat.mul_le_mul (by omega) (by omega)
  have hsqrt_le : (Nat.sqrt N : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← Nat.cast_pow, sq]
    exact_mod_cast Nat.sqrt_le N
  have hcard_r : (PP.card : ℝ) ≤ (Nat.sqrt N : ℝ) * (Nat.log 2 N + 1 : ℝ) := by exact_mod_cast hcard
  exact le_trans hcard_r (mul_le_mul_of_nonneg_right hsqrt_le (by positivity))

lemma vonMangoldt_pair_sum_le_prime_pairs {N h z : ℕ} (hN : 4 ≤ N) (h2h : 2 * h ≤ N) :
    ∑ k ∈ Finset.Icc 1 (N - h), ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (k + h) ≤
      (Real.log (N : ℝ)) ^ 2 *
        ((((Finset.Icc 1 (N - h)).filter (fun p => p.Prime ∧ (p + h).Prime ∧ z ≤ p + h)).card : ℝ) +
          (z : ℝ) + 2 * Real.sqrt (N : ℝ) * (Nat.log 2 N + 1 : ℝ)) := by
  set X := N - h
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hΛ_le : ∀ m : ℕ, m ≤ N → ArithmeticFunction.vonMangoldt m ≤ Real.log (N : ℝ) := by
    intro m hm
    by_cases hm0 : m = 0
    · subst hm0; simpa using hlogN_nn
    · exact le_trans ArithmeticFunction.vonMangoldt_le_log
        (Real.log_le_log (by exact_mod_cast (Nat.pos_of_ne_zero hm0)) (by exact_mod_cast hm))
  set A := (Finset.Icc 1 X).filter (fun p => p.Prime ∧ (p + h).Prime ∧ z ≤ p + h)
  set B := (Finset.Icc 1 X).filter (fun p => p.Prime ∧ (p + h).Prime ∧ p + h < z)
  set PP := (Finset.Icc 1 N).filter (fun m => IsPrimePow m ∧ ¬ m.Prime)
  set C1 := (Finset.Icc 1 X).filter (fun k => IsPrimePow k ∧ ¬ k.Prime)
  set C2 := (Finset.Icc 1 X).filter (fun k => IsPrimePow (k + h) ∧ ¬ (k + h).Prime)
  have hB_le : B.card ≤ z := by
    have hsub : B.image (fun p => p + h) ⊆ Finset.range z := by
      intro y hy
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2.2.2
    calc B.card = (B.image (fun p => p + h)).card :=
          (Finset.card_image_of_injective B (fun a b hab => by omega)).symm
      _ ≤ (Finset.range z).card := Finset.card_le_card hsub
      _ = z := Finset.card_range z
  have hC1_le : C1.card ≤ PP.card := Finset.card_le_card fun k hk => by
    obtain ⟨hkI, h1, h2⟩ := Finset.mem_filter.mp hk
    obtain ⟨hk1, hkX⟩ := Finset.mem_Icc.mp hkI
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, by omega⟩, h1, h2⟩
  have hC2_le : C2.card ≤ PP.card := by
    have hsub : C2.image (fun k => k + h) ⊆ PP := by
      intro y hy
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hkI, h1, h2⟩ := Finset.mem_filter.mp hk
      obtain ⟨hk1, hkX⟩ := Finset.mem_Icc.mp hkI
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, h1, h2⟩
    calc C2.card = (C2.image (fun k => k + h)).card :=
          (Finset.card_image_of_injective C2 (fun a b hab => by omega)).symm
      _ ≤ PP.card := Finset.card_le_card hsub
  set U := A ∪ B ∪ C1 ∪ C2
  have hU_sub : U ⊆ Finset.Icc 1 X := by
    intro k hk
    simp only [U, Finset.mem_union, A, B, C1, C2, Finset.mem_filter] at hk
    rcases hk with (((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  have hsum_eq : ∑ k ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (k + h) =
      ∑ k ∈ U, ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (k + h) := by
    symm
    apply Finset.sum_subset hU_sub
    intro k hk hnot
    by_cases hΛ1 : ArithmeticFunction.vonMangoldt k = 0
    · rw [hΛ1, zero_mul]
    · by_cases hΛ2 : ArithmeticFunction.vonMangoldt (k + h) = 0
      · rw [hΛ2, mul_zero]
      · exfalso
        have hpp1 : IsPrimePow k := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ1
        have hpp2 : IsPrimePow (k + h) := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ2
        apply hnot
        by_cases hp1 : k.Prime
        · by_cases hp2 : (k + h).Prime
          · by_cases hz' : z ≤ k + h
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_filter.mpr ⟨hk, hp1, hp2, hz'⟩)))
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨hk, hp1, hp2, by omega⟩)))
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hk, hpp2, hp2⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hk, hpp1, hp1⟩))
  rw [hsum_eq]
  have hU_card : (U.card : ℝ) ≤ (A.card : ℝ) + (z : ℝ) + 2 * Real.sqrt (N : ℝ) * (Nat.log 2 N + 1 : ℝ) := by
    have h1 : U.card ≤ A.card + B.card + C1.card + C2.card := by
      have hU1 := Finset.card_union_le (A ∪ B ∪ C1) C2
      have hU2 := Finset.card_union_le (A ∪ B) C1
      have hU3 := Finset.card_union_le A B
      dsimp only [U]
      omega
    have h2 : (U.card : ℝ) ≤ (A.card : ℝ) + (z : ℝ) + 2 * (PP.card : ℝ) := by
      have h1' : U.card ≤ A.card + z + 2 * PP.card := by omega
      exact_mod_cast h1'
    have hPP := card_proper_prime_powers_le N hN
    linarith
  calc ∑ k ∈ U, ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (k + h)
      ≤ ∑ _k ∈ U, (Real.log (N : ℝ)) ^ 2 := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hkX := (Finset.mem_Icc.mp (hU_sub hk)).2
        rw [sq]
        exact mul_le_mul (hΛ_le k (by omega)) (hΛ_le (k + h) (by omega))
          ArithmeticFunction.vonMangoldt_nonneg hlogN_nn
    _ = (U.card : ℝ) * (Real.log (N : ℝ)) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((A.card : ℝ) + (z : ℝ) + 2 * Real.sqrt (N : ℝ) * (Nat.log 2 N + 1 : ℝ)) *
          (Real.log (N : ℝ)) ^ 2 := mul_le_mul_of_nonneg_right hU_card (sq_nonneg _)
    _ = _ := by ring

/-! ### Section 6: Selberg sieve upper bound on `A` using Elliott–Halberstam -/

lemma selberg_prime_pair_upper {X h z Q : ℕ} (hX : 3 ≤ X) (hh : 1 ≤ h)
    (hz : 10 ^ 8 ≤ z) (hz2 : z ^ 2 ≤ Q) (hQX : Q ≤ X)
    {E_eh : ℝ} (_hE_nn : 0 ≤ E_eh)
    (hEH_X : ∀ a : ℕ → ℕ, (∀ d : ℕ, 1 ≤ d → Nat.Coprime (a d) d) →
      ∑ d ∈ Finset.Icc 1 Q,
        |((((Finset.Icc 1 X).filter (fun p => p.Prime ∧ p % d = a d % d)).card : ℝ) -
          (((Finset.Icc 1 X).filter Nat.Prime).card : ℝ) / (Nat.totient d : ℝ))| ≤ E_eh) :
    (((Finset.Icc 1 X).filter (fun p => p.Prime ∧ (p + h).Prime ∧ z ≤ p + h)).card : ℝ) ≤
      (((Finset.Icc 1 X).filter Nat.Prime).card : ℝ) *
        ((13204 / 10000 : ℝ) * singFactor h / Real.log (z : ℝ)) +
      Real.sqrt (3 * (X : ℝ) * (Real.log (Q : ℝ) + 1) ^ 32) * Real.sqrt E_eh := by
  have hz2' : 2 ≤ z := by omega
  have hQ1 : 1 ≤ Q := by
    have : 4 ≤ z ^ 2 := by nlinarith
    omega
  set A := (Finset.Icc 1 X).filter (fun p => p.Prime ∧ (p + h).Prime ∧ z ≤ p + h)
  set P := (Finset.Icc 1 X).filter Nat.Prime
  set D := Dh h z
  -- Step 1: Indicator bound |A| ≤ ∑_{p ∈ P} (∑_{d ∈ D, d ∣ p + h} λ(d))^2
  have hA_le_quad : (A.card : ℝ) ≤
      ∑ p ∈ P, (∑ d ∈ D.filter (fun d => d ∣ p + h), lamSel h z d) ^ 2 := by
    have hA_sub : A ⊆ P := fun p hp => by
      obtain ⟨hpI, hpr, _, _⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hpI, hpr⟩
    have hA_eq : (A.card : ℝ) = ∑ p ∈ A, (∑ d ∈ D.filter (fun d => d ∣ p + h), lamSel h z d) ^ 2 := by
      have h1 : ∀ p ∈ A, ∑ d ∈ D.filter (fun d => d ∣ p + h), lamSel h z d = 1 := by
        intro p hp
        obtain ⟨_, _, hph_pr, hph_ge⟩ := Finset.mem_filter.mp hp
        have hfilt : D.filter (fun d => d ∣ p + h) = {1} := by
          ext d
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hd, hdvd⟩
            rcases hph_pr.eq_one_or_self_of_dvd d hdvd with rfl | rfl
            · rfl
            · exfalso
              have hlt : p + h < z := (mem_Dh_iff.mp hd).1
              omega
          · rintro rfl
            exact ⟨one_mem_Dh hz2', one_dvd _⟩
        rw [hfilt, Finset.sum_singleton, lamSel_one hz2']
      calc (A.card : ℝ) = ∑ _p ∈ A, (1 : ℝ) := by simp
        _ = ∑ p ∈ A, (∑ d ∈ D.filter (fun d => d ∣ p + h), lamSel h z d) ^ 2 :=
            Finset.sum_congr rfl fun p hp => by rw [h1 p hp, one_pow]
    rw [hA_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg hA_sub fun _ _ _ => sq_nonneg _
  -- Step 2: Expand the quadratic form
  have hexpand : ∑ p ∈ P, (∑ d ∈ D.filter (fun d => d ∣ p + h), lamSel h z d) ^ 2 =
      ∑ d₁ ∈ D, ∑ d₂ ∈ D, lamSel h z d₁ * lamSel h z d₂ *
        ((P.filter (fun p => Nat.lcm d₁ d₂ ∣ p + h)).card : ℝ) := by
    have hpt : ∀ p ∈ P, (∑ d ∈ D.filter (fun d => d ∣ p + h), lamSel h z d) ^ 2 =
        ∑ d₁ ∈ D, ∑ d₂ ∈ D,
          if Nat.lcm d₁ d₂ ∣ p + h then lamSel h z d₁ * lamSel h z d₂ else 0 := by
      intro p _
      rw [sq, Finset.sum_mul]
      simp only [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      by_cases h1 : d₁ ∣ p + h
      · simp only [h1, ↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d₂ _ => ?_
        by_cases h2 : d₂ ∣ p + h <;> simp [Nat.lcm_dvd_iff, h1, h2]
      · simp only [h1, ↓reduceIte]
        symm
        apply Finset.sum_eq_zero
        intro d₂ _
        simp [Nat.lcm_dvd_iff, h1]
    rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₂ _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- Step 3: Split into Main Term and Error Term using residue class a(M)
  let aRes : ℕ → ℕ := fun M => if Nat.Coprime M h then (M - h % M) % M else 1
  have haRes_cop : ∀ M : ℕ, 1 ≤ M → Nat.Coprime (aRes M) M := by
    intro M hM
    dsimp [aRes]
    split_ifs with hcop
    · exact residue_neg_h_coprime hM hcop
    · exact Nat.coprime_one_left M
  let Err : ℕ → ℝ := fun M =>
    (((Finset.Icc 1 X).filter (fun p => p.Prime ∧ p % M = aRes M % M)).card : ℝ) -
      (P.card : ℝ) / (Nat.totient M : ℝ)
  have hcount_eq : ∀ d₁ ∈ D, ∀ d₂ ∈ D,
      ((P.filter (fun p => Nat.lcm d₁ d₂ ∣ p + h)).card : ℝ) =
        (P.card : ℝ) / (Nat.totient (Nat.lcm d₁ d₂) : ℝ) + Err (Nat.lcm d₁ d₂) := by
    intro d₁ hd₁ d₂ hd₂
    have h1 := mem_Dh_iff.mp hd₁
    have h2 := mem_Dh_iff.mp hd₂
    set M := Nat.lcm d₁ d₂
    have hM1 : 1 ≤ M := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (oddSqfree_ne_zero h1.2.1) (oddSqfree_ne_zero h2.2.1))
    have hMcop : Nat.Coprime M h := by
      have hcop_mul : Nat.Coprime (d₁ * d₂) h := h1.2.2.mul_left h2.2.2
      have hMdvd : M ∣ d₁ * d₂ := Nat.lcm_dvd (dvd_mul_right d₁ d₂) (dvd_mul_left d₂ d₁)
      exact hcop_mul.coprime_dvd_left hMdvd
    have hfilt_eq : P.filter (fun p => M ∣ p + h) =
        (Finset.Icc 1 X).filter (fun p => p.Prime ∧ p % M = aRes M % M) := by
      ext p
      simp only [P, Finset.mem_filter, and_assoc]
      refine and_congr_right fun _ => and_congr_right fun _ => ?_
      dsimp only [aRes]
      rw [ite_eq_left_iff.mpr fun hn => absurd hMcop hn]
      exact dvd_add_iff_mod_eq hM1
    dsimp [Err]
    rw [hfilt_eq]
    ring
  have hsplit : ∑ d₁ ∈ D, ∑ d₂ ∈ D, lamSel h z d₁ * lamSel h z d₂ *
        ((P.filter (fun p => Nat.lcm d₁ d₂ ∣ p + h)).card : ℝ) =
      (P.card : ℝ) * (1 / Gsel h z) +
      ∑ d₁ ∈ D, ∑ d₂ ∈ D, lamSel h z d₁ * lamSel h z d₂ * Err (Nat.lcm d₁ d₂) := by
    have h1 : ∑ d₁ ∈ D, ∑ d₂ ∈ D, lamSel h z d₁ * lamSel h z d₂ *
          ((P.filter (fun p => Nat.lcm d₁ d₂ ∣ p + h)).card : ℝ) =
        ∑ d₁ ∈ D, ∑ d₂ ∈ D,
          ((P.card : ℝ) * (lamSel h z d₁ * lamSel h z d₂ / (Nat.totient (Nat.lcm d₁ d₂) : ℝ)) +
            lamSel h z d₁ * lamSel h z d₂ * Err (Nat.lcm d₁ d₂)) := by
      refine Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => ?_
      rw [hcount_eq d₁ hd₁ d₂ hd₂]; ring
    rw [h1]
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [selberg_quad_eq_inv_G hz2']
  -- Step 4: Bound the error double sum by ∑_{M ∈ Icc 1 Q} d(M)^2 |Err M|
  have herr_double :
      |∑ d₁ ∈ D, ∑ d₂ ∈ D, lamSel h z d₁ * lamSel h z d₂ * Err (Nat.lcm d₁ d₂)| ≤
        ∑ M ∈ Finset.Icc 1 Q, ((M.divisors.card : ℝ) ^ 2) * |Err M| := by
    calc |∑ d₁ ∈ D, ∑ d₂ ∈ D, lamSel h z d₁ * lamSel h z d₂ * Err (Nat.lcm d₁ d₂)|
        ≤ ∑ d₁ ∈ D, |∑ d₂ ∈ D, lamSel h z d₁ * lamSel h z d₂ * Err (Nat.lcm d₁ d₂)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d₁ ∈ D, ∑ d₂ ∈ D, |lamSel h z d₁ * lamSel h z d₂ * Err (Nat.lcm d₁ d₂)| :=
          Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d₁ ∈ D, ∑ d₂ ∈ D, |Err (Nat.lcm d₁ d₂)| := by
          refine Finset.sum_le_sum fun d₁ hd₁ => Finset.sum_le_sum fun d₂ hd₂ => ?_
          rw [abs_mul, abs_mul]
          have h1 := abs_lamSel_le_one hz2' hd₁
          have h2 := abs_lamSel_le_one hz2' hd₂
          have hprod : |lamSel h z d₁| * |lamSel h z d₂| ≤ 1 := by
            calc |lamSel h z d₁| * |lamSel h z d₂| ≤ 1 * 1 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
              _ = 1 := one_mul 1
          calc |lamSel h z d₁| * |lamSel h z d₂| * |Err (Nat.lcm d₁ d₂)|
              ≤ 1 * |Err (Nat.lcm d₁ d₂)| := mul_le_mul_of_nonneg_right hprod (abs_nonneg _)
            _ = |Err (Nat.lcm d₁ d₂)| := one_mul _
      _ = ∑ p ∈ D ×ˢ D, |Err (Nat.lcm p.1 p.2)| := (Finset.sum_product' _ _ _).symm
      _ ≤ ∑ M ∈ Finset.Icc 1 Q, ((M.divisors.card : ℝ) ^ 2) * |Err M| := by
          have hmaps : ∀ p ∈ D ×ˢ D, Nat.lcm p.1 p.2 ∈ Finset.Icc 1 Q := by
            intro ⟨d₁, d₂⟩ hp
            obtain ⟨hd1, hd2⟩ := Finset.mem_product.mp hp
            have h1 := mem_Dh_iff.mp hd1
            have h2 := mem_Dh_iff.mp hd2
            have hpos : 1 ≤ Nat.lcm d₁ d₂ :=
              Nat.pos_of_ne_zero (Nat.lcm_ne_zero (oddSqfree_ne_zero h1.2.1) (oddSqfree_ne_zero h2.2.1))
            have hle : Nat.lcm d₁ d₂ ≤ Q := by
              have h1' : Nat.lcm d₁ d₂ ≤ d₁ * d₂ :=
                Nat.le_of_dvd (Nat.mul_pos (oddSqfree_pos h1.2.1) (oddSqfree_pos h2.2.1))
                  (Nat.lcm_dvd (dvd_mul_right d₁ d₂) (dvd_mul_left d₂ d₁))
              have h2' : d₁ * d₂ ≤ z ^ 2 := by rw [sq]; exact Nat.mul_le_mul h1.1.le h2.1.le
              omega
            exact Finset.mem_Icc.mpr ⟨hpos, hle⟩
          rw [← Finset.sum_fiberwise_of_maps_to hmaps]
          refine Finset.sum_le_sum fun M hM => ?_
          have hfib : ∑ p ∈ (D ×ˢ D).filter (fun p => Nat.lcm p.1 p.2 = M), |Err (Nat.lcm p.1 p.2)| =
              (((D ×ˢ D).filter (fun p => Nat.lcm p.1 p.2 = M)).card : ℝ) * |Err M| := by
            rw [Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2],
                Finset.sum_const, nsmul_eq_mul]
          rw [hfib]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          have hsub : (D ×ˢ D).filter (fun p => Nat.lcm p.1 p.2 = M) ⊆ M.divisors ×ˢ M.divisors := by
            intro ⟨d₁, d₂⟩ hp
            have hlcm : Nat.lcm d₁ d₂ = M := (Finset.mem_filter.mp hp).2
            have hM0 : M ≠ 0 := by have := (Finset.mem_Icc.mp hM).1; omega
            exact Finset.mem_product.mpr
              ⟨Nat.mem_divisors.mpr ⟨hlcm ▸ Nat.dvd_lcm_left d₁ d₂, hM0⟩,
               Nat.mem_divisors.mpr ⟨hlcm ▸ Nat.dvd_lcm_right d₁ d₂, hM0⟩⟩
          have hcard : ((D ×ˢ D).filter (fun p => Nat.lcm p.1 p.2 = M)).card ≤ M.divisors.card ^ 2 := by
            calc _ ≤ (M.divisors ×ˢ M.divisors).card := Finset.card_le_card hsub
              _ = M.divisors.card * M.divisors.card := Finset.card_product _ _
              _ = M.divisors.card ^ 2 := (sq _).symm
          exact_mod_cast hcard
  -- Step 5: Cauchy-Schwarz on ∑_{M ∈ Icc 1 Q} d(M)^2 |Err M|
  have hCS : ∑ M ∈ Finset.Icc 1 Q, ((M.divisors.card : ℝ) ^ 2) * |Err M| ≤
      Real.sqrt (3 * (X : ℝ) * (Real.log (Q : ℝ) + 1) ^ 32) * Real.sqrt E_eh := by
    have hcs1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 Q)
      (fun M => (M.divisors.card : ℝ) ^ 2 * Real.sqrt |Err M|)
      (fun M => Real.sqrt |Err M|)
    have hrew_lhs : ∑ M ∈ Finset.Icc 1 Q,
        ((M.divisors.card : ℝ) ^ 2 * Real.sqrt |Err M|) * Real.sqrt |Err M| =
        ∑ M ∈ Finset.Icc 1 Q, ((M.divisors.card : ℝ) ^ 2) * |Err M| := by
      refine Finset.sum_congr rfl fun M _ => ?_
      rw [mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
    have hrew_r1 : ∑ M ∈ Finset.Icc 1 Q, ((M.divisors.card : ℝ) ^ 2 * Real.sqrt |Err M|) ^ 2 =
        ∑ M ∈ Finset.Icc 1 Q, ((M.divisors.card : ℝ) ^ 4) * |Err M| := by
      refine Finset.sum_congr rfl fun M _ => ?_
      rw [mul_pow, Real.sq_sqrt (abs_nonneg _), ← pow_mul]
    have hrew_r2 : ∑ M ∈ Finset.Icc 1 Q, (Real.sqrt |Err M|) ^ 2 =
        ∑ M ∈ Finset.Icc 1 Q, |Err M| :=
      Finset.sum_congr rfl fun M _ => Real.sq_sqrt (abs_nonneg _)
    rw [hrew_lhs, hrew_r1, hrew_r2] at hcs1
    have hE_triv : ∀ M ∈ Finset.Icc 1 Q, |Err M| ≤ 3 * (X : ℝ) * (M.divisors.card : ℝ) / (M : ℝ) := by
      intro M hM
      obtain ⟨hM1, hMQ⟩ := Finset.mem_Icc.mp hM
      have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
      have hφ_pos : (0 : ℝ) < (Nat.totient M : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hM1
      have hMX : (M : ℝ) ≤ (X : ℝ) := by exact_mod_cast le_trans hMQ hQX
      have h1 : (((Finset.Icc 1 X).filter (fun p => p.Prime ∧ p % M = aRes M % M)).card : ℝ) ≤
          (X : ℝ) / (M : ℝ) + 1 := by
        have hsub : (Finset.Icc 1 X).filter (fun p => p.Prime ∧ p % M = aRes M % M) ⊆
            (Finset.Icc 1 X).filter (fun n => n % M = aRes M % M) :=
          fun n hn => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1, (Finset.mem_filter.mp hn).2.2⟩
        exact le_trans (by exact_mod_cast Finset.card_le_card hsub) (card_filter_mod_le X M (aRes M) hM1)
      have h2 : (P.card : ℝ) / (Nat.totient M : ℝ) ≤ (X : ℝ) / (Nat.totient M : ℝ) := by
        apply div_le_div_of_nonneg_right _ hφ_pos.le
        have : P.card ≤ (Finset.Icc 1 X).card := Finset.card_filter_le _ _
        simp only [Nat.card_Icc, add_tsub_cancel_right] at this
        exact_mod_cast this
      have hinv_φ : (1 : ℝ) / (Nat.totient M : ℝ) ≤ (M.divisors.card : ℝ) / (M : ℝ) := by
        rw [div_le_div_iff₀ hφ_pos hM_pos, one_mul, mul_comm]
        exact_mod_cast nat_le_totient_mul_divisors_card M hM1
      have hd1 : (1 : ℝ) ≤ (M.divisors.card : ℝ) := by
        have : 1 ∈ M.divisors := Nat.mem_divisors.mpr ⟨one_dvd M, by omega⟩
        exact_mod_cast Finset.card_pos.mpr ⟨1, this⟩
      have hXφ : (X : ℝ) / (Nat.totient M : ℝ) ≤ (X : ℝ) * (M.divisors.card : ℝ) / (M : ℝ) := by
        calc (X : ℝ) / (Nat.totient M : ℝ) = (X : ℝ) * (1 / (Nat.totient M : ℝ)) := by ring
          _ ≤ (X : ℝ) * ((M.divisors.card : ℝ) / (M : ℝ)) := mul_le_mul_of_nonneg_left hinv_φ (by positivity)
          _ = _ := by ring
      have hXM : (X : ℝ) / (M : ℝ) ≤ (X : ℝ) * (M.divisors.card : ℝ) / (M : ℝ) := by
        apply div_le_div_of_nonneg_right _ hM_pos.le
        have : (X : ℝ) * 1 ≤ (X : ℝ) * (M.divisors.card : ℝ) :=
          mul_le_mul_of_nonneg_left hd1 (by positivity)
        linarith
      have h1_le : (1 : ℝ) ≤ (X : ℝ) * (M.divisors.card : ℝ) / (M : ℝ) := by
        rw [le_div_iff₀ hM_pos, one_mul]
        calc (M : ℝ) ≤ (X : ℝ) := hMX
          _ = (X : ℝ) * 1 := (mul_one _).symm
          _ ≤ (X : ℝ) * (M.divisors.card : ℝ) := mul_le_mul_of_nonneg_left hd1 (by positivity)
      have habs : |Err M| ≤
          (((Finset.Icc 1 X).filter (fun p => p.Prime ∧ p % M = aRes M % M)).card : ℝ) +
          (P.card : ℝ) / (Nat.totient M : ℝ) := by
        dsimp [Err]
        rw [abs_le]
        have hc1 : (0 : ℝ) ≤ (((Finset.Icc 1 X).filter (fun p => p.Prime ∧ p % M = aRes M % M)).card : ℝ) :=
          Nat.cast_nonneg _
        have hc2 : (0 : ℝ) ≤ (P.card : ℝ) / (Nat.totient M : ℝ) :=
          div_nonneg (Nat.cast_nonneg _) hφ_pos.le
        constructor <;> linarith
      have h3sum : 3 * (X : ℝ) * (M.divisors.card : ℝ) / (M : ℝ) =
          (X : ℝ) * (M.divisors.card : ℝ) / (M : ℝ) +
          (X : ℝ) * (M.divisors.card : ℝ) / (M : ℝ) +
          (X : ℝ) * (M.divisors.card : ℝ) / (M : ℝ) := by ring
      linarith
    have hfac1 : ∑ M ∈ Finset.Icc 1 Q, ((M.divisors.card : ℝ) ^ 4) * |Err M| ≤
        3 * (X : ℝ) * (Real.log (Q : ℝ) + 1) ^ 32 := by
      calc ∑ M ∈ Finset.Icc 1 Q, ((M.divisors.card : ℝ) ^ 4) * |Err M|
          ≤ ∑ M ∈ Finset.Icc 1 Q, (3 * (X : ℝ)) * (((M.divisors.card : ℝ) ^ 5) / (M : ℝ)) := by
            refine Finset.sum_le_sum fun M hM => ?_
            calc ((M.divisors.card : ℝ) ^ 4) * |Err M|
                ≤ ((M.divisors.card : ℝ) ^ 4) * (3 * (X : ℝ) * (M.divisors.card : ℝ) / (M : ℝ)) :=
                  mul_le_mul_of_nonneg_left (hE_triv M hM) (by positivity)
              _ = (3 * (X : ℝ)) * (((M.divisors.card : ℝ) ^ 5) / (M : ℝ)) := by ring
        _ = 3 * (X : ℝ) * ∑ M ∈ Finset.Icc 1 Q, ((M.divisors.card : ℝ) ^ 5) / (M : ℝ) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ 3 * (X : ℝ) * (∑ n ∈ Finset.Icc 1 Q, (1 : ℝ) / (n : ℝ)) ^ 32 := by
            have h5 := sum_divisors_pow_div_le Q 5
            rw [show (2 : ℕ) ^ 5 = 32 by norm_num] at h5
            exact mul_le_mul_of_nonneg_left h5 (by positivity)
        _ ≤ 3 * (X : ℝ) * (Real.log (Q : ℝ) + 1) ^ 32 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity)
              (harmonic_sum_le_log_add_one Q hQ1) 32
    have hfac2 : ∑ M ∈ Finset.Icc 1 Q, |Err M| ≤ E_eh := hEH_X aRes haRes_cop
    have hsq_le : (∑ M ∈ Finset.Icc 1 Q, ((M.divisors.card : ℝ) ^ 2) * |Err M|) ^ 2 ≤
        (3 * (X : ℝ) * (Real.log (Q : ℝ) + 1) ^ 32) * E_eh := by
      calc _ ≤ (∑ M ∈ Finset.Icc 1 Q, ((M.divisors.card : ℝ) ^ 4) * |Err M|) *
                (∑ M ∈ Finset.Icc 1 Q, |Err M|) := hcs1
        _ ≤ (3 * (X : ℝ) * (Real.log (Q : ℝ) + 1) ^ 32) * E_eh :=
            mul_le_mul hfac1 hfac2 (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by
              have hlogQ : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast hQ1)
              positivity)
    rw [← Real.sqrt_mul (by have : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast hQ1); positivity)]
    exact Real.le_sqrt_of_sq_le hsq_le
  -- Combine Steps 1-5
  have hmain_le : (P.card : ℝ) * (1 / Gsel h z) ≤
      (P.card : ℝ) * ((13204 / 10000 : ℝ) * singFactor h / Real.log (z : ℝ)) :=
    mul_le_mul_of_nonneg_left (inv_Gsel_le hh hz) (Nat.cast_nonneg _)
  have herr_le : ∑ d₁ ∈ D, ∑ d₂ ∈ D, lamSel h z d₁ * lamSel h z d₂ * Err (Nat.lcm d₁ d₂) ≤
      Real.sqrt (3 * (X : ℝ) * (Real.log (Q : ℝ) + 1) ^ 32) * Real.sqrt E_eh :=
    le_trans (le_abs_self _) (le_trans herr_double hCS)
  calc (A.card : ℝ)
      ≤ ∑ p ∈ P, (∑ d ∈ D.filter (fun d => d ∣ p + h), lamSel h z d) ^ 2 := hA_le_quad
    _ = (P.card : ℝ) * (1 / Gsel h z) +
          ∑ d₁ ∈ D, ∑ d₂ ∈ D, lamSel h z d₁ * lamSel h z d₂ * Err (Nat.lcm d₁ d₂) := by
        rw [hexpand, hsplit]
    _ ≤ _ := by linarith [hmain_le, herr_le]

/-! ### Section 7: Final asymptotic assembly -/

lemma eventually_log_rpow_le (a b C : ℝ) (hb : 0 < b) :
    ∀ᶠ N : ℕ in Filter.atTop, C * (Real.log (N : ℝ)) ^ a ≤ (N : ℝ) ^ b := by
  have h0 : Tendsto (fun x : ℝ => (Real.log x) ^ a / x ^ b) atTop (nhds 0) :=
    (isLittleO_log_rpow_rpow_atTop a hb).tendsto_div_nhds_zero
  have h0_nat : Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ a / (N : ℝ) ^ b) atTop (nhds 0) :=
    h0.comp tendsto_natCast_atTop_atTop
  have hmul : Tendsto (fun N : ℕ => C * ((Real.log (N : ℝ)) ^ a / (N : ℝ) ^ b)) atTop (nhds 0) := by
    simpa using h0_nat.const_mul C
  filter_upwards [hmul.eventually (gt_mem_nhds zero_lt_one), Filter.eventually_ge_atTop 1] with N hN hN1
  have hNb : (0 : ℝ) < (N : ℝ) ^ b := Real.rpow_pos_of_pos (by exact_mod_cast hN1) b
  have h1 : C * (Real.log (N : ℝ)) ^ a / (N : ℝ) ^ b ≤ 1 := by
    rw [mul_div_assoc]; exact le_of_lt hN
  exact (div_le_one hNb).mp h1

lemma eh_err_bound {N X Q h : ℕ} {C_eh ε' : ℝ}
    (hCeh_pos : 0 < C_eh) (hε'_pos : 0 < ε')
    (hXpos : (0 : ℝ) < (X : ℝ)) (hX_le_N : (X : ℝ) ≤ (N : ℝ))
    (hQ1 : 1 ≤ Q) (hQ_le_X : Q ≤ X)
    (hlogN_pos : 0 < Real.log (N : ℝ)) (hlogX_pos : 0 < Real.log (X : ℝ))
    (hlogX_ge : Real.log (N : ℝ) - 1 ≤ Real.log (X : ℝ))
    (hlogN_ge100 : (100 : ℝ) ≤ Real.log (N : ℝ))
    (hlog_ge_cube : (2000000 * Real.sqrt (3 * C_eh) / ε') ^ (1 / 3 : ℝ) + 10 ≤ Real.log (N : ℝ)) :
    (Real.log (N : ℝ)) ^ 2 *
      (Real.sqrt (3 * (X : ℝ) * (Real.log (Q : ℝ) + 1) ^ 32) *
        Real.sqrt (C_eh * (X : ℝ) / (Real.log (X : ℝ)) ^ (42 : ℝ))) ≤
      (ε' / 4) * (6602 / 10000 : ℝ) * (N : ℝ) * singFactor h := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ1
  have hlogQ_le : Real.log (Q : ℝ) + 1 ≤ 2 * Real.log (X : ℝ) := by
    have h1 : Real.log (Q : ℝ) ≤ Real.log (X : ℝ) :=
      Real.log_le_log hQ_pos (by exact_mod_cast hQ_le_X)
    linarith
  have h1 : Real.sqrt (3 * (X : ℝ) * (Real.log (Q : ℝ) + 1) ^ 32) *
      Real.sqrt (C_eh * (X : ℝ) / (Real.log (X : ℝ)) ^ (42 : ℝ)) ≤
      Real.sqrt (3 * C_eh) * (2 : ℝ) ^ 16 * (X : ℝ) / (Real.log (X : ℝ)) ^ 5 := by
    have hpow42 : (Real.log (X : ℝ)) ^ (42 : ℝ) = (Real.log (X : ℝ)) ^ (42 : ℕ) := by
      rw [show (42 : ℝ) = ((42 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hpow42, ← Real.sqrt_mul (by positivity)]
    have hprod_le :
        3 * (X : ℝ) * (Real.log (Q : ℝ) + 1) ^ 32 * (C_eh * (X : ℝ) / (Real.log (X : ℝ)) ^ 42) ≤
        (Real.sqrt (3 * C_eh) * (2 : ℝ) ^ 16 * (X : ℝ) / (Real.log (X : ℝ)) ^ 5) ^ 2 := by
      have h32 : (Real.log (Q : ℝ) + 1) ^ 32 ≤ (2 * Real.log (X : ℝ)) ^ 32 :=
        pow_le_pow_left₀ (by have : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast hQ1); linarith) hlogQ_le 32
      have hrhs : (Real.sqrt (3 * C_eh) * (2 : ℝ) ^ 16 * (X : ℝ) / (Real.log (X : ℝ)) ^ 5) ^ 2 =
          3 * C_eh * (2 : ℝ) ^ 32 * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 10 := by
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, ← pow_mul]
      rw [hrhs]
      calc 3 * (X : ℝ) * (Real.log (Q : ℝ) + 1) ^ 32 * (C_eh * (X : ℝ) / (Real.log (X : ℝ)) ^ 42)
          ≤ 3 * (X : ℝ) * (2 * Real.log (X : ℝ)) ^ 32 * (C_eh * (X : ℝ) / (Real.log (X : ℝ)) ^ 42) := by
            have hnn : 0 ≤ C_eh * (X : ℝ) / (Real.log (X : ℝ)) ^ 42 := by positivity
            have := mul_le_mul_of_nonneg_left h32 (by positivity : (0 : ℝ) ≤ 3 * (X : ℝ))
            exact mul_le_mul_of_nonneg_right this hnn
        _ = 3 * C_eh * (2 : ℝ) ^ 32 * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 10 := by
            rw [mul_pow]; field_simp [hlogX_pos.ne']
    calc Real.sqrt (3 * (X : ℝ) * (Real.log (Q : ℝ) + 1) ^ 32 * (C_eh * (X : ℝ) / (Real.log (X : ℝ)) ^ 42))
        ≤ Real.sqrt ((Real.sqrt (3 * C_eh) * (2 : ℝ) ^ 16 * (X : ℝ) / (Real.log (X : ℝ)) ^ 5) ^ 2) :=
          Real.sqrt_le_sqrt hprod_le
      _ = Real.sqrt (3 * C_eh) * (2 : ℝ) ^ 16 * (X : ℝ) / (Real.log (X : ℝ)) ^ 5 :=
          Real.sqrt_sq (by positivity)
  have hlogN_le_2logX : Real.log (N : ℝ) ≤ 2 * Real.log (X : ℝ) := by linarith
  have hL3_ge : 2000000 * Real.sqrt (3 * C_eh) / ε' ≤ (Real.log (X : ℝ)) ^ 3 := by
    have h1' : (2000000 * Real.sqrt (3 * C_eh) / ε') ^ (1 / 3 : ℝ) ≤ Real.log (X : ℝ) := by linarith
    have h3 := pow_le_pow_left₀ (by positivity) h1' 3
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h3
    have hexp : (1 / 3 : ℝ) * (3 : ℕ) = 1 := by norm_num
    rwa [hexp, Real.rpow_one] at h3
  have hS1 : (1 : ℝ) ≤ singFactor h := singFactor_ge_one h
  have hcoef_eh : 4 * Real.sqrt (3 * C_eh) * (2 : ℝ) ^ 16 / (Real.log (X : ℝ)) ^ 3 ≤
      (ε' / 4) * (6602 / 10000 : ℝ) := by
    rw [div_le_iff₀ (pow_pos hlogX_pos 3)]
    have hmul := mul_le_mul_of_nonneg_left hL3_ge (by positivity : (0 : ℝ) ≤ (ε' / 4) * (6602 / 10000 : ℝ))
    have heq : (ε' / 4) * (6602 / 10000 : ℝ) * (2000000 * Real.sqrt (3 * C_eh) / ε') =
        330100 * Real.sqrt (3 * C_eh) := by
      field_simp [hε'_pos.ne']; ring
    rw [heq] at hmul
    have hconst : 4 * Real.sqrt (3 * C_eh) * (2 : ℝ) ^ 16 ≤ 330100 * Real.sqrt (3 * C_eh) := by
      have hrew : 4 * Real.sqrt (3 * C_eh) * (2 : ℝ) ^ 16 = (4 * (2 : ℝ) ^ 16) * Real.sqrt (3 * C_eh) := by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
    exact le_trans hconst hmul
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le hXpos hX_le_N
  calc (Real.log (N : ℝ)) ^ 2 *
        (Real.sqrt (3 * (X : ℝ) * (Real.log (Q : ℝ) + 1) ^ 32) *
          Real.sqrt (C_eh * (X : ℝ) / (Real.log (X : ℝ)) ^ (42 : ℝ)))
      ≤ (2 * Real.log (X : ℝ)) ^ 2 *
          (Real.sqrt (3 * C_eh) * (2 : ℝ) ^ 16 * (X : ℝ) / (Real.log (X : ℝ)) ^ 5) :=
        mul_le_mul (pow_le_pow_left₀ hlogN_pos.le hlogN_le_2logX 2) h1 (by positivity) (by positivity)
    _ = (4 * Real.sqrt (3 * C_eh) * (2 : ℝ) ^ 16 / (Real.log (X : ℝ)) ^ 3) * (X : ℝ) := by
        field_simp [hlogX_pos.ne']; ring
    _ ≤ ((ε' / 4) * (6602 / 10000 : ℝ)) * (N : ℝ) :=
        mul_le_mul hcoef_eh hX_le_N hXpos.le (by positivity)
    _ ≤ ((ε' / 4) * (6602 / 10000 : ℝ) * (N : ℝ)) * singFactor h := by
        have := mul_le_mul_of_nonneg_left hS1 (by positivity : (0 : ℝ) ≤ (ε' / 4) * (6602 / 10000 : ℝ) * (N : ℝ))
        linarith
    _ = (ε' / 4) * (6602 / 10000 : ℝ) * (N : ℝ) * singFactor h := by ring

lemma tail_err_bound {N X z h : ℕ} {θ ε' : ℝ}
    (hε'_pos : 0 < ε') (hθ_pos : 0 < θ) (hθ_lt1 : θ < 1)
    (hN4 : 4 ≤ N) (hXpos : (0 : ℝ) < (X : ℝ)) (hX_le_N : (X : ℝ) ≤ (N : ℝ))
    (hz_le_r : (z : ℝ) ≤ (X : ℝ) ^ (θ / 2))
    (hlogN_ge100 : (100 : ℝ) ≤ Real.log (N : ℝ))
    (hpow2 : (10000 / ε') * (Real.log (N : ℝ)) ^ (3 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2)) :
    (Real.log (N : ℝ)) ^ 2 * ((z : ℝ) + 2 * Real.sqrt (N : ℝ) * (Nat.log 2 N + 1 : ℝ)) ≤
      (ε' / 4) * (6602 / 10000 : ℝ) * (N : ℝ) * singFactor h := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have hz_le_sqrtN : (z : ℝ) ≤ Real.sqrt (N : ℝ) := by
    calc (z : ℝ) ≤ (X : ℝ) ^ (θ / 2) := hz_le_r
      _ ≤ (N : ℝ) ^ (θ / 2) := Real.rpow_le_rpow hXpos.le hX_le_N (by positivity)
      _ ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by linarith)
      _ = Real.sqrt (N : ℝ) := (Real.sqrt_eq_rpow _).symm
  have hlog2N : (Nat.log 2 N : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    have hpow : (2 : ℝ) ^ (Nat.log 2 N) ≤ (N : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
    have h1 := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at h1
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h2 := mul_le_mul_of_nonneg_left hlog2.le (Nat.cast_nonneg (Nat.log 2 N))
    linarith
  have hbr : (z : ℝ) + 2 * Real.sqrt (N : ℝ) * (Nat.log 2 N + 1 : ℝ) ≤
      6 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
    have hsqN : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
    have h1 : 2 * Real.sqrt (N : ℝ) * (Nat.log 2 N + 1 : ℝ) ≤
        2 * Real.sqrt (N : ℝ) * (2 * Real.log (N : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h2 : 3 * Real.sqrt (N : ℝ) ≤ 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
      have := mul_le_mul_of_nonneg_left (by linarith : (3 : ℝ) ≤ 2 * Real.log (N : ℝ)) hsqN
      linarith
    linarith
  have hpow2' : (10000 / ε') * (Real.log (N : ℝ)) ^ 3 ≤ Real.sqrt (N : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    rwa [show (Real.log (N : ℝ)) ^ (3 : ℝ) = (Real.log (N : ℝ)) ^ (3 : ℕ) by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]] at hpow2
  have hS1 : (1 : ℝ) ≤ singFactor h := singFactor_ge_one h
  calc (Real.log (N : ℝ)) ^ 2 * ((z : ℝ) + 2 * Real.sqrt (N : ℝ) * (Nat.log 2 N + 1 : ℝ))
      ≤ (Real.log (N : ℝ)) ^ 2 * (6 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hbr (sq_nonneg _)
    _ = 6 * (Real.log (N : ℝ)) ^ 3 * Real.sqrt (N : ℝ) := by ring
    _ ≤ (ε' / 4) * (6602 / 10000 : ℝ) * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by
        have h1 : 6 * (Real.log (N : ℝ)) ^ 3 ≤ (ε' / 4) * (6602 / 10000 : ℝ) * Real.sqrt (N : ℝ) := by
          have h2 := mul_le_mul_of_nonneg_left hpow2' (by positivity : (0 : ℝ) ≤ (ε' / 4) * (6602 / 10000 : ℝ))
          have h3 : (ε' / 4) * (6602 / 10000 : ℝ) * (10000 / ε') = 6602 / 4 := by field_simp [hε'_pos.ne']
          have h4 : (ε' / 4) * (6602 / 10000 : ℝ) * ((10000 / ε') * (Real.log (N : ℝ)) ^ 3) =
              (6602 / 4) * (Real.log (N : ℝ)) ^ 3 := by
            rw [← mul_assoc, h3]
          rw [h4] at h2
          have hnn : 0 ≤ (Real.log (N : ℝ)) ^ 3 := by positivity
          linarith
        have := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg (N : ℝ))
        linarith
    _ = (ε' / 4) * (6602 / 10000 : ℝ) * (N : ℝ) := by rw [Real.mul_self_sqrt hNpos.le]
    _ ≤ (ε' / 4) * (6602 / 10000 : ℝ) * (N : ℝ) * singFactor h := by
        have := mul_le_mul_of_nonneg_left hS1 (by positivity : (0 : ℝ) ≤ (ε' / 4) * (6602 / 10000 : ℝ) * (N : ℝ))
        linarith

lemma main_proof :
    (∀ θ A : ℝ, 0 < θ → θ < 1 → 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X → ∀ a : ℕ → ℕ,
      (∀ d : ℕ, 1 ≤ d → Nat.Coprime (a d) d) →
      Finset.sum (Finset.Icc 1 ⌊(X : ℝ) ^ θ⌋₊) (fun d =>
        |((((Finset.Icc 1 X).filter (fun p => Nat.Prime p ∧ p % d = a d % d)).card : ℝ) -
          (((Finset.Icc 1 X).filter Nat.Prime).card : ℝ) / (Nat.totient d : ℝ))|) ≤
        C * (X : ℝ) / (Real.log (X : ℝ)) ^ A) →
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N h : ℕ, N₀ ≤ N → Even h → 1 ≤ h → 2 * h ≤ N →
      Finset.sum (Finset.Icc 1 (N - h)) (fun k =>
        ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (k + h)) ≤
        (4 + ε) * (6602 / 10000 : ℝ) * (N : ℝ) *
          Finset.prod (h.primeFactors.filter (fun p => 2 < p)) (fun p => ((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
  intro hEH ε hε
  set ε' : ℝ := min ε 1
  have hε'_pos : 0 < ε' := lt_min hε one_pos
  have hε'_le1 : ε' ≤ 1 := min_le_right ε 1
  have hε'_le : ε' ≤ ε := min_le_left ε 1
  set δ : ℝ := ε' / 64
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / 64 := by dsimp [δ]; linarith
  set θ : ℝ := 1 - δ
  have hθ_pos : 0 < θ := by dsimp [θ]; linarith
  have hθ_lt1 : θ < 1 := by dsimp [θ]; linarith
  have hθ_ge : (63 / 64 : ℝ) ≤ θ := by dsimp [θ]; linarith
  set η : ℝ := ε' / 64
  have hη_pos : 0 < η := by positivity
  have hη_le : η ≤ 1 / 64 := by dsimp [η]; linarith
  -- Apply EH with θ = 1 - δ and A = 42
  obtain ⟨C_eh, hCeh_pos, hEH42⟩ := hEH θ 42 hθ_pos hθ_lt1 (by norm_num)
  -- Collect asymptotic thresholds
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp (eventually_pi_le hη_pos)
  have hlog_atTop : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev_log_big : ∀ᶠ N : ℕ in Filter.atTop,
      max (max (100 : ℝ) (4 / δ)) (max (4 / η) ((2000000 * Real.sqrt (3 * C_eh) / ε') ^ (1 / 3 : ℝ) + 10)) ≤
        Real.log (N : ℝ) :=
    hlog_atTop.eventually (Filter.eventually_ge_atTop _)
  have hev_pow1 : ∀ᶠ N : ℕ in Filter.atTop,
      ((10 ^ 8 + 2 : ℝ) * 2 ^ (θ / 2)) * (Real.log (N : ℝ)) ^ (0 : ℝ) ≤ (N : ℝ) ^ (θ / 2) :=
    eventually_log_rpow_le 0 (θ / 2) _ (by positivity)
  have hev_pow2 : ∀ᶠ N : ℕ in Filter.atTop,
      (10000 / ε') * (Real.log (N : ℝ)) ^ (3 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) :=
    eventually_log_rpow_le 3 (1 / 2) (10000 / ε') (by norm_num)
  have hall : ∀ᶠ N : ℕ in Filter.atTop,
      max (2 * X₁ + 10) 1000 ≤ N ∧
      max (max (100 : ℝ) (4 / δ)) (max (4 / η) ((2000000 * Real.sqrt (3 * C_eh) / ε') ^ (1 / 3 : ℝ) + 10)) ≤
        Real.log (N : ℝ) ∧
      ((10 ^ 8 + 2 : ℝ) * 2 ^ (θ / 2)) * (Real.log (N : ℝ)) ^ (0 : ℝ) ≤ (N : ℝ) ^ (θ / 2) ∧
      (10000 / ε') * (Real.log (N : ℝ)) ^ (3 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
    filter_upwards [Filter.eventually_ge_atTop (max (2 * X₁ + 10) 1000),
      hev_log_big, hev_pow1, hev_pow2] with N h0 h1 h2 h3
    exact ⟨h0, h1, h2, h3⟩
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hall
  refine ⟨max N₀ 4, le_max_right _ _, ?_⟩
  intro N h hN _heven hh1 h2h
  obtain ⟨hN_base, hlog_big, hpow1, hpow2⟩ := hN₀ N (le_trans (le_max_left _ _) hN)
  have hN4 : 4 ≤ N := le_trans (le_max_right _ _) hN
  have hN1000 : 1000 ≤ N := le_trans (le_max_right _ _) hN_base
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  set X := N - h
  have hX_ge_half : (N : ℝ) / 2 ≤ (X : ℝ) := by
    have : N ≤ 2 * X := by omega
    have h' : (N : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast this
    linarith
  have hX_le_N : (X : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : X ≤ N)
  have hX_ge_X1 : X₁ ≤ X := by
    have : 2 * X₁ + 10 ≤ N := le_trans (le_max_left _ _) hN_base
    omega
  have hX3 : 3 ≤ X := by omega
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  have hlogN_ge100 : (100 : ℝ) ≤ Real.log (N : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hlog_big
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have hlogX_ge : Real.log (N : ℝ) - 1 ≤ Real.log (X : ℝ) := by
    have h1 : Real.log ((N : ℝ) / 2) ≤ Real.log (X : ℝ) :=
      Real.log_le_log (by positivity) hX_ge_half
    rw [Real.log_div hNpos.ne' (by norm_num)] at h1
    have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    linarith
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  have hlogX_le : Real.log (X : ℝ) ≤ Real.log (N : ℝ) := Real.log_le_log hXpos hX_le_N
  set z : ℕ := ⌊(X : ℝ) ^ (θ / 2)⌋₊
  set Q : ℕ := ⌊(X : ℝ) ^ θ⌋₊
  -- Basic inequalities on z and Q
  have hz_le_r : (z : ℝ) ≤ (X : ℝ) ^ (θ / 2) := Nat.floor_le (by positivity)
  have hz2_le_Q : z ^ 2 ≤ Q := by
    apply Nat.le_floor
    have h1 : ((z ^ 2 : ℕ) : ℝ) = (z : ℝ) ^ 2 := by push_cast; rfl
    rw [h1]
    calc (z : ℝ) ^ 2 ≤ ((X : ℝ) ^ (θ / 2)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg z) hz_le_r 2
      _ = (X : ℝ) ^ ((θ / 2) * (2 : ℕ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]
      _ = (X : ℝ) ^ θ := by congr 1; norm_num
  have hQ_le_X : Q ≤ X := by
    have h1 : (Q : ℝ) ≤ (X : ℝ) ^ θ := Nat.floor_le (by positivity)
    have h2 : (X : ℝ) ^ θ ≤ (X : ℝ) := by
      conv_rhs => rw [← Real.rpow_one (X : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X)) hθ_lt1.le
    exact_mod_cast (le_trans h1 h2)
  have hXθ2_ge : (10 ^ 8 + 2 : ℝ) ≤ (X : ℝ) ^ (θ / 2) := by
    rw [Real.rpow_zero, mul_one] at hpow1
    have h1 : ((N : ℝ) / 2) ^ (θ / 2) ≤ (X : ℝ) ^ (θ / 2) :=
      Real.rpow_le_rpow (by positivity) hX_ge_half (by positivity)
    rw [Real.div_rpow hNpos.le (by norm_num)] at h1
    have h2 : (10 ^ 8 + 2 : ℝ) ≤ (N : ℝ) ^ (θ / 2) / (2 : ℝ) ^ (θ / 2) :=
      (le_div_iff₀ (by positivity)).mpr hpow1
    exact le_trans h2 h1
  have hz_ge : 10 ^ 8 ≤ z := by
    have h1 : (10 ^ 8 : ℝ) ≤ (z : ℝ) := by
      have := Nat.sub_one_lt_floor ((X : ℝ) ^ (θ / 2))
      linarith
    exact_mod_cast h1
  have hz_ge_half : (X : ℝ) ^ (θ / 2) / 2 ≤ (z : ℝ) := by
    have := Nat.sub_one_lt_floor ((X : ℝ) ^ (θ / 2))
    linarith
  have hlogz_ge : ((1 - 2 * δ) / 2) * Real.log (N : ℝ) ≤ Real.log (z : ℝ) := by
    have h1 : Real.log ((X : ℝ) ^ (θ / 2) / 2) ≤ Real.log (z : ℝ) :=
      Real.log_le_log (by positivity) hz_ge_half
    rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hXpos] at h1
    have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    have h4δ : 4 / δ ≤ Real.log (N : ℝ) :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hlog_big
    have hδL : 4 ≤ δ * Real.log (N : ℝ) := by
      have := (div_le_iff₀ hδ_pos).mp h4δ; linarith
    have h2 : (θ / 2) * (Real.log (N : ℝ) - 1) ≤ (θ / 2) * Real.log (X : ℝ) :=
      mul_le_mul_of_nonneg_left hlogX_ge (by positivity)
    have h3 : ((1 - 2 * δ) / 2) * Real.log (N : ℝ) ≤ (θ / 2) * (Real.log (N : ℝ) - 1) - 1 := by
      have hsub : (θ / 2) * (Real.log (N : ℝ) - 1) - 1 - ((1 - 2 * δ) / 2) * Real.log (N : ℝ) =
          (δ * Real.log (N : ℝ) + δ - 3) / 2 := by dsimp [θ]; ring
      linarith
    linarith
  have hlogz_pos : 0 < Real.log (z : ℝ) :=
    lt_of_lt_of_le (mul_pos (by linarith) hlogN_pos) hlogz_ge
  -- Apply Selberg sieve + EH(θ, 42)
  have hsel := selberg_prime_pair_upper hX3 hh1 hz_ge hz2_le_Q hQ_le_X
    (by positivity : 0 ≤ C_eh * (X : ℝ) / (Real.log (X : ℝ)) ^ (42 : ℝ))
    (fun a ha => hEH42 X hX3 a ha)
  -- Step A: Prime-pair main term bound
  have hpiX := hX₁ X hX_ge_X1
  have hlogN_div_logX : Real.log (N : ℝ) / Real.log (X : ℝ) ≤ 1 + η := by
    rw [div_le_iff₀ hlogX_pos]
    have h4η : 4 / η ≤ Real.log (N : ℝ) :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlog_big
    have hηL : 4 ≤ η * Real.log (N : ℝ) := by
      have := (div_le_iff₀ hη_pos).mp h4η; linarith
    have h1 : (1 + η) * (Real.log (N : ℝ) - 1) ≤ (1 + η) * Real.log (X : ℝ) :=
      mul_le_mul_of_nonneg_left hlogX_ge (by linarith)
    have h2 : (1 + η) * (Real.log (N : ℝ) - 1) - Real.log (N : ℝ) = η * Real.log (N : ℝ) - 1 - η := by ring
    linarith
  have hlogN_div_logz : Real.log (N : ℝ) / Real.log (z : ℝ) ≤ 2 / (1 - 2 * δ) := by
    rw [div_le_div_iff₀ hlogz_pos (by linarith)]
    linarith
  have hmain_term :
      (Real.log (N : ℝ)) ^ 2 *
        ((((Finset.Icc 1 X).filter Nat.Prime).card : ℝ) *
          ((13204 / 10000 : ℝ) * singFactor h / Real.log (z : ℝ))) ≤
        (4 + ε' / 2) * (6602 / 10000 : ℝ) * (N : ℝ) * singFactor h := by
    have hSpos : 0 < singFactor h := lt_of_lt_of_le zero_lt_one (singFactor_ge_one h)
    have hcoef_le : 4 * (1 + η) ^ 2 / (1 - 2 * δ) ≤ 4 + ε' / 2 := by
      rw [div_le_iff₀ (by linarith)]
      have hdiff : (4 + ε' / 2) * (1 - 2 * δ) - 4 * (1 + η) ^ 2 =
          ε' * (256 - 17 * ε') / 1024 := by dsimp [η, δ]; ring
      have hnn : 0 ≤ ε' * (256 - 17 * ε') / 1024 :=
        div_nonneg (mul_nonneg hε'_pos.le (by linarith)) (by norm_num)
      linarith
    calc (Real.log (N : ℝ)) ^ 2 *
          ((((Finset.Icc 1 X).filter Nat.Prime).card : ℝ) *
            ((13204 / 10000 : ℝ) * singFactor h / Real.log (z : ℝ)))
        ≤ (Real.log (N : ℝ)) ^ 2 *
            (((1 + η) * (X : ℝ) / Real.log (X : ℝ)) *
              ((13204 / 10000 : ℝ) * singFactor h / Real.log (z : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpiX (by positivity)) (sq_nonneg _)
      _ = (2 * (1 + η) * (Real.log (N : ℝ) / Real.log (X : ℝ)) *
            (Real.log (N : ℝ) / Real.log (z : ℝ))) * ((6602 / 10000 : ℝ) * (X : ℝ) * singFactor h) := by ring
      _ ≤ (2 * (1 + η) * (1 + η) * (2 / (1 - 2 * δ))) * ((6602 / 10000 : ℝ) * (N : ℝ) * singFactor h) := by
          have h1 : 2 * (1 + η) * (Real.log (N : ℝ) / Real.log (X : ℝ)) *
              (Real.log (N : ℝ) / Real.log (z : ℝ)) ≤ 2 * (1 + η) * (1 + η) * (2 / (1 - 2 * δ)) := by
            have ha : 2 * (1 + η) * (Real.log (N : ℝ) / Real.log (X : ℝ)) ≤ 2 * (1 + η) * (1 + η) :=
              mul_le_mul_of_nonneg_left hlogN_div_logX (by positivity)
            exact mul_le_mul ha hlogN_div_logz (by positivity) (by positivity)
          have h2 : (6602 / 10000 : ℝ) * (X : ℝ) * singFactor h ≤
              (6602 / 10000 : ℝ) * (N : ℝ) * singFactor h :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX_le_N (by norm_num)) hSpos.le
          have h12δ : 0 < 1 - 2 * δ := by linarith
          exact mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = (4 * (1 + η) ^ 2 / (1 - 2 * δ)) * ((6602 / 10000 : ℝ) * (N : ℝ) * singFactor h) := by ring
      _ ≤ (4 + ε' / 2) * ((6602 / 10000 : ℝ) * (N : ℝ) * singFactor h) :=
          mul_le_mul_of_nonneg_right hcoef_le (by positivity)
      _ = (4 + ε' / 2) * (6602 / 10000 : ℝ) * (N : ℝ) * singFactor h := by ring
  -- Step B: EH sieve error term bound
  have hQ1 : 1 ≤ Q := le_trans (one_le_pow₀ (by omega : 1 ≤ z)) hz2_le_Q
  have hlog_ge_cube : (2000000 * Real.sqrt (3 * C_eh) / ε') ^ (1 / 3 : ℝ) + 10 ≤ Real.log (N : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hlog_big
  have heh_err := eh_err_bound (h := h) hCeh_pos hε'_pos hXpos hX_le_N hQ1 hQ_le_X
    hlogN_pos hlogX_pos hlogX_ge hlogN_ge100 hlog_ge_cube
  -- Step C: Proper prime-power + small z tail bound
  have htail_err := tail_err_bound (h := h) hε'_pos hθ_pos hθ_lt1 hN4 hXpos hX_le_N
    hz_le_r hlogN_ge100 hpow2
  -- Final assembly
  have hstep := vonMangoldt_pair_sum_le_prime_pairs (N := N) (h := h) (z := z) hN4 h2h
  calc ∑ k ∈ Finset.Icc 1 (N - h),
        ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (k + h)
      ≤ (Real.log (N : ℝ)) ^ 2 *
          ((((Finset.Icc 1 X).filter (fun p => p.Prime ∧ (p + h).Prime ∧ z ≤ p + h)).card : ℝ) +
            (z : ℝ) + 2 * Real.sqrt (N : ℝ) * (Nat.log 2 N + 1 : ℝ)) := hstep
    _ ≤ (Real.log (N : ℝ)) ^ 2 *
          ((((Finset.Icc 1 X).filter Nat.Prime).card : ℝ) *
              ((13204 / 10000 : ℝ) * singFactor h / Real.log (z : ℝ)) +
            Real.sqrt (3 * (X : ℝ) * (Real.log (Q : ℝ) + 1) ^ 32) *
              Real.sqrt (C_eh * (X : ℝ) / (Real.log (X : ℝ)) ^ (42 : ℝ)) +
            ((z : ℝ) + 2 * Real.sqrt (N : ℝ) * (Nat.log 2 N + 1 : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        linarith [hsel]
    _ = (Real.log (N : ℝ)) ^ 2 *
          ((((Finset.Icc 1 X).filter Nat.Prime).card : ℝ) *
            ((13204 / 10000 : ℝ) * singFactor h / Real.log (z : ℝ))) +
        (Real.log (N : ℝ)) ^ 2 *
          (Real.sqrt (3 * (X : ℝ) * (Real.log (Q : ℝ) + 1) ^ 32) *
            Real.sqrt (C_eh * (X : ℝ) / (Real.log (X : ℝ)) ^ (42 : ℝ))) +
        (Real.log (N : ℝ)) ^ 2 *
          ((z : ℝ) + 2 * Real.sqrt (N : ℝ) * (Nat.log 2 N + 1 : ℝ)) := by
        rw [mul_add, mul_add]
    _ ≤ (4 + ε' / 2) * (6602 / 10000 : ℝ) * (N : ℝ) * singFactor h +
        (ε' / 4) * (6602 / 10000 : ℝ) * (N : ℝ) * singFactor h +
        (ε' / 4) * (6602 / 10000 : ℝ) * (N : ℝ) * singFactor h := by
        linarith [hmain_term, heh_err, htail_err]
    _ = (4 + ε') * ((6602 / 10000 : ℝ) * (N : ℝ) * singFactor h) := by ring
    _ ≤ (4 + ε) * ((6602 / 10000 : ℝ) * (N : ℝ) * singFactor h) := by
        have hSnn : 0 ≤ singFactor h := le_trans zero_le_one (singFactor_ge_one h)
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = (4 + ε) * (6602 / 10000 : ℝ) * (N : ℝ) * singFactor h := by ring

end Conjectures.Goldbach.LinnikK3EhPairSieveAux

theorem Conjectures.Goldbach.LinnikK3EhPairSieve : ((∀ θ A : ℝ, 0 < θ → θ < 1 → 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X → ∀ a : ℕ → ℕ, (∀ d : ℕ, 1 ≤ d → Nat.Coprime (a d) d) → Finset.sum (Finset.Icc 1 ⌊(X : ℝ) ^ θ⌋₊) (fun d => |((((Finset.Icc 1 X).filter (fun p => Nat.Prime p ∧ p % d = a d % d)).card : ℝ) - (((Finset.Icc 1 X).filter Nat.Prime).card : ℝ) / (Nat.totient d : ℝ))|) ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ A) → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N h : ℕ, N₀ ≤ N → Even h → 1 ≤ h → 2 * h ≤ N → Finset.sum (Finset.Icc 1 (N - h)) (fun k => ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (k + h)) ≤ (4 + ε) * (6602 / 10000 : ℝ) * (N : ℝ) * Finset.prod (h.primeFactors.filter (fun p => 2 < p)) (fun p => ((p : ℝ) - 1) / ((p : ℝ) - 2))) :=
  Conjectures.Goldbach.LinnikK3EhPairSieveAux.main_proof
