import Mathlib


namespace Conjectures.Goldbach.LinnikK3ThreePowersGrhEh.BundledOutside

namespace LinnikK3Outside

open ArithmeticFunction

lemma prod_ratio_le_card_add_one :
    ∀ S : Finset ℕ, (∀ p ∈ S, 2 ≤ p) →
      ∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1)) ≤ (S.card : ℝ) + 1 := by
  intro S
  induction S using Finset.strongInductionOn with
  | _ S IH =>
    intro hS
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    · obtain ⟨m, hmS, hmax⟩ : ∃ m, m ∈ S ∧ ∀ p ∈ S, p ≤ m :=
        ⟨S.max' hne, Finset.max'_mem S hne, fun p hp => Finset.le_max' S p hp⟩
      have h2m : 2 ≤ m := hS m hmS
      have hmcast : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast h2m
      have hm0 : (0 : ℝ) < (m : ℝ) := by linarith
      have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
      have hcard : S.card ≤ m - 1 := by
        have hsub : S ⊆ Finset.Icc 2 m := fun p hp =>
          Finset.mem_Icc.mpr ⟨hS p hp, hmax p hp⟩
        have h1 := Finset.card_le_card hsub
        rw [Nat.card_Icc] at h1
        omega
      have hkey : ((m : ℝ) / ((m : ℝ) - 1)) * (S.card : ℝ) ≤ (S.card : ℝ) + 1 := by
        have hr : (S.card : ℝ) ≤ (m : ℝ) - 1 := by
          have h2 : (S.card : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast hcard
          have h3 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
          linarith
        have hsplit : ((m : ℝ) / ((m : ℝ) - 1)) * (S.card : ℝ)
            = (S.card : ℝ) + (S.card : ℝ) / ((m : ℝ) - 1) := by
          field_simp [hm1.ne']
          ring
        have h4 : (S.card : ℝ) / ((m : ℝ) - 1) ≤ 1 := (div_le_one hm1).mpr hr
        rw [hsplit]
        linarith
      have hIH : ∏ p ∈ S.erase m, ((p : ℝ) / ((p : ℝ) - 1))
          ≤ ((S.erase m).card : ℝ) + 1 :=
        IH (S.erase m) (Finset.erase_ssubset hmS)
          (fun p hp => hS p (Finset.mem_of_mem_erase hp))
      calc ∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1))
          = (∏ p ∈ S.erase m, ((p : ℝ) / ((p : ℝ) - 1))) * ((m : ℝ) / ((m : ℝ) - 1)) :=
            (Finset.prod_erase_mul S (fun p => (p : ℝ) / ((p : ℝ) - 1)) hmS).symm
        _ = ((m : ℝ) / ((m : ℝ) - 1)) * ∏ p ∈ S.erase m, ((p : ℝ) / ((p : ℝ) - 1)) := by
            ring
        _ ≤ ((m : ℝ) / ((m : ℝ) - 1)) * (((S.erase m).card : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hIH (div_pos hm0 hm1).le
        _ = ((m : ℝ) / ((m : ℝ) - 1)) * (S.card : ℝ) := by
            have h1 : 1 ≤ S.card := Finset.one_le_card.mpr ⟨m, hmS⟩
            rw [Finset.card_erase_of_mem hmS, Nat.cast_sub h1]
            ring
        _ ≤ (S.card : ℝ) + 1 := hkey

lemma one_le_prod_pred :
    ∀ S : Finset ℕ, (∀ p ∈ S, 2 ≤ p) → (1 : ℝ) ≤ ∏ p ∈ S, ((p : ℝ) - 1) := by
  intro S
  induction S using Finset.induction_on with
  | empty => intro _; simp
  | @insert a s ha ih =>
    intro hS
    rw [Finset.prod_insert ha]
    have h2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast hS a (Finset.mem_insert_self a s)
    nlinarith [ih (fun p hp => hS p (Finset.mem_insert_of_mem hp))]

theorem totient_ratio_le (q : ℕ) (hq : 1 ≤ q) :
    (q : ℝ) / (Nat.totient q : ℝ) ≤ 1 + Real.log q / Real.log 2 := by
  have hqpos : 0 < q := by omega
  have hmem : ∀ p ∈ q.primeFactors, 2 ≤ p := fun p hp =>
    (Nat.prime_of_mem_primeFactors hp).two_le
  have hphi : (Nat.totient q : ℝ) ≠ 0 := by
    have h1 : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hqpos
    exact h1.ne'
  have hB1 : (1 : ℝ) ≤ ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) :=
    one_le_prod_pred q.primeFactors hmem
  have hB : (∏ p ∈ q.primeFactors, ((p : ℝ) - 1)) ≠ 0 :=
    (ne_of_gt (lt_of_lt_of_le zero_lt_one hB1))
  have hpred : ∀ p ∈ q.primeFactors, ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 :=
    fun p hp => by rw [Nat.cast_sub (by have := hmem p hp; omega), Nat.cast_one]
  have heq : (∏ p ∈ q.primeFactors, ((p - 1 : ℕ) : ℝ))
      = ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) := Finset.prod_congr rfl hpred
  have hcast : (Nat.totient q : ℝ) * ∏ p ∈ q.primeFactors, (p : ℝ)
      = (q : ℝ) * ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) := by
    calc (Nat.totient q : ℝ) * ∏ p ∈ q.primeFactors, (p : ℝ)
        = ((Nat.totient q * ∏ p ∈ q.primeFactors, p : ℕ) : ℝ) := by
          rw [Nat.cast_mul, Nat.cast_prod]
      _ = ((q * ∏ p ∈ q.primeFactors, (p - 1) : ℕ) : ℝ) := by
          rw [Nat.totient_mul_prod_primeFactors]
      _ = (q : ℝ) * ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) := by
          rw [Nat.cast_mul, Nat.cast_prod, heq]
  have hmain : (q : ℝ) / (Nat.totient q : ℝ)
      = (∏ p ∈ q.primeFactors, (p : ℝ)) / (∏ p ∈ q.primeFactors, ((p : ℝ) - 1)) := by
    refine (div_eq_div_iff hphi hB).mpr ?_
    calc (q : ℝ) * ∏ p ∈ q.primeFactors, ((p : ℝ) - 1)
        = (Nat.totient q : ℝ) * ∏ p ∈ q.primeFactors, (p : ℝ) := hcast.symm
      _ = (∏ p ∈ q.primeFactors, (p : ℝ)) * (Nat.totient q : ℝ) := by ring
  have hpow : 2 ^ q.primeFactors.card ≤ q := by
    calc 2 ^ q.primeFactors.card = ∏ _ ∈ q.primeFactors, (2 : ℕ) := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ q.primeFactors, p := Finset.prod_le_prod (fun p hp => hmem p hp)
      _ ≤ q := Nat.le_of_dvd hqpos (Nat.prod_primeFactors_dvd q)
  have hlog : (q.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log (q : ℝ) := by
    have h1 : ((2 : ℝ) ^ q.primeFactors.card) ≤ (q : ℝ) := by
      have h1' : ((2 ^ q.primeFactors.card : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hpow
      simpa using h1'
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    exact h2
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hcard : (q.primeFactors.card : ℝ) ≤ Real.log (q : ℝ) / Real.log 2 :=
    (le_div_iff₀ hlog2).mpr hlog
  calc (q : ℝ) / (Nat.totient q : ℝ)
      = (∏ p ∈ q.primeFactors, (p : ℝ)) / (∏ p ∈ q.primeFactors, ((p : ℝ) - 1)) := hmain
    _ = ∏ p ∈ q.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
        rw [Finset.prod_div_distrib]
    _ ≤ (q.primeFactors.card : ℝ) + 1 := prod_ratio_le_card_add_one q.primeFactors hmem
    _ ≤ 1 + Real.log q / Real.log 2 := by linarith

theorem sum_vonMangoldt_not_coprime_le (q X : ℕ) (hq : 0 < q) (hX : 0 < X) :
    (∑ n ∈ (Finset.range (X + 1)).filter (fun n => ¬n.Coprime q), vonMangoldt n) ≤
      (q.primeFactors.card : ℝ) * Real.log (X : ℝ) := by
  classical
  let bad := (Finset.range (X + 1)).filter (fun n => ¬n.Coprime q)
  let powers := bad.filter IsPrimePow
  have hsupport : ∑ n ∈ powers, vonMangoldt n = ∑ n ∈ bad, vonMangoldt n := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro n hn hn'
    exact vonMangoldt_eq_zero_iff.mpr
      (fun hpow => hn' (Finset.mem_filter.mpr ⟨hn, hpow⟩))
  have hinfo {n : ℕ} (hn : n ∈ powers) :
      n ≤ X ∧ ¬n.Coprime q ∧ IsPrimePow n := by
    obtain ⟨hbad, hp⟩ := Finset.mem_filter.mp hn
    obtain ⟨hrange, hnc⟩ := Finset.mem_filter.mp hbad
    exact ⟨Nat.le_of_lt_succ (Finset.mem_range.mp hrange), hnc, hp⟩
  have hmaps : ∀ n ∈ powers, n.minFac ∈ q.primeFactors := by
    intro n hn
    obtain ⟨_, hnc, hpow⟩ := hinfo hn
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hpow
    rw [hp.pow_minFac hk.ne']
    apply hp.mem_primeFactors _ hq.ne'
    by_contra hnd
    exact hnc ((Nat.coprime_pow_left_iff hk p q).2 (hp.coprime_iff_not_dvd.mpr hnd))
  have hfiber (p : ℕ) (hpq : p ∈ q.primeFactors) :
      (∑ n ∈ powers.filter (fun n => n.minFac = p), vonMangoldt n) ≤
        Real.log (X : ℝ) := by
    have hp : Nat.Prime p := Nat.prime_of_mem_primeFactors hpq
    have hsub : powers.filter (fun n => n.minFac = p) ⊆ (p ^ Nat.log p X).divisors := by
      intro n hn
      obtain ⟨hn', hmin⟩ := Finset.mem_filter.mp hn
      obtain ⟨hnX, _, hpow⟩ := hinfo hn'
      obtain ⟨k, _, _, heq⟩ := (isPrimePow_nat_iff_bounded_log_minFac n).mp hpow
      rw [hmin] at heq
      have hk : k ≤ Nat.log p X := (Nat.le_log_iff_pow_le hp.one_lt hX.ne').2
        (heq ▸ hnX)
      apply Nat.mem_divisors.mpr
      refine ⟨?_, pow_ne_zero _ hp.ne_zero⟩
      rw [heq]
      exact pow_dvd_pow p hk
    calc
      _ ≤ ∑ n ∈ (p ^ Nat.log p X).divisors, vonMangoldt n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => vonMangoldt_nonneg)
      _ = Real.log ((p ^ Nat.log p X : ℕ) : ℝ) := vonMangoldt_sum
      _ ≤ _ := Real.log_le_log (by exact_mod_cast pow_pos hp.pos (Nat.log p X))
        (by exact_mod_cast Nat.pow_log_le_self p hX.ne')
  calc
    _ = ∑ n ∈ powers, vonMangoldt n := hsupport.symm
    _ = ∑ p ∈ q.primeFactors, ∑ n ∈ powers.filter (fun n => n.minFac = p),
          vonMangoldt n := (Finset.sum_fiberwise_of_maps_to hmaps (fun n => vonMangoldt n)).symm
    _ ≤ ∑ _p ∈ q.primeFactors, Real.log (X : ℝ) := Finset.sum_le_sum hfiber
    _ = _ := by simp [nsmul_eq_mul]

/-- The total contribution of noncoprime terms is bounded by a product of
two logarithms, uniformly in the modulus and cutoff. -/
theorem sum_vonMangoldt_not_coprime_le_logs (q X : ℕ) (hq : 0 < q) (hX : 0 < X) :
    (∑ n ∈ (Finset.range (X + 1)).filter (fun n => ¬n.Coprime q), vonMangoldt n) ≤
      (Real.log (q : ℝ) / Real.log 2) * Real.log (X : ℝ) := by
  have hpow : (2 : ℕ) ^ q.primeFactors.card ≤ q := by
    calc
      _ = ∏ _p ∈ q.primeFactors, (2 : ℕ) := by simp
      _ ≤ ∏ p ∈ q.primeFactors, p :=
        Finset.prod_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
      _ ≤ q := Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)
  have hreal : (2 : ℝ) ^ q.primeFactors.card ≤ (q : ℝ) := by exact_mod_cast hpow
  have hcard : (q.primeFactors.card : ℝ) ≤ Real.log (q : ℝ) / Real.log 2 := by
    apply (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).2
    simpa only [Real.log_pow] using Real.log_le_log (by positivity) hreal
  exact (sum_vonMangoldt_not_coprime_le q X hq hX).trans
    (mul_le_mul_of_nonneg_right hcard
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ X from hX))))

end LinnikK3Outside
