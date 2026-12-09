import Mathlib
import Main
import Conjectures.Goldbach.LinnikK3GrhModelAndPairEnergy
import Conjectures.Goldbach.LinnikK3EhOnly.OutsideL2Mass

open scoped BigOperators

private noncomputable def ePhase (t : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

private lemma ePhase_add (x y : ℝ) : ePhase (x + y) = ePhase x * ePhase y := by
  unfold ePhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma ePhase_norm (t : ℝ) : ‖ePhase t‖ = 1 := by
  unfold ePhase
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * t)

private lemma continuous_ePhase : Continuous ePhase := by
  unfold ePhase
  fun_prop

private lemma integral_ePhase_int (m : ℤ) :
    intervalIntegral (fun α : ℝ => ePhase ((m : ℝ) * α)) 0 1 MeasureTheory.volume =
      if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp [ePhase]
  · simp only [hm, ↓reduceIte]
    set c : ℂ := ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I
    have hc : c ≠ 0 := by
      have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
      have hreal : (2 * Real.pi * (m : ℝ) : ℝ) ≠ 0 := by
        exact mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hmR
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hreal) Complex.I_ne_zero
    have hfun : (fun α : ℝ => ePhase ((m : ℝ) * α)) =
        fun α : ℝ => Complex.exp (c * (α : ℂ)) := by
      funext α
      unfold ePhase
      congr 1
      simp only [c]
      push_cast
      ring
    rw [hfun]
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun α : ℝ => Complex.exp (c * (α : ℂ)) / c)
          (Complex.exp (c * (x : ℂ))) x := by
      intro x _
      have h1 : HasDerivAt (fun α : ℝ => (α : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
      have h2 : HasDerivAt (fun α : ℝ => c * (α : ℂ)) (c * 1) x := h1.const_mul c
      have h3 : HasDerivAt (fun α : ℝ => Complex.exp (c * (α : ℂ)))
          (Complex.exp (c * (x : ℂ)) * (c * 1)) x := h2.cexp
      have h4 := h3.div_const c
      simpa [mul_assoc, div_eq_mul_inv, mul_inv_cancel₀ hc] using h4
    have hint : IntervalIntegrable (fun α : ℝ => Complex.exp (c * (α : ℂ)))
        MeasureTheory.volume 0 1 := by
      exact (Continuous.intervalIntegrable (by fun_prop) 0 1)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hexp : Complex.exp c = 1 := by
      have harg : c = (m : ℂ) * (2 * Real.pi * Complex.I) := by
        simp only [c]
        push_cast
        ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    simp [hexp, div_eq_mul_inv]

private lemma ePhase_six (a b c d e' n : ℕ) (α : ℝ) :
    ePhase ((a : ℝ) * α) * ePhase ((b : ℝ) * α) * ePhase ((c : ℝ) * α) *
    ePhase ((d : ℝ) * α) * ePhase ((e' : ℝ) * α) * ePhase (-(n : ℝ) * α) =
    ePhase (((((d + e' + a + b + c : ℕ) : ℤ) - (n : ℤ) : ℤ) : ℝ) * α) := by
  rw [← ePhase_add, ← ePhase_add, ← ePhase_add, ← ePhase_add, ← ePhase_add]
  congr 1
  push_cast
  ring

private lemma mul_six_comm (x y a b c d e' f : ℂ) :
    a * b * c * (x * d) * (y * e') * f = (x * y) * (a * b * c * d * e' * f) := by
  ring

private lemma expand_integrand (N ℓ : ℕ) (f : ℕ → ℝ) (α : ℝ) :
    (∑ n ∈ Finset.Icc 1 N, (f n : ℂ) * ePhase ((n : ℝ) * α)) ^ 2 *
    (∑ ν ∈ Finset.Icc 1 ℓ, ePhase (((2 ^ ν : ℕ) : ℝ) * α)) ^ 3 *
    ePhase (-(N : ℝ) * α) =
      ∑ ν₁ ∈ Finset.Icc 1 ℓ, ∑ ν₂ ∈ Finset.Icc 1 ℓ, ∑ ν₃ ∈ Finset.Icc 1 ℓ,
        ∑ k₁ ∈ Finset.Icc 1 N, ∑ k₂ ∈ Finset.Icc 1 N,
          ((f k₁ * f k₂ : ℝ) : ℂ) *
            ePhase (((((k₁ + k₂ + 2 ^ ν₁ + 2 ^ ν₂ + 2 ^ ν₃ : ℕ) : ℤ) - (N : ℤ) : ℤ) : ℝ) * α) := by
  set F : ℂ := ∑ n ∈ Finset.Icc 1 N, (f n : ℂ) * ePhase ((n : ℝ) * α)
  set Z : ℂ := ∑ ν ∈ Finset.Icc 1 ℓ, ePhase (((2 ^ ν : ℕ) : ℝ) * α)
  have hpow : F ^ 2 * Z ^ 3 * ePhase (-(N : ℝ) * α) =
      Z * (Z * (Z * (F * (F * ePhase (-(N : ℝ) * α))))) := by ring
  rw [hpow]
  dsimp only [Z, F]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun ν₁ _ => ?_
  rw [← mul_assoc, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ν₂ _ => ?_
  rw [← mul_assoc, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ν₃ _ => ?_
  rw [← mul_assoc, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k₁ _ => ?_
  rw [← mul_assoc, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k₂ _ => ?_
  rw [mul_six_comm, ePhase_six, Complex.ofReal_mul]

private lemma circle_method_S_ff (N ℓ : ℕ) (f : ℕ → ℝ)
    (hsmall : ∀ ν ∈ Finset.Icc 1 ℓ, 3 * 2 ^ ν < N) :
    let F : ℝ → ℂ := fun α => ∑ n ∈ Finset.Icc 1 N, (f n : ℂ) * ePhase ((n : ℝ) * α)
    let Z : ℝ → ℂ := fun α => ∑ ν ∈ Finset.Icc 1 ℓ, ePhase (((2 ^ ν : ℕ) : ℝ) * α)
    intervalIntegral (fun α : ℝ => F α ^ 2 * Z α ^ 3 * ePhase (-(N : ℝ) * α))
      0 1 MeasureTheory.volume =
      ((∑ ν₁ ∈ Finset.Icc 1 ℓ, ∑ ν₂ ∈ Finset.Icc 1 ℓ, ∑ ν₃ ∈ Finset.Icc 1 ℓ,
        let M := N - 2 ^ ν₁ - 2 ^ ν₂ - 2 ^ ν₃
        ∑ k ∈ Finset.Icc 1 (M - 1), f k * f (M - k) : ℝ) : ℂ) := by
  intro F Z
  simp_rw [F, Z, expand_integrand N ℓ f]
  have hcont_term : ∀ (c : ℂ) (m : ℤ),
      Continuous (fun α : ℝ => c * ePhase ((m : ℝ) * α)) := by
    intro c m
    exact continuous_const.mul (continuous_ePhase.comp (continuous_const.mul continuous_id))
  rw [intervalIntegral.integral_finsetSum]
  · rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun ν₁ hν₁ => ?_
    rw [intervalIntegral.integral_finsetSum]
    · rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun ν₂ hν₂ => ?_
      rw [intervalIntegral.integral_finsetSum]
      · rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun ν₃ hν₃ => ?_
        rw [intervalIntegral.integral_finsetSum]
        · have hlt : 2 ^ ν₁ + 2 ^ ν₂ + 2 ^ ν₃ < N := by
            have h1 := hsmall ν₁ hν₁
            have h2 := hsmall ν₂ hν₂
            have h3 := hsmall ν₃ hν₃
            omega
          set M := N - 2 ^ ν₁ - 2 ^ ν₂ - 2 ^ ν₃
          have hM_le : M ≤ N := ((Nat.sub_le _ _).trans (Nat.sub_le _ _)).trans (Nat.sub_le _ _)
          have hM_add : M + (2 ^ ν₁ + 2 ^ ν₂ + 2 ^ ν₃) = N := by omega
          have hinner : ∀ k₁ ∈ Finset.Icc 1 N,
              intervalIntegral (fun α : ℝ => ∑ k₂ ∈ Finset.Icc 1 N,
                ((f k₁ * f k₂ : ℝ) : ℂ) *
                  ePhase (((((k₁ + k₂ + 2 ^ ν₁ + 2 ^ ν₂ + 2 ^ ν₃ : ℕ) : ℤ) - (N : ℤ) : ℤ) : ℝ) * α))
                0 1 MeasureTheory.volume =
              if k₁ ∈ Finset.Icc 1 (M - 1) then ((f k₁ * f (M - k₁) : ℝ) : ℂ) else 0 := by
            intro k₁ hk₁
            rw [intervalIntegral.integral_finsetSum]
            · simp_rw [intervalIntegral.integral_const_mul, integral_ePhase_int]
              by_cases hk1M : k₁ ∈ Finset.Icc 1 (M - 1)
              · simp only [hk1M, ↓reduceIte]
                have hmem : M - k₁ ∈ Finset.Icc 1 N := by
                  simp only [Finset.mem_Icc] at hk1M ⊢
                  omega
                rw [Finset.sum_eq_single (M - k₁)]
                · have hzero : (((k₁ + (M - k₁) + 2 ^ ν₁ + 2 ^ ν₂ + 2 ^ ν₃ : ℕ) : ℤ) - (N : ℤ)) = 0 := by
                    simp only [Finset.mem_Icc] at hk1M
                    omega
                  simp only [hzero, ↓reduceIte, mul_one]
                · intro k₂ _ hne
                  have hnz : (((k₁ + k₂ + 2 ^ ν₁ + 2 ^ ν₂ + 2 ^ ν₃ : ℕ) : ℤ) - (N : ℤ)) ≠ 0 := by
                    simp only [Finset.mem_Icc] at hk1M
                    omega
                  simp only [hnz, ↓reduceIte, mul_zero]
                · intro habs; exact absurd hmem habs
              · simp only [hk1M, ↓reduceIte]
                refine Finset.sum_eq_zero fun k₂ hk₂ => ?_
                have hnz : (((k₁ + k₂ + 2 ^ ν₁ + 2 ^ ν₂ + 2 ^ ν₃ : ℕ) : ℤ) - (N : ℤ)) ≠ 0 := by
                  simp only [Finset.mem_Icc] at hk₁ hk₂ hk1M
                  omega
                simp only [hnz, ↓reduceIte, mul_zero]
            · intro k₂ _; exact (hcont_term _ _).intervalIntegrable 0 1
          rw [Finset.sum_congr rfl hinner]
          rw [← Finset.sum_filter]
          have hsub : (Finset.Icc 1 N).filter (fun k₁ => k₁ ∈ Finset.Icc 1 (M - 1)) = Finset.Icc 1 (M - 1) := by
            ext k₁
            simp only [Finset.mem_filter, Finset.mem_Icc]
            omega
          rw [hsub, Complex.ofReal_sum]
        · intro k₁ _
          exact (continuous_finsetSum _ fun k₂ _ => hcont_term _ _).intervalIntegrable 0 1
      · intro ν₃ _
        exact (continuous_finsetSum _ fun k₁ _ =>
          continuous_finsetSum _ fun k₂ _ => hcont_term _ _).intervalIntegrable 0 1
    · intro ν₂ _
      exact (continuous_finsetSum _ fun ν₃ _ =>
        continuous_finsetSum _ fun k₁ _ =>
          continuous_finsetSum _ fun k₂ _ => hcont_term _ _).intervalIntegrable 0 1
  · intro ν₁ _
    exact (continuous_finsetSum _ fun ν₂ _ =>
      continuous_finsetSum _ fun ν₃ _ =>
        continuous_finsetSum _ fun k₁ _ =>
          continuous_finsetSum _ fun k₂ _ => hcont_term _ _).intervalIntegrable 0 1

private lemma S_fg_symm (M : ℕ) (f g : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 (M - 1), g k * f (M - k) =
      ∑ k ∈ Finset.Icc 1 (M - 1), f k * g (M - k) := by
  refine Finset.sum_bij (fun k _ => M - k) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    omega
  · intro k₁ hk₁ k₂ hk₂ h
    simp only [Finset.mem_Icc] at hk₁ hk₂
    omega
  · intro b hb
    refine ⟨M - b, ?_, ?_⟩
    · simp only [Finset.mem_Icc] at hb ⊢
      omega
    · simp only [Finset.mem_Icc] at hb
      omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    have hsub : M - (M - k) = k := by omega
    rw [hsub, mul_comm]

private lemma card_proper_prime_powers (N : ℕ) :
    ((Finset.Icc 1 N).filter (fun k => IsPrimePow k ∧ ¬Nat.Prime k)).card ≤
      Nat.sqrt N * Nat.log 2 N := by
  let S := (Finset.Icc 1 (Nat.sqrt N) ×ˢ Finset.Icc 2 (Nat.log 2 N)).image (fun pa => pa.1 ^ pa.2)
  have hsub : (Finset.Icc 1 N).filter (fun k => IsPrimePow k ∧ ¬Nat.Prime k) ⊆ S := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk
    obtain ⟨⟨hk1, hkN⟩, hpp, hnp⟩ := hk
    obtain ⟨p, a, hp, ha, rfl⟩ := (isPrimePow_nat_iff k).mp hpp
    have hp_prime : Nat.Prime p := hp
    have ha2 : 2 ≤ a := by
      by_contra hlt
      have ha1 : a = 1 := by omega
      subst ha1
      exact hnp (by simpa using hp_prime)
    have hp_sq : p * p ≤ N := by
      calc p * p = p ^ 2 := (sq p).symm
        _ ≤ p ^ a := Nat.pow_le_pow_right hp_prime.pos ha2
        _ ≤ N := hkN
    have hp_le : p ≤ Nat.sqrt N := Nat.le_sqrt.mpr hp_sq
    have ha_le : a ≤ Nat.log 2 N := by
      refine Nat.le_log_of_pow_le (by norm_num) ?_
      calc 2 ^ a ≤ p ^ a := Nat.pow_le_pow_left hp_prime.two_le a
        _ ≤ N := hkN
    refine Finset.mem_image.mpr ⟨(p, a), ?_, rfl⟩
    simp only [Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨hp_prime.one_le, hp_le⟩, ⟨ha2, ha_le⟩⟩
  calc ((Finset.Icc 1 N).filter (fun k => IsPrimePow k ∧ ¬Nat.Prime k)).card
      ≤ S.card := Finset.card_le_card hsub
    _ ≤ (Finset.Icc 1 (Nat.sqrt N) ×ˢ Finset.Icc 2 (Nat.log 2 N)).card := Finset.card_image_le
    _ = Nat.sqrt N * (Nat.log 2 N + 1 - 2) := by simp
    _ ≤ Nat.sqrt N * Nat.log 2 N := Nat.mul_le_mul_left _ (by omega)

private lemma prime_pow_error (N M : ℕ) (hMN : M ≤ N) (hN1 : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 (M - 1),
      ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (M - k) -
    ∑ p ∈ (Finset.Icc 1 (M - 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (M - p)),
      Real.log (p : ℝ) * Real.log ((M - p : ℕ) : ℝ)
    ≤ 2 * ((Nat.sqrt N : ℝ) * (Nat.log 2 N : ℝ)) * (Real.log (N : ℝ)) ^ 2 := by
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
  have hΛ_le : ∀ n : ℕ, n ≤ N → ArithmeticFunction.vonMangoldt n ≤ Real.log (N : ℝ) := by
    intro n hn
    by_cases hn0 : n = 0
    · subst hn0; simp [hlogN_nn]
    · exact (ArithmeticFunction.vonMangoldt_le_log (n := n)).trans
        (Real.log_le_log (by positivity) (by exact_mod_cast hn))
  have hprime_eq :
      ∑ p ∈ (Finset.Icc 1 (M - 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (M - p)),
        Real.log (p : ℝ) * Real.log ((M - p : ℕ) : ℝ) =
      ∑ p ∈ (Finset.Icc 1 (M - 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (M - p)),
        ArithmeticFunction.vonMangoldt p * ArithmeticFunction.vonMangoldt (M - p) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [Finset.mem_filter] at hp
    rw [ArithmeticFunction.vonMangoldt_apply_prime hp.2.1,
      ArithmeticFunction.vonMangoldt_apply_prime hp.2.2]
  rw [hprime_eq]
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (M - 1))
    (fun p => Nat.Prime p ∧ Nat.Prime (M - p))
    (fun k => ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (M - k))).symm
  have hdiff :
      ∑ k ∈ Finset.Icc 1 (M - 1),
        ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (M - k) -
      ∑ p ∈ (Finset.Icc 1 (M - 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (M - p)),
        ArithmeticFunction.vonMangoldt p * ArithmeticFunction.vonMangoldt (M - p) =
      ∑ k ∈ (Finset.Icc 1 (M - 1)).filter (fun p => ¬(Nat.Prime p ∧ Nat.Prime (M - p))),
        ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (M - k) := by
    linarith
  rw [hdiff]
  let B₁ := (Finset.Icc 1 (M - 1)).filter (fun k => IsPrimePow k ∧ ¬Nat.Prime k)
  let B₂ := (Finset.Icc 1 (M - 1)).filter (fun k => IsPrimePow (M - k) ∧ ¬Nat.Prime (M - k))
  have hterm_le : ∀ k ∈ (Finset.Icc 1 (M - 1)).filter (fun p => ¬(Nat.Prime p ∧ Nat.Prime (M - p))),
      ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (M - k) ≤
        (if k ∈ B₁ then (Real.log (N : ℝ)) ^ 2 else 0) +
        (if k ∈ B₂ then (Real.log (N : ℝ)) ^ 2 else 0) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk
    have hkN : k ≤ N := by omega
    have hMkN : M - k ≤ N := by omega
    have hprod_le : ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (M - k) ≤
        (Real.log (N : ℝ)) ^ 2 := by
      rw [sq]
      exact mul_le_mul (hΛ_le k hkN) (hΛ_le (M - k) hMkN)
        ArithmeticFunction.vonMangoldt_nonneg hlogN_nn
    by_cases hpp1 : IsPrimePow k
    · by_cases hpp2 : IsPrimePow (M - k)
      · rcases not_and_or.mp hk.2 with hnp1 | hnp2
        · have hmem1 : k ∈ B₁ := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hk.1, hpp1, hnp1⟩
          simp only [hmem1, ↓reduceIte]
          have hnn : 0 ≤ if k ∈ B₂ then (Real.log (N : ℝ)) ^ 2 else 0 := by
            split_ifs <;> positivity
          linarith
        · have hmem2 : k ∈ B₂ := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hk.1, hpp2, hnp2⟩
          simp only [hmem2, ↓reduceIte]
          have hnn : 0 ≤ if k ∈ B₁ then (Real.log (N : ℝ)) ^ 2 else 0 := by
            split_ifs <;> positivity
          linarith
      · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp2, mul_zero]
        positivity
    · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp1, zero_mul]
      positivity
  have hB₁_card : B₁.card ≤ Nat.sqrt N * Nat.log 2 N := by
    refine (Finset.card_le_card ?_).trans (card_proper_prime_powers N)
    intro k hk
    simp only [B₁, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
    exact ⟨⟨hk.1.1, by omega⟩, hk.2⟩
  have hB₂_card : B₂.card ≤ Nat.sqrt N * Nat.log 2 N := by
    have hinj : B₂.card ≤ ((Finset.Icc 1 N).filter (fun j => IsPrimePow j ∧ ¬Nat.Prime j)).card := by
      refine Finset.card_le_card_of_injOn (fun k => M - k) ?_ ?_
      · intro k hk
        simp only [B₂, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
        exact ⟨⟨by omega, by omega⟩, hk.2⟩
      · intro k₁ hk₁ k₂ hk₂ h
        dsimp only at h
        simp only [B₂, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hk₁ hk₂
        have hk1M : k₁ < M := by omega
        have hk2M : k₂ < M := by omega
        omega
    exact hinj.trans (card_proper_prime_powers N)
  calc ∑ k ∈ (Finset.Icc 1 (M - 1)).filter (fun p => ¬(Nat.Prime p ∧ Nat.Prime (M - p))),
        ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (M - k)
      ≤ ∑ k ∈ (Finset.Icc 1 (M - 1)).filter (fun p => ¬(Nat.Prime p ∧ Nat.Prime (M - p))),
          ((if k ∈ B₁ then (Real.log (N : ℝ)) ^ 2 else 0) +
           (if k ∈ B₂ then (Real.log (N : ℝ)) ^ 2 else 0)) := Finset.sum_le_sum hterm_le
    _ ≤ ∑ k ∈ Finset.Icc 1 (M - 1),
          ((if k ∈ B₁ then (Real.log (N : ℝ)) ^ 2 else 0) +
           (if k ∈ B₂ then (Real.log (N : ℝ)) ^ 2 else 0)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
        intro k _ _; positivity
    _ = (B₁.card : ℝ) * (Real.log (N : ℝ)) ^ 2 + (B₂.card : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
        rw [Finset.sum_add_distrib]
        have h1 : ∑ k ∈ Finset.Icc 1 (M - 1), (if k ∈ B₁ then (Real.log (N : ℝ)) ^ 2 else 0) =
            (B₁.card : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
          rw [← Finset.sum_filter]
          have hsub : (Finset.Icc 1 (M - 1)).filter (fun k => k ∈ B₁) = B₁ := by
            ext k; simp [B₁]
          rw [hsub, Finset.sum_const, nsmul_eq_mul]
        have h2 : ∑ k ∈ Finset.Icc 1 (M - 1), (if k ∈ B₂ then (Real.log (N : ℝ)) ^ 2 else 0) =
            (B₂.card : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
          rw [← Finset.sum_filter]
          have hsub : (Finset.Icc 1 (M - 1)).filter (fun k => k ∈ B₂) = B₂ := by
            ext k; simp [B₂]
          rw [hsub, Finset.sum_const, nsmul_eq_mul]
        rw [h1, h2]
    _ ≤ 2 * ((Nat.sqrt N : ℝ) * (Nat.log 2 N : ℝ)) * (Real.log (N : ℝ)) ^ 2 := by
        have h1' : (B₁.card : ℝ) ≤ (Nat.sqrt N : ℝ) * (Nat.log 2 N : ℝ) := by exact_mod_cast hB₁_card
        have h2' : (B₂.card : ℝ) ≤ (Nat.sqrt N : ℝ) * (Nat.log 2 N : ℝ) := by exact_mod_cast hB₂_card
        nlinarith [sq_nonneg (Real.log (N : ℝ))]

private lemma asymp_bounds :
    ∃ N₃ : ℕ, 64 ≤ N₃ ∧ ∀ N : ℕ, N₃ ≤ N →
      let ℓ : ℕ := ⌊Real.log ((N : ℝ) / (16 * (Real.log (N : ℝ)) ^ 2)) / Real.log 2⌋₊
      1 ≤ ℓ ∧
      (∀ ν ∈ Finset.Icc 1 ℓ, 3 * 2 ^ ν < N) ∧
      2 * ((Nat.sqrt N : ℝ) * (Nat.log 2 N : ℝ)) * (Real.log (N : ℝ)) ^ 2 ≤ (1 / 1000 : ℝ) * (N : ℝ) := by
  have hlog : (fun x : ℝ => Real.log x) =o[Filter.atTop] (fun x : ℝ => x ^ ((1 : ℝ) / 8)) :=
    isLittleO_log_rpow_atTop (by norm_num)
  have hev : ∀ᶠ x : ℝ in Filter.atTop, Real.log x ≤ x ^ ((1 : ℝ) / 8) := by
    filter_upwards [hlog.bound (show (0 : ℝ) < 1 by norm_num), Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
    have hnn : 0 ≤ Real.log x := Real.log_nonneg hx1
    have hpnn : 0 ≤ x ^ ((1 : ℝ) / 8) := Real.rpow_nonneg (by linarith) _
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg hpnn, one_mul] at hx
    exact hx
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp hev
  let N₃ : ℕ := max (max 64 (Nat.ceil X₀)) (4000 ^ 8)
  refine ⟨N₃, le_trans (le_max_left _ _) (le_max_left _ _), fun N hN => ?_⟩
  have hN64 : 64 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNX : X₀ ≤ (N : ℝ) := by
    have : Nat.ceil X₀ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
    exact (Nat.le_ceil X₀).trans (by exact_mod_cast this)
  have hNbig : (4000 : ℝ) ^ 8 ≤ (N : ℝ) := by
    have : 4000 ^ 8 ≤ N := le_trans (le_max_right _ _) hN
    exact_mod_cast this
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlog_le : Real.log (N : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 8) := hX₀ (N : ℝ) hNX
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hlog_ge2 : (2 : ℝ) ≤ Real.log (N : ℝ) := by
    have h64 : Real.exp 2 ≤ (64 : ℝ) := by
      have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      calc Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        _ ≤ 3 * 3 := by nlinarith [Real.exp_pos 1]
        _ ≤ 64 := by norm_num
    have hle : Real.exp 2 ≤ (N : ℝ) := h64.trans (by exact_mod_cast hN64)
    have := Real.log_le_log (Real.exp_pos 2) hle
    simpa [Real.log_exp] using this
  have hpow8 : (4000 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 8) := by
    have h1 : ((4000 : ℝ) ^ (8 : ℕ)) ^ ((1 : ℝ) / 8) ≤ (N : ℝ) ^ ((1 : ℝ) / 8) :=
      Real.rpow_le_rpow (by positivity) hNbig (by norm_num)
    rw [← Real.rpow_natCast (4000 : ℝ) 8, ← Real.rpow_mul (by positivity)] at h1
    norm_num at h1
    exact h1
  have h16log2_le : 16 * (Real.log (N : ℝ)) ^ 2 ≤ (N : ℝ) / 2 := by
    have hsq : (Real.log (N : ℝ)) ^ 2 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
      calc (Real.log (N : ℝ)) ^ 2 ≤ ((N : ℝ) ^ ((1 : ℝ) / 8)) ^ 2 := by nlinarith
        _ = (N : ℝ) ^ ((1 : ℝ) / 4) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
    have hprod : (N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((3 : ℝ) / 4) = (N : ℝ) := by
      rw [← Real.rpow_add hNpos]; norm_num
    have h34 : (32 : ℝ) ≤ (N : ℝ) ^ ((3 : ℝ) / 4) := by
      have h6 : (4000 : ℝ) ^ 6 ≤ ((N : ℝ) ^ ((1 : ℝ) / 8)) ^ 6 :=
        pow_le_pow_left₀ (by norm_num) hpow8 6
      have heq : ((N : ℝ) ^ ((1 : ℝ) / 8)) ^ 6 = (N : ℝ) ^ ((3 : ℝ) / 4) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
      rw [heq] at h6
      linarith [show (32 : ℝ) ≤ (4000 : ℝ) ^ 6 by norm_num]
    have hnn14 : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_nonneg hNpos.le _
    nlinarith
  have hdiv_ge2 : (2 : ℝ) ≤ (N : ℝ) / (16 * (Real.log (N : ℝ)) ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  set ℓ : ℕ := ⌊Real.log ((N : ℝ) / (16 * (Real.log (N : ℝ)) ^ 2)) / Real.log 2⌋₊
  have hℓ1 : 1 ≤ ℓ := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1 : (1 : ℝ) ≤ Real.log ((N : ℝ) / (16 * (Real.log (N : ℝ)) ^ 2)) / Real.log 2 := by
      rw [le_div_iff₀ hlog2_pos, one_mul]
      exact Real.log_le_log (by norm_num) hdiv_ge2
    exact Nat.le_floor h1
  have hsmall : ∀ ν ∈ Finset.Icc 1 ℓ, 3 * 2 ^ ν < N := by
    intro ν hν
    simp only [Finset.mem_Icc] at hν
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hℓ_le : (ℓ : ℝ) ≤ Real.log ((N : ℝ) / (16 * (Real.log (N : ℝ)) ^ 2)) / Real.log 2 :=
      Nat.floor_le (by
        have h1 : (1 : ℝ) ≤ Real.log ((N : ℝ) / (16 * (Real.log (N : ℝ)) ^ 2)) / Real.log 2 := by
          rw [le_div_iff₀ hlog2_pos, one_mul]
          exact Real.log_le_log (by norm_num) hdiv_ge2
        linarith)
    have hν_le : (ν : ℝ) * Real.log 2 ≤ Real.log ((N : ℝ) / (16 * (Real.log (N : ℝ)) ^ 2)) := by
      have hνℓ : (ν : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hν.2
      have := (le_div_iff₀ hlog2_pos).mp (hνℓ.trans hℓ_le)
      exact this
    have hexp_le : (2 : ℝ) ^ ν ≤ (N : ℝ) / (16 * (Real.log (N : ℝ)) ^ 2) := by
      have h2eq : (2 : ℝ) ^ ν = Real.exp ((ν : ℝ) * Real.log 2) := by
        rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
      rw [h2eq]
      calc Real.exp ((ν : ℝ) * Real.log 2)
          ≤ Real.exp (Real.log ((N : ℝ) / (16 * (Real.log (N : ℝ)) ^ 2))) := Real.exp_le_exp.mpr hν_le
        _ = (N : ℝ) / (16 * (Real.log (N : ℝ)) ^ 2) := Real.exp_log (by positivity)
    have h16_ge : (16 : ℝ) ≤ 16 * (Real.log (N : ℝ)) ^ 2 := by nlinarith
    have hlt_real : (3 * 2 ^ ν : ℝ) < (N : ℝ) := by
      have hdiv_le : (N : ℝ) / (16 * (Real.log (N : ℝ)) ^ 2) ≤ (N : ℝ) / 16 := by
        exact div_le_div_of_nonneg_left hNpos.le (by norm_num) h16_ge
      linarith
    exact_mod_cast hlt_real
  have herr : 2 * ((Nat.sqrt N : ℝ) * (Nat.log 2 N : ℝ)) * (Real.log (N : ℝ)) ^ 2 ≤
      (1 / 1000 : ℝ) * (N : ℝ) := by
    have hsqrt_le : (Nat.sqrt N : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]
      have hsq : (Nat.sqrt N : ℝ) ^ 2 ≤ (N : ℝ) := by
        have := Nat.sqrt_le N
        rw [sq]
        exact_mod_cast this
      exact (Real.le_sqrt (by positivity) hNpos.le).mpr hsq
    have hlog2_le : (Nat.log 2 N : ℝ) ≤ 2 * Real.log (N : ℝ) := by
      have h2pow : (2 : ℝ) ^ (Nat.log 2 N) ≤ (N : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
      have h1 : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
        have := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (Nat.log 2 N)) h2pow
        simpa [Real.log_pow] using this
      have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      nlinarith
    have hlog3_le : (Real.log (N : ℝ)) ^ 3 ≤ (N : ℝ) ^ ((3 : ℝ) / 8) := by
      calc (Real.log (N : ℝ)) ^ 3 ≤ ((N : ℝ) ^ ((1 : ℝ) / 8)) ^ 3 :=
            pow_le_pow_left₀ hlog_pos.le hlog_le 3
        _ = (N : ℝ) ^ ((3 : ℝ) / 8) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
    have hprod78 : (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((3 : ℝ) / 8) = (N : ℝ) ^ ((7 : ℝ) / 8) := by
      rw [← Real.rpow_add hNpos]; norm_num
    have hprodN : (N : ℝ) ^ ((7 : ℝ) / 8) * (N : ℝ) ^ ((1 : ℝ) / 8) = (N : ℝ) := by
      rw [← Real.rpow_add hNpos]; norm_num
    have h78_nn : 0 ≤ (N : ℝ) ^ ((7 : ℝ) / 8) := Real.rpow_nonneg hNpos.le _
    have hstep1 : 2 * ((Nat.sqrt N : ℝ) * (Nat.log 2 N : ℝ)) * (Real.log (N : ℝ)) ^ 2 ≤
        4 * (N : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (N : ℝ)) ^ 3 := by
      have h1 : (Nat.sqrt N : ℝ) * (Nat.log 2 N : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) * (2 * Real.log (N : ℝ)) :=
        mul_le_mul hsqrt_le hlog2_le (by positivity) (by positivity)
      nlinarith [sq_nonneg (Real.log (N : ℝ))]
    have hstep2 : 4 * (N : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (N : ℝ)) ^ 3 ≤ 4 * (N : ℝ) ^ ((7 : ℝ) / 8) := by
      have h1 : (N : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (N : ℝ)) ^ 3 ≤
          (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((3 : ℝ) / 8) :=
        mul_le_mul_of_nonneg_left hlog3_le (Real.rpow_nonneg hNpos.le _)
      linarith [hprod78]
    have hstep3 : 4 * (N : ℝ) ^ ((7 : ℝ) / 8) ≤ (1 / 1000 : ℝ) * (N : ℝ) := by
      nlinarith
    linarith
  exact ⟨hℓ1, hsmall, herr⟩

theorem Conjectures.Goldbach.LinnikK3EhOnly :
    (∀ θ A : ℝ, 0 < θ → θ < 1 → 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X → ∀ a : ℕ → ℕ, (∀ d : ℕ, 1 ≤ d → Nat.Coprime (a d) d) → Finset.sum (Finset.Icc 1 ⌊(X : ℝ) ^ θ⌋₊) (fun d => |((((Finset.Icc 1 X).filter (fun p => Nat.Prime p ∧ p % d = a d % d)).card : ℝ) - (((Finset.Icc 1 X).filter Nat.Prime).card : ℝ) / (Nat.totient d : ℝ))|) ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ A) → ∃ N₀ : ℕ, 64 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N → let ℓ : ℕ := ⌊Real.log ((N : ℝ) / (16 * (Real.log (N : ℝ)) ^ 2)) / Real.log 2⌋₊; ((3 / 100 : ℝ) * (N : ℝ) * (ℓ : ℝ) ^ 3 ≤ Finset.sum (Finset.Icc 1 ℓ) (fun ν₁ => Finset.sum (Finset.Icc 1 ℓ) (fun ν₂ => Finset.sum (Finset.Icc 1 ℓ) (fun ν₃ => let M := N - 2 ^ ν₁ - 2 ^ ν₂ - 2 ^ ν₃; Finset.sum ((Finset.Icc 1 (M - 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (M - p))) (fun p => Real.log (p : ℝ) * Real.log ((M - p : ℕ) : ℝ)))))) ∧ (∃ p₁ p₂ ν₁ ν₂ ν₃ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ 1 ≤ ν₁ ∧ 1 ≤ ν₂ ∧ 1 ≤ ν₃ ∧ p₁ + p₂ + 2 ^ ν₁ + 2 ^ ν₂ + 2 ^ ν₃ = N) := by
  intro hEH
  have hGRH :
      ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
        0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2 :=
    fun Q _ χ s h0 h1 hz => LFunction_eq_zero_re Q χ s h0 h1 hz
  obtain ⟨N₁, hN₁_64, hModel⟩ :=
    Conjectures.Goldbach.LinnikK3GrhModelAndPairEnergy hGRH hEH (1 / 10000 : ℝ) (by norm_num)
  obtain ⟨N₂, hN₂_64, hOut⟩ :=
    Conjectures.Goldbach.LinnikK3EhOnly.BundledOutside.main_outside_l2_mass
      hGRH (1 / 10000 : ℝ) (by norm_num)
  obtain ⟨N₃, hN₃_64, hAsymp⟩ := asymp_bounds
  refine ⟨max N₁ (max N₂ N₃), le_trans hN₁_64 (le_max_left _ _), fun N hN hEven => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN3 : N₃ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hN64 : 64 ≤ N := le_trans hN₁_64 hN1
  have ⟨hℓ1, hsmall, herr⟩ := hAsymp N hN3
  have ⟨hS_gg, hS_fg, hPair⟩ := hModel N hN1 hEven
  have hOutN := hOut N hN2 hEven
  dsimp only at hS_gg hS_fg hPair hOutN hℓ1 hsmall herr ⊢
  set ℓ : ℕ := ⌊Real.log ((N : ℝ) / (16 * (Real.log (N : ℝ)) ^ 2)) / Real.log 2⌋₊
  set R₂ : ℕ := ⌊((N / 2 : ℕ) : ℝ) ^ (4999 / 10000 : ℝ)⌋₊
  set c_ram : ℕ → ℕ → ℤ := fun q n =>
    Finset.sum (Nat.divisors (Nat.gcd q n)) (fun d => (d : ℤ) * (ArithmeticFunction.moebius (q / d) : ℤ))
  set g₂ : ℕ → ℝ := fun n =>
    Finset.sum (Finset.Icc 1 R₂)
      (fun q => ((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) * (c_ram q n : ℝ))
  set f₂ : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n - g₂ n
  set F₂ : ℝ → ℂ := fun α =>
    Finset.sum (Finset.Icc 1 N) (fun n => (f₂ n : ℂ) * ePhase ((n : ℝ) * α))
  set z : ℝ → ℂ := fun α =>
    ((ℓ : ℝ) : ℂ)⁻¹ * Finset.sum (Finset.Icc 1 ℓ) (fun ν => ePhase (((2 ^ ν : ℕ) : ℝ) * α))
  set S_gg : ℝ :=
    ∑ ν₁ ∈ Finset.Icc 1 ℓ, ∑ ν₂ ∈ Finset.Icc 1 ℓ, ∑ ν₃ ∈ Finset.Icc 1 ℓ,
      let M := N - 2 ^ ν₁ - 2 ^ ν₂ - 2 ^ ν₃
      ∑ k ∈ Finset.Icc 1 (M - 1), g₂ k * g₂ (M - k)
  set S_fg : ℝ :=
    ∑ ν₁ ∈ Finset.Icc 1 ℓ, ∑ ν₂ ∈ Finset.Icc 1 ℓ, ∑ ν₃ ∈ Finset.Icc 1 ℓ,
      let M := N - 2 ^ ν₁ - 2 ^ ν₂ - 2 ^ ν₃
      ∑ k ∈ Finset.Icc 1 (M - 1), f₂ k * g₂ (M - k)
  set S_ff : ℝ :=
    ∑ ν₁ ∈ Finset.Icc 1 ℓ, ∑ ν₂ ∈ Finset.Icc 1 ℓ, ∑ ν₃ ∈ Finset.Icc 1 ℓ,
      let M := N - 2 ^ ν₁ - 2 ^ ν₂ - 2 ^ ν₃
      ∑ k ∈ Finset.Icc 1 (M - 1), f₂ k * f₂ (M - k)
  set S_Λ : ℝ :=
    ∑ ν₁ ∈ Finset.Icc 1 ℓ, ∑ ν₂ ∈ Finset.Icc 1 ℓ, ∑ ν₃ ∈ Finset.Icc 1 ℓ,
      let M := N - 2 ^ ν₁ - 2 ^ ν₂ - 2 ^ ν₃
      ∑ k ∈ Finset.Icc 1 (M - 1),
        ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (M - k)
  set S_prime : ℝ :=
    ∑ ν₁ ∈ Finset.Icc 1 ℓ, ∑ ν₂ ∈ Finset.Icc 1 ℓ, ∑ ν₃ ∈ Finset.Icc 1 ℓ,
      let M := N - 2 ^ ν₁ - 2 ^ ν₂ - 2 ^ ν₃
      ∑ p ∈ (Finset.Icc 1 (M - 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (M - p)),
        Real.log (p : ℝ) * Real.log ((M - p : ℕ) : ℝ)
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (show 0 < ℓ by omega)
  have hz_le1 : ∀ α : ℝ, ‖z α‖ ≤ 1 := by
    intro α
    simp only [z, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hℓpos.le]
    have hsum : ‖∑ ν ∈ Finset.Icc 1 ℓ, ePhase (((2 ^ ν : ℕ) : ℝ) * α)‖ ≤ (ℓ : ℝ) := by
      calc ‖∑ ν ∈ Finset.Icc 1 ℓ, ePhase (((2 ^ ν : ℕ) : ℝ) * α)‖
          ≤ ∑ ν ∈ Finset.Icc 1 ℓ, ‖ePhase (((2 ^ ν : ℕ) : ℝ) * α)‖ := norm_sum_le _ _
        _ = (ℓ : ℝ) := by simp [ePhase_norm]
    calc (ℓ : ℝ)⁻¹ * ‖∑ ν ∈ Finset.Icc 1 ℓ, ePhase (((2 ^ ν : ℕ) : ℝ) * α)‖
        ≤ (ℓ : ℝ)⁻¹ * (ℓ : ℝ) := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hℓpos.le)
      _ = 1 := inv_mul_cancel₀ hℓpos.ne'
  have hcontF : Continuous F₂ := by
    unfold F₂
    exact continuous_finsetSum _ fun _ _ =>
      continuous_const.mul (continuous_ePhase.comp (continuous_const.mul continuous_id))
  have hcontZ : Continuous z := by
    unfold z
    exact continuous_const.mul
      (continuous_finsetSum _ fun _ _ => continuous_ePhase.comp (continuous_const.mul continuous_id))
  have hS_ff_int :
      intervalIntegral (fun α : ℝ => F₂ α ^ 2 * z α ^ 3 * ePhase (-(N : ℝ) * α))
        0 1 MeasureTheory.volume = ((ℓ : ℝ) : ℂ)⁻¹ ^ 3 * (S_ff : ℂ) := by
    have hcm := circle_method_S_ff N ℓ f₂ hsmall
    dsimp only at hcm
    have hZ_eq : ∀ α : ℝ,
        F₂ α ^ 2 * z α ^ 3 * ePhase (-(N : ℝ) * α) =
        ((ℓ : ℝ) : ℂ)⁻¹ ^ 3 *
          (F₂ α ^ 2 * (∑ ν ∈ Finset.Icc 1 ℓ, ePhase (((2 ^ ν : ℕ) : ℝ) * α)) ^ 3 *
            ePhase (-(N : ℝ) * α)) := by
      intro α
      simp only [z]
      ring
    simp_rw [hZ_eq]
    rw [intervalIntegral.integral_const_mul, hcm]
  have hS_ff_abs : |S_ff| ≤ (ℓ : ℝ) ^ 3 *
      intervalIntegral (fun α : ℝ => ‖F₂ α‖ ^ 2 * ‖z α‖ ^ 3) 0 1 MeasureTheory.volume := by
    have hnorm : ‖((ℓ : ℝ) : ℂ)⁻¹ ^ 3 * (S_ff : ℂ)‖ ≤
        intervalIntegral (fun α : ℝ => ‖F₂ α ^ 2 * z α ^ 3 * ePhase (-(N : ℝ) * α)‖)
          0 1 MeasureTheory.volume := by
      rw [← hS_ff_int]
      exact intervalIntegral.norm_integral_le_integral_norm (by norm_num)
    have hnorm_lhs : ‖((ℓ : ℝ) : ℂ)⁻¹ ^ 3 * (S_ff : ℂ)‖ = (ℓ : ℝ)⁻¹ ^ 3 * |S_ff| := by
      rw [norm_mul, norm_pow, norm_inv, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hℓpos.le, Real.norm_eq_abs]
    have hnorm_integrand : ∀ α : ℝ,
        ‖F₂ α ^ 2 * z α ^ 3 * ePhase (-(N : ℝ) * α)‖ = ‖F₂ α‖ ^ 2 * ‖z α‖ ^ 3 := by
      intro α
      rw [norm_mul, norm_mul, norm_pow, norm_pow, ePhase_norm, mul_one]
    rw [hnorm_lhs] at hnorm
    simp_rw [hnorm_integrand] at hnorm
    have hmul := mul_le_mul_of_nonneg_left hnorm (pow_nonneg hℓpos.le 3)
    have hcancel : (ℓ : ℝ) ^ 3 * ((ℓ : ℝ)⁻¹ ^ 3 * |S_ff|) = |S_ff| := by
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hℓpos.ne', one_pow, one_mul]
    linarith
  have hsplit_int :
      intervalIntegral (fun α : ℝ => ‖F₂ α‖ ^ 2 * ‖z α‖ ^ 3) 0 1 MeasureTheory.volume ≤
      (5901 / 10000 : ℝ) *
        intervalIntegral (fun α : ℝ => ‖F₂ α‖ ^ 2 * ‖z α‖ ^ 2) 0 1 MeasureTheory.volume +
      intervalIntegral (fun α : ℝ => if (5901 / 10000 : ℝ) < ‖z α‖ then ‖F₂ α‖ ^ 2 else 0)
        0 1 MeasureTheory.volume := by
    have hpt : ∀ α : ℝ, ‖F₂ α‖ ^ 2 * ‖z α‖ ^ 3 ≤
        (5901 / 10000 : ℝ) * (‖F₂ α‖ ^ 2 * ‖z α‖ ^ 2) +
        (if (5901 / 10000 : ℝ) < ‖z α‖ then ‖F₂ α‖ ^ 2 else 0) := by
      intro α
      by_cases hgt : (5901 / 10000 : ℝ) < ‖z α‖
      · simp only [hgt, ↓reduceIte]
        have hz1 : ‖z α‖ ≤ 1 := hz_le1 α
        have hz3 : ‖z α‖ ^ 3 ≤ 1 := by
          calc ‖z α‖ ^ 3 ≤ (1 : ℝ) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hz1 3
            _ = 1 := one_pow 3
        have h1 : ‖F₂ α‖ ^ 2 * ‖z α‖ ^ 3 ≤ ‖F₂ α‖ ^ 2 := by
          nlinarith [sq_nonneg ‖F₂ α‖]
        have h2 : 0 ≤ (5901 / 10000 : ℝ) * (‖F₂ α‖ ^ 2 * ‖z α‖ ^ 2) := by positivity
        linarith
      · simp only [hgt, ↓reduceIte, add_zero]
        have hle : ‖z α‖ ≤ (5901 / 10000 : ℝ) := not_lt.mp hgt
        have h3 : ‖z α‖ ^ 3 = ‖z α‖ ^ 2 * ‖z α‖ := by ring
        have hprod_nn : 0 ≤ ‖F₂ α‖ ^ 2 * ‖z α‖ ^ 2 := by positivity
        rw [h3]
        nlinarith
    have hint1 : IntervalIntegrable (fun α : ℝ => ‖F₂ α‖ ^ 2 * ‖z α‖ ^ 3) MeasureTheory.volume 0 1 :=
      Continuous.intervalIntegrable ((hcontF.norm.pow 2).mul (hcontZ.norm.pow 3)) 0 1
    have hint2 : IntervalIntegrable (fun α : ℝ => (5901 / 10000 : ℝ) * (‖F₂ α‖ ^ 2 * ‖z α‖ ^ 2))
        MeasureTheory.volume 0 1 :=
      Continuous.intervalIntegrable (continuous_const.mul ((hcontF.norm.pow 2).mul (hcontZ.norm.pow 2))) 0 1
    have hmeas : MeasurableSet {α : ℝ | (5901 / 10000 : ℝ) < ‖z α‖} :=
      (isOpen_lt continuous_const hcontZ.norm).measurableSet
    have hint3 : IntervalIntegrable
        (fun α : ℝ => if (5901 / 10000 : ℝ) < ‖z α‖ then ‖F₂ α‖ ^ 2 else 0)
        MeasureTheory.volume 0 1 := by
      have hind : (fun α : ℝ => if (5901 / 10000 : ℝ) < ‖z α‖ then ‖F₂ α‖ ^ 2 else 0) =
          Set.indicator {α : ℝ | (5901 / 10000 : ℝ) < ‖z α‖} (fun α : ℝ => ‖F₂ α‖ ^ 2) := by
        funext α; simp [Set.indicator]
      rw [hind]
      have hbase : IntervalIntegrable (fun α : ℝ => ‖F₂ α‖ ^ 2) MeasureTheory.volume 0 1 :=
        Continuous.intervalIntegrable (hcontF.norm.pow 2) 0 1
      exact ⟨hbase.1.indicator hmeas, hbase.2.indicator hmeas⟩
    have hmono := intervalIntegral.integral_mono (by norm_num : (0 : ℝ) ≤ 1) hint1 (hint2.add hint3) hpt
    rw [intervalIntegral.integral_add hint2 hint3, intervalIntegral.integral_const_mul] at hmono
    exact hmono
  have hPair' :
      intervalIntegral (fun α : ℝ => ‖F₂ α‖ ^ 2 * ‖z α‖ ^ 2) 0 1 MeasureTheory.volume ≤
      (1463 / 1000 + (1 / 10000 : ℝ)) * (2 * (N : ℝ)) := by
    simpa only [F₂, z, ePhase, f₂, g₂, c_ram, R₂, ℓ] using hPair
  have hOutN' :
      intervalIntegral (fun α : ℝ => if (5901 / 10000 : ℝ) < ‖z α‖ then ‖F₂ α‖ ^ 2 else 0)
        0 1 MeasureTheory.volume ≤ (1 / 10000 : ℝ) * (N : ℝ) := by
    simpa only [F₂, z, ePhase, f₂, g₂, c_ram, R₂, ℓ] using hOutN
  have hS_ff_bound : |S_ff| ≤ (17269 / 10000 : ℝ) * (N : ℝ) * (ℓ : ℝ) ^ 3 := by
    have h1 : intervalIntegral (fun α : ℝ => ‖F₂ α‖ ^ 2 * ‖z α‖ ^ 3) 0 1 MeasureTheory.volume ≤
        (17269 / 10000 : ℝ) * (N : ℝ) := by
      have hNnn : (0 : ℝ) ≤ (N : ℝ) := by positivity
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg hℓpos.le 3)
    linarith
  have hdecomp : S_Λ = S_gg + 2 * S_fg + S_ff := by
    have hM_eq : ∀ M : ℕ,
        ∑ k ∈ Finset.Icc 1 (M - 1),
          ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (M - k) =
        ∑ k ∈ Finset.Icc 1 (M - 1), g₂ k * g₂ (M - k) +
        2 * ∑ k ∈ Finset.Icc 1 (M - 1), f₂ k * g₂ (M - k) +
        ∑ k ∈ Finset.Icc 1 (M - 1), f₂ k * f₂ (M - k) := by
      intro M
      have hpt : ∀ k ∈ Finset.Icc 1 (M - 1),
          ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (M - k) =
          g₂ k * g₂ (M - k) + f₂ k * g₂ (M - k) + g₂ k * f₂ (M - k) + f₂ k * f₂ (M - k) := by
        intro k _
        simp only [f₂]
        ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib, S_fg_symm M f₂ g₂]
      ring
    simp only [S_Λ, S_gg, S_fg, S_ff]
    simp_rw [hM_eq, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hS_Λ_diff : S_Λ - S_prime ≤ (1 / 1000 : ℝ) * (N : ℝ) * (ℓ : ℝ) ^ 3 := by
    have hsub : S_Λ - S_prime =
        ∑ ν₁ ∈ Finset.Icc 1 ℓ, ∑ ν₂ ∈ Finset.Icc 1 ℓ, ∑ ν₃ ∈ Finset.Icc 1 ℓ,
          let M := N - 2 ^ ν₁ - 2 ^ ν₂ - 2 ^ ν₃
          (∑ k ∈ Finset.Icc 1 (M - 1),
            ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (M - k) -
          ∑ p ∈ (Finset.Icc 1 (M - 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (M - p)),
            Real.log (p : ℝ) * Real.log ((M - p : ℕ) : ℝ)) := by
      simp only [S_Λ, S_prime, ← Finset.sum_sub_distrib]
    rw [hsub]
    have hpt : ∀ ν₁ ∈ Finset.Icc 1 ℓ, ∀ ν₂ ∈ Finset.Icc 1 ℓ, ∀ ν₃ ∈ Finset.Icc 1 ℓ,
        let M := N - 2 ^ ν₁ - 2 ^ ν₂ - 2 ^ ν₃
        (∑ k ∈ Finset.Icc 1 (M - 1),
          ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (M - k) -
        ∑ p ∈ (Finset.Icc 1 (M - 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (M - p)),
          Real.log (p : ℝ) * Real.log ((M - p : ℕ) : ℝ)) ≤ (1 / 1000 : ℝ) * (N : ℝ) := by
      intro ν₁ _ ν₂ _ ν₃ _
      dsimp only
      have hMN : N - 2 ^ ν₁ - 2 ^ ν₂ - 2 ^ ν₃ ≤ N :=
        ((Nat.sub_le _ _).trans (Nat.sub_le _ _)).trans (Nat.sub_le _ _)
      exact (prime_pow_error N (N - 2 ^ ν₁ - 2 ^ ν₂ - 2 ^ ν₃) hMN (by omega)).trans herr
    have hbound_sum :
        ∑ ν₁ ∈ Finset.Icc 1 ℓ, ∑ ν₂ ∈ Finset.Icc 1 ℓ, ∑ ν₃ ∈ Finset.Icc 1 ℓ,
          (∑ k ∈ Finset.Icc 1 ((N - 2 ^ ν₁ - 2 ^ ν₂ - 2 ^ ν₃) - 1),
            ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt ((N - 2 ^ ν₁ - 2 ^ ν₂ - 2 ^ ν₃) - k) -
          ∑ p ∈ (Finset.Icc 1 ((N - 2 ^ ν₁ - 2 ^ ν₂ - 2 ^ ν₃) - 1)).filter
              (fun p => Nat.Prime p ∧ Nat.Prime ((N - 2 ^ ν₁ - 2 ^ ν₂ - 2 ^ ν₃) - p)),
            Real.log (p : ℝ) * Real.log (((N - 2 ^ ν₁ - 2 ^ ν₂ - 2 ^ ν₃) - p : ℕ) : ℝ))
        ≤ ∑ _ν₁ ∈ Finset.Icc 1 ℓ, ∑ _ν₂ ∈ Finset.Icc 1 ℓ, ∑ _ν₃ ∈ Finset.Icc 1 ℓ,
            ((1 / 1000 : ℝ) * (N : ℝ)) := by
      refine Finset.sum_le_sum fun ν₁ h₁ => Finset.sum_le_sum fun ν₂ h₂ =>
        Finset.sum_le_sum fun ν₃ h₃ => hpt ν₁ h₁ ν₂ h₂ ν₃ h₃
    have hconst_sum :
        ∑ _ν₁ ∈ Finset.Icc 1 ℓ, ∑ _ν₂ ∈ Finset.Icc 1 ℓ, ∑ _ν₃ ∈ Finset.Icc 1 ℓ,
          ((1 / 1000 : ℝ) * (N : ℝ)) = (1 / 1000 : ℝ) * (N : ℝ) * (ℓ : ℝ) ^ 3 := by
      simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      ring
    exact hbound_sum.trans_eq hconst_sum
  have hS_fg_lo : -(1 / 10000 : ℝ) * (2 * (N : ℝ) * (ℓ : ℝ) ^ 3) ≤ S_fg := by
    have := (abs_le.mp hS_fg).1
    linarith
  have hS_ff_lo : -((17269 / 10000 : ℝ) * (N : ℝ) * (ℓ : ℝ) ^ 3) ≤ S_ff := by
    have := (abs_le.mp hS_ff_bound).1
    linarith
  have hmain_lb : (3 / 100 : ℝ) * (N : ℝ) * (ℓ : ℝ) ^ 3 ≤ S_prime := by
    have hNℓ_pos : (0 : ℝ) ≤ (N : ℝ) * (ℓ : ℝ) ^ 3 := by positivity
    linarith
  refine ⟨hmain_lb, ?_⟩
  by_contra hnone
  push Not at hnone
  have hzero : S_prime = 0 := by
    refine Finset.sum_eq_zero fun ν₁ hν₁ => Finset.sum_eq_zero fun ν₂ hν₂ =>
      Finset.sum_eq_zero fun ν₃ hν₃ => Finset.sum_eq_zero fun p hp => ?_
    simp only [Finset.mem_filter, Finset.mem_Icc] at hν₁ hν₂ hν₃ hp
    have hlt : 2 ^ ν₁ + 2 ^ ν₂ + 2 ^ ν₃ < N := by
      have h1 := hsmall ν₁ (Finset.mem_Icc.mpr hν₁)
      have h2 := hsmall ν₂ (Finset.mem_Icc.mpr hν₂)
      have h3 := hsmall ν₃ (Finset.mem_Icc.mpr hν₃)
      omega
    have heq : p + (N - 2 ^ ν₁ - 2 ^ ν₂ - 2 ^ ν₃ - p) + 2 ^ ν₁ + 2 ^ ν₂ + 2 ^ ν₃ = N := by omega
    exact absurd heq (hnone p (N - 2 ^ ν₁ - 2 ^ ν₂ - 2 ^ ν₃ - p) ν₁ ν₂ ν₃
      hp.2.1 hp.2.2 hν₁.1 hν₂.1 hν₃.1)
  have hpos : (0 : ℝ) < (3 / 100 : ℝ) * (N : ℝ) * (ℓ : ℝ) ^ 3 := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    positivity
  linarith
