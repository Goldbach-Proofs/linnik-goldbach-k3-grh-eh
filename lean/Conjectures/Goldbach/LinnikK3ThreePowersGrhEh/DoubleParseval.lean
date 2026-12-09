import Conjectures.Goldbach.LinnikK3ThreePowersGrhEh.Shared


namespace Conjectures.Goldbach.LinnikK3ThreePowersGrhEh.BundledOutside

namespace LinnikK3Outside

section A_ramanujan

open Polynomial ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-- Sum of the primitive n-th roots of unity. -/
theorem A_sumPrimitive (n : ℕ) :
    (∑ z ∈ primitiveRoots n ℂ, z) = (μ n : ℂ) := by
  classical
  let F : ArithmeticFunction ℂ := ⟨fun k => ∑ z ∈ primitiveRoots k ℂ, z, by simp⟩
  have hF : F * (ζ : ArithmeticFunction ℂ) = 1 := by
    ext k
    by_cases hk : k = 0
    · subst k
      simp
    let : NeZero k := ⟨hk⟩
    have hk' := Nat.pos_of_ne_zero hk
    let z := Complex.exp (2 * Real.pi * Complex.I / k)
    have hz : IsPrimitiveRoot z k := Complex.isPrimitiveRoot_exp k hk
    rw [coe_mul_zeta_apply]
    change (∑ i ∈ k.divisors, ∑ t ∈ primitiveRoots i ℂ, t) = _
    rw [← Finset.sum_biUnion (fun i _ j _ hij => IsPrimitiveRoot.disjoint hij),
      ← IsPrimitiveRoot.nthRoots_one_eq_biUnion_primitiveRoots]
    have hall : (∑ j ∈ Finset.range k, z ^ j) = ∑ t ∈ nthRootsFinset k (1 : ℂ), t := by
      apply Finset.sum_bij (fun j _ => z ^ j)
      · intro j _
        apply (mem_nthRootsFinset hk' _).mpr
        rw [← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow]
      · intro i hi j hj eq
        exact hz.pow_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) eq
      · intro x hx
        obtain ⟨j, hj, he⟩ := hz.eq_pow_of_pow_eq_one ((mem_nthRootsFinset hk' _).mp hx)
        exact ⟨j, Finset.mem_range.mpr hj, he⟩
      · intros
        rfl
    rw [← hall]
    by_cases h : k = 1
    · subst k
      simp
    · rw [hz.geom_sum_eq_zero (by omega)]
      simp [h]
  have hμ : F = (μ : ArithmeticFunction ℂ) := by
    calc
      F = (F * (ζ : ArithmeticFunction ℂ)) * (μ : ArithmeticFunction ℂ) := by
        rw [mul_assoc, coe_zeta_mul_coe_moebius, mul_one]
      _ = _ := by rw [hF, one_mul]
  exact congrArg (fun f : ArithmeticFunction ℂ => f n) hμ

/-- Ramanujan sum over reduced residues in range q, at a coprime numerator. -/
theorem A_ramanujan_range (q h : ℕ) (hq : 0 < q) (hh : h.Coprime q) :
    (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      Complex.exp (((2 * Real.pi * (h : ℝ) * a / q : ℝ) : ℂ) * Complex.I)) = (μ q : ℂ) := by
  classical
  let : NeZero q := ⟨hq.ne'⟩
  let θ : ℂ := 2 * Real.pi * Complex.I * ((h : ℂ) / q)
  have hz : IsPrimitiveRoot (Complex.exp θ) q :=
    Complex.isPrimitiveRoot_exp_of_coprime h q hq.ne' hh
  rw [← A_sumPrimitive q]
  apply Finset.sum_bij (fun i _ => Complex.exp θ ^ i)
  · intro i hi
    exact (mem_primitiveRoots hq).mpr (hz.pow_of_coprime i (Finset.mem_filter.mp hi).2)
  · intro i hi j hj
    exact hz.pow_inj (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
  · intro x hx
    obtain ⟨i, hi, hc, he⟩ := hz.isPrimitiveRoot_iff.mp ((mem_primitiveRoots hq).mp hx)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hc⟩, he⟩
  · intro i _
    rw [← Complex.exp_nat_mul]
    congr 1
    dsimp [θ]
    push_cast
    ring

end A_ramanujan

/-- Ramanujan sum at a numerator coprime to the modulus. -/
theorem ramanujan_sum_coprime (q a : ℕ) (hq : 1 ≤ q) (ha : Nat.Coprime a q) :
    Finset.sum ((Finset.Icc 1 q).filter (fun r => Nat.Coprime r q))
      (fun r => e ((r : ℝ) * ((a : ℝ) / (q : ℝ)))) =
      (((ArithmeticFunction.moebius q : ℤ) : ℝ) : ℂ) := by
  rcases Nat.eq_or_lt_of_le hq with h1 | h2
  · subst h1
    have hset : (Finset.Icc 1 1).filter (fun r => Nat.Coprime r 1) = {1} := by
      ext r
      simp
    rw [hset, Finset.sum_singleton]
    have hexp : e (((1 : ℕ) : ℝ) * ((a : ℝ) / ((1 : ℕ) : ℝ))) = 1 := by
      unfold e
      rw [Complex.exp_eq_one_iff]
      refine ⟨(a : ℤ), ?_⟩
      push_cast
      ring
    rw [hexp]
    simp
  · have hset : (Finset.Icc 1 q).filter (fun r => Nat.Coprime r q) =
        (Finset.range q).filter (fun r => Nat.Coprime r q) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
      constructor
      · rintro ⟨⟨_, hle⟩, hc⟩
        refine ⟨lt_of_le_of_ne hle ?_, hc⟩
        rintro rfl
        rw [Nat.coprime_self] at hc
        omega
      · rintro ⟨hlt, hc⟩
        refine ⟨⟨?_, hlt.le⟩, hc⟩
        rcases Nat.eq_zero_or_pos r with h0 | hpos
        · subst h0
          rw [Nat.coprime_zero_left] at hc
          omega
        · exact hpos
    rw [hset]
    have key := A_ramanujan_range q a (by omega) ha
    have hcast : (((ArithmeticFunction.moebius q : ℤ) : ℝ) : ℂ) =
        ((ArithmeticFunction.moebius q : ℤ) : ℂ) := by
      push_cast
      rfl
    rw [hcast, ← key]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    have hexp : (2 * Real.pi * ((r : ℝ) * ((a : ℝ) / (q : ℝ))) : ℝ) =
        2 * Real.pi * (a : ℝ) * r / q := by ring
    unfold e
    rw [hexp]

/-- Casting to ZMod q is injective on Icc 1 q. -/
theorem A_cast_injOn (q : ℕ) :
    Set.InjOn (fun r : ℕ => (r : ZMod q)) (Finset.Icc 1 q : Set ℕ) := by
  intro a ha b hb hab
  simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
  have hab' : a ≡ b [MOD q] := (ZMod.natCast_eq_natCast_iff a b q).mp hab
  rcases le_total a b with h | h
  · have hd : q ∣ b - a := (Nat.modEq_iff_dvd' h).mp hab'
    have h0 : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hd (by omega)
    omega
  · have hd : q ∣ a - b := (Nat.modEq_iff_dvd' h).mp hab'.symm
    have h0 : a - b = 0 := Nat.eq_zero_of_dvd_of_lt hd (by omega)
    omega

/-- A sum over Icc 1 q of a function of the residue class is a sum over ZMod q. -/
theorem A_sum_zmod (q : ℕ) [NeZero q] {M : Type*} [AddCommMonoid M] (F : ZMod q → M) :
    ∑ r ∈ Finset.Icc 1 q, F (r : ZMod q) = ∑ x : ZMod q, F x := by
  classical
  have himg : (Finset.Icc 1 q).image (fun r : ℕ => (r : ZMod q)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn (A_cast_injOn q), Nat.card_Icc, ZMod.card]
    simp
  rw [← himg, Finset.sum_image (A_cast_injOn q)]

/-- The additive character of the frozen statement is the standard character of ZMod q. -/
theorem A_e_eq (q : ℕ) [NeZero q] (n a : ℕ) :
    e ((n : ℝ) * ((a : ℝ) / (q : ℝ))) = ZMod.stdAddChar ((n : ZMod q) * (a : ZMod q)) := by
  have h := ZMod.stdAddChar_coe (N := q) ((n * a : ℕ) : ℤ)
  have hcast : ((n : ZMod q) * (a : ZMod q)) = (((n * a : ℕ) : ℤ) : ZMod q) := by
    push_cast
    ring
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  rw [hcast, h]
  unfold e
  congr 1
  push_cast
  field_simp

theorem A_normsq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * (starRingEnd ℂ) z := by
  rw [Complex.mul_conj']
  push_cast
  rfl

/-- Parseval for the discrete Fourier transform on ZMod q. -/
theorem A_dft_parseval (q : ℕ) [NeZero q] (f : ZMod q → ℂ) :
    ∑ a : ZMod q, ‖∑ x : ZMod q, f x * ZMod.stdAddChar (x * a)‖ ^ 2 =
      (q : ℝ) * ∑ x : ZMod q, ‖f x‖ ^ 2 := by
  classical
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.ofReal_pow, A_normsq]
  calc ∑ a : ZMod q, (∑ x : ZMod q, f x * ZMod.stdAddChar (x * a)) *
        (starRingEnd ℂ) (∑ y : ZMod q, f y * ZMod.stdAddChar (y * a))
      = ∑ a : ZMod q, ∑ x : ZMod q, ∑ y : ZMod q,
          f x * (starRingEnd ℂ) (f y) * ZMod.stdAddChar (a * (x - y)) := by
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [map_sum, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
        have hcj : (starRingEnd ℂ) (f y * ZMod.stdAddChar (y * a)) =
            (starRingEnd ℂ) (f y) * ZMod.stdAddChar (-(y * a)) := by
          rw [map_mul (starRingEnd ℂ), AddChar.map_neg_eq_conj]
        have hsp : ZMod.stdAddChar (a * (x - y)) =
            ZMod.stdAddChar (x * a) * ZMod.stdAddChar (-(y * a)) := by
          rw [← AddChar.map_add_eq_mul]
          congr 1
          ring
        rw [hcj, hsp]
        ring
    _ = ∑ x : ZMod q, ∑ y : ZMod q, f x * (starRingEnd ℂ) (f y) *
          ∑ a : ZMod q, ZMod.stdAddChar (a * (x - y)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        rw [Finset.mul_sum]
    _ = ∑ x : ZMod q, ∑ y : ZMod q, if y = x then (q : ℂ) * (f x * (starRingEnd ℂ) (f x)) else 0 := by
        refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
        rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q), ZMod.card]
        by_cases hxy : y = x
        · subst hxy
          simp
          ring
        · have hne : x - y ≠ 0 := fun h0 => hxy (sub_eq_zero.mp h0).symm
          simp [hxy, hne]
    _ = (q : ℂ) * ∑ x : ZMod q, f x * (starRingEnd ℂ) (f x) := by
        simp [Finset.mul_sum]

/-- Parseval on the character group, for functions supported on the units. -/
theorem A_char_parseval (q : ℕ) [NeZero q] (f : ZMod q → ℂ)
    (hf : ∀ x : ZMod q, ¬ IsUnit x → f x = 0) :
    ∑ χ : DirichletCharacter ℂ q, ‖∑ x : ZMod q, χ x * f x‖ ^ 2 =
      (Nat.totient q : ℝ) * ∑ x : ZMod q, ‖f x‖ ^ 2 := by
  classical
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.ofReal_pow, A_normsq]
  calc ∑ χ : DirichletCharacter ℂ q, (∑ x : ZMod q, χ x * f x) *
        (starRingEnd ℂ) (∑ y : ZMod q, χ y * f y)
      = ∑ χ : DirichletCharacter ℂ q, ∑ x : ZMod q, ∑ y : ZMod q,
          (χ x * f x) * (starRingEnd ℂ) (χ y * f y) := by
        refine Finset.sum_congr rfl (fun χ _ => ?_)
        rw [map_sum, Finset.sum_mul_sum]
    _ = ∑ x : ZMod q, ∑ y : ZMod q, ∑ χ : DirichletCharacter ℂ q,
          (χ x * f x) * (starRingEnd ℂ) (χ y * f y) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.sum_comm]
    _ = ∑ x : ZMod q, ∑ y : ZMod q,
          if y = x then (Nat.totient q : ℂ) * (f x * (starRingEnd ℂ) (f x)) else 0 := by
        refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
        by_cases hy : IsUnit y
        · have hterm : ∀ χ : DirichletCharacter ℂ q,
              (χ x * f x) * (starRingEnd ℂ) (χ y * f y) =
                (f x * (starRingEnd ℂ) (f y)) * (χ y⁻¹ * χ x) := by
            intro χ
            have hnorm : ‖χ y‖ = 1 := by
              have := χ.unit_norm_eq_one hy.unit
              simpa using this
            have hinv : χ y⁻¹ = (starRingEnd ℂ) (χ y) := by
              have h1 : χ y⁻¹ * χ y = 1 := by
                rw [← map_mul, ZMod.inv_mul_of_unit y hy, map_one]
              have h2 : (starRingEnd ℂ) (χ y) * χ y = 1 := by
                rw [mul_comm, Complex.mul_conj', hnorm]
                simp
              have hne : χ y ≠ 0 := by
                intro h0
                rw [h0] at hnorm
                simp at hnorm
              exact mul_right_cancel₀ hne (h1.trans h2.symm)
            rw [map_mul, hinv]
            ring
          simp only [hterm]
          rw [← Finset.mul_sum, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hy x]
          by_cases hxy : y = x
          · subst hxy
            simp
            ring
          · simp [hxy]
        · have hy0 : f y = 0 := hf y hy
          by_cases hxy : y = x
          · subst hxy
            simp [hy0]
          · simp [hxy, hy0]
    _ = (Nat.totient q : ℂ) * ∑ x : ZMod q, f x * (starRingEnd ℂ) (f x) := by
        simp [Finset.mul_sum]

/-- Parseval on Z/q and on the character group, for coefficients supported on residues coprime
to q, with the Ramanujan main term removed. -/
theorem coprime_residue_parseval (q N : ℕ) [NeZero q] (c : ℕ → ℂ) (t : ℂ)
    (hc : ∀ n ∈ Finset.Icc 1 N, c n ≠ 0 → Nat.Coprime n q) :
    Finset.sum ((Finset.Icc 1 q).filter (fun a => Nat.Coprime a q))
      (fun a => ‖Finset.sum (Finset.Icc 1 N) (fun n => c n * e ((n : ℝ) * ((a : ℝ) / (q : ℝ)))) -
        ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ) * t‖ ^ 2) ≤
      (q : ℝ) / (Nat.totient q : ℝ) *
        ∑ χ : DirichletCharacter ℂ q,
          ‖Finset.sum (Finset.Icc 1 N) (fun n => χ (n : ZMod q) * c n) -
            (if χ.conductor = 1 then t else 0)‖ ^ 2 := by
  classical
  have hq0 : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hφ : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq0
  have hφC : (Nat.totient q : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr hq0).ne'
  set Ac : ZMod q → ℂ :=
    fun x => ∑ n ∈ Finset.Icc 1 N, if (n : ZMod q) = x then c n else 0 with hAc
  set f : ZMod q → ℂ :=
    fun x => Ac x - (if IsUnit x then t / (Nat.totient q : ℂ) else 0) with hf
  have hAc_swap : ∀ g : ZMod q → ℂ,
      ∑ x : ZMod q, Ac x * g x = ∑ n ∈ Finset.Icc 1 N, c n * g (n : ZMod q) := by
    intro g
    simp only [hAc, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    simp [ite_mul]
  have hf_nonunit : ∀ x : ZMod q, ¬ IsUnit x → f x = 0 := by
    intro x hx
    simp only [hf, hAc, hx, ite_false, sub_zero]
    refine Finset.sum_eq_zero (fun n hn => ?_)
    split_ifs with h
    · by_contra hne
      exact hx (h ▸ (ZMod.isUnit_iff_coprime n q).mpr (hc n hn hne))
    · rfl
  have h1 : ∀ a : ℕ, Nat.Coprime a q →
      Finset.sum (Finset.Icc 1 N) (fun n => c n * e ((n : ℝ) * ((a : ℝ) / (q : ℝ)))) -
        ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ) * t =
      ∑ x : ZMod q, f x * ZMod.stdAddChar (x * (a : ZMod q)) := by
    intro a ha
    have hram : ∑ x : ZMod q, (if IsUnit x then ZMod.stdAddChar (x * (a : ZMod q)) else 0) =
        (((ArithmeticFunction.moebius q : ℤ) : ℝ) : ℂ) := by
      rw [← A_sum_zmod q (fun x => if IsUnit x then ZMod.stdAddChar (x * (a : ZMod q)) else 0),
        ← ramanujan_sum_coprime q a hq0 ha, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      simp only [ZMod.isUnit_iff_coprime, A_e_eq q r a]
    have hmul : ∀ x : ZMod q,
        (if IsUnit x then t / (Nat.totient q : ℂ) else 0) * ZMod.stdAddChar (x * (a : ZMod q)) =
          t / (Nat.totient q : ℂ) *
            (if IsUnit x then ZMod.stdAddChar (x * (a : ZMod q)) else 0) := by
      intro x
      split_ifs <;> simp
    have hsplit : ∑ x : ZMod q, f x * ZMod.stdAddChar (x * (a : ZMod q)) =
        ∑ x : ZMod q, Ac x * ZMod.stdAddChar (x * (a : ZMod q)) -
          t / (Nat.totient q : ℂ) *
            ∑ x : ZMod q, (if IsUnit x then ZMod.stdAddChar (x * (a : ZMod q)) else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [← hmul x]
      simp only [hf]
      ring
    have e1 : Finset.sum (Finset.Icc 1 N) (fun n => c n * e ((n : ℝ) * ((a : ℝ) / (q : ℝ)))) =
        ∑ n ∈ Finset.Icc 1 N, c n * ZMod.stdAddChar ((n : ZMod q) * (a : ZMod q)) := by
      refine Finset.sum_congr rfl (fun n _ => ?_)
      rw [A_e_eq q n a]
    have e2 : ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ) * t =
        t / (Nat.totient q : ℂ) * (((ArithmeticFunction.moebius q : ℤ) : ℝ) : ℂ) := by
      push_cast
      field_simp
    rw [hsplit, hAc_swap, hram, e1, e2]
  have h2 : ∀ χ : DirichletCharacter ℂ q,
      ∑ x : ZMod q, χ x * f x =
        Finset.sum (Finset.Icc 1 N) (fun n => χ (n : ZMod q) * c n) -
          (if χ.conductor = 1 then t else 0) := by
    intro χ
    have hmul : ∀ x : ZMod q, χ x * (if IsUnit x then t / (Nat.totient q : ℂ) else 0) =
        t / (Nat.totient q : ℂ) * χ x := by
      intro x
      split_ifs with hx
      · ring
      · rw [MulChar.map_nonunit χ hx]
        ring
    have hs : ∑ x : ZMod q, χ x * (if IsUnit x then t / (Nat.totient q : ℂ) else 0) =
        if χ.conductor = 1 then t else 0 := by
      simp only [hmul, ← Finset.mul_sum]
      split_ifs with hχ
      · have hχ1 : χ = 1 := (DirichletCharacter.eq_one_iff_conductor_eq_one).mpr hχ
        rw [hχ1, MulChar.sum_one_eq_card_units, ZMod.card_units_eq_totient]
        field_simp
      · have hχ1 : χ ≠ 1 := fun h => hχ ((DirichletCharacter.eq_one_iff_conductor_eq_one).mp h)
        rw [MulChar.sum_eq_zero_of_ne_one hχ1, mul_zero]
    have hA : ∑ x : ZMod q, χ x * Ac x =
        Finset.sum (Finset.Icc 1 N) (fun n => χ (n : ZMod q) * c n) := by
      calc ∑ x : ZMod q, χ x * Ac x = ∑ x : ZMod q, Ac x * χ x :=
            Finset.sum_congr rfl (fun x _ => mul_comm _ _)
        _ = ∑ n ∈ Finset.Icc 1 N, c n * χ (n : ZMod q) := hAc_swap (fun x => χ x)
        _ = _ := Finset.sum_congr rfl (fun n _ => mul_comm _ _)
    rw [← hs, ← hA, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    simp only [hf]
    ring
  have hL : Finset.sum ((Finset.Icc 1 q).filter (fun a => Nat.Coprime a q))
      (fun a => ‖Finset.sum (Finset.Icc 1 N) (fun n => c n * e ((n : ℝ) * ((a : ℝ) / (q : ℝ)))) -
        ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ) * t‖ ^ 2) ≤
      (q : ℝ) * ∑ x : ZMod q, ‖f x‖ ^ 2 := by
    calc Finset.sum ((Finset.Icc 1 q).filter (fun a => Nat.Coprime a q))
          (fun a => ‖Finset.sum (Finset.Icc 1 N)
            (fun n => c n * e ((n : ℝ) * ((a : ℝ) / (q : ℝ)))) -
            ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ) * t‖ ^ 2)
        = ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
            ‖∑ x : ZMod q, f x * ZMod.stdAddChar (x * (a : ZMod q))‖ ^ 2 := by
          refine Finset.sum_congr rfl (fun a ha => ?_)
          rw [h1 a (Finset.mem_filter.mp ha).2]
      _ ≤ ∑ a ∈ Finset.Icc 1 q, ‖∑ x : ZMod q, f x * ZMod.stdAddChar (x * (a : ZMod q))‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => by positivity)
      _ = ∑ a : ZMod q, ‖∑ x : ZMod q, f x * ZMod.stdAddChar (x * a)‖ ^ 2 :=
          A_sum_zmod q (fun a => ‖∑ x : ZMod q, f x * ZMod.stdAddChar (x * a)‖ ^ 2)
      _ = (q : ℝ) * ∑ x : ZMod q, ‖f x‖ ^ 2 := A_dft_parseval q f
  have hR : ∑ χ : DirichletCharacter ℂ q,
      ‖Finset.sum (Finset.Icc 1 N) (fun n => χ (n : ZMod q) * c n) -
        (if χ.conductor = 1 then t else 0)‖ ^ 2 =
      (Nat.totient q : ℝ) * ∑ x : ZMod q, ‖f x‖ ^ 2 := by
    rw [← A_char_parseval q f hf_nonunit]
    refine Finset.sum_congr rfl (fun χ _ => ?_)
    rw [h2 χ]
  rw [hR]
  refine le_of_le_of_eq hL ?_
  field_simp

end LinnikK3Outside
