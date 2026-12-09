import Conjectures.Goldbach.LinnikK3ThreePowersGrhEh.Shared


namespace Conjectures.Goldbach.LinnikK3ThreePowersGrhEh.BundledOutside

open Finset

namespace LinnikK3Outside

lemma complete_phase_sum (m a : ℕ) (hm : 0 < m) :
    ∑ b ∈ Finset.range m, e ((a : ℝ) * (b : ℝ) / m) =
      if m ∣ a then (m : ℂ) else 0 := by
  let z : ℂ := Complex.exp (2 * Real.pi * Complex.I * a / m)
  have hz : z = 1 ↔ m ∣ a :=
    Complex.exp_two_pi_mul_I_mul_div_eq_one_iff hm.ne'
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hpow (b : ℕ) : e ((a : ℝ) * (b : ℝ) / m) = z ^ b := by
    rw [← Complex.exp_nat_mul]
    unfold e
    push_cast
    congr 1
    field_simp
  simp_rw [hpow]
  by_cases h : m ∣ a
  · simp [h, hz.mpr h]
  · simp only [h, ite_false]
    have hzm : z ^ m = 1 := by
      rw [← Complex.exp_nat_mul]
      have harg : (m : ℂ) * (2 * Real.pi * Complex.I * a / m) =
          a * (2 * Real.pi * Complex.I) := by
        field_simp
      rw [harg]
      exact Complex.exp_nat_mul_two_pi_mul_I a
    have hsum := geom_sum_mul z m
    rw [hzm, sub_self] at hsum
    exact (mul_eq_zero.mp hsum).resolve_right
      (sub_ne_zero.mpr (fun hz1 => h (hz.mp hz1)))

lemma coprime_indicator (q b : ℕ) (hq : 0 < q) :
    (∑ d ∈ q.divisors, if d ∣ b then (ArithmeticFunction.moebius d : ℂ) else 0) =
      if Nat.Coprime b q then 1 else 0 := by
  have hg : Nat.gcd b q ≠ 0 := (Nat.gcd_pos_of_pos_right b hq).ne'
  have hs : q.divisors.filter (fun d => d ∣ b) = (Nat.gcd b q).divisors := by
    ext d
    simp [Nat.mem_divisors, hq.ne', hg, Nat.dvd_gcd_iff, and_comm]
  rw [← Finset.sum_filter, hs]
  have h := DFunLike.congr_fun
    (ArithmeticFunction.coe_zeta_mul_coe_moebius (R := ℂ)) (Nat.gcd b q)
  simpa only [ArithmeticFunction.coe_zeta_mul_apply, ArithmeticFunction.one_apply,
    ArithmeticFunction.intCoe_apply, Nat.Coprime] using h

lemma multiples_phase_sum (q a d : ℕ) (hq : 0 < q) (hd : d ∣ q) :
    ∑ b ∈ (Finset.range q).filter (fun b => d ∣ b),
        e ((a : ℝ) * (b : ℝ) / q) =
      if q / d ∣ a then ((q / d : ℕ) : ℂ) else 0 := by
  obtain ⟨m, rfl⟩ := hd
  have hd : 0 < d := Nat.pos_of_mul_pos_right hq
  have hm : 0 < m := Nat.pos_of_mul_pos_left hq
  rw [Nat.mul_div_cancel_left _ hd, ← complete_phase_sum m a hm]
  symm
  apply Finset.sum_nbij' (d * ·) (· / d)
  · intro j hj
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hj) hd),
        dvd_mul_right d j⟩
  · intro k hk
    apply Finset.mem_range.mpr
    exact (Nat.div_lt_iff_lt_mul hd).mpr
      (by simpa [Nat.mul_comm] using Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
  · intro j _
    exact Nat.mul_div_cancel_left j hd
  · intro k hk
    exact Nat.mul_div_cancel' (Finset.mem_filter.mp hk).2
  · intro j _
    unfold e
    push_cast
    congr 1
    have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    field_simp

lemma ramanujan_sum (q a : ℕ) (hq : 0 < q) :
    ∑ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b q),
        e ((a : ℝ) * (b : ℝ) / q) =
      ∑ d ∈ q.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
        (if q / d ∣ a then ((q / d : ℕ) : ℂ) else 0) := by
  calc
    _ = ∑ b ∈ Finset.range q,
        (∑ d ∈ q.divisors,
          if d ∣ b then (ArithmeticFunction.moebius d : ℂ) else 0) *
          e ((a : ℝ) * (b : ℝ) / q) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro b _
      rw [coprime_indicator q b hq]
      by_cases h : Nat.Coprime b q <;> simp [h]
    _ = ∑ d ∈ q.divisors, ∑ b ∈ Finset.range q,
        (if d ∣ b then (ArithmeticFunction.moebius d : ℂ) else 0) *
          e ((a : ℝ) * (b : ℝ) / q) := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [← multiples_phase_sum q a d hq (Nat.dvd_of_mem_divisors hd),
        Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro b _
      by_cases h : d ∣ b <;> simp [h]

lemma ramanujan_divisor_formula (q a : ℕ) (hq : 0 < q) :
    ∑ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b q),
        e ((a : ℝ) * (b : ℝ) / q) =
      ∑ d ∈ q.divisors,
        if d ∣ a then
          (d : ℂ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℂ)
        else 0 := by
  rw [ramanujan_sum q a hq]
  let f : ℕ → ℂ := fun d =>
    if d ∣ a then (d : ℂ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℂ) else 0
  calc
    (∑ d ∈ q.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
        (if q / d ∣ a then ((q / d : ℕ) : ℂ) else 0)) =
        ∑ d ∈ q.divisors, f (q / d) := by
      apply Finset.sum_congr rfl
      intro d hd
      have hcomp : q / (q / d) = d :=
        Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hq.ne'
      unfold f
      rw [hcomp]
      by_cases ha : q / d ∣ a <;> simp [ha]
      ring
    _ = ∑ d ∈ q.divisors, f d := Nat.sum_div_divisors q f
    _ = ∑ d ∈ q.divisors,
        if d ∣ a then
          (d : ℂ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℂ)
        else 0 := rfl

theorem e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem norm_e (x : ℝ) : ‖e x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem e_int (j : ℤ) : e j = 1 := by
  unfold e
  rw [Complex.exp_eq_one_iff]
  refine ⟨j, ?_⟩
  push_cast
  ring

theorem e_fract (x : ℝ) : e (Int.fract x) = e x := by
  rw [show x = Int.fract x + (⌊x⌋ : ℤ) by rw [Int.fract]; ring, e_add, e_int, mul_one]
  simp only [Int.fract]
  congr 1
  have h := Int.floor_intCast (⌊x⌋ : ℤ) (R := ℝ)
  rw [sub_add_cancel]

def centers (R T : ℕ) : Finset (ℕ × ℕ) :=
  (Ioc R T).sigma (fun q => (range q).filter fun a => a.Coprime q) |>.image
    (fun p => (p.1, p.2))

noncomputable def center (p : ℕ × ℕ) : ℝ := (p.2 : ℝ) / (p.1 : ℝ)

theorem cRam_eq_sum_centers {q n : ℕ} (hq : 0 < q) :
    (cRam q n : ℂ) = ∑ a ∈ (range q).filter (fun a => a.Coprime q),
      e ((n : ℝ) * ((a : ℝ) / (q : ℝ))) := by
  have hs : q.divisors.filter (fun d => d ∣ n) = (q.gcd n).divisors := by
    ext d
    simp [Nat.mem_divisors, hq.ne', (Nat.gcd_pos_of_pos_left n hq).ne', Nat.dvd_gcd_iff]
  unfold cRam
  push_cast
  rw [← hs, sum_filter, ← ramanujan_divisor_formula q n hq]
  exact sum_congr rfl fun a _ => by congr 1; ring

theorem modelBand_eq_centers {R T : ℕ} (hRT : R ≤ T) (N : ℕ) (α : ℝ) :
    S N (fun n => g T n - g R n) α =
      ∑ q ∈ Ioc R T, (coefficient q : ℂ) *
        ∑ a ∈ (range q).filter (fun a => a.Coprime q), D N (α + (a : ℝ) / (q : ℝ)) := by
  have hsub : Icc 1 R ⊆ Icc 1 T := Icc_subset_Icc_right hRT
  have hs : Icc 1 T \ Icc 1 R = Ioc R T := by
    ext x
    simp only [mem_sdiff, mem_Icc, mem_Ioc]
    omega
  have hg (n : ℕ) : g T n - g R n = ∑ q ∈ Ioc R T, coefficient q * (cRam q n : ℝ) := by
    rw [← hs]
    exact (eq_sub_iff_add_eq.mpr (sum_sdiff hsub)).symm
  unfold S
  simp only [hg, Complex.ofReal_sum, Complex.ofReal_mul, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun q hq => ?_
  have hq0 : 0 < q := Nat.zero_lt_of_lt (mem_Ioc.mp hq).1
  simp only [mul_assoc, ← mul_sum, D]
  congr 1
  simp only [Complex.ofReal_intCast, cRam_eq_sum_centers hq0, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun n _ => ?_
  rw [← e_add]
  congr 1
  ring

end LinnikK3Outside
