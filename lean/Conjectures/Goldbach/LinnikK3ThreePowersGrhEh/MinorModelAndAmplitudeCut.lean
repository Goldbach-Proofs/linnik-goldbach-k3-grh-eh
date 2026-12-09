import Conjectures.Goldbach.LinnikK3ThreePowersGrhEh.BadMass
import Conjectures.Goldbach.LinnikK3ThreePowersGrhEh.ModelBounds
import Conjectures.Goldbach.LinnikK3ThreePowersGrhEh.MinorScalarBounds
import Conjectures.Goldbach.LinnikK3ThreePowersGrhEh.MinorDivisorBounds


namespace Conjectures.Goldbach.LinnikK3ThreePowersGrhEh.BundledOutside

open Filter MeasureTheory
open scoped Interval ArithmeticFunction.Moebius

namespace LinnikK3Outside

private theorem reduced_approximation (B : ℕ) (t : ℝ) (hH0 : 0 < B)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ q a : ℕ, 0 < q ∧ q ≤ B ∧ a ≤ q ∧ Nat.Coprime a q ∧
      |t - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * B) := by
  have hH1 : (1 : ℝ) ≤ ((B : ℕ) : ℝ) := by exact_mod_cast hH0
  have hhalf : (1 : ℝ) / (((B : ℕ) : ℝ) + 1) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  obtain ⟨j, k, hk0, hkH, habs⟩ := Real.exists_int_int_abs_mul_sub_le t hH0
  have hkr : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
  have hkt0 : (0 : ℝ) ≤ (k : ℝ) * t := mul_nonneg hkr.le ht0
  have hkt1 : (k : ℝ) * t ≤ (k : ℝ) := by
    have hx := mul_le_mul_of_nonneg_left ht1 hkr.le
    linarith
  have hab1 := (abs_le.mp habs).1
  have hab2 := (abs_le.mp habs).2
  have hj0 : (0 : ℤ) ≤ j := by
    by_contra hc
    have h1 : (j : ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
    linarith
  have hjk : j ≤ k := by
    by_contra hc
    have h1 : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (show k + 1 ≤ j by omega)
    linarith
  obtain ⟨kN, hkN⟩ : ∃ kN : ℕ, (kN : ℤ) = k := ⟨k.toNat, Int.toNat_of_nonneg hk0.le⟩
  obtain ⟨jN, hjN⟩ : ∃ jN : ℕ, (jN : ℤ) = j := ⟨j.toNat, Int.toNat_of_nonneg hj0⟩
  subst hkN
  subst hjN
  have hkN0 : 0 < kN := by exact_mod_cast hk0
  have hjkN : jN ≤ kN := by exact_mod_cast hjk
  have hkNH : kN ≤ B := by exact_mod_cast hkH
  have hkey : |((kN : ℕ) : ℝ) * t - ((jN : ℕ) : ℝ)| ≤ 1 / (((B : ℕ) : ℝ) + 1) := by
    push_cast at habs
    exact habs
  have hd0 : 0 < Nat.gcd jN kN := Nat.gcd_pos_of_pos_right jN hkN0
  have hdle : Nat.gcd jN kN ≤ kN := Nat.gcd_le_right jN hkN0
  have hcop : Nat.Coprime (jN / Nat.gcd jN kN) (kN / Nat.gcd jN kN) :=
    Nat.coprime_div_gcd_div_gcd hd0
  have haq : jN / Nat.gcd jN kN ≤ kN / Nat.gcd jN kN :=
    Nat.div_le_div_right (c := Nat.gcd jN kN) hjkN
  have hqpos : 0 < kN / Nat.gcd jN kN := Nat.div_pos hdle hd0
  have hqle : kN / Nat.gcd jN kN ≤ kN := Nat.div_le_self _ _
  have hqd : kN / Nat.gcd jN kN * Nat.gcd jN kN = kN :=
    Nat.div_mul_cancel (Nat.gcd_dvd_right jN kN)
  have had : jN / Nat.gcd jN kN * Nat.gcd jN kN = jN :=
    Nat.div_mul_cancel (Nat.gcd_dvd_left jN kN)
  have hqp : (0 : ℝ) < ((kN / Nat.gcd jN kN : ℕ) : ℝ) := by exact_mod_cast hqpos
  have hqne : ((kN / Nat.gcd jN kN : ℕ) : ℝ) ≠ 0 := ne_of_gt hqp
  have hmul : ((jN / Nat.gcd jN kN : ℕ) : ℝ) / ((kN / Nat.gcd jN kN : ℕ) : ℝ) * ((kN : ℕ) : ℝ)
      = ((jN : ℕ) : ℝ) := by
    have e1 : ((jN / Nat.gcd jN kN : ℕ) : ℝ) * ((Nat.gcd jN kN : ℕ) : ℝ) = ((jN : ℕ) : ℝ) := by
      rw [← Nat.cast_mul, had]
    have e2 : ((kN / Nat.gcd jN kN : ℕ) : ℝ) * ((Nat.gcd jN kN : ℕ) : ℝ) = ((kN : ℕ) : ℝ) := by
      rw [← Nat.cast_mul, hqd]
    calc ((jN / Nat.gcd jN kN : ℕ) : ℝ) / ((kN / Nat.gcd jN kN : ℕ) : ℝ) * ((kN : ℕ) : ℝ)
        = ((jN / Nat.gcd jN kN : ℕ) : ℝ) / ((kN / Nat.gcd jN kN : ℕ) : ℝ) *
            (((kN / Nat.gcd jN kN : ℕ) : ℝ) * ((Nat.gcd jN kN : ℕ) : ℝ)) := by rw [← e2]
      _ = ((jN / Nat.gcd jN kN : ℕ) : ℝ) * ((Nat.gcd jN kN : ℕ) : ℝ) := by
          rw [← mul_assoc, div_mul_cancel₀ _ hqne]
      _ = ((jN : ℕ) : ℝ) := e1
  have hkNr : (0 : ℝ) < ((kN : ℕ) : ℝ) := by exact_mod_cast hkN0
  have hbound : |t - ((jN / Nat.gcd jN kN : ℕ) : ℝ) / ((kN / Nat.gcd jN kN : ℕ) : ℝ)| ≤
      1 / (((kN / Nat.gcd jN kN : ℕ) : ℝ) * (((B : ℕ) : ℝ) + 1)) := by
    have h1 : |t - ((jN / Nat.gcd jN kN : ℕ) : ℝ) / ((kN / Nat.gcd jN kN : ℕ) : ℝ)| *
        ((kN : ℕ) : ℝ) = |((kN : ℕ) : ℝ) * t - ((jN : ℕ) : ℝ)| := by
      calc |t - ((jN / Nat.gcd jN kN : ℕ) : ℝ) / ((kN / Nat.gcd jN kN : ℕ) : ℝ)| *
              ((kN : ℕ) : ℝ)
          = |(t - ((jN / Nat.gcd jN kN : ℕ) : ℝ) / ((kN / Nat.gcd jN kN : ℕ) : ℝ)) *
              ((kN : ℕ) : ℝ)| := by rw [abs_mul, abs_of_pos hkNr]
        _ = |((kN : ℕ) : ℝ) * t - ((jN : ℕ) : ℝ)| := by
            have hz : (t - ((jN / Nat.gcd jN kN : ℕ) : ℝ) / ((kN / Nat.gcd jN kN : ℕ) : ℝ)) *
                ((kN : ℕ) : ℝ) = ((kN : ℕ) : ℝ) * t - ((jN : ℕ) : ℝ) := by
              have hw : (t - ((jN / Nat.gcd jN kN : ℕ) : ℝ) /
                  ((kN / Nat.gcd jN kN : ℕ) : ℝ)) * ((kN : ℕ) : ℝ) =
                  t * ((kN : ℕ) : ℝ) - (((jN / Nat.gcd jN kN : ℕ) : ℝ) /
                    ((kN / Nat.gcd jN kN : ℕ) : ℝ)) * ((kN : ℕ) : ℝ) := by ring
              rw [hw, hmul]
              ring
            rw [hz]
    have h2 : |t - ((jN / Nat.gcd jN kN : ℕ) : ℝ) / ((kN / Nat.gcd jN kN : ℕ) : ℝ)| *
        ((kN : ℕ) : ℝ) ≤ 1 / (((B : ℕ) : ℝ) + 1) := by rw [h1]; exact hkey
    calc |t - ((jN / Nat.gcd jN kN : ℕ) : ℝ) / ((kN / Nat.gcd jN kN : ℕ) : ℝ)|
        = (|t - ((jN / Nat.gcd jN kN : ℕ) : ℝ) / ((kN / Nat.gcd jN kN : ℕ) : ℝ)| *
            ((kN : ℕ) : ℝ)) / ((kN : ℕ) : ℝ) := by
          rw [mul_div_cancel_right₀ _ (ne_of_gt hkNr)]
      _ ≤ (1 / (((B : ℕ) : ℝ) + 1)) / ((kN : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right h2 hkNr.le
      _ = 1 / ((((B : ℕ) : ℝ) + 1) * ((kN : ℕ) : ℝ)) := by rw [div_div]
      _ = 1 / (((kN : ℕ) : ℝ) * (((B : ℕ) : ℝ) + 1)) := by
          congr 1
          ring
      _ ≤ 1 / (((kN / Nat.gcd jN kN : ℕ) : ℝ) * (((B : ℕ) : ℝ) + 1)) :=
          one_div_le_one_div_of_le (mul_pos hqp (by positivity))
            (mul_le_mul_of_nonneg_right (by exact_mod_cast hqle) (by positivity))
  refine ⟨_, _, hqpos, hqle.trans hkNH, haq, hcop, hbound.trans ?_⟩
  have hB : (0 : ℝ) < B := by exact_mod_cast hH0
  exact one_div_le_one_div_of_le (mul_pos hqp hB)
    (mul_le_mul_of_nonneg_left (by linarith) hqp.le)

/-- Reduced approximation on the integration interval, with both endpoints
included in the denominator-one major arcs. -/
theorem minor_reduced_approximation {N : ℕ} (hN : 0 < N) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hminor : t ∉ major N) :
    ∃ q a : ℕ, R₁ N < q ∧ q ≤ Q N ∧ a ≤ q ∧ Nat.Coprime a q ∧
      |t - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * Q N) ∧
      1 / ((q : ℝ) * Q N) ≤ 1 / (q : ℝ) ^ 2 := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hQ : 0 < Q N := Nat.ceil_pos.mpr (mul_pos (by norm_num) (Real.rpow_pos_of_pos hn _))
  obtain ⟨q, a, hq, hqQ, ha, hcop, herr⟩ := reduced_approximation (Q N) t hQ ht.1 ht.2
  have hqR : R₁ N < q := by
    by_contra! h
    exact hminor ⟨q, a, hq, h, ha, hcop, herr⟩
  refine ⟨q, a, hqR, hqQ, ha, hcop, herr, ?_⟩
  have hp : (0 : ℝ) < q := by exact_mod_cast hq
  rw [pow_two]
  exact one_div_le_one_div_of_le (mul_pos hp hp)
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hqQ) hp.le)

noncomputable def primeSum (N : ℕ) : ℝ → ℂ :=
  S N (fun n => ArithmeticFunction.vonMangoldt n)

noncomputable def amplitudeThreshold (N : ℕ) : ℝ :=
  (N : ℝ) ^ (6672 / 10000 : ℝ)

def highAmplitude (N : ℕ) : Set ℝ :=
  {t | amplitudeThreshold N < ‖primeSum N t‖}

noncomputable def progressionModel (d n : ℕ) : ℝ :=
  if Nat.Coprime n d then (d : ℝ) / d.totient else 0

theorem F_eq_primeSum_sub (N R : ℕ) (t : ℝ) :
    F N R t = primeSum N t - S N (g R) t := by
  simp only [F, primeSum, S, Finset.sum_sub_distrib, Complex.ofReal_sub, sub_mul]

theorem high_amplitude_transfer {N d : ℕ} {t : ℝ} (ht : t ∈ highAmplitude N)
    (hg : ‖S N (g (R₁ N)) t‖ ≤ amplitudeThreshold N / 2)
    (hu : ‖S N (progressionModel d) t‖ ≤ amplitudeThreshold N / 2) :
    ‖F N (R₁ N) t‖ ≤ 2 * ‖primeSum N t‖ ∧
      ‖primeSum N t‖ ≤ 2 * ‖primeSum N t - S N (progressionModel d) t‖ := by
  have hp : amplitudeThreshold N < ‖primeSum N t‖ := ht
  constructor
  · rw [F_eq_primeSum_sub]
    have hn := norm_sub_le (primeSum N t) (S N (g (R₁ N)) t)
    linarith [norm_nonneg (primeSum N t)]
  · have hn := norm_add_le (primeSum N t - S N (progressionModel d) t)
      (S N (progressionModel d) t)
    rw [sub_add_cancel] at hn
    linarith

theorem low_amplitude_energy (N : ℕ)
    (hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∉ major N →
      ‖S N (g (R₁ N)) t‖ ≤ amplitudeThreshold N) :
    energy ((bad N \ major N) \ highAmplitude N) (F N (R₁ N)) ≤
      4 * amplitudeThreshold N ^ 2 * mass (bad N) := by
  let A := (bad N \ major N) \ highAmplitude N
  let C := 4 * amplitudeThreshold N ^ 2
  have hG : MeasurableSet (highAmplitude N) :=
    (isOpen_lt continuous_const (continuous_S N _).norm).measurableSet
  have hA : MeasurableSet A :=
    ((measurableSet_bad N).diff (measurableSet_major N)).diff hG
  have hi := intervalIntegrable_indicator hA ((continuous_F N (R₁ N)).norm.pow 2)
  have hm := intervalIntegrable_indicator (measurableSet_bad N)
    (continuous_const (y := (1 : ℝ)))
  change energy A (F N (R₁ N)) ≤ C * mass (bad N)
  unfold energy mass
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on (by norm_num) (hi) (hm.const_mul C)
  intro t ht
  have hC : 0 ≤ C := by dsimp [C]; positivity
  by_cases ha : t ∈ A
  · have hbad : t ∈ bad N := ha.1.1
    simp only [Set.indicator_of_mem ha, Set.indicator_of_mem hbad, mul_one]
    have hp : ‖primeSum N t‖ ≤ amplitudeThreshold N := le_of_not_gt ha.2
    change ‖F N (R₁ N) t‖ ^ 2 ≤ C
    rw [F_eq_primeSum_sub]
    have hb := hg t ht ha.1.2
    have hnorm := (norm_sub_le (primeSum N t) (S N (g (R₁ N)) t)).trans (add_le_add hp hb)
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq (by dsimp [C]; ring)
  · rw [Set.indicator_of_notMem ha]
    exact mul_nonneg hC (Set.indicator_nonneg (fun _ _ => zero_le_one) _)

theorem low_amplitude_small
    (hg : ∀ᶠ N in atTop, ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∉ major N →
      ‖S N (g (R₁ N)) t‖ ≤ amplitudeThreshold N) :
    Small (fun N => energy ((bad N \ major N) \ highAmplitude N) (F N (R₁ N))) := by
  obtain ⟨C, hC, hmass⟩ := mass_bound
  apply small_of_eventually_le (v := fun N =>
    (4 * C) * ((N : ℝ) ^ (9994 / 10000 : ℝ) * (Real.log (N : ℝ)) ^ 2))
  · filter_upwards [hg, hmass, eventually_ge_atTop (1 : ℕ)] with N hN hm hn
    have hn' : (0 : ℝ) < N := by exact_mod_cast hn
    refine (low_amplitude_energy N hN).trans ?_
    calc
      _ ≤ 4 * amplitudeThreshold N ^ 2 *
          (C * (N : ℝ) ^ (-(67 / 200 : ℝ)) * (Real.log (N : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left hm (by positivity)
      _ = _ := by
        unfold amplitudeThreshold
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le]
        have hex :
            (N : ℝ) ^ ((6672 / 10000 : ℝ) * ((2 : ℕ) : ℝ)) *
              (N : ℝ) ^ (-(67 / 200 : ℝ)) = (N : ℝ) ^ (9994 / 10000 : ℝ) := by
          rw [← Real.rpow_add hn']
          congr 1
          norm_num
        rw [← hex]
        ring
  · exact small_const_mul (small_rpow_log (by norm_num) 2) (by positivity)

theorem multiples_kernel (N d : ℕ) (hd : 0 < d) (t : ℝ) :
    (∑ n ∈ (Finset.Icc 1 N).filter (fun n => d ∣ n), e ((n : ℝ) * t)) =
      D (N / d) ((d : ℝ) * t) := by
  unfold D
  symm
  apply Finset.sum_nbij' (d * ·) (· / d)
  · intro m hm
    obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hm
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd hm1,
        (Nat.mul_comm d m ▸ (Nat.le_div_iff_mul_le hd).mp hmN)⟩, dvd_mul_right d m⟩
  · intro n hn
    obtain ⟨hn', hdn⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn'
    exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn1 hdn) hd,
      Nat.div_le_div_right hnN⟩
  · intro m _
    exact Nat.mul_div_cancel_left m hd
  · intro n hn
    exact Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2
  · intro m _
    push_cast
    congr 1
    ring

/-- A sharp Fourier sum of a finite divisor expansion. -/
theorem S_divisor_expansion (N : ℕ) (A : Finset ℕ) (hA : ∀ d ∈ A, 0 < d)
    (w : ℕ → ℝ) (t : ℝ) :
    S N (fun n => ∑ d ∈ A, if d ∣ n then w d else 0) t =
      ∑ d ∈ A, (w d : ℂ) * D (N / d) ((d : ℝ) * t) := by
  unfold S
  simp only [Complex.ofReal_sum, apply_ite, Complex.ofReal_zero, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  simp_rw [ite_mul, zero_mul]
  rw [← Finset.sum_filter, ← Finset.mul_sum, multiples_kernel N d (hA d hd)]

theorem progression_fourier (N d : ℕ) (hd : 0 < d) (t : ℝ) :
    S N (progressionModel d) t =
      ∑ l ∈ d.divisors,
        (((d : ℝ) / d.totient : ℝ) : ℂ) * (ArithmeticFunction.moebius l : ℂ) *
          D (N / l) ((l : ℝ) * t) := by
  let c : ℝ := (d : ℝ) / d.totient
  let w : ℕ → ℝ := fun l => c * (μ l : ℝ)
  have heq : progressionModel d = fun n => ∑ l ∈ d.divisors, if l ∣ n then w l else 0 := by
    funext n
    have hg : Nat.gcd n d ≠ 0 := (Nat.gcd_pos_of_pos_right n hd).ne'
    have hs : d.divisors.filter (fun l => l ∣ n) = (Nat.gcd n d).divisors := by
      ext l
      simp [Nat.mem_divisors, hd.ne', hg, Nat.dvd_gcd_iff, and_comm]
    have hm := DFunLike.congr_fun (ArithmeticFunction.coe_zeta_mul_coe_moebius (R := ℝ))
      (Nat.gcd n d)
    rw [ArithmeticFunction.coe_zeta_mul_apply, ArithmeticFunction.one_apply] at hm
    simp only [progressionModel, w, ← Finset.sum_filter, hs, ← Finset.mul_sum]
    rw [show (∑ x ∈ (n.gcd d).divisors, (μ x : ℝ)) =
        ∑ x ∈ (n.gcd d).divisors, (μ : ArithmeticFunction ℝ) x by
      simp only [ArithmeticFunction.intCoe_apply], hm]
    by_cases h : n.Coprime d <;> simp [h, Nat.Coprime, c] at *
  rw [heq, S_divisor_expansion N d.divisors (fun l hl => Nat.pos_of_mem_divisors hl) w t]
  simp [w, c]


open MinorScalar.RationalPhaseSpacing in
theorem progression_fourier_le (N d q : ℕ) (a : ℤ) (t : ℝ)
    (hd : 0 < d) (hq : 0 < q) (hcop : IsCoprime a (q : ℤ))
    (happrox : |t - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    ‖S N (progressionModel d) t‖ ≤
      ((d : ℝ) / d.totient) * d.divisors.card * (2 * (q : ℝ) + 2 * N / q) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hratio : 0 ≤ (d : ℝ) / d.totient := by positivity
  rw [progression_fourier N d hd]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _l ∈ d.divisors, ((d : ℝ) / d.totient) * (2 * (q : ℝ) + 2 * N / q) := ?_
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
  apply Finset.sum_le_sum
  intro l hl
  have hl0 := Nat.pos_of_mem_divisors hl
  have hlr : (0 : ℝ) < l := by exact_mod_cast hl0
  have hD : ‖D (N / l) ((l : ℝ) * t)‖ ≤ 2 * (q : ℝ) + 2 * N / q := by
    by_cases hs : 2 * l ≤ q
    · have hint : 2 * |(l : ℤ)| ≤ (q : ℤ) := by
        simpa only [Int.abs_natCast] using (show 2 * (l : ℤ) ≤ q by exact_mod_cast hs)
      have hdist := intDistance_lower_bound t a q hq hcop happrox
        (l : ℤ) (by exact_mod_cast hl0.ne') hint
      rw [Int.cast_natCast, mul_comm t] at hdist
      exact (D_le_inv_fract _ _ (lt_of_lt_of_le (by positivity) hdist)).trans
        ((one_div_le_one_div_of_le (by positivity) hdist).trans (by
          rw [one_div_div, div_one]
          linarith [show (0 : ℝ) ≤ 2 * N / q by positivity]))
    · have hs' : (q : ℝ) ≤ 2 * l := by exact_mod_cast (le_of_not_ge hs)
      refine (D_le_length _ _).trans (Nat.cast_div_le.trans ?_)
      have hn : (N : ℝ) / l ≤ 2 * N / q := by
        rw [div_le_div_iff₀ hlr hqr]
        nlinarith only [mul_le_mul_of_nonneg_left hs' (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
      linarith
  have hμ : ‖(ArithmeticFunction.moebius l : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast, ← Int.cast_abs]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := l)
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hratio]
  exact mul_le_mul (by simpa using mul_le_mul_of_nonneg_left hμ hratio) hD
    (norm_nonneg _) hratio

private theorem separation_of_strong_approximation
    (α : ℝ) (a : ℤ) (q B : ℕ) (hq : 0 < q) (hB : 0 < B)
    (hcop : IsCoprime a (q : ℤ))
    (happrox : |α - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * B))
    (h : ℤ) (hne : h ≠ 0) (hlt : |h| < (q : ℤ)) (hsmall : 2 * |h| ≤ (B : ℤ)) (k : ℤ) :
    1 / (2 * (q : ℝ)) ≤ |α * (h : ℝ) - k| := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hhpos : (0 : ℤ) < |h| := abs_pos.mpr hne
  have hnotdvd : ¬ (q : ℤ) ∣ h := by
    intro hd
    have hle := Int.le_of_dvd hhpos ((dvd_abs (q : ℤ) h).mpr hd)
    exact (not_le_of_gt hlt) hle
  have hnonzero : a * h - k * (q : ℤ) ≠ 0 := by
    intro hz
    apply hnotdvd
    apply hcop.symm.dvd_of_dvd_mul_left
    refine ⟨k, ?_⟩
    linear_combination hz
  have hinteger : (1 : ℝ) ≤ |(a : ℝ) * h - (k : ℝ) * q| := by
    exact_mod_cast Int.one_le_abs hnonzero
  have hsmallR : (2 : ℝ) * |(h : ℝ)| ≤ B := by exact_mod_cast hsmall
  have herr : (q : ℝ) * |α - (a : ℝ) / q| * |(h : ℝ)| ≤ 1 / 2 := by
    have hBr : (0 : ℝ) < B := by exact_mod_cast hB
    have hb := (le_div_iff₀ (mul_pos hqR hBr)).mp happrox
    have hc := mul_le_mul_of_nonneg_left hsmallR
      (mul_nonneg hqR.le (abs_nonneg (α - (a : ℝ) / q)))
    nlinarith only [hb, hc]
  have hid : (a : ℝ) * h - (k : ℝ) * q =
      (q : ℝ) * (α * h - k) - (q : ℝ) * (α - (a : ℝ) / q) * h := by
    field_simp
    ring
  have htri : |(a : ℝ) * h - (k : ℝ) * q| ≤
      (q : ℝ) * |α * h - k| + (q : ℝ) * |α - (a : ℝ) / q| * |(h : ℝ)| := by
    rw [hid]
    calc
      _ ≤ |(q : ℝ) * (α * h - k)| + |(q : ℝ) * (α - (a : ℝ) / q) * h| :=
        abs_sub _ _
      _ = _ := by simp only [abs_mul, abs_of_pos hqR]
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * q)).mpr
  nlinarith

noncomputable def ramanujanWeight (R d : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 R, if d ∣ q then coefficient q * ((d : ℝ) * (μ (q / d) : ℝ)) else 0

theorem g_divisor_expansion (R n : ℕ) :
    g R n = ∑ d ∈ Finset.Icc 1 R, if d ∣ n then ramanujanWeight R d else 0 := by
  unfold g ramanujanWeight
  simp_rw [Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q hq
  have hq0 := (Finset.mem_Icc.mp hq).1
  have hg : q.gcd n ≠ 0 := (Nat.gcd_pos_of_pos_left n hq0).ne'
  rw [cRam, Int.cast_sum, Finset.mul_sum]
  have hfilter : ((Finset.Icc 1 R).filter (fun d => d ∣ q ∧ d ∣ n)) =
      (q.gcd n).divisors := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, Nat.dvd_gcd_iff]
    exact ⟨fun h => ⟨h.2, hg⟩, fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hq0,
      (Nat.le_of_dvd hq0 h.1.1).trans (Finset.mem_Icc.mp hq).2⟩, h.1⟩⟩
  rw [← hfilter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d _
  push_cast
  by_cases hq' : d ∣ q <;> by_cases hn : d ∣ n <;> simp [hq', hn]

theorem ramanujan_fourier (R N : ℕ) (t : ℝ) :
    S N (g R) t =
      ∑ d ∈ Finset.Icc 1 R, (ramanujanWeight R d : ℂ) * D (N / d) ((d : ℝ) * t) := by
  rw [show g R = _ by funext n; exact g_divisor_expansion R n]
  exact S_divisor_expansion N _ (fun d hd => (Finset.mem_Icc.mp hd).1) _ t

theorem ramanujanWeight_le (R d : ℕ) (hR : 0 < R) (hd : 0 < d) :
    ‖(ramanujanWeight R d : ℂ)‖ ≤
      (1 + Real.log (R : ℝ) / Real.log 2) * (1 + Real.log (R : ℝ)) := by
  let A := 1 + Real.log (R : ℝ) / Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hA : 0 ≤ A := by dsimp [A]; positivity
  unfold ramanujanWeight
  simp only [← Finset.sum_filter, Complex.ofReal_sum]
  rw [show (∑ q ∈ (Finset.Icc 1 R).filter (fun q => d ∣ q),
        (↑(coefficient q * ((d : ℝ) * (μ (q / d) : ℝ))) : ℂ)) =
      ∑ k ∈ Finset.Icc 1 (R / d),
        (↑(coefficient (d * k) * ((d : ℝ) * (μ k : ℝ))) : ℂ) by
    symm
    apply Finset.sum_nbij' (d * ·) (· / d)
    · intro m hm
      obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hm
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd hm1,
          (Nat.mul_comm d m ▸ (Nat.le_div_iff_mul_le hd).mp hmN)⟩, dvd_mul_right d m⟩
    · intro q hq
      obtain ⟨hq', hdq⟩ := Finset.mem_filter.mp hq
      obtain ⟨hq1, hqR⟩ := Finset.mem_Icc.mp hq'
      exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hq1 hdq) hd,
        Nat.div_le_div_right hqR⟩
    · intro m _
      exact Nat.mul_div_cancel_left m hd
    · intro q hq
      exact Nat.mul_div_cancel' (Finset.mem_filter.mp hq).2
    · intro m _
      rw [Nat.mul_div_cancel_left m hd] ]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ k ∈ Finset.Icc 1 (R / d), A * (1 / (k : ℝ)) := by
      apply Finset.sum_le_sum
      intro k hk
      obtain ⟨hk0, hkR⟩ := Finset.mem_Icc.mp hk
      have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
      have hk0' : (0 : ℝ) < k := by exact_mod_cast hk0
      have hdk : d * k ≤ R := Nat.mul_comm d k ▸ (Nat.le_div_iff_mul_le hd).mp hkR
      have hdk0 : 0 < d * k := Nat.mul_pos hd hk0
      have hlog : Real.log ((d * k : ℕ) : ℝ) ≤ Real.log (R : ℝ) :=
        Real.log_le_log (by exact_mod_cast hdk0) (by exact_mod_cast hdk)
      have hcoeff := (coefficient_bound hdk0).trans
        (div_le_div_of_nonneg_right (add_le_add_right (div_le_div_of_nonneg_right hlog hlog2.le) 1)
          (Nat.cast_nonneg (d * k)))
      have hμ : ‖(μ k : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast, ← Int.cast_abs]
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := k)
      simp only [Complex.ofReal_mul, norm_mul, Complex.ofReal_intCast]
      rw [show ‖((d : ℝ) : ℂ)‖ = (d : ℝ) by simp]
      refine (mul_le_mul hcoeff (mul_le_mul_of_nonneg_left hμ hd0.le) (by positivity) (by positivity)).trans_eq ?_
      push_cast
      dsimp only [A]
      field_simp
    _ ≤ ∑ k ∈ Finset.Icc 1 R, A * (1 / (k : ℝ)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.div_le_self R d))
      intro k _ _
      positivity
    _ = A * (harmonic R : ℝ) := by
      rw [← Finset.mul_sum]
      congr 1
      rw [show Finset.Icc 1 R = Finset.Ioc 0 R by ext n; simp; omega]
      clear hA A hR1 hR
      induction R with
      | zero => simp [harmonic]
      | succ R ih =>
          rw [Finset.sum_Ioc_succ_top (Nat.zero_le R), ih]
          simp [harmonic, Finset.sum_range_succ, Rat.cast_sum, Rat.cast_inv,
            Rat.cast_natCast, one_div]
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log R) hA

open Finset in
private theorem sum_variable_D_of_separated {ι : Type*} (s : Finset ι) (N : ι → ℕ) (K : ℕ) (hK : 0 < K)
    (x : ι → ℝ) {A : ℝ} (hA : 0 ≤ A)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 / (K : ℝ) ≤ |Int.fract (x i) - Int.fract (x j)|)
    (hcap : ∀ i ∈ s, ‖D (N i) (x i)‖ ≤ A) :
    ∑ i ∈ s, ‖D (N i) (x i)‖ ≤ 2 * (A + ((K + 1 : ℕ) : ℝ) * (1 + Real.log ((K + 1 : ℕ) : ℝ))) := by
  classical
  let low := s.filter (fun i => Int.fract (x i) ≤ 1 / 2)
  let high := s.filter (fun i => ¬ Int.fract (x i) ≤ 1 / 2)
  let u := fun i => ‖D (N i) (x i)‖
  have hi (i : ι) : Int.fract (x i) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hlow := separated_one_sided_row low K hK (fun i => Int.fract (x i)) u hA
    (fun i _ => hi i)
    (fun i hi j hj hn => hsep i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 hn)
    (fun i hi => hcap i (mem_filter.mp hi).1)
    (fun i hi hp => by
      have hm : min (Int.fract (x i)) (1 - Int.fract (x i)) = Int.fract (x i) :=
        min_eq_left (by linarith [(mem_filter.mp hi).2])
      simpa only [hm] using D_le_inv_fract (N i) (x i) (by rw [hm]; exact hp))
  have hhigh := separated_one_sided_row high K hK (fun i => 1 - Int.fract (x i)) u hA
    (fun i _ => ⟨by have := (hi i).2; linarith, by have := (hi i).1; linarith⟩)
    (fun i hi j hj hn => by
      have hh := hsep i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 hn
      rw [show 1 - Int.fract (x i) - (1 - Int.fract (x j)) =
        Int.fract (x j) - Int.fract (x i) by ring, abs_sub_comm]
      exact hh)
    (fun i hi => hcap i (mem_filter.mp hi).1)
    (fun i hi hp => by
      have hh := lt_of_not_ge (mem_filter.mp hi).2
      have hm : min (Int.fract (x i)) (1 - Int.fract (x i)) = 1 - Int.fract (x i) :=
        min_eq_right (by linarith)
      simpa only [hm] using D_le_inv_fract (N i) (x i) (by rw [hm]; exact hp))
  have he : ∑ i ∈ low, u i + ∑ i ∈ high, u i = ∑ i ∈ s, u i :=
    sum_filter_add_sum_filter_not s (fun i => Int.fract (x i) ≤ 1 / 2) u
  change ∑ i ∈ s, u i ≤ _
  rw [← he]
  linarith only [hlow, hhigh]

/-- The divisor frequencies of the model occupy one separated row because
the Diophantine error has the full Dirichlet denominator. -/
theorem ramanujan_fourier_le (R N q B : ℕ) (a : ℤ) (t : ℝ)
    (hR : 0 < R) (hRq : R < q) (hRB : 2 * R ≤ B)
    (hcop : IsCoprime a (q : ℤ)) (herr : |t - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * B)) :
    ‖S N (g R) t‖ ≤
      ((1 + Real.log (R : ℝ) / Real.log 2) * (1 + Real.log (R : ℝ))) *
        (2 * (2 * (q : ℝ) + ((2 * q + 1 : ℕ) : ℝ) *
          (1 + Real.log ((2 * q + 1 : ℕ) : ℝ)))) := by
  let s := Finset.Icc 1 R
  let x : ℕ → ℝ := fun d => (d : ℝ) * t
  let C := (1 + Real.log (R : ℝ) / Real.log 2) * (1 + Real.log (R : ℝ))
  have hq : 0 < q := by omega
  have hB : 0 < B := by omega
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hbound (h : ℤ) (hne : h ≠ 0) (hh : |h| ≤ (R : ℤ)) (k : ℤ) :
      1 / (2 * (q : ℝ)) ≤ |t * (h : ℝ) - k| :=
    separation_of_strong_approximation t a q B hq hB hcop herr h hne
      (hh.trans_lt (by exact_mod_cast hRq))
      ((mul_le_mul_of_nonneg_left hh (by norm_num)).trans (by exact_mod_cast hRB)) k
  have hsep (i : ℕ) (hi : i ∈ s) (j : ℕ) (hj : j ∈ s) (hij : i ≠ j) :
      1 / ((2 * q : ℕ) : ℝ) ≤ |Int.fract (x i) - Int.fract (x j)| := by
    have hi' := Finset.mem_Icc.mp hi
    have hj' := Finset.mem_Icc.mp hj
    have h := hbound ((i : ℤ) - j) (by omega) (by rw [abs_le]; omega)
      (⌊x i⌋ - ⌊x j⌋)
    rw [Nat.cast_mul, Nat.cast_ofNat]
    convert h using 1
    congr 1
    simp only [x, Int.fract, Int.cast_sub, Int.cast_natCast]
    ring
  have hcap (d : ℕ) (hd : d ∈ s) : ‖D (N / d) (x d)‖ ≤ 2 * (q : ℝ) := by
    have hd' := Finset.mem_Icc.mp hd
    have h := hbound (d : ℤ) (by omega) (by simpa using hd'.2) (round (x d))
    simp only [Int.cast_natCast, mul_comm t] at h
    change 1 / (2 * (q : ℝ)) ≤ |x d - round (x d)| at h
    rw [abs_sub_round_eq_min] at h
    have hD := D_le_inv_fract (N / d) (x d) (lt_of_lt_of_le (by positivity) h)
    exact hD.trans ((one_div_le_one_div_of_le (by positivity) h).trans_eq (by simp))
  have hC : 0 ≤ C := by
    have h1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
    dsimp [C]
    positivity
  rw [ramanujan_fourier]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ d ∈ s, C * ‖D (N / d) (x d)‖ := by
      apply Finset.sum_le_sum
      intro d hd
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        (ramanujanWeight_le R d hR (Finset.mem_Icc.mp hd).1) (norm_nonneg _)
    _ = C * ∑ d ∈ s, ‖D (N / d) (x d)‖ := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_variable_D_of_separated s (N / ·) (2 * q) (by omega) x (by positivity) hsep hcap) hC

theorem minor_sizes {N q : ℕ} (hN : 1 ≤ N) (hRq : R₁ N < q) (hqQ : q ≤ Q N) :
    0 < R₁ N ∧ 2 * R₁ N ≤ Q N ∧
      (N : ℝ) ^ (1 / 3 : ℝ) ≤ q ∧ (q : ℝ) ≤ 5 * (N : ℝ) ^ (2 / 3 + 1 / 10000 : ℝ) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  let A := (N : ℝ) ^ (1 / 3 : ℝ)
  let B := (N : ℝ) ^ (2 / 3 + 1 / 10000 : ℝ)
  have hA : 1 ≤ A := Real.one_le_rpow hN1 (by norm_num)
  have hAB : A ≤ B := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hRB : ((R₁ N : ℕ) : ℝ) ≤ A := Nat.floor_le (by linarith)
  have hQR : 4 * B ≤ (Q N : ℝ) := Nat.le_ceil _
  have hqR : (q : ℝ) ≤ Q N := by exact_mod_cast hqQ
  have hceil : (Q N : ℝ) < 4 * B + 1 := Nat.ceil_lt_add_one (show 0 ≤ 4 * B by linarith)
  refine ⟨Nat.floor_pos.mpr hA, ?_, ?_, show (q : ℝ) ≤ 5 * B by linarith⟩
  · exact_mod_cast (show (2 : ℝ) * (R₁ N : ℝ) ≤ Q N by linarith)
  · exact (Nat.lt_floor_add_one A).le.trans (by exact_mod_cast Nat.succ_le_of_lt hRq)

theorem model_size_bound {N q : ℕ} (hN : 1 ≤ N) (hRq : R₁ N < q) (hqQ : q ≤ Q N) :
    (q : ℝ) + (N : ℝ) / q ≤ 6 * (N : ℝ) ^ (2 / 3 + 1 / 10000 : ℝ) := by
  obtain ⟨_, _, ha, hb⟩ := minor_sizes hN hRq hqQ
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hdiv : (N : ℝ) / q ≤ (N : ℝ) ^ (2 / 3 : ℝ) := by
    calc
      _ ≤ (N : ℝ) / (N : ℝ) ^ (1 / 3 : ℝ) :=
        div_le_div_of_nonneg_left hn.le (Real.rpow_pos_of_pos hn _) ha
      _ = _ := by
        calc
          _ = (N : ℝ) ^ (1 : ℝ) / (N : ℝ) ^ (1 / 3 : ℝ) := by rw [Real.rpow_one]
          _ = _ := by
            rw [← Real.rpow_sub hn]
            congr 1
            norm_num
  have hh : (N : ℝ) ^ (2 / 3 : ℝ) ≤ (N : ℝ) ^ (2 / 3 + 1 / 10000 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  linarith

private theorem log_budget (C δ : ℝ) (hδ : 0 < δ) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, C * (Real.log (N : ℝ)) ^ k ≤ (N : ℝ) ^ δ / 2 := by
  have h := (isLittleO_log_rpow_rpow_atTop (k : ℝ) hδ).def
    (show 0 < 1 / (2 * (|C| + 1)) by positivity)
  have hp : ∀ᶠ x : ℝ in atTop, C * (Real.log x) ^ k ≤ x ^ δ / 2 := by
    filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with x hx h1
    have hx0 : 0 < x := by linarith
    have hlog : 0 ≤ (Real.log x) ^ k := pow_nonneg (Real.log_nonneg h1) _
    change ‖(Real.log x) ^ (k : ℝ)‖ ≤ _ at hx
    rw [Real.rpow_natCast, Real.norm_eq_abs, abs_of_nonneg hlog,
      Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx0.le _)] at hx
    have hC : 0 ≤ |C| + 1 := by positivity
    have hh := mul_le_mul_of_nonneg_left hx hC
    have he : (|C| + 1) * (1 / (2 * (|C| + 1)) * x ^ δ) = x ^ δ / 2 := by
      field_simp
    rw [he] at hh
    exact (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) hlog).trans hh
  exact hp.natCast_atTop

theorem progression_minor_eventually (η : ℝ) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ d : ℕ, 1 ≤ d → d ≤ N →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∉ major N →
        ‖S N (progressionModel d) t‖ ≤ (N : ℝ) ^ (2 / 3 + 1 / 10000 + η) / 2 := by
  obtain ⟨A, hA, hdiv⟩ := MinorDivisorBounds.divisor_card_le_rpow
    (δ := η / 2) (by positivity)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [log_budget (24 * A / Real.log 2) (η / 2) (by positivity) 1,
    eventually_ge_atTop (2 : ℕ)] with N hlog hN
  intro d hd hdN t ht htminor
  have hn : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hn2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨q, a, hqR, hqQ, _, hc, herr, hsq⟩ := minor_reduced_approximation (by omega) ht htminor
  have hq : 0 < q := by omega
  have hratio := totient_ratio_le d hd
  have hlN : Real.log 2 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) hn2
  have hl : Real.log (d : ℝ) ≤ Real.log (N : ℝ) := Real.log_le_log hdr (by exact_mod_cast hdN)
  have hratio' : (d : ℝ) / d.totient ≤ 2 * Real.log (N : ℝ) / Real.log 2 := by
    refine hratio.trans ?_
    rw [le_div_iff₀ hlog2]
    field_simp
    linarith
  have hd' := (hdiv d hd).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (show (d : ℝ) ≤ N by exact_mod_cast hdN) (by positivity : 0 ≤ η / 2)) hA.le)
  have hq' := mul_le_mul_of_nonneg_left (model_size_bound (by omega) hqR hqQ)
    (by norm_num : (0 : ℝ) ≤ 2)
  have hq'' : 2 * (q : ℝ) + 2 * N / q ≤ 12 * (N : ℝ) ^ (2 / 3 + 1 / 10000 : ℝ) := by
    convert hq' using 1
    · ring
    · ring
  refine (progression_fourier_le N d q a t hd hq hc.isCoprime
    (by simpa only [Int.cast_natCast] using herr.trans hsq)).trans ?_
  calc
    _ ≤ (2 * Real.log (N : ℝ) / Real.log 2) * (A * (N : ℝ) ^ (η / 2)) *
        (12 * (N : ℝ) ^ (2 / 3 + 1 / 10000 : ℝ)) :=
      mul_le_mul (mul_le_mul hratio' hd' (by positivity) (by positivity)) hq'' (by positivity) (by positivity)
    _ = ((24 * A / Real.log 2) * Real.log (N : ℝ) ^ 1) *
        ((N : ℝ) ^ (η / 2) * (N : ℝ) ^ (2 / 3 + 1 / 10000 : ℝ)) := by ring
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_right hlog (by positivity :
        0 ≤ (N : ℝ) ^ (η / 2) * (N : ℝ) ^ (2 / 3 + 1 / 10000 : ℝ))).trans_eq ?_
      rw [div_mul_eq_mul_div, ← mul_assoc, ← Real.rpow_add hn, ← Real.rpow_add hn]
      congr 2
      ring

theorem ramanujan_minor_eventually (η : ℝ) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∉ major N →
      ‖S N (g (R₁ N)) t‖ ≤ (N : ℝ) ^ (2 / 3 + 1 / 10000 + η) / 2 := by
  filter_upwards [log_budget 3000 η hη 3, eventually_ge_atTop (2 : ℕ)] with N hlog hN
  intro t ht hminor
  have hn : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hn2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨q, a, hqR, hqQ, _, hc, herr, _⟩ := minor_reduced_approximation (by omega) ht hminor
  obtain ⟨hR, hRQ, _, hq⟩ := minor_sizes (by omega) hqR hqQ
  let L := Real.log (N : ℝ)
  let L₂ := Real.log 2
  let γ : ℝ := 2 / 3 + 1 / 10000
  have hL₂ : 1 / 2 ≤ L₂ := by dsimp [L₂]; linarith [Real.log_two_gt_d9]
  have hL₂pos : 0 < L₂ := by linarith
  have hL : L₂ ≤ L := Real.log_le_log (by norm_num) hn2
  have hLpos : 0 < L := hL₂pos.trans_le hL
  have hRpos : (0 : ℝ) < R₁ N := by exact_mod_cast hR
  have hRle : (R₁ N : ℝ) ≤ N := by
    refine (Nat.floor_le (Real.rpow_nonneg hn.le _)).trans ?_
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hn1 (show (1 / 3 : ℝ) ≤ 1 by norm_num)
  have hlogR := Real.log_le_log hRpos hRle
  have hlogR0 : 0 ≤ Real.log (R₁ N : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast hR
  have h1 : 1 + Real.log (R₁ N : ℝ) / L₂ ≤ 4 * L := by
    have h : Real.log (R₁ N : ℝ) / L₂ ≤ 2 * L := by
      rw [div_le_iff₀ hL₂pos]
      nlinarith only [hlogR, mul_nonneg hLpos.le (show 0 ≤ 2 * L₂ - 1 by linarith)]
    linarith
  have h2 : 1 + Real.log (R₁ N : ℝ) ≤ 3 * L := by linarith
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hqN : (q : ℝ) ≤ 5 * N := hq.trans
    (mul_le_mul_of_nonneg_left (by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hn1 (show γ ≤ 1 by dsimp [γ]; norm_num)) (by norm_num))
  let T : ℝ := (2 * q + 1 : ℕ)
  have hT0 : 0 < T := by dsimp [T]; positivity
  have hT1 : 1 ≤ T := by
    dsimp [T]
    exact_mod_cast (show 1 ≤ 2 * q + 1 by omega)
  have hTq : T ≤ 3 * q := by dsimp [T]; push_cast; linarith
  have hTN : T ≤ 16 * N := by dsimp [T]; push_cast; linarith
  have hlogT : Real.log T ≤ 5 * L := by
    refine (Real.log_le_log hT0 hTN).trans ?_
    rw [Real.log_mul (by norm_num : (16 : ℝ) ≠ 0) hn.ne',
      show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]
    change 4 * L₂ + L ≤ 5 * L
    linarith
  have hrow : 2 * (2 * (q : ℝ) + T * (1 + Real.log T)) ≤ 50 * q * L := by
    have hTL : T * (1 + Real.log T) ≤ (3 * q) * (7 * L) := by
      exact mul_le_mul hTq (by linarith)
        (by linarith [Real.log_nonneg hT1]) (by positivity)
    nlinarith only [hTL, mul_nonneg (show (0 : ℝ) ≤ q by positivity)
      (show 0 ≤ 2 * L - 1 by linarith)]
  have hbound := ramanujan_fourier_le (R₁ N) N q (Q N) a t hR hqR hRQ hc.isCoprime
    (by simpa only [Int.cast_natCast] using herr)
  have hbound' : ‖S N (g (R₁ N)) t‖ ≤ (4 * L * (3 * L)) * (50 * q * L) :=
    hbound.trans (mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity))
      hrow (by positivity) (by positivity))
  calc
    _ ≤ (600 * L ^ 3) * q := hbound'.trans_eq (by ring)
    _ ≤ (600 * L ^ 3) * (5 * (N : ℝ) ^ γ) := mul_le_mul_of_nonneg_left hq (by positivity)
    _ = (3000 * L ^ 3) * (N : ℝ) ^ γ := by ring
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_right hlog (Real.rpow_nonneg hn.le γ)).trans_eq ?_
      rw [div_mul_eq_mul_div, ← Real.rpow_add hn, add_comm η]

theorem low_amplitude_minor_budget :
    Small (fun N => energy ((bad N \ major N) \ highAmplitude N) (F N (R₁ N))) := by
  apply low_amplitude_small
  filter_upwards [ramanujan_minor_eventually (6672 / 10000 - (2 / 3 + 1 / 10000 : ℝ)) (by norm_num)]
    with N hN
  intro t ht hminor
  have h := hN t ht hminor
  rw [show (2 / 3 + 1 / 10000 + (6672 / 10000 - (2 / 3 + 1 / 10000)) : ℝ) =
      6672 / 10000 by ring] at h
  exact h.trans (by
    unfold amplitudeThreshold
    linarith [Real.rpow_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N) (6672 / 10000)])

theorem high_amplitude_minor_transfer :
    ∀ᶠ N : ℕ in atTop, ∀ d : ℕ, 1 ≤ d → d ≤ N →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∉ major N → t ∈ highAmplitude N →
        ‖F N (R₁ N) t‖ ≤ 2 * ‖primeSum N t‖ ∧
          ‖primeSum N t‖ ≤ 2 * ‖primeSum N t - S N (progressionModel d) t‖ := by
  let η : ℝ := 6672 / 10000 - (2 / 3 + 1 / 10000)
  have hη : 0 < η := by dsimp [η]; norm_num
  have hex : (2 / 3 + 1 / 10000 + η : ℝ) = 6672 / 10000 := by dsimp [η]; ring
  filter_upwards [ramanujan_minor_eventually η hη, progression_minor_eventually η hη] with N hg hu
  intro d hd hdN t ht hminor hhigh
  apply high_amplitude_transfer hhigh
  · simpa only [hex, amplitudeThreshold] using hg t ht hminor
  · simpa only [hex, amplitudeThreshold] using hu d hd hdN t ht hminor

def highMinorSet (N : ℕ) : Set ℝ :=
  (bad N \ major N) ∩ highAmplitude N

theorem measurableSet_highAmplitude (N : ℕ) : MeasurableSet (highAmplitude N) :=
  (isOpen_lt continuous_const (continuous_S N _).norm).measurableSet

theorem measurableSet_highMinorSet (N : ℕ) : MeasurableSet (highMinorSet N) :=
  ((measurableSet_bad N).diff (measurableSet_major N)).inter (measurableSet_highAmplitude N)

/-- The remaining minor-arc budget is the prime-sum budget on the high set. -/
theorem minor_budget_of_high_prime_energy
    (hhigh : Small (fun N => energy (highMinorSet N) (primeSum N))) : MinorBudget := by
  apply small_of_eventually_le (v := fun N =>
    4 * energy (highMinorSet N) (primeSum N) +
      energy ((bad N \ major N) \ highAmplitude N) (F N (R₁ N)))
  · filter_upwards [high_amplitude_minor_transfer, eventually_ge_atTop (1 : ℕ)] with N hN hN1
    rw [energy_split ((measurableSet_bad N).diff (measurableSet_major N))
      (measurableSet_highAmplitude N) (continuous_F N (R₁ N))]
    apply add_le_add_left
    have hmf := measurableSet_highMinorSet N
    change energy (highMinorSet N) (F N (R₁ N)) ≤ _
    unfold energy
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by norm_num)
      (intervalIntegrable_indicator hmf ((continuous_F N (R₁ N)).norm.pow 2))
      ((intervalIntegrable_indicator hmf ((continuous_S N _).norm.pow 2)).const_mul 4) ?_
    intro t ht
    by_cases ha : t ∈ highMinorSet N
    · simp only [Set.indicator_of_mem ha]
      have hp := (hN 1 le_rfl hN1 t ht ha.1.2 ha.2).1
      change ‖F N (R₁ N) t‖ ^ 2 ≤ 4 * ‖primeSum N t‖ ^ 2
      exact (pow_le_pow_left₀ (norm_nonneg _) hp 2).trans_eq (by ring)
    · simp [ha]
  · exact small_add (small_const_mul hhigh (by norm_num)) low_amplitude_minor_budget

/-- A uniform pointwise estimate on a subset of the bad set converts to a
sublinear energy estimate at the exact mass exponent. -/
theorem small_energy_of_bad_sup {A : ℕ → Set ℝ} {f : ℕ → ℝ → ℂ}
    (hm : ∀ N, MeasurableSet (A N)) (hsub : ∀ N, A N ⊆ bad N)
    (hf : ∀ N, Continuous (f N)) {σ C : ℝ} (hσ : 2 * σ - 67 / 200 < 1)
    (hC : 0 < C) (k : ℕ)
    (hpoint : ∀ᶠ N in atTop, ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∈ A N →
      ‖f N t‖ ≤ C * (N : ℝ) ^ σ * Real.log (N : ℝ) ^ k) :
    Small (fun N => energy (A N) (f N)) := by
  obtain ⟨K, hK, hmass⟩ := mass_bound
  apply small_of_eventually_le (v := fun N =>
    (C ^ 2 * K) * ((N : ℝ) ^ (2 * σ - 67 / 200) * Real.log (N : ℝ) ^ (2 * k + 2)))
  · filter_upwards [hpoint, hmass, eventually_ge_atTop (2 : ℕ)] with N hh hmassN hN
    let X : ℝ := N
    let L := Real.log X
    let P := C * X ^ σ * L ^ k
    have hX : 0 < X := by dsimp [X]; exact_mod_cast (by omega : 0 < N)
    have hI : IntervalIntegrable ((bad N).indicator (fun _ => (1 : ℝ))) volume 0 1 :=
      intervalIntegrable_indicator (measurableSet_bad N) continuous_const
    have hbound : energy (A N) (f N) ≤ P ^ 2 * mass (bad N) := by
      unfold energy mass
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by norm_num)
        (intervalIntegrable_indicator (hm N) ((hf N).norm.pow 2)) (hI.const_mul _) ?_
      intro t ht
      by_cases ha : t ∈ A N
      · simp only [Set.indicator_of_mem ha, Set.indicator_of_mem (hsub N ha), mul_one]
        exact pow_le_pow_left₀ (norm_nonneg _) (hh t ht ha) 2
      · simp only [Set.indicator_of_notMem ha]
        exact mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    calc
      _ ≤ P ^ 2 * (K * X ^ (-(67 / 200 : ℝ)) * L ^ 2) :=
        hbound.trans (mul_le_mul_of_nonneg_left hmassN (sq_nonneg P))
      _ = _ := by
        have hpow : (X ^ σ) ^ (2 : ℕ) * X ^ (-(67 / 200 : ℝ)) = X ^ (2 * σ - 67 / 200) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hX.le, ← Real.rpow_add hX]
          congr 1
          push_cast
          ring
        change P ^ 2 * (K * X ^ (-(67 / 200 : ℝ)) * L ^ 2) =
          (C ^ 2 * K) * (X ^ (2 * σ - 67 / 200) * L ^ (2 * k + 2))
        rw [pow_add, pow_mul]
        unfold P
        rw [mul_pow, mul_pow, ← hpow]
        rw [← pow_mul L k 2, mul_comm k 2, pow_mul]
        ring
  · exact small_const_mul (small_rpow_log hσ _) (by positivity)

/-- The dyadic regrouping can absorb its fixed factor into exponent 0.3331
while keeping the entire cubic window below the digit cutoff. -/
theorem typeII_window_log :
    ∀ᶠ N : ℕ in atTop, ∀ Z : ℕ, 0 < Z →
      (Z : ℝ) ≤ (N : ℝ) ^ (3331 / 10000 : ℝ) → Nat.log 2 (Z ^ 3) ≤ ell N := by
  filter_upwards [log_budget 16 (7 / 10000) (by norm_num) 2,
    eventually_ge_atTop (2 : ℕ)] with N hlog hN
  intro Z hZ hsize
  let X : ℝ := N
  let Y := X / (16 * Real.log X ^ 2)
  have hX1 : 1 < X := by dsimp [X]; exact_mod_cast hN
  have hX : 0 < X := by linarith
  have hL : 0 < Real.log X := Real.log_pos hX1
  have hY : 0 < Y := by dsimp [Y]; positivity
  have hpow : (Z : ℝ) ^ 3 ≤ X ^ (9993 / 10000 : ℝ) :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hsize 3).trans_eq (by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX.le]
      congr 1
      norm_num)
  have hXY : X ^ (9993 / 10000 : ℝ) ≤ Y := by
    apply (le_div_iff₀ (show 0 < 16 * Real.log X ^ 2 by positivity)).mpr
    have ht : 16 * Real.log X ^ 2 ≤ X ^ (7 / 10000 : ℝ) := hlog.trans
      (by linarith [Real.rpow_nonneg hX.le (7 / 10000)])
    refine (mul_le_mul_of_nonneg_left ht (Real.rpow_nonneg hX.le _)).trans_eq ?_
    rw [← Real.rpow_add hX, show (9993 / 10000 + 7 / 10000 : ℝ) = 1 by norm_num,
      Real.rpow_one]
  have h2 : (2 : ℝ) ^ Nat.log 2 (Z ^ 3) ≤ Y := by
    have hz : Z ^ 3 ≠ 0 := pow_ne_zero _ hZ.ne'
    exact (by exact_mod_cast Nat.pow_log_le_self 2 hz :
      (2 : ℝ) ^ Nat.log 2 (Z ^ 3) ≤ (Z : ℝ) ^ 3).trans (hpow.trans hXY)
  have h := Real.log_le_log (by positivity) h2
  rw [Real.log_pow] at h
  apply Nat.le_floor
  exact (le_div_iff₀ (Real.log_pos (by norm_num))).mpr h

end LinnikK3Outside
