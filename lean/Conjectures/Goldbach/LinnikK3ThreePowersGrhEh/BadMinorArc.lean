import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic


namespace Conjectures.Goldbach.LinnikK3ThreePowersGrhEh.BundledOutside

open scoped BigOperators ENNReal
open Finset Filter MeasureTheory Asymptotics

namespace LinnikK3Outside.BadMinorArc

noncomputable section

theorem lowEnergy {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (B : Set Ω) (S : Ω → ℂ) (A : ℝ) (hB : MeasurableSet B) (hS : Measurable S) :
    (∫⁻ x in B ∩ {x | ‖S x‖ ≤ A}, ENNReal.ofReal (‖S x‖ ^ 2) ∂μ) ≤
      ENNReal.ofReal (A ^ 2) * μ B := by
  have hset : MeasurableSet (B ∩ {x | ‖S x‖ ≤ A}) :=
    hB.inter (measurableSet_le hS.norm measurable_const)
  calc
    _ ≤ ∫⁻ _ in B ∩ {x | ‖S x‖ ≤ A}, ENNReal.ofReal (A ^ 2) ∂μ :=
      setLIntegral_mono' hset (fun x hx ↦
        ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hx.2 2))
    _ ≤ _ := by
      rw [setLIntegral_const]
      gcongr
      exact Set.inter_subset_left


theorem modelAtHighAmplitude (S U : ℂ) (A : ℝ) (hS : A ≤ ‖S‖)
    (hU : ‖U‖ ≤ A / 2) : ‖S‖ ≤ 2 * ‖S - U‖ := by
  have h := norm_add_le (S - U) U
  rw [sub_add_cancel] at h
  linarith

theorem lowBudgetArithmetic {N C : ℝ} (hN : 0 ≤ N) :
    ENNReal.ofReal ((N ^ (6672/10000 : ℝ)) ^ 2) *
      ENNReal.ofReal (C * N ^ (-(67/200) : ℝ) * (Real.log N) ^ (67/100 : ℝ)) =
      ENNReal.ofReal (C * N ^ (9994/10000 : ℝ) * (Real.log N) ^ (67/100 : ℝ)) := by
  by_cases h : N = 0
  · subst N
    norm_num [Real.zero_rpow]
  · rw [← ENNReal.ofReal_mul (sq_nonneg _), ← Real.rpow_mul_natCast hN]
    have hsplit : (6672/10000 : ℝ) * (2 : ℕ) + (-(67/200) : ℝ) = 9994/10000 := by norm_num
    congr 1
    calc
      _ = C * (N ^ ((6672/10000 : ℝ)*(2:ℕ)) * N ^ (-(67/200) : ℝ)) *
          Real.log N ^ (67/100 : ℝ) := by ring
      _ = _ := by rw [← Real.rpow_add (lt_of_le_of_ne hN (Ne.symm h)), hsplit]

theorem lowBudgetLittleO (C : ℝ) :
    (fun N : ℝ ↦ C * N ^ (9994/10000 : ℝ) * (Real.log N) ^ (67/100 : ℝ))
      =o[atTop] (fun N ↦ N) := by
  have h := (isLittleO_log_rpow_rpow_atTop (s := 6/10000) (67/100)
    (by norm_num)).mul_isBigO (isBigO_refl (fun N : ℝ ↦ C * N ^ (9994/10000 : ℝ)) atTop)
  refine (h.congr_left (fun N ↦ by ring)).trans_isBigO ?_
  refine (isBigO_const_mul_self C (fun N : ℝ ↦ N) atTop).congr' ?_ (EventuallyEq.rfl)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
  rw [← mul_left_comm, ← Real.rpow_add hN]
  norm_num

theorem liftZeroIff {s i : ℕ} {u v : ℤ} (his : i ≤ s) (hu : u.natAbs < 2^i) :
    2*u + (2 : ℤ)^(s+1)*v = 0 ↔ u = 0 ∧ v = 0 := by
  constructor
  · intro hz
    rw [pow_succ] at hz
    have he : u = -((2 : ℤ)^s*v) := by linarith
    by_cases hv : v = 0
    · simp [hv] at he
      exact ⟨he, hv⟩
    · have h : 0 < v.natAbs := Int.natAbs_pos.mpr hv
      have hpow : (2 : ℕ)^i ≤ 2^s := Nat.pow_le_pow_right (by decide) his
      rw [he, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_pow] at hu
      change 2^s * v.natAbs < 2^i at hu
      exact False.elim ((not_lt_of_ge (hpow.trans (Nat.le_mul_of_pos_right _ h))) hu)
  · rintro ⟨rfl, rfl⟩
    simp

private theorem sumCyclicShift {E : Type*} [AddCommMonoid E] (x : ℕ → E)
    {l : ℕ} (hl : 0 < l) (r : ℕ) :
    (∑ s ∈ range l, x (Nat.mod (s+r) l)) = ∑ s ∈ range l, x s := by
  refine sum_bij (fun s _ ↦ Nat.mod (s+r) l) (fun s _ ↦ mem_range.mpr (Nat.mod_lt _ hl)) ?_ ?_ ?_
  · intro a ha b hb hab
    exact (Nat.ModEq.add_right_cancel' r (show a+r ≡ b+r [MOD l] from hab)).eq_of_lt_of_lt
      (mem_range.mp ha) (mem_range.mp hb)
  · intro b hb
    let a := Nat.mod (b + (l - Nat.mod r l)) l
    refine ⟨a, mem_range.mpr (Nat.mod_lt _ hl), ?_⟩
    have hr : Nat.mod r l < l := Nat.mod_lt r hl
    have h : b + (l - Nat.mod r l) + Nat.mod r l = b+l := by omega
    calc
      Nat.mod (a + r) l = Nat.mod ((b + (l - Nat.mod r l)) + r) l := Nat.mod_add_mod ..
      _ = Nat.mod ((b + (l - Nat.mod r l)) + Nat.mod r l) l :=
        (Nat.add_mod_mod ..).symm
      _ = Nat.mod (b + l) l := congrArg (fun a ↦ Nat.mod a l) h
      _ = b := (Nat.add_mod_right b l).trans (Nat.mod_eq_of_lt (mem_range.mp hb))
  · intros
    rfl

def cyclicMean (l m : ℕ) (x : ℕ → ℝ) (s : ℕ) : ℝ :=
  (∑ k ∈ range m, x (Nat.mod (s+k) l)) / m

theorem cyclicCover {l m : ℕ} (hl : 0 < l) (hm : 0 < m) (x : ℕ → ℝ) (b : ℝ)
    (h : b < (∑ s ∈ range l, x s) / l) :
    ∃ s ∈ range l, b < cyclicMean l m x s := by
  by_contra! hn
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have hs := sum_le_sum hn
  simp only [cyclicMean, ← sum_div, sum_const, card_range, nsmul_eq_mul] at hs
  rw [sum_comm] at hs
  simp_rw [sumCyclicShift x hl, sum_const, card_range, nsmul_eq_mul] at hs
  rw [mul_div_cancel_left₀ _ hm'.ne'] at hs
  exact (not_lt_of_ge hs) (by simpa only [mul_comm b (l : ℝ)] using (lt_div_iff₀ hl').mp h)

section Schur

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]

omit [SFinite μ] in
theorem cutHighRow (f L : Ω → ℝ≥0∞) (T W H : ℝ≥0∞)
    (hf : Measurable f) (hL : Measurable L)
    (hT : T ≠ 0) (hTtop : T ≠ ⊤) (hrow : ∀ x, H < L x → T ≤ L x - W) :
    (∫⁻ x in {x | H < L x}, f x ∂μ) ≤
      (∫⁻ x, f x * (L x - W) ∂μ) / T := by
  have hset : MeasurableSet {x | H < L x} := measurableSet_lt measurable_const hL
  apply ENNReal.le_div_iff_mul_le (Or.inl hT) (Or.inl hTtop)
    |>.mpr
  rw [← lintegral_mul_const _ hf, ← lintegral_indicator hset]
  apply lintegral_mono
  intro x
  by_cases hx : H < L x
  · rw [Set.indicator_of_mem hx]
    exact mul_le_mul_right (hrow x hx) (f x)
  · rw [Set.indicator_of_notMem (show x ∉ {x | H < L x} from hx)]
    simp

theorem symmetricSchur (K : Ω → Ω → ℝ≥0∞) (f : Ω → ℝ≥0∞) (A : ℝ≥0∞)
    (hK : Measurable (Function.uncurry K)) (hf : Measurable f)
    (hsym : ∀ x y, K x y = K y x)
    (hrow : ∀ᵐ x ∂μ, (∫⁻ y, K x y ∂μ) ≤ A) :
    (∫⁻ p, K p.1 p.2 * (f p.1 * f p.2) ∂(μ.prod μ)) ≤
      A * ∫⁻ x, (f x)^2 ∂μ := by
  have hm₁ : Measurable (fun p : Ω × Ω ↦ K p.1 p.2 * f p.1 ^ 2) :=
    hK.mul ((hf.comp measurable_fst).pow_const _)
  have hm₂ : Measurable (fun p : Ω × Ω ↦ K p.1 p.2 * f p.2 ^ 2) :=
    hK.mul ((hf.comp measurable_snd).pow_const _)
  have hbound :
      (∫⁻ p : Ω × Ω, K p.1 p.2 * f p.1 ^ 2 ∂(μ.prod μ)) ≤
        A * ∫⁻ x, f x ^ 2 ∂μ := by
    rw [lintegral_prod _ hm₁.aemeasurable, ← lintegral_const_mul _ (hf.pow_const 2)]
    apply lintegral_mono_ae
    filter_upwards [hrow] with x hx
    have hkx : Measurable (K x) := hK.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_mul_const _ hkx]
    exact mul_le_mul_left hx _
  have hswap :
      (∫⁻ p : Ω × Ω, K p.1 p.2 * f p.2 ^ 2 ∂(μ.prod μ)) =
        ∫⁻ p : Ω × Ω, K p.1 p.2 * f p.1 ^ 2 ∂(μ.prod μ) := by
    rw [← lintegral_prod_swap]
    exact lintegral_congr fun p ↦ by simpa only [Prod.fst_swap, Prod.snd_swap] using
      (congrArg (fun z ↦ z * f p.1 ^ 2) (hsym p.2 p.1))
  have ham (a b : ℝ≥0∞) : a*b ≤ (2 : ℝ≥0∞)⁻¹ * (a^2+b^2) := by
    by_cases ha : a = ⊤
    · subst a
      simp
    by_cases hb : b = ⊤
    · subst b
      simp
    lift a to NNReal using ha
    lift b to NNReal using hb
    have h : a*b ≤ (2 : NNReal)⁻¹ * (a^2+b^2) := by
      rw [← div_eq_inv_mul]
      apply (le_div_iff₀ (by norm_num : (0 : NNReal) < 2)).mpr
      exact_mod_cast (by nlinarith [sq_nonneg ((a : ℝ) - (b : ℝ))] :
        (a : ℝ) * b * 2 ≤ (a : ℝ)^2 + (b : ℝ)^2)
    rw [← div_eq_inv_mul] at h
    rw [← ENNReal.div_eq_inv_mul]
    apply (ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))).mpr
    exact_mod_cast (le_div_iff₀ (by norm_num : (0 : NNReal) < 2)).mp h
  calc
    _ ≤ ∫⁻ p : Ω × Ω, (2 : ℝ≥0∞)⁻¹ *
          (K p.1 p.2 * f p.1 ^ 2 + K p.1 p.2 * f p.2 ^ 2) ∂(μ.prod μ) := by
      apply lintegral_mono
      intro p
      calc
        _ ≤ K p.1 p.2 * ((2 : ℝ≥0∞)⁻¹ * (f p.1 ^ 2 + f p.2 ^ 2)) :=
          mul_le_mul_right (ham (f p.1) (f p.2)) _
        _ = _ := by rw [mul_left_comm, mul_add]
    _ ≤ _ := by
      have hm : Measurable (fun p : Ω × Ω ↦
          K p.1 p.2 * f p.1 ^ 2 + K p.1 p.2 * f p.2 ^ 2) := hm₁.add hm₂
      rw [lintegral_const_mul _ hm, lintegral_add_left hm₁ _, hswap, ← two_mul,
        ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
      exact hbound

end Schur

abbrev T := AddCircle (1 : ℝ)

local instance : MeasureSpace T := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure T) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure T) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)


open scoped ComplexConjugate

def band (D : ℕ) : Finset ℤ := Ioo (-(D : ℤ)) (D : ℤ)

theorem mem_band {D : ℕ} {r : ℤ} : r ∈ band D ↔ r.natAbs < D := by
  simp only [band, mem_Ioo]
  omega

def tent (D : ℕ) (r : ℤ) : ℝ := ((D - r.natAbs : ℕ) : ℝ) / (D : ℝ)

theorem tent_range (D : ℕ) (r : ℤ) : 0 ≤ tent D r ∧ tent D r ≤ 1 := by
  constructor
  · unfold tent
    positivity
  · by_cases hD : D = 0
    · simp [tent, hD]
    · rw [tent, div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hD), one_mul]
      exact_mod_cast Nat.sub_le D r.natAbs

theorem tent_zero {D : ℕ} (hD : 0 < D) : tent D 0 = 1 := by
  simp [tent, Nat.ne_of_gt hD]

private theorem diffFiberCard (D : ℕ) (r : ℤ) :
    ((range D ×ˢ range D).filter (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - p.2 = r)).card =
      D - r.natAbs := by
  let F := (range D ×ˢ range D).filter (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - p.2 = r)
  change F.card = D - r.natAbs
  rw [← card_range (D - r.natAbs)]
  by_cases hr : 0 ≤ r
  · refine card_bij (fun p _ ↦ p.2) (fun p hp ↦ ?_) ?_ ?_
    · have h : (p.1 < D ∧ p.2 < D) ∧ (p.1 : ℤ) - p.2 = r := by
        simpa [F, mem_filter, mem_product, mem_range] using hp
      rw [mem_range]
      omega
    · intro p hp q hq he
      have h₁ : (p.1 < D ∧ p.2 < D) ∧ (p.1 : ℤ) - p.2 = r := by
        simpa [F, mem_filter, mem_product, mem_range] using hp
      have h₂ : (q.1 < D ∧ q.2 < D) ∧ (q.1 : ℤ) - q.2 = r := by
        simpa [F, mem_filter, mem_product, mem_range] using hq
      exact Prod.ext (by omega) he
    · intro k hk
      refine ⟨(k + r.natAbs, k), ?_, rfl⟩
      simp only [F, mem_filter, mem_product, mem_range] at hk ⊢
      omega
  · refine card_bij (fun p _ ↦ p.1) (fun p hp ↦ ?_) ?_ ?_
    · have h : (p.1 < D ∧ p.2 < D) ∧ (p.1 : ℤ) - p.2 = r := by
        simpa [F, mem_filter, mem_product, mem_range] using hp
      rw [mem_range]
      omega
    · intro p hp q hq he
      have h₁ : (p.1 < D ∧ p.2 < D) ∧ (p.1 : ℤ) - p.2 = r := by
        simpa [F, mem_filter, mem_product, mem_range] using hp
      have h₂ : (q.1 < D ∧ q.2 < D) ∧ (q.1 : ℤ) - q.2 = r := by
        simpa [F, mem_filter, mem_product, mem_range] using hq
      exact Prod.ext he (by omega)
    · intro k hk
      refine ⟨(k, k + r.natAbs), ?_, rfl⟩
      simp only [F, mem_filter, mem_product, mem_range] at hk ⊢
      omega

def fejer (D : ℕ) (x : T) : ℝ :=
  ‖∑ n ∈ range D, fourier (n : ℤ) x‖ ^ 2 / (D : ℝ)

theorem fejer_nonneg (D : ℕ) (x : T) : 0 ≤ fejer D x := by
  unfold fejer
  positivity

theorem fejer_continuous (D : ℕ) : Continuous (fejer D) := by
  unfold fejer
  fun_prop

private theorem fourier_norm_one (r : ℤ) (x : T) : ‖fourier r x‖ = 1 := Circle.norm_coe _

theorem fejer_expansion (D : ℕ) (x : T) :
    (fejer D x : ℂ) = ∑ r ∈ band D, (tent D r : ℂ) * fourier r x := by
  have hexpand :
      ((‖∑ n ∈ range D, fourier (n : ℤ) x‖ ^ 2 : ℝ) : ℂ) =
        ∑ p ∈ range D ×ˢ range D, fourier ((p.1 : ℤ) - p.2) x := by
    rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
    rw [mul_comm, map_sum, sum_mul]
    simp only [sum_product, mul_sum, ← fourier_neg, ← fourier_add, sub_eq_add_neg]
  have hm (p : ℕ × ℕ) (hp : p ∈ range D ×ˢ range D) : (p.1 : ℤ) - p.2 ∈ band D := by
    simp only [mem_product, mem_range] at hp
    simp only [band, mem_Ioo]
    omega
  rw [fejer, Complex.ofReal_div, hexpand, ← sum_fiberwise_of_maps_to hm,
    sum_div]
  apply sum_congr rfl
  intro r hr
  have h :
      (∑ p ∈ (range D ×ˢ range D).filter (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - p.2 = r),
        fourier ((p.1 : ℤ) - p.2) x) =
      ((D - r.natAbs : ℕ) : ℂ) * fourier r x := by
    calc
      _ = ∑ _p ∈ (range D ×ˢ range D).filter (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - p.2 = r),
          fourier r x := sum_congr rfl (fun p hp ↦ by rw [(mem_filter.mp hp).2])
      _ = _ := by rw [sum_const, diffFiberCard, nsmul_eq_mul]
  rw [h, tent, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast,
    div_mul_eq_mul_div]

theorem fejer_even (D : ℕ) (x : T) : fejer D (-x) = fejer D x := by
  unfold fejer
  congr 1
  have h (r : ℤ) : fourier r (-x) = conj (fourier r x) := by
    rw [← fourier_neg]
    simp only [fourier_apply, zsmul_neg, neg_zsmul]
  simp_rw [h, ← map_sum, Complex.norm_conj]

theorem fejer_centralLower {D : ℕ} (hD : 0 < D) {t : ℝ}
    (ht : |t| ≤ 1/(8*(D : ℝ))) : (D : ℝ)/4 ≤ fejer D (t : T) := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hp : (D : ℝ)/2 ≤ (∑ n ∈ range D, fourier (n : ℤ) (t : T)).re := by
    rw [Complex.re_sum]
    calc
      _ = ∑ _n ∈ range D, (1/2 : ℝ) := by simp [div_eq_mul_inv]
      _ ≤ _ := by
        apply sum_le_sum
        intro n hn
        have hnr : (n : ℝ) ≤ D := by exact_mod_cast (mem_range.mp hn).le
        have ht' : |2*Real.pi*(n : ℝ)*t| ≤ 1 := by
          rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi*(n : ℝ))]
          have h₁ := mul_le_mul_of_nonneg_left ht (show 0 ≤ 2*Real.pi*(n : ℝ) by positivity)
          have h₂ := mul_le_mul_of_nonneg_right hnr (show 0 ≤ 2*Real.pi by positivity)
          have h₃ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ 1/(8*(D : ℝ)) by positivity)
          calc
            _ ≤ _ := h₁.trans (by convert h₃ using 1; ring)
            _ = Real.pi/4 := by field_simp; ring
            _ ≤ 1 := by linarith [Real.pi_lt_four]
        have hcos : (1/2 : ℝ) ≤ Real.cos (2*Real.pi*(n : ℝ)*t) := by
          have hsq := pow_le_pow_left₀ (abs_nonneg _) ht' 2
          rw [sq_abs] at hsq
          linarith [Real.one_sub_sq_div_two_le_cos (x := 2*Real.pi*(n : ℝ)*t)]
        rw [fourier_coe_apply]
        have he : 2 * (Real.pi : ℂ) * Complex.I * ((n : ℤ) : ℂ) * (t : ℂ) / 1 =
            ((2*Real.pi*(n : ℝ)*t : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [Complex.ofReal_one, he, Complex.exp_ofReal_mul_I_re]
        exact hcos
  have hnorm := hp.trans (Complex.re_le_norm _)
  rw [fejer, le_div_iff₀ hD']
  nlinarith [pow_le_pow_left₀ (show 0 ≤ (D : ℝ)/2 by positivity) hnorm 2]

abbrev Torus2 := UnitAddTorus (Fin 2)

def frequencyPair (k : ℤ × ℤ) : Fin 2 → ℤ := ![k.1, k.2]

private theorem frequencyPair_injective : Function.Injective frequencyPair := by
  intro x y h
  exact Prod.ext (congrFun h 0) (congrFun h 1)

private theorem char_pair (k : ℤ × ℤ) (x : Torus2) :
    UnitAddTorus.mFourier (frequencyPair k) x = fourier k.1 (x 0) * fourier k.2 (x 1) := by
  simp [UnitAddTorus.mFourier, frequencyPair, Fin.prod_univ_two]

def doubleBand (D E : ℕ) : Finset (ℤ × ℤ) := band D ×ˢ band E

def blockCoeff (A : Set Torus2) (k : ℤ × ℤ) : ℂ :=
  ∫ y in A, UnitAddTorus.mFourier (-frequencyPair k) y

def smoothCoeff (A : Set Torus2) (D E : ℕ) (k : ℤ × ℤ) : ℂ :=
  (256 : ℂ) * (tent D k.1 : ℂ) * (tent E k.2 : ℂ) * blockCoeff A k

def smooth (A : Set Torus2) (D E : ℕ) (x : Torus2) : ℝ :=
  256 * ∫ y in A, fejer D (x 0 - y 0) * fejer E (x 1 - y 1)

private theorem smoothIntegrable (A : Set Torus2) (D E : ℕ) (x : Torus2) :
    IntegrableOn (fun y : Torus2 ↦ fejer D (x 0 - y 0) * fejer E (x 1 - y 1)) A := by
  refine Continuous.integrable_of_hasCompactSupport ?_ (.of_compactSpace _) |>.integrableOn
  exact ((fejer_continuous D).comp (continuous_const.sub (continuous_apply 0))).mul
    ((fejer_continuous E).comp (continuous_const.sub (continuous_apply 1)))

theorem smooth_nonneg (A : Set Torus2) (D E : ℕ) (x : Torus2) : 0 ≤ smooth A D E x := by
  refine mul_nonneg (by norm_num) (integral_nonneg fun y ↦ ?_)
  exact mul_nonneg (fejer_nonneg _ _) (fejer_nonneg _ _)

set_option maxHeartbeats 600000 in
theorem smooth_expansion (A : Set Torus2)
    (D E : ℕ) (x : Torus2) :
    (smooth A D E x : ℂ) =
      ∑ k ∈ doubleBand D E, smoothCoeff A D E k * UnitAddTorus.mFourier (frequencyPair k) x := by
  have hchar (k : ℤ × ℤ) :
      Integrable (fun y : Torus2 ↦ UnitAddTorus.mFourier (-frequencyPair k) y)
        (volume.restrict A) := by
    apply Integrable.integrableOn
    exact (UnitAddTorus.mFourier (-frequencyPair k)).continuous.integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hp (y : Torus2) :
      ((fejer D (x 0 - y 0) * fejer E (x 1 - y 1) : ℝ) : ℂ) =
        ∑ k ∈ doubleBand D E,
          ((tent D k.1 : ℂ) * (tent E k.2 : ℂ) *
            UnitAddTorus.mFourier (frequencyPair k) x) *
            UnitAddTorus.mFourier (-frequencyPair k) y := by
    rw [Complex.ofReal_mul, fejer_expansion, fejer_expansion, sum_mul]
    simp_rw [mul_sum]
    rw [doubleBand, sum_product]
    apply sum_congr rfl
    intro r hr
    apply sum_congr rfl
    intro s hs
    rw [show -(frequencyPair (r,s)) = frequencyPair (-r,-s) by
      ext j; fin_cases j <;> rfl]
    rw [char_pair, char_pair]
    simp only [fourier_apply, sub_eq_add_neg, smul_add, smul_neg, AddCircle.toCircle_add,
      Circle.coe_mul, neg_zsmul]
    ring
  rw [smooth, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hcast := integral_ofReal (𝕜 := ℂ) (μ := (volume : Measure Torus2).restrict A)
    (f := fun y ↦ fejer D (x 0-y 0) * fejer E (x 1-y 1))
  have hc : (256 : ℂ) * _ = _ := congrArg ((256 : ℂ) * ·) hcast
  refine hc.symm.trans ?_
  let M := fun k : ℤ × ℤ ↦ (tent D k.1 : ℂ) * (tent E k.2 : ℂ) *
    UnitAddTorus.mFourier (frequencyPair k) x
  have hchange :
      (∫ y in A, ((fejer D (x 0-y 0) * fejer E (x 1-y 1) : ℝ) : ℂ)) =
      ∫ y in A, ∑ k ∈ doubleBand D E, M k * UnitAddTorus.mFourier (-frequencyPair k) y :=
    integral_congr_ae (Filter.Eventually.of_forall hp)
  change (256 : ℂ) * (∫ y in A, ((fejer D (x 0-y 0) * fejer E (x 1-y 1) : ℝ) : ℂ)) = _
  rw [hchange, integral_finsetSum _ (fun k _ ↦ (hchar k).const_mul _), mul_sum]
  apply sum_congr rfl
  intro k hk
  rw [integral_const_mul]
  change 256 * (M k * blockCoeff A k) = _
  unfold smoothCoeff M
  ring

theorem smooth_zero {A : Set Torus2} {D E : ℕ}
    (hD : 0 < D) (hE : 0 < E) :
    smoothCoeff A D E (0,0) = (256 * (volume A).toReal : ℝ) := by
  rw [smoothCoeff, tent_zero hD, tent_zero hE, Complex.ofReal_one, mul_one, mul_one]
  have h0 : frequencyPair (0,0) = 0 := by ext j; fin_cases j <;> rfl
  simp [blockCoeff, h0, UnitAddTorus.mFourier_zero, integral_const, measureReal_def]

set_option maxHeartbeats 600000 in
theorem smooth_bessel (A : Set Torus2) (hA : MeasurableSet A) (D E : ℕ) :
    (∑ k ∈ doubleBand D E, ‖smoothCoeff A D E k‖^2) ≤
      256^2 * (volume A).toReal := by
  let f := A.indicator (fun _ ↦ (1 : ℂ))
  have hf : MemLp f 2 volume := (memLp_const (1 : ℂ)).indicator hA.nullMeasurableSet
  have hfae : (hf.toLp f : Torus2 → ℂ) =ᵐ[volume] f := hf.coeFn_toLp
  have hrepr (k : Fin 2 → ℤ) :
      UnitAddTorus.mFourierCoeff (hf.toLp f) k = UnitAddTorus.mFourierCoeff f k := by
    change (∫ y : Torus2, UnitAddTorus.mFourier (-k) y * (hf.toLp f : Torus2 → ℂ) y) =
      ∫ y : Torus2, UnitAddTorus.mFourier (-k) y * f y
    have hr : (fun y : Torus2 ↦ UnitAddTorus.mFourier (-k) y) =ᵐ[volume]
        (fun y : Torus2 ↦ UnitAddTorus.mFourier (-k) y) := Filter.EventuallyEq.rfl
    exact integral_congr_ae (hr.mul hfae)
  have hblock (k : ℤ × ℤ) :
      UnitAddTorus.mFourierCoeff f (frequencyPair k) = blockCoeff A k := by
    unfold UnitAddTorus.mFourierCoeff blockCoeff
    calc
      _ = ∫ y : Torus2, A.indicator (fun y ↦ UnitAddTorus.mFourier (-frequencyPair k) y) y := by
        apply integral_congr_ae
        refine Filter.Eventually.of_forall (fun y ↦ ?_)
        by_cases hy : y ∈ A
        · simp only [f, Set.indicator_of_mem hy, smul_eq_mul, mul_one]
        · simp only [f, Set.indicator_of_notMem hy, smul_zero]
      _ = _ := integral_indicator hA
  have hs := UnitAddTorus.hasSum_sq_mFourierCoeff (hf.toLp f)
  simp_rw [hrepr] at hs
  have hmass : (∫ y : Torus2, ‖hf.toLp f y‖ ^ 2) = (volume A).toReal := by
    have hfn : (fun y : Torus2 ↦ ‖(hf.toLp f : Torus2 → ℂ) y‖ ^ 2) =ᵐ[volume]
        (fun y ↦ ‖f y‖ ^ 2) := hfae.fun_comp (fun z : ℂ ↦ ‖z‖^2)
    rw [integral_congr_ae hfn]
    have he : (fun y ↦ ‖f y‖ ^ 2) = A.indicator (fun _ ↦ (1 : ℝ)) := by
      funext y
      by_cases hy : y ∈ A <;> simp [f, hy]
    rw [he, integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
  rw [hmass] at hs
  have hb := hs.summable.sum_le_tsum
    ((doubleBand D E).map ⟨frequencyPair, frequencyPair_injective⟩) (fun _ _ ↦ sq_nonneg _)
  rw [hs.tsum_eq, sum_map] at hb
  simp only [Function.Embedding.coeFn_mk, hblock] at hb
  apply le_trans _ (mul_le_mul_of_nonneg_left hb (show 0 ≤ (256 : ℝ)^2 by norm_num))
  rw [mul_sum]
  apply sum_le_sum
  intro k hk
  rw [smoothCoeff, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (tent_range D k.1).1,
    abs_of_nonneg (tent_range E k.2).1]
  have hweight : ‖(256 : ℂ)‖ * tent D k.1 * tent E k.2 ≤ 256 := by
    exact ((mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (tent_range D k.1).1) (tent_range E k.2).2).trans
      (mul_le_of_le_one_right (norm_nonneg _) (tent_range D k.1).2)).trans_eq (by norm_num)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg (mul_nonneg (norm_nonneg _) (tent_range D k.1).1)
    (tent_range E k.2).1) hweight 2) (sq_nonneg _)

def liftFreq (s : ℕ) (k : ℤ × ℤ) : ℤ :=
  2*k.1 + (2 : ℤ)^(s+1)*k.2

def liftPoint (s : ℕ) (x : T) : Torus2 := ![(2 : ℤ) • x, ((2 : ℤ)^(s+1)) • x]

theorem lift_character (s : ℕ) (k : ℤ × ℤ) (x : T) :
    UnitAddTorus.mFourier (frequencyPair k) (liftPoint s x) =
      fourier (liftFreq s k) x := by
  rw [char_pair, liftFreq, fourier_add]
  simp only [liftPoint, Matrix.cons_val_zero, Matrix.cons_val_one, fourier_apply, smul_smul]
  have h₁ : k.1 * 2 = 2 * k.1 := by ring
  have h₂ : k.2 * 2^(s+1) = 2^(s+1)*k.2 := by ring
  rw [h₁,h₂]

def windowMajorant (l : ℕ) (i j : ℕ → ℕ) (A : ℕ → Set Torus2) (x : T) : ℝ :=
  ∑ s ∈ range l, smooth (A s) (2^i s) (2^j s) (liftPoint s x)

def liftedSupport (l : ℕ) (i j : ℕ → ℕ) : Finset ℤ :=
  (range l).biUnion (fun s ↦ (doubleBand (2^i s) (2^j s)).image (liftFreq s))

def liftedCoeff (l : ℕ) (i j : ℕ → ℕ) (A : ℕ → Set Torus2) (r : ℤ) : ℂ :=
  ∑ s ∈ range l, ∑ k ∈ (doubleBand (2^i s) (2^j s)).filter (fun k ↦ liftFreq s k = r),
    smoothCoeff (A s) (2^i s) (2^j s) k

theorem windowMajorant_expansion (l : ℕ) (i j : ℕ → ℕ) (A : ℕ → Set Torus2)
    (x : T) :
    (windowMajorant l i j A x : ℂ) =
      ∑ r ∈ liftedSupport l i j, liftedCoeff l i j A r * fourier r x := by
  simp only [windowMajorant, Complex.ofReal_sum, smooth_expansion,
    lift_character, liftedCoeff, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro s hs
  symm
  refine Eq.trans ?_ (sum_fiberwise_of_maps_to (s := doubleBand (2^i s) (2^j s))
    (t := liftedSupport l i j) (g := liftFreq s)
    (fun k hk ↦ mem_biUnion.mpr ⟨s,hs,mem_image_of_mem _ hk⟩)
    (fun k ↦ smoothCoeff (A s) (2^i s) (2^j s) k * fourier (liftFreq s k) x))
  apply sum_congr rfl
  intro r hr
  apply sum_congr rfl
  intro k hk
  rw [(mem_filter.mp hk).2]

theorem windowMajorant_zero (l : ℕ) (i j : ℕ → ℕ) (A : ℕ → Set Torus2)
    (hi : ∀ s ∈ range l, i s ≤ s) :
    liftedCoeff l i j A 0 = (∑ s ∈ range l, 256 * (volume (A s)).toReal : ℝ) := by
  simp only [liftedCoeff, Complex.ofReal_sum]
  apply sum_congr rfl
  intro s hs
  have hfilter : (doubleBand (2^i s) (2^j s)).filter (fun k ↦ liftFreq s k = 0) = {(0,0)} := by
    ext k
    constructor
    · intro hk
      have hk' := mem_filter.mp hk
      have h₁ : k.1.natAbs < 2^i s := mem_band.mp (mem_product.mp hk'.1).1
      obtain ⟨hu,hv⟩ := (liftZeroIff (hi s hs) h₁).mp hk'.2
      exact mem_singleton.mpr (Prod.ext hu hv)
    · intro hk
      obtain rfl := mem_singleton.mp hk
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_band.mpr ?_, mem_band.mpr ?_⟩, ?_⟩
      · exact pow_pos (by decide) _
      · exact pow_pos (by decide) _
      · simp [liftFreq]
  rw [hfilter, sum_singleton, smooth_zero (by positivity) (by positivity)]

theorem band_card_le (D : ℕ) : (band D).card ≤ 2*D := by
  rw [band, Int.card_Ioo]
  omega

theorem smooth_l1 (A : Set Torus2) (hA : MeasurableSet A) (D E : ℕ) :
    (∑ k ∈ doubleBand D E, ‖smoothCoeff A D E k‖) ≤
        512 * Real.sqrt ((D : ℝ) * E * (volume A).toReal) := by
  let U := doubleBand D E
  let c : ℤ × ℤ → ℝ := fun k ↦ ‖smoothCoeff A D E k‖
  have h₁ : (∑ k ∈ U, c k)^2 ≤ (U.card : ℝ) * ∑ k ∈ U, c k ^ 2 := by
    simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] using
      (sum_mul_sq_le_sq_mul_sq U (fun _ ↦ (1 : ℝ)) c)
  have hcard : (U.card : ℝ) ≤ 4*(D : ℝ)*E := by
    dsimp only [U, doubleBand]
    rw [card_product, Nat.cast_mul, show (4 : ℝ) * D * E = (2*D)*(2*E) by ring]
    gcongr <;> exact_mod_cast band_card_le _
  have h₂ := mul_le_mul hcard (smooth_bessel A hA D E) (sum_nonneg (by intros; positivity))
    (by positivity)
  have hrad : 0 ≤ (D : ℝ) * E * (volume A).toReal := by positivity
  have hsq : (∑ k ∈ U, c k)^2 ≤ (512 * Real.sqrt ((D : ℝ) * E * (volume A).toReal))^2 := by
    refine h₁.trans (h₂.trans_eq ?_)
    rw [mul_pow, Real.sq_sqrt hrad]
    ring
  exact le_of_pow_le_pow_left₀ (by decide) (by positivity) hsq

theorem windowMajorant_weighted (l : ℕ) (i j : ℕ → ℕ) (A : ℕ → Set Torus2)
    (hA : ∀ s, MeasurableSet (A s)) (ω : ℤ → ℝ) (hω : ∀ r, 0 ≤ ω r)
    (W : ℝ) (hW : ∀ r ∈ liftedSupport l i j, ω r ≤ W) (hW₀ : 0 ≤ W) :
    (∑ r ∈ liftedSupport l i j, ‖liftedCoeff l i j A r‖ * ω r) ≤
      W * ∑ s ∈ range l, 512 *
        Real.sqrt (((2^i s : ℕ) : ℝ) * ((2^j s : ℕ) : ℝ) * (volume (A s)).toReal) := by
  let U := liftedSupport l i j
  let V := fun s ↦ doubleBand (2^i s) (2^j s)
  let c := fun s k ↦ smoothCoeff (A s) (2^i s) (2^j s) k
  have hnorm (r : ℤ) :
      ‖liftedCoeff l i j A r‖ ≤ ∑ s ∈ range l, ∑ k ∈ (V s).filter (fun k ↦ liftFreq s k = r),
        ‖c s k‖ :=
    (norm_sum_le _ _).trans (sum_le_sum (fun _ _ ↦ norm_sum_le _ _))
  calc
    _ ≤ ∑ r ∈ U, (∑ s ∈ range l, ∑ k ∈ (V s).filter (fun k ↦ liftFreq s k = r),
        ‖c s k‖) * W := by
      apply sum_le_sum
      intro r hr
      exact mul_le_mul (hnorm r) (hW r hr) (hω r)
        (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _)
    _ = W * ∑ s ∈ range l, ∑ k ∈ V s, ‖c s k‖ := by
      rw [← sum_mul, mul_comm W, sum_comm]
      congr 1
      apply sum_congr rfl
      intro s hs
      exact sum_fiberwise_of_maps_to (g := liftFreq s)
        (fun k hk ↦ mem_biUnion.mpr ⟨s,hs,mem_image_of_mem _ hk⟩) _
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum (fun s _ ↦ smooth_l1 _ (hA s) _ _)) hW₀

private def halfWidth (D E : ℕ) (k : Fin 2) : ℝ :=
  if k = 0 then 1 / (8 * (D : ℝ)) else 1 / (8 * (E : ℝ))

open Set in
set_option maxHeartbeats 600000 in
theorem smooth_ge_one {A : Set Torus2} (hA : MeasurableSet A)
    {D E : ℕ} (hD : 0 < D) (hE : 0 < E) (x : Torus2)
    (hbox : ∀ h : Fin 2 → ℝ, |h 0| ≤ 1/(8*(D : ℝ)) →
      |h 1| ≤ 1/(8*(E : ℝ)) → x - (fun k ↦ (h k : T)) ∈ A) :
    1 ≤ smooth A D E x := by
  let f : Torus2 → ℝ := A.indicator (fun y ↦ fejer D (x 0-y 0) * fejer E (x 1-y 1))
  have hpo (y : Torus2) : 0 ≤ f y := Set.indicator_nonneg (fun _ _ ↦
    mul_nonneg (fejer_nonneg _ _) (fejer_nonneg _ _)) _
  have hf : Integrable f := (integrable_indicator_iff hA).2 (smoothIntegrable A D E x)
  let B : Set (Fin 2 → ℝ) := univ.pi (fun k ↦ Ioc (-(halfWidth D E k)) (halfWidth D E k))
  let C : Set (Fin 2 → ℝ) := univ.pi (fun _ ↦ Ioc (-(1/2 : ℝ)) (1/2))
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hB : MeasurableSet B := MeasurableSet.pi Set.countable_univ (fun _ _ ↦ measurableSet_Ioc)
  have hDC : (0 : ℝ) < D := by exact_mod_cast hD
  have hEC : (0 : ℝ) < E := by exact_mod_cast hE
  have hw (k : Fin 2) : halfWidth D E k ≤ 1/2 := by
    have hd : (1 : ℝ) ≤ D := by exact_mod_cast hD
    have he : (1 : ℝ) ≤ E := by exact_mod_cast hE
    unfold halfWidth
    split
    · rw [div_le_iff₀ (by positivity)]
      linarith
    · rw [div_le_iff₀ (by positivity)]
      linarith
  have hBC : B ⊆ C := by
    intro h hh
    rw [mem_univ_pi] at hh ⊢
    exact fun k ↦ ⟨(neg_le_neg (hw k)).trans_lt (hh k).1, (hh k).2.trans (hw k)⟩
  have hmeasure : volume B =
      ENNReal.ofReal (1/(4*(D : ℝ))) * ENNReal.ofReal (1/(4*(E : ℝ))) := by
    rw [show B = univ.pi (fun k ↦ Ioc (-(halfWidth D E k)) (halfWidth D E k)) from rfl,
      volume_pi_pi, Fin.prod_univ_two, Real.volume_Ioc, Real.volume_Ioc]
    simp only [halfWidth, ↓reduceIte, h10]
    congr 2 <;> ring
  have hmass : (∫ _h in B, (D : ℝ)/4 * ((E : ℝ)/4)) = (1:ℝ)/256 := by
    rw [setIntegral_const, measureReal_def, hmeasure, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    field_simp
    ring
  let F : (Fin 2 → ℝ) → ℝ := fun h ↦ f (x - fun k ↦ (h k : T))
  have hconst : IntegrableOn (fun _ : Fin 2 → ℝ ↦ (D : ℝ)/4 * ((E : ℝ)/4)) B :=
    integrableOn_const (by rw [hmeasure]; finiteness)
  have hxmp : MeasurePreserving (fun y : Torus2 ↦ x-y) volume volume := by
    exact measurePreserving_pi (fun _ : Fin 2 ↦ (volume : Measure T))
      (fun _ : Fin 2 ↦ (volume : Measure T))
      (fun k ↦ (volume : Measure T).measurePreserving_sub_left (x k))
  have hF : IntegrableOn F C := by
    have hf' : Integrable (fun y : Torus2 ↦ f (x-y)) := hxmp.integrable_comp_of_integrable hf
    have hmap : MeasurePreserving (fun h : Fin 2 → ℝ ↦ (fun k ↦ (h k : T)) : _ → Torus2)
        (volume.restrict C) volume := by
      have hm := measurePreserving_pi (fun _ : Fin 2 ↦ volume.restrict (Ioc (-(1/2 : ℝ)) (1/2)))
        (fun _ : Fin 2 ↦ (AddCircle.haarAddCircle : Measure T))
        (fun _ : Fin 2 ↦ by
          simpa only [show -(1/2 : ℝ) + 1 = 1/2 by norm_num, AddCircle.volume_eq_smul_haarAddCircle,
            ENNReal.ofReal_one, one_smul] using
            AddCircle.measurePreserving_mk 1 (-(1/2 : ℝ)))
      rw [show (volume.restrict C) = Measure.pi
        (fun _ : Fin 2 ↦ volume.restrict (Ioc (-(1/2 : ℝ)) (1/2))) by
          dsimp only [C]; rw [volume_pi, Measure.restrict_pi_pi] ]
      exact hm
    exact hmap.integrable_comp_of_integrable hf'
  have hpoint (h : Fin 2 → ℝ) (hh : h ∈ B) :
      (D : ℝ)/4 * ((E : ℝ)/4) ≤ F h := by
    rw [mem_univ_pi] at hh
    have hadd0 : |h 0| ≤ 1/(8*(D : ℝ)) := by
      simpa only [halfWidth, ↓reduceIte] using
        (abs_le.mpr ⟨(hh 0).1.le, (hh 0).2⟩)
    have hadd1 : |h 1| ≤ 1/(8*(E : ℝ)) := by
      simpa only [halfWidth, h10, ↓reduceIte] using
        (abs_le.mpr ⟨(hh 1).1.le, (hh 1).2⟩)
    dsimp only [F, f]
    rw [Set.indicator_of_mem (hbox h hadd0 hadd1)]
    simpa [sub_sub_cancel] using
      (mul_le_mul (fejer_centralLower hD hadd0) (fejer_centralLower hE hadd1)
        (by positivity) (fejer_nonneg D (h 0 : T)))
  have hineq : (1:ℝ)/256 ≤ ∫ h in C, F h := by
    rw [← hmass]
    exact (setIntegral_mono_on hconst (hF.mono_set hBC) hB hpoint).trans
      (setIntegral_mono_set hF (ae_of_all _ fun h ↦ hpo _) (Filter.Eventually.of_forall hBC))
  have heval : (∫ h in C, F h) = ∫ y in A, fejer D (x 0-y 0) * fejer E (x 1-y 1) := by
    calc
      _ = ∫ h : Torus2, f (x-h) := by
        have hC : C = {h | ∀ k : Fin 2, h k ∈ Ioc (-(1/2 : ℝ)) (1/2)} := by
          ext h
          exact mem_univ_pi
        rw [hC]
        simpa only [F, show -(1/2 : ℝ) + 1 = 1/2 by norm_num] using
          (UnitAddTorus.integral_preimage (fun h ↦ f (x-h)) (fun _ ↦ -(1/2 : ℝ))).symm
      _ = ∫ h : Torus2, f h := by
        have hm := integral_map hxmp.measurable.aemeasurable
          (by rw [hxmp.map_eq]; exact hf.aestronglyMeasurable)
        rw [hxmp.map_eq] at hm
        exact hm.symm
      _ = _ := integral_indicator hA
  rw [heval] at hineq
  unfold smooth
  linarith

def tailLength (l m s : ℕ) : ℕ := min m (l-s)

def headLength (l m s : ℕ) : ℕ := m - tailLength l m s

theorem window_lengths {l m s : ℕ} (hm : m ≤ l) (hs : s < l) :
    tailLength l m s + headLength l m s = m ∧
    headLength l m s ≤ s ∧ s + tailLength l m s ≤ l := by
  unfold headLength tailLength
  omega

private theorem cyclic_split {V : Type*} [AddCommMonoid V] (a : ℕ → V)
    {l m s : ℕ} (hm : m ≤ l) (hs : s < l) :
    (∑ k ∈ range m, a (Nat.mod (s+k) l)) =
      (∑ k ∈ range (headLength l m s), a k) + ∑ k ∈ range (tailLength l m s), a (s+k) := by
  obtain ⟨hm', hi, hj⟩ := window_lengths hm hs
  conv_lhs => rw [← hm', sum_range_add, add_comm]
  congr 1
  · apply sum_congr rfl
    intro k hk
    have hj' : s + tailLength l m s = l := by
      have hk' := mem_range.mp hk
      unfold headLength tailLength at *
      omega
    have hk' : k < l := (mem_range.mp hk).trans_le (hi.trans hs.le)
    rw [← add_assoc, hj', add_comm l k]
    exact congrArg a ((Nat.add_mod_right k l).trans (Nat.mod_eq_of_lt hk'))
  · apply sum_congr rfl
    intro k hk
    exact congrArg a (Nat.mod_eq_of_lt (by have := mem_range.mp hk; omega))

def digitBlock (i : ℕ) (x : T) : ℂ :=
  ∑ k ∈ range i, fourier ((2 : ℤ)^k) x

def twoBlock (i j : ℕ) (x : Torus2) : ℂ :=
  ((i+j : ℕ) : ℂ)⁻¹ * (digitBlock i (x 0) + digitBlock j (x 1))

def digit (x : T) (k : ℕ) : ℂ := fourier ((2 : ℤ)^(k+1)) x

def digitMean (l : ℕ) (x : T) : ℂ :=
  (l : ℂ)⁻¹ * ∑ k ∈ range l, digit x k

private theorem digitBlock_lift (n s : ℕ) (x : T) :
    digitBlock n (((2 : ℤ)^(s+1)) • x) = ∑ k ∈ range n, digit x (s+k) := by
  apply sum_congr rfl
  intro k hk
  simp only [digit, fourier_apply, smul_smul]
  rw [← pow_add, show k + (s+1) = s+k+1 by omega]

theorem cyclic_digit_eq {l m s : ℕ} (hm : m ≤ l) (hs : s < l) (x : T) :
    twoBlock (headLength l m s) (tailLength l m s) (liftPoint s x) =
      (m : ℂ)⁻¹ * ∑ k ∈ range m, digit x (Nat.mod (s+k) l) := by
  obtain ⟨hlen,_,_⟩ := window_lengths hm hs
  simp only [twoBlock, add_comm (headLength l m s), hlen, liftPoint, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  have h0 := digitBlock_lift (headLength l m s) 0 x
  norm_num at h0
  rw [h0, digitBlock_lift, cyclic_split (digit x) hm hs]

def facetLeft (k : Fin 24) : ℂ :=
  Complex.exp ((-(2 * Real.pi * (k : ℝ) / 24 : ℝ) : ℂ) * Complex.I)

def facet (k : Fin 24) (w : ℂ) : ℝ := (facetLeft k * w).re

def faceHeight : ℝ := (59/100) * Real.cos (Real.pi / 24)

private theorem faceHeight_lower : 1/4 ≤ faceHeight := by
  have hcos : 1/2 ≤ Real.cos (Real.pi / 24) := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  unfold faceHeight
  linarith

def outsidePoly (i j : ℕ) : Set Torus2 :=
  {x | ∃ k : Fin 24, faceHeight < facet k (twoBlock i j x)}

theorem outsidePoly_measurable (i j : ℕ) : MeasurableSet (outsidePoly i j) := by
  rw [show outsidePoly i j = ⋃ k : Fin 24, {x | faceHeight < facet k (twoBlock i j x)} by
    ext x
    simp [outsidePoly] ]
  apply MeasurableSet.iUnion
  intro k
  apply measurableSet_lt measurable_const
  apply Continuous.measurable
  unfold facet twoBlock digitBlock
  fun_prop

private theorem facet_dir_norm (k : Fin 24) : ‖facetLeft k‖ = 1 := by
  rw [facetLeft, Complex.norm_exp, Complex.mul_re]
  simp

private theorem facet_perturb (k : Fin 24) (z w : ℂ) :
    facet k z - facet k w ≤ ‖z-w‖ := by
  have h := Complex.re_le_norm (facetLeft k * (z-w))
  have h' : (facetLeft k * (z-w)).re = facet k z - facet k w := by
    rw [facet, facet, mul_sub, Complex.sub_re]
  rw [h', norm_mul, facet_dir_norm, one_mul] at h
  exact h

private theorem digitBlock_perturb (i : ℕ) (x : T) {h : ℝ}
    (hh : |h| ≤ 1/(8*((2^i : ℕ) : ℝ))) :
    ‖digitBlock i (x-(h:T)) - digitBlock i x‖ ≤ 2 := by
  rw [digitBlock, digitBlock, ← sum_sub_distrib]
  have hp : (0:ℝ) < 2^i := by positivity
  have hh' : |h| ≤ 1/(8*(2:ℝ)^i) := by exact_mod_cast hh
  have hterm (k : ℕ) (hk : k ∈ range i) :
      ‖fourier ((2 : ℤ)^k) (x-(h:T)) - fourier ((2 : ℤ)^k) x‖ ≤ 4*Real.pi*(2:ℝ)^k*|h| := by
    let r := (2:ℤ)^k
    have hchar : fourier r (x-(h:T)) = fourier r x * fourier (-r) (h:T) := by
      simp only [fourier_apply, sub_eq_add_neg, smul_add, smul_neg, neg_zsmul,
        AddCircle.toCircle_add, Circle.coe_mul]
    have he : fourier (-r) (h:T) =
        Complex.exp (((-(2*Real.pi*(2:ℝ)^k*h) : ℝ) : ℂ) * Complex.I) := by
      rw [fourier_coe_apply, Complex.ofReal_one, div_one]
      push_cast
      dsimp [r]
      push_cast
      ring_nf
    have hnorm : ‖(((-(2*Real.pi*(2:ℝ)^k*h) : ℝ) : ℂ) * Complex.I)‖ =
        2*Real.pi*(2:ℝ)^k*|h| := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg,
        abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi * (2:ℝ)^k)]
    have hkp : (2:ℝ)^k ≤ 2^i := pow_le_pow_right₀ (by norm_num) (mem_range.mp hk).le
    have hle : 2*Real.pi*(2:ℝ)^k*|h| ≤ 1 := calc
      _ ≤ 2*Real.pi*(2:ℝ)^i*(1/(8*(2:ℝ)^i)) := by gcongr
      _ = Real.pi/4 := by field_simp; norm_num
      _ ≤ 1 := by linarith [Real.pi_lt_four]
    rw [hchar, ← mul_sub_one, norm_mul, fourier_norm_one, one_mul, he]
    refine (Complex.norm_exp_sub_one_le (hnorm.trans_le hle)).trans_eq ?_
    rw [hnorm]
    ring
  calc
    _ ≤ ∑ k ∈ range i, ‖fourier ((2 : ℤ)^k) (x-(h:T)) - fourier ((2 : ℤ)^k) x‖ :=
      norm_sum_le _ _
    _ ≤ ∑ k ∈ range i, 4*Real.pi*(2:ℝ)^k*|h| := sum_le_sum hterm
    _ = 4 * Real.pi * ((2:ℝ)^i - 1) * |h| := by
      rw [← sum_mul, ← mul_sum, geom_sum_eq (by norm_num : (2:ℝ) ≠ 1)]
      norm_num
    _ ≤ 4 * Real.pi * (2:ℝ)^i * (1/(8*(2:ℝ)^i)) := by
      have hn := Real.pi_pos.le
      gcongr
      linarith
    _ = Real.pi/2 := by field_simp; norm_num
    _ ≤ 2 := by linarith [Real.pi_lt_four]

theorem window_box_violation {i j : ℕ} (hm : 160000 ≤ i+j) (x : Torus2) (k : Fin 24)
    (hx : (1+1/10000)*faceHeight < facet k (twoBlock i j x))
    (h : Fin 2 → ℝ) (h₀ : |h 0| ≤ 1/(8*((2^i : ℕ) : ℝ)))
    (h₁ : |h 1| ≤ 1/(8*((2^j : ℕ) : ℝ))) :
    x - (fun k ↦ (h k : T)) ∈ outsidePoly i j := by
  refine ⟨k,?_⟩
  have hpert := facet_perturb k (twoBlock i j x) (twoBlock i j (x - fun k ↦ (h k : T)))
  have hm' : (160000 : ℝ) ≤ ((i+j : ℕ) : ℝ) := by exact_mod_cast hm
  have hm₀ : (0 : ℝ) < ((i+j : ℕ) : ℝ) := by linarith
  have hsum : ‖twoBlock i j x - twoBlock i j (x - fun k ↦ (h k : T))‖ ≤
      4 / ((i+j : ℕ) : ℝ) := by
    simp only [twoBlock, Pi.sub_apply, ← mul_sub, norm_mul, norm_inv, ← Complex.ofReal_natCast,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm₀]
    rw [show digitBlock i (x 0) + digitBlock j (x 1) -
      (digitBlock i (x 0 - ↑(h 0)) + digitBlock j (x 1 - ↑(h 1))) =
      (digitBlock i (x 0) - digitBlock i (x 0 - ↑(h 0))) +
        (digitBlock j (x 1) - digitBlock j (x 1 - ↑(h 1))) by ring, div_eq_inv_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (norm_add_le ..).trans ?_
    rw [norm_sub_rev, norm_sub_rev (digitBlock j (x 1))]
    linarith [digitBlock_perturb i (x 0) h₀, digitBlock_perturb j (x 1) h₁]
  have hbudget : 4 / ((i+j : ℕ) : ℝ) ≤ faceHeight / 10000 := by
    have h₄ : 4 / ((i+j : ℕ) : ℝ) ≤ (1:ℝ)/40000 := by
      rw [div_le_iff₀ hm₀]
      linarith
    linarith [faceHeight_lower]
  linarith

private theorem facetAverage (k : Fin 24) (m : ℕ) (s : Finset ℕ) (d : ℕ → ℂ) :
    facet k ((m : ℂ)⁻¹ * ∑ j ∈ s, d j) = (∑ j ∈ s, facet k (d j)) / m := by
  simp only [facet, mul_left_comm (facetLeft k), ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
    Complex.re_ofReal_mul, mul_sum, Complex.re_sum, div_eq_inv_mul]

private theorem facet_cos (k : Fin 24) (z : ℂ) :
    facet k z = ‖z‖ * Real.cos (z.arg - 2*Real.pi*(k : ℝ)/24) := by
  unfold facet facetLeft
  conv_lhs =>
    rw [← Complex.norm_mul_exp_arg_mul_I z, mul_left_comm, ← Complex.exp_add]
  rw [Complex.re_ofReal_mul, ← add_mul, ← Complex.ofReal_neg, ← Complex.ofReal_add, Complex.exp_ofReal_mul_I_re]
  congr 2
  ring

theorem norm_gives_dilated_facet (z : ℂ) (hz : 5901/10000 < ‖z‖) :
    ∃ k : Fin 24, (1+1/10000)*faceHeight < facet k z := by
  let u : ℤ := ⌊z.arg * 24 / (2*Real.pi) + 1/2⌋
  let r : ℤ := Int.emod u 24
  have hr₀ : 0 ≤ r := Int.emod_nonneg _ (by norm_num)
  have hrlt : r < 24 := Int.emod_lt_of_pos _ (by norm_num)
  let k : Fin 24 := ⟨r.toNat, by omega⟩
  have hk : (k : ℤ) = r := by simpa [k] using Int.toNat_of_nonneg hr₀
  have hkr : (k : ℝ) = (r : ℝ) := by exact_mod_cast hk
  refine ⟨k,?_⟩
  have hu₁ : (u : ℝ) ≤ z.arg * 24 / (2*Real.pi) + 1/2 := Int.floor_le _
  have hu₂ : z.arg * 24 / (2*Real.pi) + 1/2 < (u : ℝ) + 1 := Int.lt_floor_add_one _
  have hnear : |z.arg - 2*Real.pi*(u : ℝ)/24| ≤ Real.pi/24 := by
    rw [abs_le]
    have hpi : 0 < 2*Real.pi := by positivity
    have h₁ := (le_div_iff₀ hpi).mp (show (u : ℝ)-1/2 ≤ z.arg * 24 / (2*Real.pi) by linarith)
    have h₂ := (div_lt_iff₀ hpi).mp (show z.arg * 24 / (2*Real.pi) < (u : ℝ)+1/2 by linarith)
    constructor <;> nlinarith only [h₁,h₂]
  have hcos : Real.cos (Real.pi/24) ≤ Real.cos (z.arg - 2*Real.pi*(u : ℝ)/24) := by
    rw [← Real.cos_abs (z.arg - 2*Real.pi*(u : ℝ)/24)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hnear
  have hu : (u : ℝ) = (r : ℝ) + 24 * ((u/24 : ℤ) : ℝ) := by
    exact_mod_cast (Int.emod_add_mul_ediv u 24).symm
  have hθ : z.arg - 2*Real.pi*(k : ℝ)/24 =
      (z.arg - 2*Real.pi*(u : ℝ)/24) + ((u/24 : ℤ) : ℝ) * (2*Real.pi) := by
    rw [hkr, hu]
    ring
  have hcospos : 0 < Real.cos (Real.pi/24) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith [Real.pi_pos]
  have hc : (1+1/10000 : ℝ)*(59/100) < ‖z‖ := (by norm_num : (1+1/10000:ℝ)*(59/100) < 5901/10000).trans hz
  rw [facet_cos, hθ, Real.cos_add_int_mul_two_pi, faceHeight, ← mul_assoc]
  exact (mul_lt_mul_of_pos_right hc hcospos).trans_le (mul_le_mul_of_nonneg_left hcos (norm_nonneg z))

def polyMajorant (l m : ℕ) (x : T) : ℝ :=
  windowMajorant l (headLength l m) (tailLength l m)
    (fun s ↦ outsidePoly (headLength l m s) (tailLength l m s)) x

theorem polyMajorant_nonneg (l m : ℕ) (x : T) : 0 ≤ polyMajorant l m x := by
  unfold polyMajorant windowMajorant
  exact sum_nonneg (fun _ _ ↦ smooth_nonneg _ _ _ _)

theorem polyMajorant_ge_one {l m : ℕ} (hm : 160000 ≤ m) (hml : m ≤ l) {x : T}
    (hx : 5901/10000 < ‖digitMean l x‖) : 1 ≤ polyMajorant l m x := by
  obtain ⟨k, hk⟩ := norm_gives_dilated_facet _ hx
  rw [digitMean, facetAverage] at hk
  obtain ⟨s, hs, hwindow⟩ := cyclicCover (by omega : 0 < l) (by omega : 0 < m)
    (fun j ↦ facet k (digit x j)) ((1+1/10000)*faceHeight) hk
  have hs' := mem_range.mp hs
  have hwide : (1+1/10000)*faceHeight <
      facet k (twoBlock (headLength l m s) (tailLength l m s) (liftPoint s x)) := by
    rw [cyclic_digit_eq hml hs', facetAverage]
    exact hwindow
  have hlen := (window_lengths hml hs').1
  have hthis : 1 ≤ smooth (outsidePoly (headLength l m s) (tailLength l m s))
      (2^headLength l m s) (2^tailLength l m s) (liftPoint s x) := by
    refine smooth_ge_one (outsidePoly_measurable _ _) (by positivity) (by positivity)
      (liftPoint s x) (fun h h₀ h₁ ↦ ?_)
    have hlength : 160000 ≤ headLength l m s + tailLength l m s := by omega
    exact window_box_violation hlength _ k hwide h h₀ h₁
  exact hthis.trans (single_le_sum (f := fun s ↦ smooth
    (outsidePoly (headLength l m s) (tailLength l m s))
    (2^headLength l m s) (2^tailLength l m s) (liftPoint s x))
    (fun _ _ ↦ smooth_nonneg _ _ _ _) hs)

def phase (t : ℝ) : ℂ := Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

private theorem fourier_phase (r : ℤ) (x : ℝ) :
    fourier r (x : T) = phase ((r : ℝ) * x) := by
  rw [phase, fourier_coe_apply, Complex.ofReal_one, div_one]
  congr 1
  push_cast
  ring

def circleSharp (N : ℕ) (f : ℕ → ℝ) (x : T) : ℂ :=
  ∑ n ∈ Icc 1 N, (f n : ℂ) * fourier (n : ℤ) x

theorem circleSharp_continuous (N : ℕ) (f : ℕ → ℝ) : Continuous (circleSharp N f) :=
  continuous_finsetSum _ (fun _ _ ↦ continuous_const.mul (fourier _).continuous)

theorem circleSharp_real (N : ℕ) (f : ℕ → ℝ) (t : ℝ) :
    circleSharp N f (t : T) = ∑ n ∈ Icc 1 N, (f n : ℂ) * phase ((n : ℝ) * t) := by
  simp only [circleSharp, fourier_phase, Int.cast_natCast]

theorem digitMean_eq_frozen (l : ℕ) (t : ℝ) :
    digitMean l (t : T) =
      ((l : ℝ) : ℂ)⁻¹ * ∑ v ∈ Finset.Icc 1 l, phase (((2^v : ℕ) : ℝ) * t) := by
  rw [Complex.ofReal_natCast, digitMean]
  congr 1
  apply sum_bij (fun k _ ↦ k+1)
  · intro k hk
    rw [mem_Icc]
    have := mem_range.mp hk
    omega
  · intro a ha b hb he
    omega
  · intro v hv
    rw [mem_Icc] at hv
    exact ⟨v-1, mem_range.mpr (by omega), by omega⟩
  · intro k hk
    simp only [digit, fourier_phase, Int.cast_pow, Int.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat]

def blockReal (i j : ℕ) (p : ℝ × ℝ) : ℂ :=
  (((i+j : ℕ) : ℝ) : ℂ)⁻¹ *
    ((∑ k ∈ range i, phase (((2^k : ℕ) : ℝ) * p.1)) +
     ∑ k ∈ range j, phase (((2^k : ℕ) : ℝ) * p.2))

theorem twoBlock_real (i j : ℕ) (p : Fin 2 → ℝ) :
    twoBlock i j (fun k ↦ (p k : T)) = blockReal i j (p 0,p 1) := by
  simp only [twoBlock, blockReal, Complex.ofReal_natCast, digitBlock, fourier_phase,
    Int.cast_pow, Int.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat]

def outsidePolyReal (i j : ℕ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Icc (0:ℝ) 1 ∧ p.2 ∈ Set.Icc (0:ℝ) 1 ∧
    ¬ ∀ k : Fin 24, facet k (blockReal i j p) ≤ faceHeight}

theorem outsidePoly_volume_le (i j : ℕ) :
    volume (outsidePoly i j) ≤ volume (outsidePolyReal i j) := by
  classical
  let S := outsidePoly i j
  let E := outsidePolyReal i j
  let π' := MeasurableEquiv.piFinTwo (fun _ ↦ ℝ)
  let C : Set (Fin 2 → ℝ) := {p | ∀ k : Fin 2, p k ∈ Set.Ioc (0 : ℝ) 1}
  have hS : MeasurableSet S := outsidePoly_measurable i j
  have h := UnitAddTorus.lintegral_preimage (S.indicator (fun _ ↦ (1 : ℝ≥0∞))) (fun _ ↦ 0)
  rw [lintegral_indicator_const hS, one_mul] at h
  have hC : MeasurableSet C := MeasurableSet.univ_pi' (fun _ ↦ measurableSet_Ioc)
  have hsimp : volume S =
      (∫⁻ p in C, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (fun k ↦ (p k : T))) := by
    simpa only [C, zero_add] using h
  have hsub :
      C ∩ (fun p : Fin 2 → ℝ ↦ fun k ↦ (p k : T)) ⁻¹' S ⊆ π' ⁻¹' E := by
    intro p hp
    refine ⟨⟨(hp.1 0).1.le, (hp.1 0).2⟩, ⟨(hp.1 1).1.le, (hp.1 1).2⟩, ?_⟩
    obtain ⟨k,hk⟩ := hp.2
    rw [twoBlock_real] at hk
    exact fun ha ↦ (not_lt_of_ge (ha k)) hk
  have hf : Measurable (fun p : Fin 2 → ℝ ↦ fun k ↦ (p k : T)) :=
    Measurable.of_eval (fun k ↦ AddCircle.measurable_mk'.comp (measurable_pi_apply k))
  have hs : MeasurableSet ((fun p : Fin 2 → ℝ ↦ fun k ↦ (p k : T)) ⁻¹' S) :=
    hf hS
  calc
    _ = volume (C ∩ (fun p : Fin 2 → ℝ ↦ fun k ↦ (p k : T)) ⁻¹' S) := by
      rw [hsimp]
      change (∫⁻ p in C, ((fun p : Fin 2 → ℝ ↦ fun k ↦ (p k : T)) ⁻¹' S).indicator
        (fun _ ↦ (1 : ℝ≥0∞)) p) = _
      rw [lintegral_indicator_const hs, one_mul, Measure.restrict_apply hs, Set.inter_comm]
    _ ≤ volume (π' ⁻¹' E) := measure_mono hsub
    _ = _ := (volume_preserving_piFinTwo (fun _ ↦ ℝ)).measure_preimage_equiv E

def polyCoeff (l m : ℕ) (r : ℤ) : ℂ :=
  liftedCoeff l (headLength l m) (tailLength l m)
    (fun s ↦ outsidePoly (headLength l m s) (tailLength l m s)) r

def polySupport (l m : ℕ) : Finset ℤ :=
  liftedSupport l (headLength l m) (tailLength l m)

theorem polyMajorant_fourier (l m : ℕ) (x : T) :
    (polyMajorant l m x : ℂ) = ∑ r ∈ polySupport l m, polyCoeff l m r * fourier r x :=
  windowMajorant_expansion ..

theorem polySupport_size {l m : ℕ} (hml : m ≤ l) {r : ℤ} (hr : r ∈ polySupport l m) :
    r.natAbs ≤ 4*2^l := by
  obtain ⟨s,hs,hfs⟩ := mem_biUnion.mp hr
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hfs
  have hs' := mem_range.mp hs
  obtain ⟨_,hi,hj⟩ := window_lengths hml hs'
  have h₁ := (mem_band.mp (mem_product.mp hk).1).le
  have h₂ := (mem_band.mp (mem_product.mp hk).2).le
  calc
    _ ≤ 2*k.1.natAbs + 2^(s+1)*k.2.natAbs := by
      unfold liftFreq
      refine (Int.natAbs_add_le ..).trans_eq ?_
      simp [Int.natAbs_mul, Int.natAbs_pow]
    _ ≤ 2*2^headLength l m s + 2^(s+1)*2^tailLength l m s := by
      exact add_le_add (Nat.mul_le_mul_left _ h₁) (Nat.mul_le_mul_left _ h₂)
    _ ≤ 2*2^l + 2^(l+1) := by
      rw [← pow_add (2 : ℕ) (s+1) (tailLength l m s)]
      exact add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
        (Nat.pow_le_pow_right (by decide) (by omega))
    _ = _ := by rw [pow_succ]; ring

theorem polyCoeff_budget {l m : ℕ} (hml : m ≤ l) (C : ℝ) (hC : 0 ≤ C)
    (hmass : ∀ i j, i+j=m → volume (outsidePolyReal i j) ≤
        ENNReal.ofReal (C * (2 : ℝ)^(-(67/200 : ℝ)*(m : ℝ))))
    (ω : ℤ → ℝ) (hω : ∀ r, 0 ≤ ω r) (W : ℝ) (hW₀ : 0 ≤ W)
    (hW : ∀ r ∈ polySupport l m, ω r ≤ W) :
    (polyCoeff l m 0).re ≤ 256 * (l:ℝ) * (C*(2:ℝ)^(-(67/200:ℝ)*(m:ℝ))) ∧
    (∑ r ∈ polySupport l m, ‖polyCoeff l m r‖ * ω r) ≤
      512 * W * (l:ℝ) * Real.sqrt ((2:ℝ)^m*C*(2:ℝ)^(-(67/200:ℝ)*(m:ℝ))) := by
  let D := C*(2:ℝ)^(-(67/200:ℝ)*(m:ℝ))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hi (s : ℕ) (hs : s ∈ range l) : headLength l m s ≤ s :=
    (window_lengths hml (mem_range.mp hs)).2.1
  have hlen (s : ℕ) (hs : s ∈ range l) : headLength l m s + tailLength l m s = m :=
    (window_lengths hml (mem_range.mp hs)).1.symm.trans (add_comm ..) |>.symm
  have hm (s : ℕ) (hs : s ∈ range l) :
      (volume (outsidePoly (headLength l m s) (tailLength l m s))).toReal ≤ D := by
    rw [← ENNReal.toReal_ofReal hD]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((outsidePoly_volume_le ..).trans (hmass _ _ (hlen s hs)))
  constructor
  · rw [polyCoeff, windowMajorant_zero _ _ _ _ hi, Complex.ofReal_re]
    calc
      _ ≤ ∑ _s ∈ range l, 256*D := sum_le_sum fun s hs ↦ by gcongr; exact hm s hs
      _ = _ := by simp [nsmul_eq_mul, D]; ring
  · refine (windowMajorant_weighted l (headLength l m) (tailLength l m) _
      (fun _ ↦ outsidePoly_measurable _ _) ω hω W hW hW₀).trans ?_
    calc
      _ ≤ W * ∑ _s ∈ range l, 512*Real.sqrt ((2:ℝ)^m*D) := by
        gcongr with s hs
        push_cast
        rw [← pow_add, hlen s hs]
        exact hm s hs
      _ = _ := by
        simp only [sum_const, card_range, nsmul_eq_mul]
        dsimp only [D]
        rw [← mul_assoc ((2 : ℝ)^m) C]
        ring

theorem polyCoeff_scaled_budget {l m Z : ℕ} (hZ : 0 < Z) (hm : m = Nat.log 2 (Z^3))
    (hml : m ≤ l) (C : ℝ) (hC : 0 ≤ C)
    (hmass : ∀ i j, i+j=m → volume (outsidePolyReal i j) ≤
      ENNReal.ofReal (C*(2:ℝ)^(-(67/200:ℝ)*(m:ℝ))))
    (ω : ℤ → ℝ) (hω : ∀ r, 0 ≤ ω r) (W : ℝ) (hW₀ : 0 ≤ W)
    (hW : ∀ r ∈ polySupport l m, ω r ≤ W) :
    (Z : ℝ) * (polyCoeff l m 0).re ≤
      (256*2^(67/200:ℝ)*C) * (l : ℝ) * (Z : ℝ)^(-(1/200):ℝ) ∧
    (∑ r ∈ polySupport l m, ‖polyCoeff l m r‖ * ω r) / (Z:ℝ) ≤
      (512*Real.sqrt C) * W * (l : ℝ) * (Z:ℝ)^(-(1/400):ℝ) := by
  let U := (2 : ℝ)^m
  let z : ℝ := Z
  let a : ℝ := 67/200
  have hz : 0 < z := by dsimp only [z]; exact_mod_cast hZ
  have hu : 0 < U := by dsimp [U]; positivity
  have hlo : z^3/2 ≤ U := by
    have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Z^3)
    rw [← hm, Nat.succ_eq_add_one, pow_succ] at hh
    have hh' : z^3 ≤ U*2 := by dsimp only [z, U]; exact_mod_cast hh.le
    linarith
  have hhi : U ≤ z^3 := by
    dsimp only [U,z]
    rw [hm]
    exact_mod_cast Nat.pow_log_le_self 2 (pow_ne_zero 3 (Nat.ne_of_gt hZ))
  have hex : (2:ℝ)^(-a*(m:ℝ)) = U^(-a) := by
    rw [mul_comm, Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
  obtain ⟨hzero,hweight⟩ := polyCoeff_budget hml C hC hmass ω hω W hW₀ hW
  change (polyCoeff l m 0).re ≤ 256 * (l : ℝ) * (C * (2:ℝ)^(-a*(m:ℝ))) at hzero
  change _ ≤ 512 * W * (l:ℝ) * Real.sqrt (U*C*(2:ℝ)^(-a*(m:ℝ))) at hweight
  rw [hex] at hzero hweight
  constructor
  · have hr := Real.rpow_le_rpow_of_nonpos (show 0 < z^3/2 by positivity) hlo
        (show -a ≤ 0 by norm_num [a])
    calc
      _ ≤ z * (256*(l:ℝ)*(C*U^(-a))) := mul_le_mul_of_nonneg_left hzero hz.le
      _ ≤ z * (256*(l:ℝ)*(C*(z^3/2)^(-a))) := by gcongr
      _ = _ := by
        have he : (3 : ℝ)*(-a)+1 = -(1/200:ℝ) := by norm_num [a]
        rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_natCast_mul hz.le 3,
          Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), div_inv_eq_mul]
        conv_lhs =>
          rw [show z * (256 * (l:ℝ) * (C * (z^((3:ℕ)*(-a)) * 2^a))) =
            (256*2^a*C) * (l:ℝ) * (z^((3:ℕ)*(-a)) * z ^ (1:ℝ)) by rw [Real.rpow_one]; ring,
            ← Real.rpow_add hz, Nat.cast_ofNat, he]
  · have hpow : U^((1-a)/2) ≤ (z^3)^((1-a)/2) :=
      Real.rpow_le_rpow hu.le hhi (by norm_num [a])
    have hsqrt : Real.sqrt (U*C*U^(-a)) = Real.sqrt C * U^((1-a)/2) := by
      rw [show U*C*U^(-a) = C*(U^(1:ℝ)*U^(-a)) by rw [Real.rpow_one]; ring,
        ← Real.rpow_add hu, Real.sqrt_mul hC]
      simp only [Real.sqrt_eq_rpow, ← Real.rpow_mul hu.le]
      congr 2
      ring
    rw [hsqrt] at hweight
    calc
      _ ≤ (512*W*(l:ℝ)*(Real.sqrt C * U^((1-a)/2))) / z :=
        div_le_div_of_nonneg_right hweight hz.le
      _ ≤ (512*W*(l:ℝ)*(Real.sqrt C * (z^3)^((1-a)/2))) / z := by gcongr
      _ = _ := by
        have he : (3 : ℝ)*((1-a)/2)-1 = -(1/400:ℝ) := by norm_num [a]
        rw [← Real.rpow_natCast_mul hz.le 3]
        conv_lhs =>
          rw [show (512*W*(l:ℝ)*(Real.sqrt C * z^((3:ℕ)*((1-a)/2)))) / z =
            (512*Real.sqrt C)*W*(l:ℝ)*(z^((3:ℕ)*((1-a)/2)) / z^(1:ℝ)) by
              rw [Real.rpow_one]; ring,
            ← Real.rpow_sub hz, Nat.cast_ofNat, he]

def boxKernel (M Z : ℕ) (x y : T) : ℝ :=
  ∑ n ∈ Ico Z (2*Z), ∑ p ∈ Ico Z (2*Z),
    fejer (2*M) ((n : ℤ) • x - (p : ℤ) • y)

theorem boxKernel_continuous (M Z : ℕ) : Continuous (Function.uncurry (boxKernel M Z)) := by
  unfold boxKernel Function.uncurry
  exact continuous_finsetSum _ fun n _ ↦ continuous_finsetSum _ fun p _ ↦
    (fejer_continuous _).comp (by fun_prop)

theorem boxKernel_nonneg (M Z : ℕ) (x y : T) : 0 ≤ boxKernel M Z x y :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ fejer_nonneg _ _

theorem boxKernel_symmetric (M Z : ℕ) (x y : T) :
    boxKernel M Z x y = boxKernel M Z y x := by
  unfold boxKernel
  rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  apply sum_congr rfl
  intro n hn
  rw [← neg_sub, fejer_even]

def boxRow (M Z : ℕ) (P : T → ℝ≥0∞) (x : T) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (boxKernel M Z x y) * P y ∂AddCircle.haarAddCircle

def rowCut (M Z : ℕ) (P : T → ℝ≥0∞) (A : ℝ≥0∞) (E : Set T) : Set T :=
  E ∩ {x | boxRow M Z P x ≤ A}

theorem boxRow_measurable (M Z : ℕ) (P : T → ℝ≥0∞) (hP : Measurable P) :
    Measurable (boxRow M Z P) := by
  apply Measurable.lintegral_prod_right
  exact (boxKernel_continuous M Z).measurable.ennreal_ofReal.mul (hP.comp measurable_snd)

theorem rowCut_measurable (M Z : ℕ) (P : T → ℝ≥0∞) (A : ℝ≥0∞) {E : Set T}
    (hP : Measurable P) (hE : MeasurableSet E) : MeasurableSet (rowCut M Z P A E) :=
  hE.inter (measurableSet_le (boxRow_measurable M Z P hP) measurable_const)

theorem rowCut_Schur (M Z : ℕ) (P : T → ℝ≥0∞) (A : ℝ≥0∞) {E : Set T}
    (hP : Measurable P) (hE : MeasurableSet E)
    (hmajor : ∀ y ∈ E, 1 ≤ P y) (f : T → ℝ≥0∞) (hf : Measurable f) :
    let μ := (AddCircle.haarAddCircle : Measure T).restrict (rowCut M Z P A E)
    (∫⁻ p, ENNReal.ofReal (boxKernel M Z p.1 p.2) * (f p.1 * f p.2) ∂(μ.prod μ)) ≤
      A * ∫⁻ x, f x^2 ∂μ := by
  dsimp only
  let S := rowCut M Z P A E
  let μ := (AddCircle.haarAddCircle : Measure T).restrict S
  have hS := rowCut_measurable M Z P A hP hE
  let K := fun x y : T ↦ ENNReal.ofReal (boxKernel M Z x y)
  have hK : Measurable (Function.uncurry K) := (boxKernel_continuous M Z).measurable.ennreal_ofReal
  apply symmetricSchur μ K f A hK hf
    (fun x y ↦ congrArg ENNReal.ofReal (boxKernel_symmetric M Z x y))
  rw [ae_restrict_iff' hS]
  refine Filter.Eventually.of_forall fun x hx ↦ ?_
  rw [← lintegral_indicator hS]
  refine (lintegral_mono (fun y ↦ ?_)).trans hx.2
  by_cases hy : y ∈ S
  · rw [Set.indicator_of_mem hy]
    exact le_mul_of_one_le_right' (hmajor y hy.1)
  · rw [Set.indicator_of_notMem hy]
    exact bot_le

theorem cutHighRow_of_steps {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (J : Finset ι) (f L : Ω → ℝ≥0∞) (base threshold excess C : ℝ≥0∞)
    (w : ι → ℝ≥0∞) (B : ι → Ω → ℝ≥0∞)
    (hf : Measurable f) (hL : Measurable L) (hB : ∀ i ∈ J, Measurable (B i))
    (he : excess ≠ 0) (het : excess ≠ ⊤)
    (hrow : ∀ x, threshold < L x → excess ≤ L x - base)
    (hmajor : ∀ x, L x - base ≤ ∑ i ∈ J, w i * B i x)
    (hstep : ∀ i ∈ J, (∫⁻ x, f x * B i x ∂μ) ≤ C) :
    (∫⁻ x in {x | threshold < L x}, f x ∂μ) ≤
      (C * ∑ i ∈ J, w i) / excess := by
  refine (cutHighRow μ f L excess base threshold hf hL he het hrow).trans ?_
  gcongr
  calc
    _ ≤ ∫⁻ x, ∑ i ∈ J, w i * (f x * B i x) ∂μ := by
      apply lintegral_mono
      intro x
      simpa only [mul_sum, mul_left_comm (f x)] using mul_le_mul_right (hmajor x) (f x)
    _ = ∑ i ∈ J, w i * (∫⁻ x, f x * B i x ∂μ) := by
      have hMeas (i : ι) (hi : i ∈ J) : Measurable (fun x ↦ w i * (f x * B i x)) :=
        measurable_const.mul (hf.mul (hB i hi))
      rw [lintegral_finsetSum J hMeas]
      apply sum_congr rfl
      intro i hi
      exact lintegral_const_mul _ (hf.mul (hB i hi))
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum (fun i hi ↦ by rw [mul_comm C]; exact mul_le_mul_right (hstep i hi) _)

def boxRowReal (M Z : ℕ) (P : T → ℝ) (x : T) : ℝ :=
  ∫ y, boxKernel M Z x y * P y ∂AddCircle.haarAddCircle

def boxSymbol (P : T → ℝ) (r : ℤ) : ℂ :=
  fourierCoeff (fun y ↦ (P y : ℂ)) r

private theorem fourier_sub_smul (r a b : ℤ) (x y : T) :
    fourier r (a • x - b • y) =
      fourier (r*a) x * fourier (-(r*b)) y := by
  simp only [fourier_apply, sub_eq_add_neg, smul_add, smul_neg, smul_smul,
    AddCircle.toCircle_add, Circle.coe_mul, neg_zsmul]

theorem boxRow_spectrum (M Z : ℕ) (P : T → ℝ) (hP : Continuous P) (x : T) :
    (boxRowReal M Z P x : ℂ) = ∑ n ∈ Ico Z (2*Z), ∑ p ∈ Ico Z (2*Z),
      ∑ r ∈ band (2*M), ((tent (2*M) r : ℂ) * fourier (r*(n:ℤ)) x) *
        boxSymbol P (r*(p:ℤ)) := by
  set I := Ico Z (2*Z)
  set J := band (2*M)
  let A : ℕ → ℕ → ℤ → T → ℂ := fun n p r y ↦
    ((tent (2*M) r : ℂ) * fourier (r*(n:ℤ)) x) *
      (fourier (-(r*(p:ℤ))) y * (P y : ℂ))
  have hA (n p : ℕ) (r : ℤ) : Integrable (A n p r) AddCircle.haarAddCircle := by
    apply Continuous.integrable_of_hasCompactSupport _ (.of_compactSpace _)
    unfold A
    fun_prop
  have hcast := integral_ofReal (𝕜 := ℂ) (μ := (AddCircle.haarAddCircle : Measure T))
    (f := fun y ↦ boxKernel M Z x y * P y)
  change (↑(∫ y, boxKernel M Z x y * P y ∂AddCircle.haarAddCircle) : ℂ) = _
  refine hcast.symm.trans ?_
  have hsum (y : T) : ((boxKernel M Z x y * P y : ℝ) : ℂ) =
      ∑ n ∈ I, ∑ p ∈ I, ∑ r ∈ J, A n p r y := by
    simp only [boxKernel, Complex.ofReal_mul, Complex.ofReal_sum, I, J, sum_mul, fejer_expansion]
    apply sum_congr rfl
    intro n hn
    apply sum_congr rfl
    intro p hp
    apply sum_congr rfl
    intro r hr
    unfold A
    rw [fourier_sub_smul]
    ring
  refine (integral_congr_ae (Filter.Eventually.of_forall hsum)).trans ?_
  rw [integral_finsetSum I (fun n _ ↦ integrable_finsetSum I (fun p _ ↦
    integrable_finsetSum J (fun r _ ↦ hA n p r)))]
  apply sum_congr rfl
  intro n hn
  rw [integral_finsetSum I (fun p _ ↦ integrable_finsetSum J (fun r _ ↦ hA n p r))]
  apply sum_congr rfl
  intro p hp
  rw [integral_finsetSum J (fun r _ ↦ hA n p r)]
  apply sum_congr rfl
  intro r hr
  dsimp only [A]
  rw [integral_const_mul]
  rfl

def dirichletBlock (Z : ℕ) (x : T) : ℂ :=
  ∑ n ∈ range Z, fourier (n:ℤ) x

private theorem norm_short_side (Z : ℕ) (r : ℤ) (x : T) :
    ‖∑ n ∈ Ico Z (2*Z), fourier (r*(n:ℤ)) x‖ = ‖dirichletBlock Z (r • x)‖ := by
  have h :
      (∑ n ∈ Ico Z (2*Z), fourier (r*(n:ℤ)) x) =
      fourier (r*(Z:ℤ)) x * dirichletBlock Z (r • x) := by
    rw [dirichletBlock, mul_sum]
    refine sum_bij (fun n _ ↦ n-Z) ?_ ?_ ?_ ?_
    · intro n hn
      rw [mem_Ico] at hn
      exact mem_range.mpr (by omega)
    · intro a ha b hb he
      rw [mem_Ico] at ha hb
      omega
    · intro n hn
      have hh := mem_range.mp hn
      exact ⟨n+Z,mem_Ico.mpr (by omega),by omega⟩
    · intro n hn
      have hcast : ((n-Z : ℕ) : ℤ) = (n:ℤ) - Z := by
        exact Nat.cast_sub (mem_Ico.mp hn).1
      have hc : fourier ((n-Z : ℕ) : ℤ) (r • x) =
          fourier (((n-Z : ℕ) : ℤ)*r) x := by simp only [fourier_apply, smul_smul]
      rw [hc, ← fourier_add]
      simp only [fourier_apply, hcast]
      have he : r*(n:ℤ) = r*(Z:ℤ)+((n:ℤ)-Z)*r := by ring
      rw [he]
  rw [h, norm_mul, fourier_norm_one, one_mul]

theorem rowDeviation (M Z : ℕ) (hM : 0 < M)
    (P : T → ℝ) (hP : Continuous P) (x : T) :
    ‖(boxRowReal M Z P x : ℂ) - (Z:ℂ)^2 * boxSymbol P 0‖ ≤
      ∑ p ∈ Ico Z (2*Z), ∑ r ∈ (band (2*M)).erase 0,
        ‖boxSymbol P (r*(p:ℤ))‖ * ‖dirichletBlock Z (r • x)‖ := by
  have hzero : (0:ℤ) ∈ band (2*M) := mem_band.mpr (by change 0 < 2*M; omega)
  let J := (band (2*M)).erase 0
  let I := Ico Z (2*Z)
  have hrewrite :
      (boxRowReal M Z P x : ℂ) = (Z:ℂ)^2 * boxSymbol P 0 +
        ∑ p ∈ I, ∑ r ∈ J, ((tent (2*M) r : ℂ) * boxSymbol P (r*(p:ℤ))) *
          ∑ n ∈ I, fourier (r*(n:ℤ)) x := by
    rw [boxRow_spectrum M Z P hP, show band (2*M) = insert 0 J by
      exact (insert_erase hzero).symm]
    have hJ : 0 ∉ J := notMem_erase _ _
    simp only [sum_insert hJ, zero_mul, tent_zero (show 0 < 2*M by omega),
      Complex.ofReal_one, fourier_zero, one_mul, sum_add_distrib, sum_const,
      Nat.card_Ico, show 2*Z-Z = Z by omega, nsmul_eq_mul]
    congr 1
    · ring
    · rw [sum_comm]
      apply sum_congr rfl
      intro p hp
      rw [sum_comm]
      apply sum_congr rfl
      intro r hr
      rw [mul_sum]
      apply sum_congr rfl
      intro n hn
      ring
  rw [hrewrite, add_sub_cancel_left]
  refine (norm_sum_le _ _).trans (sum_le_sum (fun p hp ↦ (norm_sum_le _ _).trans ?_))
  apply sum_le_sum
  intro r hr
  rw [norm_mul, norm_mul, norm_short_side, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (tent_range ..).1]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (norm_nonneg _) (tent_range ..).2) (norm_nonneg _)

private theorem continuous_integrable {X V : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → V} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

section BoxMode

variable (M Z : ℕ) (μ : Measure T) [IsFiniteMeasure μ]

def boxMode (a b : ℕ → ℂ) (x : T) : ℂ :=
  ∑ k ∈ Ico M (2*M), ∑ n ∈ Ico Z (2*Z), a k * b n * fourier ((k*n : ℕ) : ℤ) x

theorem boxMode_real (a b : ℕ → ℂ) (t : ℝ) :
    boxMode M Z a b (t : T) =
      ∑ k ∈ Ico M (2*M), ∑ n ∈ Ico Z (2*Z), a k * b n * phase ((k : ℝ) * n * t) := by
  apply sum_congr rfl
  intro k hk
  apply sum_congr rfl
  intro n hn
  have hcast : (((k*n : ℕ) : ℤ) : ℝ) = (k : ℝ) * n := by
    rw [Int.cast_natCast, Nat.cast_mul]
  rw [fourier_phase, hcast]

private def modeTest (c : ℕ → T → ℂ) (r : ℤ) (x : T) : ℂ :=
  ∑ n ∈ Ico Z (2*Z), c n x * fourier (r*(n:ℤ)) x

private theorem modeTest_cont (c : ℕ → T → ℂ) (hc : ∀ n, Continuous (c n)) (r : ℤ) :
    Continuous (modeTest Z c r) :=
  continuous_finsetSum _ (fun n _ ↦ (hc n).mul (fourier _).continuous)

private theorem weightedModeTest (c : ℕ → T → ℂ) (hc : ∀ n, Continuous (c n)) :
    ((∑ r ∈ band (2*M), tent (2*M) r * ‖∫ x, modeTest Z c r x ∂μ‖^2 : ℝ) : ℂ) =
      ∫ p : T × T, (∑ n ∈ Ico Z (2*Z), ∑ j ∈ Ico Z (2*Z),
        (c n p.1 * conj (c j p.2)) * (fejer (2*M) ((n:ℤ) • p.1 - (j:ℤ) • p.2) : ℂ)) ∂(μ.prod μ) := by
  let H (r : ℤ) (p : T × T) := (tent (2*M) r : ℂ) * (modeTest Z c r p.1 * conj (modeTest Z c r p.2))
  have hH (r : ℤ) : Continuous (H r) := by
    exact continuous_const.mul (((modeTest_cont Z c hc r).comp continuous_fst).mul
      (Complex.continuous_conj.comp ((modeTest_cont Z c hc r).comp continuous_snd)))
  have hRow (r : ℤ) : ((tent (2*M) r * ‖∫ x, modeTest Z c r x ∂μ‖^2 : ℝ) : ℂ) =
      ∫ p : T × T, H r p ∂(μ.prod μ) := by
    rw [Complex.ofReal_mul, Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
    dsimp only [H]
    rw [integral_const_mul,
      integral_prod_mul (modeTest Z c r) (fun y ↦ conj (modeTest Z c r y)), integral_conj]
    ring
  rw [Complex.ofReal_sum]
  simp_rw [hRow]
  rw [← integral_finsetSum _ (fun r _ ↦ continuous_integrable (hH r))]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun p ↦ ?_
  have hpoint (r : ℤ) (n j : ℕ) :
      ((tent (2*M) r : ℂ) * ((c n p.1 * fourier (r*(n:ℤ)) p.1) *
        conj (c j p.2 * fourier (r*(j:ℤ)) p.2))) =
      (c n p.1 * conj (c j p.2)) *
        ((tent (2*M) r : ℂ) * fourier r ((n:ℤ) • p.1 - (j:ℤ) • p.2)) := by
    rw [map_mul, ← fourier_neg, fourier_sub_smul]
    ring
  have hrow (r : ℤ) : H r p =
      ∑ n ∈ Ico Z (2*Z), ∑ j ∈ Ico Z (2*Z), ((tent (2*M) r : ℂ) *
        ((c n p.1 * fourier (r*(n:ℤ)) p.1) * conj (c j p.2 * fourier (r*(j:ℤ)) p.2))) := by
    unfold H modeTest
    rw [map_sum, sum_mul]
    simp only [mul_sum]
  simp only [hrow, fejer_expansion, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro n hn
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  exact sum_congr rfl (fun r _ ↦ hpoint r n j)

end BoxMode

set_option maxHeartbeats 700000 in
theorem boxMode_lowRows (M Z : ℕ) (hM : 0 < M) (a b : ℕ → ℂ)
    (B : ℝ) (hB : 0 ≤ B) (hb : ∀ n ∈ Ico Z (2*Z), ‖b n‖ ≤ B)
    (P : T → ℝ≥0∞) (hP : Measurable P) (W : ℝ) (hW : 0 ≤ W)
    {E : Set T} (hE : MeasurableSet E) (hmajor : ∀ x ∈ E, 1 ≤ P x) :
    let S := rowCut M Z P (ENNReal.ofReal W) E
    (∫ x in S, ‖boxMode M Z a b x‖^2 ∂AddCircle.haarAddCircle) ≤
      2 * (∑ k ∈ Ico M (2*M), ‖a k‖^2) * B^2 * W := by
  let S := rowCut M Z P (ENNReal.ofReal W) E
  let μ := (AddCircle.haarAddCircle : Measure T).restrict S
  let Tm := boxMode M Z a b
  let f := fun x ↦ ‖Tm x‖
  let A := ∑ k ∈ Ico M (2*M), ‖a k‖^2
  let I : ℝ := ∫ x, f x ^ 2 ∂μ
  change I ≤ 2*A*B^2*W
  have hI : 0 ≤ I := integral_nonneg (fun x ↦ sq_nonneg (f x))
  have ht : Continuous Tm := by unfold Tm boxMode; fun_prop
  have hf : Continuous f := ht.norm
  let c : ℕ → T → ℂ := fun n x ↦ conj (Tm x) * b n * fourier ((M*n : ℕ) : ℤ) x
  have hc (n : ℕ) : Continuous (c n) := by
    exact ((Complex.continuous_conj.comp ht).mul continuous_const).mul (fourier _).continuous
  let V := fun r : ℤ ↦ ∫ x, modeTest Z c r x ∂μ
  let J := band (2*M)
  let L := Ico M (2*M)
  have htest (k : ℕ) (x : T) :
      modeTest Z c ((k:ℤ)-M) x =
        ∑ n ∈ Ico Z (2*Z), conj (Tm x) * (b n * fourier ((k*n : ℕ) : ℤ) x) := by
    apply sum_congr rfl
    intro n hn
    unfold c
    rw [mul_assoc (conj (Tm x) * b n), ← fourier_add]
    have he : ((M*n : ℕ) : ℤ) + ((k:ℤ)-M)*(n:ℤ) = ((k*n : ℕ) : ℤ) := by push_cast; ring
    rw [he, mul_assoc]
  have hdual : (I:ℂ) = ∑ k ∈ L, a k * V ((k:ℤ)-M) := by
    have hpoint (x : T) : ((f x ^ 2 : ℝ) : ℂ) =
        ∑ k ∈ L, a k * modeTest Z c ((k:ℤ)-M) x := by
      rw [show f x = ‖Tm x‖ from rfl, Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
      simp_rw [fun k ↦ htest k x]
      simp only [Tm, boxMode, L, mul_sum]
      apply sum_congr rfl
      intro k hk
      apply sum_congr rfl
      intro n hn
      ring
    change (↑(∫ x, f x ^ 2 ∂μ) : ℂ) = _
    rw [← integral_complex_ofReal]
    refine (integral_congr_ae (Filter.Eventually.of_forall hpoint)).trans ?_
    have hI' (k : ℕ) : Integrable (fun x ↦ a k * modeTest Z c ((k:ℤ)-M) x) μ :=
      continuous_integrable ((modeTest_cont Z c hc ((k:ℤ)-M)).const_mul (a k))
    rw [integral_finsetSum L (fun k _ ↦ hI' k)]
    exact sum_congr rfl (fun k _ ↦ integral_const_mul ..)
  have hcs : I^2 ≤ A * ∑ k ∈ L, ‖V ((k:ℤ)-M)‖^2 := by
    have hb' : I ≤ ∑ k ∈ L, ‖a k‖ * ‖V ((k:ℤ)-M)‖ := by
      calc
        _ = ‖(I:ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hI]
        _ ≤ _ := by
          rw [hdual]
          simpa only [norm_mul] using (norm_sum_le L (fun k : ℕ ↦ a k * V ((k:ℤ)-M)))
    exact (pow_le_pow_left₀ hI hb' 2).trans
      (sum_mul_sq_le_sq_mul_sq L (fun k ↦ ‖a k‖) (fun k ↦ ‖V ((k:ℤ)-M)‖))
  have hshort : (∑ k ∈ L, ‖V ((k:ℤ)-M)‖^2) ≤ 2 * ∑ r ∈ J, tent (2*M) r * ‖V r‖^2 := by
    rw [mul_sum]
    let g : ℕ → ℤ := fun k ↦ (k:ℤ)-M
    have hg : Function.Injective g := by intro u v huv; dsimp [g] at huv; omega
    have hsub : L.image g ⊆ J := by
      intro r hr
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hr
      obtain ⟨hlo,hhi⟩ := mem_Ico.mp hk
      exact mem_band.mpr (by dsimp [g]; omega)
    let F : ℤ → ℝ := fun r ↦ 2*(tent (2*M) r * ‖V r‖^2)
    calc
      _ ≤ ∑ k ∈ L, F (g k) := by
        apply sum_le_sum
        intro k hk
        have hkp := mem_Ico.mp hk
        have hz : (0 : ℤ) ≤ g k := by dsimp [g]; omega
        have hD : (0:ℝ) < ((2*M:ℕ):ℝ) := by positivity
        have ht' : (1/2:ℝ) ≤ tent (2*M) (g k) := by
          rw [tent, le_div_iff₀ hD]
          have h : M ≤ 2*M-(g k).natAbs := by dsimp [g] at *; omega
          push_cast
          have hh : (M:ℝ) ≤ ((2*M-(g k).natAbs : ℕ) : ℝ) := by exact_mod_cast h
          linarith
        change ‖V (g k)‖^2 ≤ 2*(tent (2*M) (g k) * ‖V (g k)‖^2)
        rw [← mul_assoc]
        exact le_mul_of_one_le_left (sq_nonneg _) (by linarith)
      _ = ∑ r ∈ L.image g, F r := (sum_image hg.injOn).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun r _ _ ↦
        mul_nonneg (by norm_num) (mul_nonneg (tent_range ..).1 (sq_nonneg _)))
  let Qf := fun p : T × T ↦ boxKernel M Z p.1 p.2 * (f p.1 * f p.2)
  have hQi : Integrable Qf (μ.prod μ) := continuous_integrable
    ((boxKernel_continuous M Z).mul ((hf.comp continuous_fst).mul (hf.comp continuous_snd)))
  have hQpos (p : T × T) : 0 ≤ Qf p :=
    mul_nonneg (boxKernel_nonneg M Z _ _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hschur : (∫ p, Qf p ∂(μ.prod μ)) ≤ W * I := by
    have hh := rowCut_Schur M Z P (ENNReal.ofReal W) hP hE hmajor
      (fun x ↦ ENNReal.ofReal (f x)) hf.measurable.ennreal_ofReal
    have hpos (x : T) : 0 ≤ f x := norm_nonneg _
    have hi : Integrable (fun x ↦ f x^2) μ := continuous_integrable (hf.pow 2)
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hW hI)).mp
    have hz : ENNReal.ofReal (W*I) = ENNReal.ofReal W * (∫⁻ x, ENNReal.ofReal (f x^2) ∂μ) := by
      rw [ENNReal.ofReal_mul hW, ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun x ↦ sq_nonneg (f x)))]
    rw [ofReal_integral_eq_lintegral_ofReal hQi (Filter.Eventually.of_forall hQpos), hz]
    simpa only [Qf, ENNReal.ofReal_mul (boxKernel_nonneg _ _ _ _),
      ENNReal.ofReal_mul (hpos _), ENNReal.ofReal_pow (hpos _)] using hh
  have hgram : (∑ r ∈ J, tent (2*M) r * ‖V r‖^2) ≤ B^2 * (∫ p, Qf p ∂(μ.prod μ)) := by
    let K := fun p : T × T ↦ (∑ n ∈ Ico Z (2*Z), ∑ j ∈ Ico Z (2*Z),
      (c n p.1 * conj (c j p.2)) *
        (fejer (2*M) ((n:ℤ) • p.1 - (j:ℤ) • p.2) : ℂ))
    have hcont : Continuous K := by
      unfold K
      refine continuous_finsetSum _ (fun n _ ↦ continuous_finsetSum _ (fun j _ ↦ ?_))
      exact (((hc n).comp continuous_fst).mul (Complex.continuous_conj.comp
        ((hc j).comp continuous_snd))).mul
        (Complex.continuous_ofReal.comp ((fejer_continuous (2*M)).comp (by fun_prop)))
    have hrepr := congrArg Complex.re (weightedModeTest M Z μ c hc)
    change (∑ r ∈ J, tent (2*M) r * ‖V r‖^2) ≤ _
    rw [show (∑ r ∈ J, tent (2*M) r * ‖V r‖^2) = ∫ p, (K p).re ∂(μ.prod μ) by
      have hInt : (∫ p, K p ∂(μ.prod μ)).re = ∫ p, (K p).re ∂(μ.prod μ) :=
        (integral_re (continuous_integrable hcont)).symm
      exact (Complex.ofReal_re _).symm.trans (hrepr.trans hInt),
      ← integral_const_mul]
    refine integral_mono (continuous_integrable (Complex.continuous_re.comp hcont))
      (hQi.const_mul _) fun p ↦ ?_
    refine (Complex.re_le_norm _).trans ((norm_sum_le ..).trans ?_)
    unfold Qf boxKernel
    simp only [sum_mul, mul_sum]
    apply sum_le_sum
    intro n hn
    refine (norm_sum_le ..).trans ?_
    apply sum_le_sum
    intro j hj
    have hcn (n : ℕ) (hn : n ∈ Ico Z (2*Z)) (t : T) : ‖c n t‖ ≤ f t * B := by
      simp only [c, norm_mul, Complex.norm_conj, fourier_norm_one, mul_one]
      exact mul_le_mul_of_nonneg_left (hb n hn) (norm_nonneg _)
    simp only [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (fejer_nonneg _ _)]
    have hh := mul_le_mul (hcn n hn p.1) (hcn j hj p.2) (norm_nonneg _) (by positivity)
    refine (mul_le_mul_of_nonneg_right hh (fejer_nonneg _ _)).trans_eq ?_
    ring
  have hA : 0 ≤ A := sum_nonneg (fun _ _ ↦ sq_nonneg _)
  have hfinal : I^2 ≤ (2 * A * B^2 * W) * I := by
    refine hcs.trans ((mul_le_mul_of_nonneg_left hshort hA).trans ?_)
    have hbnd := hgram.trans (mul_le_mul_of_nonneg_left hschur (sq_nonneg B))
    rw [← mul_assoc]
    calc
      _ ≤ (A*2) * (B^2 * (W*I)) := mul_le_mul_of_nonneg_left hbnd (by positivity)
      _ = _ := by ring_nf
  by_cases hi : I = 0
  · rw [hi]; positivity
  · exact (le_of_mul_le_mul_right (by simpa only [pow_two] using hfinal)
      (lt_of_le_of_ne hI (Ne.symm hi)))

private theorem polyCoeff_zero_outside {l m : ℕ} {r : ℤ} (hr : r ∉ polySupport l m) :
    polyCoeff l m r = 0 := by
  unfold polyCoeff liftedCoeff
  apply sum_eq_zero
  intro s hs
  apply sum_eq_zero
  intro k hk
  obtain ⟨hk,he⟩ := mem_filter.mp hk
  exact (hr (mem_biUnion.mpr ⟨s,hs,mem_image.mpr ⟨k,hk,he⟩⟩)).elim

theorem polyMajorant_continuous (l m : ℕ) : Continuous (polyMajorant l m) := by
  have h : polyMajorant l m = fun x ↦ (∑ r ∈ polySupport l m,
      polyCoeff l m r * fourier r x).re := by
    funext x
    exact congrArg Complex.re (polyMajorant_fourier l m x)
  rw [h]
  exact Complex.continuous_re.comp (continuous_finsetSum _ fun r _ ↦
    continuous_const.mul (fourier _).continuous)

theorem boxSymbol_poly (l m : ℕ) (r : ℤ) :
    boxSymbol (polyMajorant l m) r = polyCoeff l m r := by
  let f : ℤ → T → ℂ := fun k x ↦ polyCoeff l m k * fourier k x
  have h : (fun x ↦ (polyMajorant l m x : ℂ)) = ∑ k ∈ polySupport l m, f k := by
    funext x
    rw [Finset.sum_apply]
    exact polyMajorant_fourier l m x
  have hfi (k : ℤ) : Integrable (f k) AddCircle.haarAddCircle :=
    continuous_integrable (continuous_const.mul (fourier _).continuous)
  rw [boxSymbol, h, fourierCoeff.sum _ f (fun k _ ↦ hfi k)]
  simp only [Finset.sum_apply, f, fourierCoeff.const_mul, fourierCoeff_fourier, Pi.single_apply]
  by_cases hr : r ∈ polySupport l m
  · calc
      _ = ∑ k ∈ polySupport l m, if k = r then polyCoeff l m k else 0 := by
        apply sum_congr rfl
        intro k hk
        by_cases he : k = r
        · subst k; simp
        · simp [he, Ne.symm he]
      _ = _ := by simp [hr]
  · rw [polyCoeff_zero_outside hr]
    exact sum_eq_zero (fun k hk ↦ by simp [show r ≠ k from fun e ↦ hr (e ▸ hk)])

theorem polyCoeff_zero_nonneg (l m : ℕ) : 0 ≤ (polyCoeff l m 0).re := by
  rw [← boxSymbol_poly, boxSymbol, fourierCoeff]
  have h : (fun t : T ↦ fourier (-0) t • (polyMajorant l m t : ℂ)) =
      (fun t : T ↦ (polyMajorant l m t : ℂ)) := by
    funext t
    simp
  rw [h, integral_complex_ofReal, Complex.ofReal_re]
  exact integral_nonneg (polyMajorant_nonneg l m)

theorem boxRow_poly_eq (l m M Z : ℕ) (x : T) :
    boxRow M Z (fun y ↦ ENNReal.ofReal (polyMajorant l m y)) x =
      ENNReal.ofReal (boxRowReal M Z (polyMajorant l m) x) := by
  unfold boxRow boxRowReal
  have hk : Continuous (fun y : T ↦ boxKernel M Z x y) := by
    unfold boxKernel
    refine continuous_finsetSum _ (fun n _ ↦ continuous_finsetSum _ (fun p _ ↦ ?_))
    exact (fejer_continuous _).comp (continuous_const.sub (continuous_zsmul (p:ℤ)))
  have hi : Integrable (fun y ↦ boxKernel M Z x y * polyMajorant l m y)
      AddCircle.haarAddCircle := continuous_integrable (hk.mul (polyMajorant_continuous l m))
  have hh := ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun y ↦
    mul_nonneg (boxKernel_nonneg M Z x y) (polyMajorant_nonneg l m y)))
  refine Eq.trans ?_ hh.symm
  exact lintegral_congr fun y ↦ (ENNReal.ofReal_mul (boxKernel_nonneg M Z x y)).symm

def rowPairs (M Z l m : ℕ) : Finset (ℕ × ℤ) :=
  (Ico Z (2*Z) ×ˢ (band (2*M)).erase 0).filter
    (fun v ↦ v.2 * (v.1 : ℤ) ∈ polySupport l m)

def rowFrequency (v : ℕ × ℤ) : ℤ := v.2 * (v.1 : ℤ)

def divisorWeight (D : ℤ) : ℝ := (D.natAbs.divisors.card : ℝ)

theorem rowPairs_divisor_bound (M Z l m : ℕ) (hZ : 0 < Z) :
    (∑ v ∈ rowPairs M Z l m, ‖polyCoeff l m (rowFrequency v)‖) ≤
    ∑ D ∈ polySupport l m, ‖polyCoeff l m D‖ * divisorWeight D := by
  classical
  let J := rowPairs M Z l m
  have hmap (v : ℕ × ℤ) (hv : v ∈ J) : rowFrequency v ∈ polySupport l m := (mem_filter.mp hv).2
  rw [← sum_fiberwise_of_maps_to (g := rowFrequency) hmap]
  apply sum_le_sum
  intro D hD
  let F := J.filter (fun v ↦ rowFrequency v = D)
  have hsum : (∑ v ∈ F, ‖polyCoeff l m (rowFrequency v)‖) =
      (F.card : ℝ) * ‖polyCoeff l m D‖ := by
    calc
      _ = ∑ _v ∈ F, ‖polyCoeff l m D‖ :=
        sum_congr rfl (fun v hv ↦ by rw [(mem_filter.mp hv).2])
      _ = _ := by simp only [sum_const, nsmul_eq_mul]
  have hcard : F.card ≤ D.natAbs.divisors.card := by
    apply card_le_card_of_injOn Prod.fst
    · intro v hv
      obtain ⟨hvj,hvD⟩ := mem_filter.mp hv
      have hprod := mem_product.mp (mem_filter.mp hvj).1
      have hp : 0 < v.1 := hZ.trans_le (mem_Ico.mp hprod.1).1
      have hr : v.2 ≠ 0 := (mem_erase.mp hprod.2).1
      have hne : D ≠ 0 := by rw [← hvD]; exact mul_ne_zero hr (by exact_mod_cast hp.ne')
      change v.1 ∈ D.natAbs.divisors
      rw [Nat.mem_divisors, ← hvD, rowFrequency, Int.natAbs_mul, Int.natAbs_natCast]
      exact ⟨dvd_mul_left _ _, by positivity⟩
    · intro v hv w hw he
      have hprod := mem_product.mp (mem_filter.mp (mem_filter.mp hv).1).1
      have hp : 0 < v.1 := hZ.trans_le (mem_Ico.mp hprod.1).1
      have hvD := (mem_filter.mp hv).2
      have hwD := (mem_filter.mp hw).2
      have hp' : (v.1 : ℤ) ≠ 0 := by exact_mod_cast hp.ne'
      refine Prod.ext he (mul_right_cancel₀ hp' ?_)
      simpa only [rowFrequency, ← he] using hvD.trans hwD.symm
  change (∑ v ∈ F, _) ≤ _
  rw [hsum, mul_comm]
  exact mul_le_mul_of_nonneg_left (by unfold divisorWeight; exact_mod_cast hcard) (norm_nonneg _)

theorem rowPairs_eligible {l m M Z N : ℕ} (hml : m ≤ l) (hN : 4*2^l ≤ N)
    {v : ℕ × ℤ} (hv : v ∈ rowPairs M Z l m) :
    0 < v.2.natAbs ∧ v.2.natAbs*Z ≤ N := by
  obtain ⟨hvprod,hD⟩ := mem_filter.mp hv
  have hprod := mem_product.mp hvprod
  have hZ' := (mem_Ico.mp hprod.1).1
  have hr := (mem_erase.mp hprod.2).1
  refine ⟨Int.natAbs_pos.mpr hr,?_⟩
  exact (Nat.mul_le_mul_left _ hZ').trans
    ((show v.2.natAbs * v.1 ≤ 4*2^l by
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using polySupport_size hml hD).trans hN)

theorem dirichletBlock_natAbs (Z : ℕ) (r : ℤ) (x : T) :
    ‖dirichletBlock Z (r • x)‖ = ‖dirichletBlock Z ((r.natAbs : ℤ) • x)‖ := by
  by_cases hr : 0 ≤ r
  · rw [Int.natAbs_of_nonneg hr]
  · have hcast : (r.natAbs : ℤ) = -r := by omega
    rw [hcast, dirichletBlock, dirichletBlock]
    have hf (k : ℕ) : fourier (k:ℤ) ((-r) • x) = conj (fourier (k:ℤ) (r • x)) := by
      rw [← fourier_neg]
      simp only [fourier_apply, smul_smul, mul_neg, neg_mul]
    simp_rw [hf, ← map_sum, Complex.norm_conj]

theorem dirichletBlock_frozen (Z d : ℕ) (alpha : ℝ) :
    dirichletBlock Z ((d:ℤ) • (alpha:T)) =
      ∑ k ∈ range Z, phase ((k:ℝ) * ((d:ℝ)*alpha)) := by
  apply sum_congr rfl
  intro k hk
  have hf : fourier (k:ℤ) ((d:ℤ) • (alpha:T)) = fourier ((k:ℤ)*d) (alpha:T) := by
    simp only [fourier_apply, smul_smul]
  rw [hf, fourier_phase]
  push_cast
  ring_nf

open scoped Interval in
theorem circleStep_eq_interval {G : Set T} (hG : MeasurableSet G)
    (w : T → ℝ) (hw : Continuous w) (hpos : ∀ t, 0 ≤ w t) :
    (∫⁻ t in G, ENNReal.ofReal (w t) ∂AddCircle.haarAddCircle) =
      ENNReal.ofReal (∫ t in (0:ℝ)..1,
        Set.indicator ((fun r : ℝ ↦ (r:T)) ⁻¹' G) (fun r ↦ w (r:T)) t) := by
  have hwint : Integrable w ((AddCircle.haarAddCircle : Measure T).restrict G) :=
    (continuous_integrable hw).integrableOn
  rw [← ofReal_integral_eq_lintegral_ofReal hwint (ae_of_all _ hpos), ← integral_indicator hG,
    AddCircle.integral_haarAddCircle, inv_one, one_smul]
  have h := (AddCircle.intervalIntegral_preimage 1 0 (G.indicator w)).symm
  rw [zero_add] at h
  exact congrArg ENNReal.ofReal h

def rowBaseline (l m Z : ℕ) : ℝ := (Z : ℝ)^2 * (polyCoeff l m 0).re

theorem rowBaseline_nonneg (l m Z : ℕ) : 0 ≤ rowBaseline l m Z :=
  mul_nonneg (sq_nonneg _) (polyCoeff_zero_nonneg l m)

theorem rowPoly_excess (M Z l m : ℕ) (hM : 0 < M) (x : T) :
    boxRow M Z (fun x ↦ ENNReal.ofReal (polyMajorant l m x)) x -
      ENNReal.ofReal (rowBaseline l m Z) ≤
      ∑ v ∈ rowPairs M Z l m, ENNReal.ofReal ‖polyCoeff l m (rowFrequency v)‖ *
        ENNReal.ofReal ‖dirichletBlock Z ((v.2.natAbs : ℤ) • x)‖ := by
  rw [boxRow_poly_eq, ← ENNReal.ofReal_sub _ (rowBaseline_nonneg l m Z)]
  have hdev := rowDeviation M Z hM _ (polyMajorant_continuous l m) x
  simp_rw [boxSymbol_poly] at hdev
  have hreal :
      boxRowReal M Z (polyMajorant l m) x - rowBaseline l m Z ≤
        ‖(boxRowReal M Z (polyMajorant l m) x : ℂ) - (Z:ℂ)^2 * polyCoeff l m 0‖ := by
    have h := Complex.re_le_norm ((boxRowReal M Z (polyMajorant l m) x : ℂ) -
      (Z:ℂ)^2 * polyCoeff l m 0)
    change _ ≤ _ at h
    simpa only [Complex.sub_re, Complex.ofReal_re, rowBaseline, ← Complex.ofReal_natCast,
      ← Complex.ofReal_pow, Complex.re_ofReal_mul] using h
  have he :
      (∑ p ∈ Ico Z (2*Z), ∑ r ∈ (band (2*M)).erase 0,
        ‖polyCoeff l m (r*(p:ℤ))‖ * ‖dirichletBlock Z (r • x)‖) =
      ∑ v ∈ rowPairs M Z l m, ‖polyCoeff l m (rowFrequency v)‖ *
        ‖dirichletBlock Z ((v.2.natAbs : ℤ) • x)‖ := by
    rw [rowPairs, sum_filter]
    rw [← sum_product (f := fun v : ℕ × ℤ ↦ ‖polyCoeff l m (v.2*(v.1:ℤ))‖ *
      ‖dirichletBlock Z (v.2 • x)‖)]
    apply sum_congr rfl
    intro v hv
    change ‖polyCoeff l m (rowFrequency v)‖ * ‖dirichletBlock Z (v.2 • x)‖ =
      if rowFrequency v ∈ polySupport l m then
        ‖polyCoeff l m (rowFrequency v)‖ * ‖dirichletBlock Z ((v.2.natAbs : ℤ) • x)‖
      else 0
    by_cases hmem : rowFrequency v ∈ polySupport l m
    · rw [ite_eq_left hmem, dirichletBlock_natAbs]
    · rw [ite_eq_right hmem, polyCoeff_zero_outside hmem, norm_zero, zero_mul]
  rw [he] at hdev
  refine (ENNReal.ofReal_le_ofReal (hreal.trans hdev)).trans_eq ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact sum_congr rfl (fun v _ ↦ ENNReal.ofReal_mul (norm_nonneg _))

set_option maxHeartbeats 700000 in
theorem highRows_of_step_variance {M Z l m N : ℕ} (hM : 0 < M) (hZ : 0 < Z)
    (hml : m ≤ l) (hN : 4*2^l ≤ N)
    {G : Set T} (S : T → ℂ) (hS : Measurable S)
    (C : ℝ≥0∞) (T₀ : ℝ) (hT : 0 < T₀)
    (hstep : ∀ d : ℕ, 0 < d → d*Z ≤ N →
      (∫⁻ x in G, ENNReal.ofReal (‖S x‖^2) *
        ENNReal.ofReal ‖dirichletBlock Z ((d:ℤ) • x)‖ ∂AddCircle.haarAddCircle) ≤ C) :
    let P := fun x ↦ ENNReal.ofReal (polyMajorant l m x)
    let W := ENNReal.ofReal (rowBaseline l m Z + T₀)
    (∫⁻ x in G ∩ {x | W < boxRow M Z P x}, ENNReal.ofReal (‖S x‖^2)
      ∂AddCircle.haarAddCircle) ≤
      C * ENNReal.ofReal (∑ D ∈ polySupport l m, ‖polyCoeff l m D‖ * divisorWeight D) /
        ENNReal.ofReal T₀ := by
  let μ := (AddCircle.haarAddCircle : Measure T).restrict G
  let L := boxRow M Z (fun x ↦ ENNReal.ofReal (polyMajorant l m x))
  let W := ENNReal.ofReal (rowBaseline l m Z + T₀)
  let J := rowPairs M Z l m
  let w := fun v ↦ ENNReal.ofReal ‖polyCoeff l m (rowFrequency v)‖
  let B := fun (v : ℕ × ℤ) (x : T) ↦ ENNReal.ofReal ‖dirichletBlock Z ((v.2.natAbs : ℤ) • x)‖
  have hL := boxRow_measurable M Z _ (polyMajorant_continuous l m).measurable.ennreal_ofReal
  have hset : MeasurableSet {x | W < L x} := measurableSet_lt measurable_const hL
  change (∫⁻ x in G ∩ {x | W < L x}, ENNReal.ofReal (‖S x‖^2) ∂AddCircle.haarAddCircle) ≤ _
  rw [Set.inter_comm, ← Measure.restrict_restrict (μ := (AddCircle.haarAddCircle : Measure T)) hset]
  have hsub (x : T) (hx : W < L x) :
      ENNReal.ofReal T₀ ≤ L x - ENNReal.ofReal (rowBaseline l m Z) := by
    have hbase : ENNReal.ofReal (rowBaseline l m Z) ≤ W :=
      ENNReal.ofReal_le_ofReal (show rowBaseline l m Z ≤ rowBaseline l m Z + T₀ from by linarith)
    apply (ENNReal.le_sub_iff_add_le_left ENNReal.ofReal_ne_top (hbase.trans hx.le)).mpr
    rw [← ENNReal.ofReal_add (rowBaseline_nonneg ..) hT.le]
    exact hx.le
  have hcZ : Continuous (dirichletBlock Z) := continuous_finsetSum _ (fun k _ ↦ (fourier (k:ℤ)).continuous)
  have hB (v : ℕ × ℤ) : Measurable (B v) :=
    (hcZ.comp (continuous_zsmul ((v.2.natAbs : ℕ) : ℤ))).norm.measurable.ennreal_ofReal
  have hv (v : ℕ × ℤ) (hv : v ∈ J) := rowPairs_eligible hml hN hv
  refine (cutHighRow_of_steps μ J _ L _ W _ C w B (hS.norm.pow_const 2).ennreal_ofReal hL
    (fun v _ ↦ hB v) (ENNReal.ofReal_ne_zero_iff.mpr hT) ENNReal.ofReal_ne_top hsub
    (rowPoly_excess M Z l m hM) (fun v hv' ↦ hstep _ (hv v hv').1 (hv v hv').2)).trans ?_
  gcongr
  unfold w J
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (rowPairs_divisor_bound M Z l m hZ)

def savingThreshold (l m Z : ℕ) : ℝ :=
  rowBaseline l m Z + (Z : ℝ) ^ (999/1000 : ℝ)

theorem boxMode_saved {l m M Z : ℕ} (hM : 0 < M) (hZ : 0 < Z)
    (hm : m = Nat.log 2 (Z^3)) (hml : m ≤ l) (hm' : 160000 ≤ m)
    (C : ℝ) (hC : 0 ≤ C)
    (hmass : ∀ i j, i+j=m → volume (outsidePolyReal i j) ≤
      ENNReal.ofReal (C*(2:ℝ)^(-(67/200:ℝ)*(m:ℝ))))
    (a b : ℕ → ℂ) (B : ℝ) (hB : 0 ≤ B) (hb : ∀ n ∈ Ico Z (2*Z), ‖b n‖ ≤ B)
    {G : Set T} (hG : MeasurableSet G) (hsubset : ∀ x ∈ G, 5901/10000 < ‖digitMean l x‖) :
    let U := rowCut M Z (fun x ↦ ENNReal.ofReal (polyMajorant l m x))
      (ENNReal.ofReal (savingThreshold l m Z)) G
    (∫ x in U, ‖boxMode M Z a b x‖^2 ∂AddCircle.haarAddCircle) ≤
      2 * (∑ k ∈ Ico M (2*M), ‖a k‖^2) * B^2 *
        (256*(2:ℝ)^(67/200:ℝ)*C*(l:ℝ)+1) * (Z:ℝ)^(999/1000:ℝ) := by
  let W := savingThreshold l m Z
  have hw : 0 ≤ W := add_nonneg (rowBaseline_nonneg ..) (by positivity)
  have hP := (polyMajorant_continuous l m).measurable.ennreal_ofReal
  have hmajor (x : T) (hx : x ∈ G) :
      (1 : ℝ≥0∞) ≤ ENNReal.ofReal (polyMajorant l m x) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (polyMajorant_ge_one hm' hml (hsubset x hx))
  refine (boxMode_lowRows M Z hM a b B hB hb _ hP W hw hG hmajor).trans ?_
  have hzero := (polyCoeff_scaled_budget hZ hm hml C hC hmass (fun _ ↦ 0)
    (fun _ ↦ le_rfl) 0 le_rfl (fun _ _ ↦ le_rfl)).1
  have hZ₁ : (1:ℝ) ≤ Z := by exact_mod_cast hZ
  have hZ₀ : (0:ℝ) < Z := by exact_mod_cast hZ
  have hW : W ≤ (256 * (2:ℝ)^(67/200:ℝ) * C * (l:ℝ) + 1) * (Z:ℝ)^(999/1000:ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hzero (Nat.cast_nonneg Z)
    have he : (Z:ℝ) * (Z:ℝ)^(-(1/200):ℝ) = (Z:ℝ)^(199/200:ℝ) := by
      conv_lhs => lhs; rw [← Real.rpow_one (Z:ℝ)]
      rw [← Real.rpow_add hZ₀]
      norm_num
    calc
      W ≤ (256 * (2:ℝ)^(67/200:ℝ) * C * (l:ℝ)) * (Z:ℝ)^(199/200:ℝ) +
          (Z:ℝ)^(999/1000:ℝ) := by
        unfold W savingThreshold rowBaseline
        rw [← he]
        nlinarith only [hh]
      _ ≤ _ := by
        rw [add_mul, one_mul]
        have hpow : (Z:ℝ)^(199/200:ℝ) ≤ (Z:ℝ)^(999/1000:ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hZ₁ (by norm_num)
        exact add_le_add_left (mul_le_mul_of_nonneg_left hpow
          (show 0 ≤ 256 * (2:ℝ)^(67/200:ℝ) * C * (l:ℝ) by positivity)) _
  let A := 2 * (∑ k ∈ Ico M (2*M), ‖a k‖^2) * B^2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  exact (mul_le_mul_of_nonneg_left hW hA).trans_eq (by dsimp [A]; ring)

theorem boxMode_normalized_budget {M Z N : ℕ} (hZ : 0 < Z) (hbox : M*Z ≤ N)
    (a : ℕ → ℂ) {A B K : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K)
    (ha : (∑ k ∈ Ico M (2*M), ‖a k‖^2) ≤ A * (M : ℝ)) :
    2 * (∑ k ∈ Ico M (2*M), ‖a k‖^2) * B^2 * K * (Z:ℝ)^(999/1000:ℝ) ≤
      2 * A * B^2 * K * (N:ℝ) * (Z:ℝ)^(-(1/1000):ℝ) := by
  have hz : 0 < (Z:ℝ) := by exact_mod_cast hZ
  have hMN : (M:ℝ) * (Z:ℝ) ≤ N := by exact_mod_cast hbox
  have he : (Z:ℝ)^(999/1000:ℝ) = (Z:ℝ) * (Z:ℝ)^(-(1/1000):ℝ) := by
    conv_rhs => lhs; rw [← Real.rpow_one (Z:ℝ)]
    rw [← Real.rpow_add hz]
    norm_num
  calc
    _ ≤ 2 * (A * (M:ℝ)) * B^2 * K * (Z:ℝ)^(999/1000:ℝ) := by gcongr
    _ = (2 * A * B^2 * K * (Z:ℝ)^(-(1/1000):ℝ)) * ((M:ℝ) * (Z:ℝ)) := by
      rw [he]
      ring
    _ ≤ (2 * A * B^2 * K * (Z:ℝ)^(-(1/1000):ℝ)) * (N:ℝ) :=
      mul_le_mul_of_nonneg_left hMN (by positivity)
    _ = _ := by ring

open scoped Interval in
theorem circleStep_of_interval {G : Set T} (hG : MeasurableSet G) (S : T → ℂ)
    (hS : Continuous S) (Z d : ℕ) (C : ℝ)
    (hstep : (∫ t in (0:ℝ)..1,
      Set.indicator ((fun r : ℝ ↦ (r:T)) ⁻¹' G)
        (fun t ↦ ‖S (t:T)‖^2 * ‖∑ k ∈ range Z, phase ((k:ℝ)*((d:ℝ)*t))‖) t) ≤ C) :
    (∫⁻ x in G, ENNReal.ofReal (‖S x‖^2) *
      ENNReal.ofReal ‖dirichletBlock Z ((d:ℤ) • x)‖ ∂AddCircle.haarAddCircle) ≤
      ENNReal.ofReal C := by
  have hcZ : Continuous (dirichletBlock Z) := continuous_finsetSum _ (fun k _ ↦ (fourier (k:ℤ)).continuous)
  have hnorm : Continuous (fun x : T ↦ ‖dirichletBlock Z ((d:ℤ) • x)‖) :=
    (hcZ.comp (continuous_zsmul (d:ℤ))).norm
  simp_rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  rw [circleStep_eq_interval hG (fun x ↦ ‖S x‖^2 * ‖dirichletBlock Z ((d:ℤ) • x)‖)
    ((hS.norm.pow 2).mul hnorm)
    (fun x ↦ mul_nonneg (sq_nonneg _) (norm_nonneg _))]
  simp_rw [dirichletBlock_frozen]
  exact ENNReal.ofReal_le_ofReal hstep

theorem highRows_saved {M Z l m N : ℕ} (hM : 0 < M) (hZ : 0 < Z)
    (hm : m = Nat.log 2 (Z^3)) (hml : m ≤ l) (hN : 4*2^l ≤ N)
    {G : Set T} (S : T → ℂ) (hS : Measurable S)
    (C W Cstep : ℝ) (hC : 0 ≤ C) (hW : 0 ≤ W) (hCstep : 0 ≤ Cstep)
    (hmass : ∀ i j, i+j=m → volume (outsidePolyReal i j) ≤
      ENNReal.ofReal (C*(2:ℝ)^(-(67/200:ℝ)*(m:ℝ))))
    (hdivisor : ∀ r ∈ polySupport l m, divisorWeight r ≤ W)
    (hstep : ∀ d : ℕ, 0 < d → d*Z ≤ N →
      (∫⁻ x in G, ENNReal.ofReal (‖S x‖^2) *
        ENNReal.ofReal ‖dirichletBlock Z ((d:ℤ) • x)‖ ∂AddCircle.haarAddCircle) ≤
        ENNReal.ofReal Cstep) :
    let P := fun x ↦ ENNReal.ofReal (polyMajorant l m x)
    let V := ENNReal.ofReal (savingThreshold l m Z)
    (∫⁻ x in G ∩ {x | V < boxRow M Z P x}, ENNReal.ofReal (‖S x‖^2)
      ∂AddCircle.haarAddCircle) ≤
      ENNReal.ofReal (512 * Real.sqrt C * W * (l:ℝ) * Cstep * (Z:ℝ)^(-(3/2000):ℝ)) := by
  have hz : 0 < (Z:ℝ) := by exact_mod_cast hZ
  have hz' : 0 < (Z:ℝ)^(999/1000:ℝ) := Real.rpow_pos_of_pos hz _
  have hw (r : ℤ) : 0 ≤ divisorWeight r := Nat.cast_nonneg _
  have hscale := (polyCoeff_scaled_budget hZ hm hml C hC hmass divisorWeight hw W hW hdivisor).2
  have hnorm : 0 ≤ ∑ r ∈ polySupport l m, ‖polyCoeff l m r‖ * divisorWeight r :=
    sum_nonneg (fun r _ ↦ mul_nonneg (norm_nonneg _) (hw r))
  refine (highRows_of_step_variance hM hZ hml hN S hS (ENNReal.ofReal Cstep)
    _ hz' hstep).trans ?_
  rw [← ENNReal.ofReal_mul hCstep, ← ENNReal.ofReal_div_of_pos hz']
  apply ENNReal.ofReal_le_ofReal
  have hnorm' := (div_le_iff₀ hz).mp hscale
  calc
    _ ≤ Cstep * ((512*Real.sqrt C)*W*(l:ℝ)*(Z:ℝ)^(-(1/400):ℝ)*(Z:ℝ)) /
        (Z:ℝ)^(999/1000:ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm' hCstep) hz'.le
    _ = _ := by
      rw [show Cstep * (512 * Real.sqrt C * W * (l:ℝ) * (Z:ℝ)^(-(1/400):ℝ) * (Z:ℝ)) /
          (Z:ℝ)^(999/1000:ℝ) =
          (512*Real.sqrt C*W*(l:ℝ)*Cstep) *
            (((Z:ℝ)^(-(1/400):ℝ) * (Z:ℝ)^(1:ℝ)) / (Z:ℝ)^(999/1000:ℝ)) by
        rw [Real.rpow_one]; ring, ← Real.rpow_add hz, ← Real.rpow_sub hz]
      norm_num

open scoped Interval in
theorem rectangle_from_interval_variance {M Z l m N : ℕ} (hM : 0 < M) (hZ : 0 < Z)
    (hm : m = Nat.log 2 (Z^3)) (hml : m ≤ l) (hm' : 160000 ≤ m) (hN : 4*2^l ≤ N)
    {G : Set T} (hG : MeasurableSet G) (hsubset : ∀ x ∈ G, 5901/10000 < ‖digitMean l x‖)
    (S : T → ℂ) (hS : Continuous S)
    (C W Cstep : ℝ) (hC : 0 ≤ C) (hW : 0 ≤ W) (hCstep : 0 ≤ Cstep)
    (hmass : ∀ i j, i+j=m → volume (outsidePolyReal i j) ≤
      ENNReal.ofReal (C*(2:ℝ)^(-(67/200:ℝ)*(m:ℝ))))
    (hdivisor : ∀ r ∈ polySupport l m, divisorWeight r ≤ W)
    (a b : ℕ → ℂ) (B : ℝ) (hB : 0 ≤ B) (hb : ∀ n ∈ Ico Z (2*Z), ‖b n‖ ≤ B)
    (hstep : ∀ d : ℕ, 0 < d → d*Z ≤ N →
      (∫ t in (0:ℝ)..1, Set.indicator ((fun r : ℝ ↦ (r:T)) ⁻¹' G)
        (fun t ↦ ‖S (t:T)‖^2 * ‖∑ k ∈ range Z, phase ((k:ℝ)*((d:ℝ)*t))‖) t) ≤ Cstep) :
    let P := fun x ↦ ENNReal.ofReal (polyMajorant l m x)
    let V := ENNReal.ofReal (savingThreshold l m Z)
    (∫⁻ x in G ∩ {x | V < boxRow M Z P x}, ENNReal.ofReal (‖S x‖^2)
      ∂AddCircle.haarAddCircle) ≤
      ENNReal.ofReal (512 * Real.sqrt C * W * (l:ℝ) * Cstep * (Z:ℝ)^(-(3/2000):ℝ)) ∧
    (∫ x in rowCut M Z P V G, ‖boxMode M Z a b x‖^2 ∂AddCircle.haarAddCircle) ≤
      2 * (∑ k ∈ Ico M (2*M), ‖a k‖^2) * B^2 *
        (256*(2:ℝ)^(67/200:ℝ)*C*(l:ℝ)+1) * (Z:ℝ)^(999/1000:ℝ) := by
  exact ⟨highRows_saved hM hZ hm hml hN S hS.measurable C W Cstep hC hW hCstep
    hmass hdivisor (fun d hd hdZ ↦ circleStep_of_interval hG S hS Z d Cstep (hstep d hd hdZ)),
    boxMode_saved hM hZ hm hml hm' C hC hmass a b B hB hb hG hsubset⟩

end

end LinnikK3Outside.BadMinorArc
