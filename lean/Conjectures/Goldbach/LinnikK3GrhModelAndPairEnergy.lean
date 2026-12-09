import Mathlib
import Conjectures.Goldbach.LinnikK3EhPairSieve
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.LinnikK3GrhModelAndPairEnergy.Ramanujan
import Conjectures.Goldbach.LinnikK3GrhModelAndPairEnergy.ModelLower
import Conjectures.Goldbach.LinnikK3GrhModelAndPairEnergy.SingularSeries
import Conjectures.Goldbach.LinnikK3GrhModelAndPairEnergy.OrderAndSeries

open scoped BigOperators
open Filter Topology

namespace Conjectures.Goldbach.LinnikK3GrhModelAndPairEnergy

private noncomputable def R2fn (N : ℕ) : ℕ :=
  ⌊((N / 2 : ℕ) : ℝ) ^ (4999 / 10000 : ℝ)⌋₊

private noncomputable def ellfn (N : ℕ) : ℕ :=
  ⌊Real.log ((N : ℝ) / (16 * (Real.log (N : ℝ)) ^ 2)) / Real.log 2⌋₊

private noncomputable def errGG (N : ℕ) : ℝ :=
  ((R2fn N : ℝ) * (Real.log ((R2fn N : ℝ) + 1) + 2) ^ 3) ^ 2

private noncomputable def errFG (C : ℝ) (N : ℕ) : ℝ :=
  ((R2fn N : ℝ) * (Real.log ((R2fn N : ℝ) + 1) + 2) ^ 3) *
    (2 * C * Real.sqrt (N : ℝ) * (Real.log (2 * (R2fn N : ℝ) * (N : ℝ))) ^ 2 +
      2 * Real.log (N : ℝ) + 2 * (R2fn N : ℝ) * (Real.log ((R2fn N : ℝ) + 1) + 2) ^ 3)

private lemma singTrunc_eq_K3OS (R n : ℕ) :
    singTrunc R n = K3OS.Goldbach.singularTrunc R n := by
  unfold singTrunc K3OS.Goldbach.singularTrunc
  refine Finset.sum_congr rfl fun q _ => ?_
  have hcr : cRam q n = K3OS.Goldbach.ramanujanInt q n := rfl
  rw [hcr, div_pow]
  ring

private lemma singFactor_eq_K3OS (n : ℕ) :
    singFactor n = K3OS.Goldbach.Linnik.shiftFactor n := rfl

private lemma singFactor_nonneg (n : ℕ) : 0 ≤ singFactor n := by
  unfold singFactor
  refine Finset.prod_nonneg fun p hp => ?_
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast (show 3 ≤ p by have := (Finset.mem_filter.mp hp).2; omega)
  have h1 : (0 : ℝ) ≤ (p : ℝ) - 1 := by linarith
  have h2 : (0 : ℝ) < (p : ℝ) - 2 := by linarith
  exact div_nonneg h1 h2.le

private lemma log_pow_div_rpow_tendsto_zero (k : ℕ) (a : ℝ) (ha : 0 < a) :
    Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ k / (N : ℝ) ^ a) atTop (𝓝 0) := by
  have hreal : Tendsto (fun x : ℝ => (Real.log x) ^ k / x ^ a) atTop (𝓝 0) := by
    have h1 := isLittleO_log_rpow_atTop (show (0 : ℝ) < a / (max (k : ℝ) 1) by positivity)
    rw [Asymptotics.isLittleO_iff_tendsto' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx h0
      exact absurd h0 (Real.rpow_pos_of_pos hx _).ne')] at h1
    by_cases hk0 : k = 0
    · subst hk0
      simp only [pow_zero, one_div]
      exact tendsto_rpow_neg_atTop ha |>.congr' (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        rw [Real.rpow_neg hx.le, inv_eq_one_div])
    · have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
      have hmax : max (k : ℝ) 1 = (k : ℝ) := max_eq_left (by exact_mod_cast Nat.pos_of_ne_zero hk0)
      rw [hmax] at h1
      have hpow : Tendsto (fun x : ℝ => (Real.log x / x ^ (a / (k : ℝ))) ^ k) atTop (𝓝 ((0 : ℝ) ^ k)) :=
        h1.pow k
      rw [zero_pow hk0] at hpow
      refine hpow.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [div_pow, ← Real.rpow_natCast (x ^ (a / (k : ℝ))) k, ← Real.rpow_mul hx.le]
      congr 2
      field_simp [hkpos.ne']
  exact hreal.comp tendsto_natCast_atTop_atTop

private lemma log_div_rpow_tendsto_zero (a : ℝ) (ha : 0 < a) :
    Tendsto (fun N : ℕ => Real.log (N : ℝ) / (N : ℝ) ^ a) atTop (𝓝 0) := by
  simpa using log_pow_div_rpow_tendsto_zero 1 a ha

private lemma R2_eventually_bounds :
    ∀ᶠ N : ℕ in atTop,
      1 ≤ R2fn N ∧
      (R2fn N : ℝ) ≤ (N : ℝ) ^ (4999 / 10000 : ℝ) ∧
      (1 / 4 : ℝ) * (N : ℝ) ^ (4999 / 10000 : ℝ) ≤ (R2fn N : ℝ) ∧
      (4999 / 10000 : ℝ) * Real.log (N : ℝ) - 2 ≤ Real.log (R2fn N : ℝ) := by
  have ht : Tendsto (fun N : ℕ => (N : ℝ) ^ (4999 / 10000 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 4999 / 10000)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 100, ht.eventually_ge_atTop (10 : ℝ)] with N hN100 hNpow
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hdiv_le : ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.div_le_self N 2
  have hdiv_ge : (N : ℝ) / 3 ≤ ((N / 2 : ℕ) : ℝ) := by
    have h1 : N ≤ 3 * (N / 2) := by omega
    have h2 : (N : ℝ) ≤ 3 * ((N / 2 : ℕ) : ℝ) := by exact_mod_cast h1
    linarith
  have hR_le : (R2fn N : ℝ) ≤ (N : ℝ) ^ (4999 / 10000 : ℝ) := by
    unfold R2fn
    exact (Nat.floor_le (by positivity)).trans
      (Real.rpow_le_rpow (by positivity) hdiv_le (by norm_num))
  have hthird : (1 / 3 : ℝ) ^ (4999 / 10000 : ℝ) ≥ (1 / 2 : ℝ) := by
    have h1 : (1 / 4 : ℝ) ≤ (1 / 3 : ℝ) := by norm_num
    have h2 : (1 / 2 : ℝ) = (1 / 4 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      norm_num
    have h3 : (1 / 4 : ℝ) ^ (1 / 2 : ℝ) ≤ (1 / 4 : ℝ) ^ (4999 / 10000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    have h4 : (1 / 4 : ℝ) ^ (4999 / 10000 : ℝ) ≤ (1 / 3 : ℝ) ^ (4999 / 10000 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) h1 (by norm_num)
    linarith
  have hpow_ge : (1 / 2 : ℝ) * (N : ℝ) ^ (4999 / 10000 : ℝ) ≤ ((N / 2 : ℕ) : ℝ) ^ (4999 / 10000 : ℝ) := by
    calc
      (1 / 2 : ℝ) * (N : ℝ) ^ (4999 / 10000 : ℝ)
        ≤ (1 / 3 : ℝ) ^ (4999 / 10000 : ℝ) * (N : ℝ) ^ (4999 / 10000 : ℝ) :=
          mul_le_mul_of_nonneg_right hthird (by positivity)
      _ = ((1 / 3 : ℝ) * (N : ℝ)) ^ (4999 / 10000 : ℝ) := by
          rw [Real.mul_rpow (by norm_num) hNpos.le]
      _ = ((N : ℝ) / 3) ^ (4999 / 10000 : ℝ) := by ring_nf
      _ ≤ ((N / 2 : ℕ) : ℝ) ^ (4999 / 10000 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hdiv_ge (by norm_num)
  have hfloor_ge : ((N / 2 : ℕ) : ℝ) ^ (4999 / 10000 : ℝ) - 1 ≤ (R2fn N : ℝ) := by
    unfold R2fn
    linarith [Nat.lt_floor_add_one (((N / 2 : ℕ) : ℝ) ^ (4999 / 10000 : ℝ))]
  have hR_ge : (1 / 4 : ℝ) * (N : ℝ) ^ (4999 / 10000 : ℝ) ≤ (R2fn N : ℝ) := by
    linarith
  have hR1 : 1 ≤ R2fn N := by
    have : (1 : ℝ) ≤ (R2fn N : ℝ) := by linarith
    exact_mod_cast this
  have hlogR : (4999 / 10000 : ℝ) * Real.log (N : ℝ) - 2 ≤ Real.log (R2fn N : ℝ) := by
    have hlog4 : Real.log 4 < 2 := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h4, Real.log_pow]
      have h2 := K3OS.Goldbach.lk_twin_of.2.2.2
      push_cast
      linarith
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (1 / 4 : ℝ) * (N : ℝ) ^ (4999 / 10000 : ℝ)) hR_ge
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hNpos,
      one_div, Real.log_inv] at h1
    linarith
  exact ⟨hR1, hR_le, hR_ge, hlogR⟩

private lemma ell_eventually_bounds :
    ∀ᶠ N : ℕ in atTop,
      4 ≤ ellfn N ∧
      ((2 ^ (ellfn N) : ℕ) : ℝ) ≤ (N : ℝ) / (16 * (Real.log (N : ℝ)) ^ 2) ∧
      3 * 2 ^ (ellfn N) < N ∧
      2 * 2 ^ (ellfn N) ≤ N := by
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hratio : Tendsto (fun N : ℕ => (N : ℝ) / (16 * (Real.log (N : ℝ)) ^ 2)) atTop atTop := by
    have h1 := log_pow_div_rpow_tendsto_zero 2 (1 / 2 : ℝ) (by norm_num)
    have h2 : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 2 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
    rw [tendsto_atTop] at h2 ⊢
    intro b
    filter_upwards [eventually_ge_atTop 10,
      h1.eventually_le_const (show (0 : ℝ) < 1 / 32 by norm_num),
      h2 (max (2 * b) 1)] with N hN10 hlog_le hsqrt_ge
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hlogpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hden_pos : 0 < 16 * (Real.log (N : ℝ)) ^ 2 := by positivity
    rw [le_div_iff₀ hden_pos]
    have hNsplit : (N : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hNpos]; norm_num
    have hlog_bd : (Real.log (N : ℝ)) ^ 2 ≤ (1 / 32 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by
      rwa [div_le_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) ^ (1 / 2 : ℝ))] at hlog_le
    have h16 : 16 * (Real.log (N : ℝ)) ^ 2 ≤ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by linarith
    have hb2 : 2 * b ≤ (N : ℝ) ^ (1 / 2 : ℝ) := (le_max_left _ _).trans hsqrt_ge
    nlinarith [hNsplit, h16, hb2, hden_pos, Real.rpow_nonneg hNpos.le (1 / 2 : ℝ)]
  have hlog_ratio : Tendsto (fun N : ℕ => Real.log ((N : ℝ) / (16 * (Real.log (N : ℝ)) ^ 2)) / Real.log 2) atTop atTop := by
    exact (Real.tendsto_log_atTop.comp hratio).atTop_div_const hlog2pos
  have hlog_ge : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 64, hlog_ratio.eventually_ge_atTop 5,
    hlog_ge.eventually_ge_atTop 4] with N hN64 hLR5 hL4
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hden_pos : 0 < 16 * (Real.log (N : ℝ)) ^ 2 := by positivity
  have hell4 : 4 ≤ ellfn N := by
    unfold ellfn
    exact Nat.le_floor (by linarith)
  have hpow_le : ((2 ^ (ellfn N) : ℕ) : ℝ) ≤ (N : ℝ) / (16 * (Real.log (N : ℝ)) ^ 2) := by
    have hfl : (ellfn N : ℝ) ≤ Real.log ((N : ℝ) / (16 * (Real.log (N : ℝ)) ^ 2)) / Real.log 2 :=
      Nat.floor_le (by linarith)
    have hmul : (ellfn N : ℝ) * Real.log 2 ≤ Real.log ((N : ℝ) / (16 * (Real.log (N : ℝ)) ^ 2)) :=
      (le_div_iff₀ hlog2pos).mp hfl
    have hexp := Real.exp_le_exp.mpr hmul
    rw [Real.exp_log (div_pos hNpos hden_pos)] at hexp
    have h2pow : ((2 ^ (ellfn N) : ℕ) : ℝ) = Real.exp ((ellfn N : ℝ) * Real.log 2) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
    rwa [h2pow]
  have h3lt : 3 * 2 ^ (ellfn N) < N := by
    have h16L : (256 : ℝ) ≤ 16 * (Real.log (N : ℝ)) ^ 2 := by nlinarith
    have h1 : (N : ℝ) / (16 * (Real.log (N : ℝ)) ^ 2) ≤ (N : ℝ) / 256 :=
      div_le_div_of_nonneg_left hNpos.le (by norm_num) h16L
    have h2 : (3 : ℝ) * ((2 ^ (ellfn N) : ℕ) : ℝ) < (N : ℝ) := by linarith
    exact_mod_cast h2
  exact ⟨hell4, hpow_le, h3lt, by omega⟩

private lemma ell_tendsto_atTop : Tendsto (fun N : ℕ => (ellfn N : ℝ)) atTop atTop := by
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 := log_pow_div_rpow_tendsto_zero 2 (1 / 2 : ℝ) (by norm_num)
  have h2 : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 2 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
  have hratio : Tendsto (fun N : ℕ => (N : ℝ) / (16 * (Real.log (N : ℝ)) ^ 2)) atTop atTop := by
    rw [tendsto_atTop] at h2 ⊢
    intro b
    filter_upwards [eventually_ge_atTop 10,
      h1.eventually_le_const (show (0 : ℝ) < 1 / 32 by norm_num),
      h2 (max (2 * b) 1)] with N hN10 hlog_le hsqrt_ge
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hlogpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hden_pos : 0 < 16 * (Real.log (N : ℝ)) ^ 2 := by positivity
    rw [le_div_iff₀ hden_pos]
    have hNsplit : (N : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hNpos]; norm_num
    have hlog_bd : (Real.log (N : ℝ)) ^ 2 ≤ (1 / 32 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by
      rwa [div_le_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) ^ (1 / 2 : ℝ))] at hlog_le
    have h16 : 16 * (Real.log (N : ℝ)) ^ 2 ≤ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by linarith
    have hb2 : 2 * b ≤ (N : ℝ) ^ (1 / 2 : ℝ) := (le_max_left _ _).trans hsqrt_ge
    nlinarith [hNsplit, h16, hb2, hden_pos, Real.rpow_nonneg hNpos.le (1 / 2 : ℝ)]
  have hlr : Tendsto (fun N : ℕ => Real.log ((N : ℝ) / (16 * (Real.log (N : ℝ)) ^ 2)) / Real.log 2 - 1) atTop atTop :=
    ((Real.tendsto_log_atTop.comp hratio).atTop_div_const hlog2pos).atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono' atTop ?_ hlr
  filter_upwards [eventually_ge_atTop 1] with N _
  unfold ellfn
  linarith [Nat.lt_floor_add_one (Real.log ((N : ℝ) / (16 * (Real.log (N : ℝ)) ^ 2)) / Real.log 2)]

private lemma log_div_ell_tendsto_log2 :
    Tendsto (fun N : ℕ => Real.log (N : ℝ) / (ellfn N : ℝ)) atTop (𝓝 (Real.log 2)) := by
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_top : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog_div : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ)) atTop (𝓝 0) := by
    have h := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)
    rw [Asymptotics.isLittleO_iff_tendsto' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx h0
      exact absurd h0 (Real.rpow_pos_of_pos hx _).ne')] at h
    have h' : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
      h.congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; rw [Real.rpow_one])
    exact h'.comp hlog_top
  have h16_div : Tendsto (fun N : ℕ => Real.log 16 / Real.log (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog_top
  have hinv_log : Tendsto (fun N : ℕ => Real.log 2 / Real.log (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog_top
  have hell_div_log : Tendsto (fun N : ℕ => (ellfn N : ℝ) / Real.log (N : ℝ)) atTop (𝓝 (1 / Real.log 2)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun N : ℕ => (1 - (Real.log 16 / Real.log (N : ℝ)) - 2 * (Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ)) -
        Real.log 2 / Real.log (N : ℝ)) / Real.log 2)
      (h := fun N : ℕ => 1 / Real.log 2) ?_ tendsto_const_nhds ?_ ?_
    · have hnum : Tendsto (fun N : ℕ => 1 - Real.log 16 / Real.log (N : ℝ) -
          2 * (Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ)) - Real.log 2 / Real.log (N : ℝ))
          atTop (𝓝 (1 - 0 - 2 * 0 - 0)) :=
        ((tendsto_const_nhds.sub h16_div).sub (hloglog_div.const_mul 2)).sub hinv_log
      simpa using hnum.div_const (Real.log 2)
    · filter_upwards [eventually_ge_atTop 10, ell_eventually_bounds] with N hN10 hell
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hLpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
      have hden_pos : 0 < 16 * (Real.log (N : ℝ)) ^ 2 := by positivity
      have hfl : Real.log ((N : ℝ) / (16 * (Real.log (N : ℝ)) ^ 2)) / Real.log 2 - 1 ≤ (ellfn N : ℝ) := by
        unfold ellfn
        linarith [Nat.lt_floor_add_one (Real.log ((N : ℝ) / (16 * (Real.log (N : ℝ)) ^ 2)) / Real.log 2)]
      have hlog_exp : Real.log ((N : ℝ) / (16 * (Real.log (N : ℝ)) ^ 2)) =
          Real.log (N : ℝ) - Real.log 16 - 2 * Real.log (Real.log (N : ℝ)) := by
        rw [Real.log_div hNpos.ne' hden_pos.ne', Real.log_mul (by norm_num) (by positivity),
          Real.log_pow]
        push_cast
        ring
      rw [hlog_exp] at hfl
      have hdiv := div_le_div_of_nonneg_right hfl hLpos.le
      refine le_trans ?_ hdiv
      have heq : (1 - Real.log 16 / Real.log (N : ℝ) - 2 * (Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ)) -
          Real.log 2 / Real.log (N : ℝ)) / Real.log 2 =
          ((Real.log (N : ℝ) - Real.log 16 - 2 * Real.log (Real.log (N : ℝ))) / Real.log 2 - 1) / Real.log (N : ℝ) := by
        field_simp [hLpos.ne', hlog2pos.ne']
      rw [heq]
    · filter_upwards [eventually_ge_atTop 10, ell_eventually_bounds] with N hN10 hell
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hLpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
      have hden_ge1 : (1 : ℝ) ≤ 16 * (Real.log (N : ℝ)) ^ 2 := by
        have h1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
          have : Real.exp 1 ≤ (N : ℝ) :=
            (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 10)).trans (by exact_mod_cast hN10)
          simpa using Real.log_le_log (Real.exp_pos 1) this
        nlinarith
      have harg_le : (N : ℝ) / (16 * (Real.log (N : ℝ)) ^ 2) ≤ (N : ℝ) :=
        div_le_self hNpos.le hden_ge1
      have hlog_le : Real.log ((N : ℝ) / (16 * (Real.log (N : ℝ)) ^ 2)) ≤ Real.log (N : ℝ) :=
        Real.log_le_log (by positivity) harg_le
      have harg_ge1 : (1 : ℝ) ≤ (N : ℝ) / (16 * (Real.log (N : ℝ)) ^ 2) := by
        have h2pos : (1 : ℝ) ≤ ((2 ^ (ellfn N) : ℕ) : ℝ) := by
          exact_mod_cast (Nat.one_le_pow (ellfn N) 2 (by decide))
        linarith [hell.2.1]
      have hfl : (ellfn N : ℝ) ≤ Real.log ((N : ℝ) / (16 * (Real.log (N : ℝ)) ^ 2)) / Real.log 2 :=
        Nat.floor_le (div_nonneg (Real.log_nonneg harg_ge1) hlog2pos.le)
      have hfl' : (ellfn N : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 :=
        hfl.trans (div_le_div_of_nonneg_right hlog_le hlog2pos.le)
      calc
        (ellfn N : ℝ) / Real.log (N : ℝ)
          ≤ (Real.log (N : ℝ) / Real.log 2) / Real.log (N : ℝ) :=
            div_le_div_of_nonneg_right hfl' hLpos.le
        _ = 1 / Real.log 2 := by field_simp [hLpos.ne', hlog2pos.ne']
  have hinv := hell_div_log.inv₀ (by positivity : (1 / Real.log 2) ≠ 0)
  rw [one_div, inv_inv] at hinv
  refine hinv.congr' ?_
  filter_upwards [eventually_ge_atTop 10] with N _
  rw [inv_div]

private lemma errGG_div_N_tendsto_zero :
    Tendsto (fun N : ℕ => errGG N / (N : ℝ)) atTop (𝓝 0) := by
  have hlog6 := log_pow_div_rpow_tendsto_zero 6 (1 / 10000 : ℝ) (by norm_num)
  have hpow0 : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(1 / 10000 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10000)).comp tendsto_natCast_atTop_atTop
  have hupper : Tendsto (fun N : ℕ => (64 : ℝ) * ((Real.log (N : ℝ)) ^ 6 / (N : ℝ) ^ (1 / 10000 : ℝ)) *
      (N : ℝ) ^ (-(1 / 10000 : ℝ))) atTop (𝓝 0) := by
    simpa using (hlog6.const_mul 64).mul hpow0
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards [eventually_ge_atTop 1] with N _
    unfold errGG
    positivity
  · filter_upwards [eventually_ge_atTop 100, R2_eventually_bounds] with N hN100 ⟨_, hRle, _, _⟩
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hLge2 : (2 : ℝ) ≤ Real.log (N : ℝ) := by
      have : Real.exp 2 ≤ (N : ℝ) := by
        have h1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        have h3 : (100 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN100
        nlinarith [Real.exp_pos 1]
      simpa using Real.log_le_log (Real.exp_pos 2) this
    have hR1le : (R2fn N : ℝ) + 1 ≤ (N : ℝ) := by
      have h1 : (N : ℝ) ^ (4999 / 10000 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
      have h2 : (N : ℝ) ^ (1 / 2 : ℝ) + 1 ≤ (N : ℝ) := by
        have hsq : ((N : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (N : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
        have hge2 : (2 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
          have : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 4 ≤ N)
          nlinarith [Real.rpow_nonneg hNpos.le (1 / 2 : ℝ)]
        nlinarith
      linarith
    have hlogR : Real.log ((R2fn N : ℝ) + 1) + 2 ≤ 2 * Real.log (N : ℝ) := by
      have := Real.log_le_log (by positivity) hR1le
      linarith
    have hWle : (R2fn N : ℝ) * (Real.log ((R2fn N : ℝ) + 1) + 2) ^ 3 ≤
        (N : ℝ) ^ (4999 / 10000 : ℝ) * (2 * Real.log (N : ℝ)) ^ 3 := by
      refine mul_le_mul hRle (pow_le_pow_left₀ (by
        have := Real.log_nonneg (show (1 : ℝ) ≤ (R2fn N : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) (R2fn N)])
        linarith) hlogR 3) (by
        have := Real.log_nonneg (show (1 : ℝ) ≤ (R2fn N : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) (R2fn N)])
        positivity) (by positivity)
    unfold errGG
    have hsq := pow_le_pow_left₀ (by
      have := Real.log_nonneg (show (1 : ℝ) ≤ (R2fn N : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) (R2fn N)])
      positivity) hWle 2
    have hpow_id : ((N : ℝ) ^ (4999 / 10000 : ℝ)) ^ 2 / (N : ℝ) =
        ((N : ℝ) ^ (1 / 10000 : ℝ))⁻¹ * (N : ℝ) ^ (-(1 / 10000 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le, ← Real.rpow_neg hNpos.le,
        ← Real.rpow_add hNpos, ← Real.rpow_sub_one hNpos.ne']
      congr 1; norm_num
    calc
      ((R2fn N : ℝ) * (Real.log ((R2fn N : ℝ) + 1) + 2) ^ 3) ^ 2 / (N : ℝ)
        ≤ ((N : ℝ) ^ (4999 / 10000 : ℝ) * (2 * Real.log (N : ℝ)) ^ 3) ^ 2 / (N : ℝ) :=
          div_le_div_of_nonneg_right hsq hNpos.le
      _ = 64 * (Real.log (N : ℝ)) ^ 6 * (((N : ℝ) ^ (4999 / 10000 : ℝ)) ^ 2 / (N : ℝ)) := by ring
      _ = 64 * ((Real.log (N : ℝ)) ^ 6 / (N : ℝ) ^ (1 / 10000 : ℝ)) * (N : ℝ) ^ (-(1 / 10000 : ℝ)) := by
          rw [hpow_id, div_eq_mul_inv]; ring

private lemma errFG_div_N_tendsto_zero (C : ℝ) (hC : 0 < C) :
    Tendsto (fun N : ℕ => errFG C N / (N : ℝ)) atTop (𝓝 0) := by
  have hlog5 := log_pow_div_rpow_tendsto_zero 5 (1 / 10000 : ℝ) (by norm_num)
  have hgg := errGG_div_N_tendsto_zero
  have hupper : Tendsto (fun N : ℕ =>
      (144 * C + 16) * ((Real.log (N : ℝ)) ^ 5 / (N : ℝ) ^ (1 / 10000 : ℝ)) + 2 * (errGG N / (N : ℝ)))
      atTop (𝓝 0) := by
    simpa using (hlog5.const_mul (144 * C + 16)).add (hgg.const_mul 2)
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards [eventually_ge_atTop 2] with N hN2
    unfold errFG
    have hlog1 : 0 ≤ Real.log ((R2fn N : ℝ) + 1) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (R2fn N)])
    have hlog2 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    positivity
  · filter_upwards [eventually_ge_atTop 100, R2_eventually_bounds] with N hN100 ⟨_, hRle, _, _⟩
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hLge2 : (2 : ℝ) ≤ Real.log (N : ℝ) := by
      have : Real.exp 2 ≤ (N : ℝ) := by
        have h1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        have h3 : (100 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN100
        nlinarith [Real.exp_pos 1]
      simpa using Real.log_le_log (Real.exp_pos 2) this
    have hR1le : (R2fn N : ℝ) + 1 ≤ (N : ℝ) := by
      have h1 : (N : ℝ) ^ (4999 / 10000 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
      have h2 : (N : ℝ) ^ (1 / 2 : ℝ) + 1 ≤ (N : ℝ) := by
        have hsq : ((N : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (N : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
        have hge2 : (2 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
          have : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 4 ≤ N)
          nlinarith [Real.rpow_nonneg hNpos.le (1 / 2 : ℝ)]
        nlinarith
      linarith
    have hlogR : Real.log ((R2fn N : ℝ) + 1) + 2 ≤ 2 * Real.log (N : ℝ) := by
      have := Real.log_le_log (by positivity) hR1le
      linarith
    have hWle : (R2fn N : ℝ) * (Real.log ((R2fn N : ℝ) + 1) + 2) ^ 3 ≤
        (N : ℝ) ^ (4999 / 10000 : ℝ) * (2 * Real.log (N : ℝ)) ^ 3 := by
      refine mul_le_mul hRle (pow_le_pow_left₀ (by
        have := Real.log_nonneg (show (1 : ℝ) ≤ (R2fn N : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) (R2fn N)])
        linarith) hlogR 3) (by
        have := Real.log_nonneg (show (1 : ℝ) ≤ (R2fn N : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) (R2fn N)])
        positivity) (by positivity)
    have h2RN : 2 * (R2fn N : ℝ) * (N : ℝ) ≤ (N : ℝ) ^ (3 : ℕ) := by
      have h1 : (R2fn N : ℝ) ≤ (N : ℝ) := by linarith
      have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
      have hN3 : (N : ℝ) ^ (3 : ℕ) = (N : ℝ) * (N : ℝ) * (N : ℝ) := by ring
      rw [hN3]
      nlinarith [Nat.cast_nonneg (α := ℝ) (R2fn N)]
    have hlog2RN : Real.log (2 * (R2fn N : ℝ) * (N : ℝ)) ≤ 3 * Real.log (N : ℝ) := by
      by_cases hR0 : R2fn N = 0
      · simp only [hR0, Nat.cast_zero, mul_zero, zero_mul, Real.log_zero]
        linarith
      · have hpos : 0 < 2 * (R2fn N : ℝ) * (N : ℝ) := by
          have : (0 : ℝ) < (R2fn N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hR0
          positivity
        have h := Real.log_le_log hpos h2RN
        rw [Real.log_pow] at h
        push_cast at h
        exact h
    have hlog2RN_sq : (Real.log (2 * (R2fn N : ℝ) * (N : ℝ))) ^ 2 ≤ 9 * (Real.log (N : ℝ)) ^ 2 := by
      have hsq_le : |Real.log (2 * (R2fn N : ℝ) * (N : ℝ))| ≤ 3 * Real.log (N : ℝ) := by
        rw [abs_le]
        constructor
        · by_cases hR0 : R2fn N = 0
          · simp only [hR0, Nat.cast_zero, mul_zero, zero_mul, Real.log_zero]; linarith
          · have hge1 : (1 : ℝ) ≤ 2 * (R2fn N : ℝ) * (N : ℝ) := by
              have : (1 : ℝ) ≤ (R2fn N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hR0
              have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
              nlinarith
            have := Real.log_nonneg hge1
            linarith
        · exact hlog2RN
      have h1 : (Real.log (2 * (R2fn N : ℝ) * (N : ℝ))) ^ 2 ≤ (3 * Real.log (N : ℝ)) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg (by linarith : 0 ≤ 3 * Real.log (N : ℝ))]; exact hsq_le)
      linarith [show (3 * Real.log (N : ℝ)) ^ 2 = 9 * (Real.log (N : ℝ)) ^ 2 by ring]
    have hsqrt_le : Real.sqrt (N : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow (N : ℝ)
    have hprod_pow : (N : ℝ) ^ (4999 / 10000 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) / (N : ℝ) =
        ((N : ℝ) ^ (1 / 10000 : ℝ))⁻¹ := by
      rw [← Real.rpow_add hNpos, ← Real.rpow_sub_one hNpos.ne', ← Real.rpow_neg hNpos.le]
      congr 1; norm_num
    have h1_le_sqrt : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
    have h1_le_L : (1 : ℝ) ≤ (Real.log (N : ℝ)) := by linarith
    unfold errFG errGG
    have hsplit :
        ((R2fn N : ℝ) * (Real.log ((R2fn N : ℝ) + 1) + 2) ^ 3) *
          (2 * C * Real.sqrt (N : ℝ) * (Real.log (2 * (R2fn N : ℝ) * (N : ℝ))) ^ 2 +
            2 * Real.log (N : ℝ) + 2 * (R2fn N : ℝ) * (Real.log ((R2fn N : ℝ) + 1) + 2) ^ 3) / (N : ℝ) =
        ((R2fn N : ℝ) * (Real.log ((R2fn N : ℝ) + 1) + 2) ^ 3) *
          (2 * C * Real.sqrt (N : ℝ) * (Real.log (2 * (R2fn N : ℝ) * (N : ℝ))) ^ 2 +
            2 * Real.log (N : ℝ)) / (N : ℝ) +
        2 * (((R2fn N : ℝ) * (Real.log ((R2fn N : ℝ) + 1) + 2) ^ 3) ^ 2 / (N : ℝ)) := by ring
    rw [hsplit]
    refine add_le_add ?_ le_rfl
    have hterm_le :
        2 * C * Real.sqrt (N : ℝ) * (Real.log (2 * (R2fn N : ℝ) * (N : ℝ))) ^ 2 + 2 * Real.log (N : ℝ) ≤
        (18 * C + 2) * (N : ℝ) ^ (1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
      rw [hsqrt_le]
      have hA : 2 * C * (N : ℝ) ^ (1 / 2 : ℝ) * (Real.log (2 * (R2fn N : ℝ) * (N : ℝ))) ^ 2 ≤
          18 * C * (N : ℝ) ^ (1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
        have hnn : 0 ≤ 2 * C * (N : ℝ) ^ (1 / 2 : ℝ) := by positivity
        linarith [mul_le_mul_of_nonneg_left hlog2RN_sq hnn]
      have hB : 2 * Real.log (N : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
        have h1 : Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith
        have h2 : (Real.log (N : ℝ)) ^ 2 ≤ (N : ℝ) ^ (1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ 2 :=
          le_mul_of_one_le_left (sq_nonneg _) h1_le_sqrt
        linarith
      linarith
    have hmul := mul_le_mul hWle hterm_le (by positivity) (by positivity)
    have hdiv := div_le_div_of_nonneg_right hmul hNpos.le
    refine hdiv.trans_eq ?_
    calc
      (N : ℝ) ^ (4999 / 10000 : ℝ) * (2 * Real.log (N : ℝ)) ^ 3 *
          ((18 * C + 2) * (N : ℝ) ^ (1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ 2) / (N : ℝ)
        = (144 * C + 16) * (Real.log (N : ℝ)) ^ 5 *
            ((N : ℝ) ^ (4999 / 10000 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) / (N : ℝ)) := by ring
      _ = (144 * C + 16) * ((Real.log (N : ℝ)) ^ 5 / (N : ℝ) ^ (1 / 10000 : ℝ)) := by
          rw [hprod_pow, div_eq_mul_inv]; ring

private lemma singTrunc_uniform_eventually (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ m : ℕ, 1 ≤ m → m ≤ N → Even m →
      |singTrunc (R2fn N) m - 2 * K3OS.Goldbach.Linnik.C₂ * singFactor m| ≤ δ := by
  obtain ⟨K, hK, htail⟩ := K3OS.Goldbach.Linnik.singular_uniform_bound K3OS.Goldbach.lk_twin_of
  obtain ⟨A, hA, hdiv⟩ := K3OS.Goldbach.card_divisors_pow_le 24
  set B : ℝ := A ^ (1 / 24 : ℝ)
  have hB : 0 < B := Real.rpow_pos_of_pos hA _
  have hpow0 : Tendsto (fun N : ℕ => (2 * K * B) * (N : ℝ) ^ (-(1 / 20 : ℝ))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 20)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [Function.comp_def, mul_zero] using h.const_mul (2 * K * B)
  filter_upwards [eventually_ge_atTop 100, R2_eventually_bounds, hpow0.eventually_le_const hδ]
    with N hN100 ⟨hR1, _, hRge, _⟩ hlim
  intro m hm1 hmN hmEven
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hseries_eq : K3OS.Goldbach.Linnik.series m = 2 * K3OS.Goldbach.Linnik.C₂ * singFactor m := by
    unfold K3OS.Goldbach.Linnik.series
    rw [if_pos ⟨by omega, hmEven⟩, K3OS.Goldbach.Linnik.localMass_eq_shiftFactor (by omega), singFactor_eq_K3OS]
  rw [singTrunc_eq_K3OS, ← hseries_eq]
  have h1 := htail m (R2fn N) (by omega) hmEven (by omega)
  have hdiv_m : (m.divisors.card : ℝ) ≤ B * (N : ℝ) ^ (1 / 24 : ℝ) := by
    have hmle : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmN
    calc
      (m.divisors.card : ℝ) = ((m.divisors.card : ℝ) ^ (24 : ℕ)) ^ (1 / 24 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
      _ ≤ (A * (N : ℝ)) ^ (1 / 24 : ℝ) := by
        refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
        exact (hdiv m (by omega)).trans (mul_le_mul_of_nonneg_left hmle hA.le)
      _ = B * (N : ℝ) ^ (1 / 24 : ℝ) := Real.mul_rpow hA.le hNpos.le
  have hRpow_ge : (1 / 2 : ℝ) * (N : ℝ) ^ (4999 / 40000 : ℝ) ≤ (R2fn N : ℝ) ^ (1 / 4 : ℝ) := by
    have hq : (1 / 2 : ℝ) ≤ (1 / 4 : ℝ) ^ (1 / 4 : ℝ) := by
      have h14 : (1 / 4 : ℝ) ^ (1 / 2 : ℝ) ≤ (1 / 4 : ℝ) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
      have h12 : (1 / 4 : ℝ) ^ (1 / 2 : ℝ) = 1 / 2 := by
        rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        norm_num
      linarith
    calc
      (1 / 2 : ℝ) * (N : ℝ) ^ (4999 / 40000 : ℝ)
        ≤ (1 / 4 : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (4999 / 40000 : ℝ) :=
          mul_le_mul_of_nonneg_right hq (by positivity)
      _ = ((1 / 4 : ℝ) * (N : ℝ) ^ (4999 / 10000 : ℝ)) ^ (1 / 4 : ℝ) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hNpos.le]
          congr 2; norm_num
      _ ≤ (R2fn N : ℝ) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hRge (by norm_num)
  have hRpow_pos : 0 < (R2fn N : ℝ) ^ (1 / 4 : ℝ) :=
    Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < R2fn N)) _
  have hexp_le : (N : ℝ) ^ (1 / 24 : ℝ) / (N : ℝ) ^ (4999 / 40000 : ℝ) ≤ (N : ℝ) ^ (-(1 / 20 : ℝ)) := by
    rw [← Real.rpow_sub hNpos]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
  calc
    |K3OS.Goldbach.singularTrunc (R2fn N) m - K3OS.Goldbach.Linnik.series m|
      ≤ K * (m.divisors.card : ℝ) / (R2fn N : ℝ) ^ (1 / 4 : ℝ) := h1
    _ ≤ K * (B * (N : ℝ) ^ (1 / 24 : ℝ)) / (R2fn N : ℝ) ^ (1 / 4 : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv_m hK) hRpow_pos.le
    _ ≤ K * (B * (N : ℝ) ^ (1 / 24 : ℝ)) / ((1 / 2 : ℝ) * (N : ℝ) ^ (4999 / 40000 : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hRpow_ge
    _ = (2 * K * B) * ((N : ℝ) ^ (1 / 24 : ℝ) / (N : ℝ) ^ (4999 / 40000 : ℝ)) := by ring
    _ ≤ (2 * K * B) * (N : ℝ) ^ (-(1 / 20 : ℝ)) :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ ≤ δ := hlim

set_option maxHeartbeats 4000000 in
private lemma main_assembly
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    (hEH : ∀ θ A : ℝ, 0 < θ → θ < 1 → 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X → ∀ a : ℕ → ℕ,
      (∀ d : ℕ, 1 ≤ d → Nat.Coprime (a d) d) →
      Finset.sum (Finset.Icc 1 ⌊(X : ℝ) ^ θ⌋₊) (fun d =>
        |((((Finset.Icc 1 X).filter (fun p => Nat.Prime p ∧ HMod.hMod p d = HMod.hMod (a d) d)).card : ℝ) -
          (((Finset.Icc 1 X).filter Nat.Prime).card : ℝ) / (Nat.totient d : ℝ))|) ≤
        C * (X : ℝ) / (Real.log (X : ℝ)) ^ A)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, 64 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
      let e : ℝ → ℂ := fun t => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I);
      let R₂ : ℕ := R2fn N;
      let g₂ : ℕ → ℝ := g2 R₂;
      let f₂ : ℕ → ℝ := f2 R₂;
      let F₂ : ℝ → ℂ := fun α => Finset.sum (Finset.Icc 1 N) (fun n => (f₂ n : ℂ) * e ((n : ℝ) * α));
      let ℓ : ℕ := ellfn N;
      let z : ℝ → ℂ := fun α => ((ℓ : ℝ) : ℂ)⁻¹ * Finset.sum (Finset.Icc 1 ℓ) (fun ν => e (((2 ^ ν : ℕ) : ℝ) * α));
      let S_gg : ℝ := Finset.sum (Finset.Icc 1 ℓ) (fun ν₁ => Finset.sum (Finset.Icc 1 ℓ) (fun ν₂ =>
        Finset.sum (Finset.Icc 1 ℓ) (fun ν₃ =>
          let M := N - 2 ^ ν₁ - 2 ^ ν₂ - 2 ^ ν₃;
          Finset.sum (Finset.Icc 1 (M - 1)) (fun k => g₂ k * g₂ (M - k)))));
      let S_fg : ℝ := Finset.sum (Finset.Icc 1 ℓ) (fun ν₁ => Finset.sum (Finset.Icc 1 ℓ) (fun ν₂ =>
        Finset.sum (Finset.Icc 1 ℓ) (fun ν₃ =>
          let M := N - 2 ^ ν₁ - 2 ^ ν₂ - 2 ^ ν₃;
          Finset.sum (Finset.Icc 1 (M - 1)) (fun k => f₂ k * g₂ (M - k)))));
      ((881 / 1000 - ε) * (2 * (N : ℝ) * (ℓ : ℝ) ^ 3) ≤ S_gg) ∧
      (|S_fg| ≤ ε * (2 * (N : ℝ) * (ℓ : ℝ) ^ 3)) ∧
      (intervalIntegral (fun α : ℝ => ‖F₂ α‖ ^ 2 * ‖z α‖ ^ 2) (0 : ℝ) 1 MeasureTheory.volume ≤
        (1463 / 1000 + ε) * (2 * (N : ℝ))) := by
  obtain ⟨C_grh, hC_grh, hProg⟩ := Conjectures.Goldbach.GrhProgressionError hGRH
  obtain ⟨N_eh, _, hPairSieve⟩ := Conjectures.Goldbach.LinnikK3EhPairSieve hEH (1 / 10000 : ℝ) (by norm_num)
  have hC2_lo : (6601 / 10000 : ℝ) < K3OS.Goldbach.Linnik.C₂ := K3OS.Goldbach.lk_twin_of.2.1
  have hlog2_hi : Real.log 2 < 694 / 1000 := K3OS.Goldbach.lk_twin_of.2.2.2
  have hsig_hi : K3OS.Goldbach.Linnik.sigma < 1952 / 1000 := K3OS.Goldbach.lk_order_sum_of.2
  set η : ℝ := min (ε / 10) (1 / 100000)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη_eps : η ≤ ε / 10 := min_le_left _ _
  have hη_small : η ≤ 1 / 100000 := min_le_right _ _
  have hlog_top : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpsi_err : Tendsto (fun N : ℕ => C_grh * Real.sqrt (N : ℝ) * (Real.log (2 * (N : ℝ))) ^ 2 / (N : ℝ)) atTop (𝓝 0) := by
    have h1 := log_pow_div_rpow_tendsto_zero 2 (1 / 2 : ℝ) (by norm_num)
    have hupper : Tendsto (fun N : ℕ => (4 * C_grh) * ((Real.log (N : ℝ)) ^ 2 / (N : ℝ) ^ (1 / 2 : ℝ))) atTop (𝓝 0) := by
      simpa using h1.const_mul (4 * C_grh)
    refine squeeze_zero' ?_ ?_ hupper
    · filter_upwards [eventually_ge_atTop 1] with N _; positivity
    · filter_upwards [eventually_ge_atTop 10] with N hN10
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have h2Nle : 2 * (N : ℝ) ≤ (N : ℝ) ^ (2 : ℕ) := by
        have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
        nlinarith
      have hlog2N : Real.log (2 * (N : ℝ)) ≤ 2 * Real.log (N : ℝ) := by
        have h := Real.log_le_log (by positivity) h2Nle
        rw [Real.log_pow] at h; push_cast at h; exact h
      have hlog2N_nn : 0 ≤ Real.log (2 * (N : ℝ)) := by
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
        exact Real.log_nonneg (by linarith)
      have hsq := pow_le_pow_left₀ hlog2N_nn hlog2N 2
      have hdiv_sqrt : Real.sqrt (N : ℝ) / (N : ℝ) = ((N : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_sub_one hNpos.ne', ← Real.rpow_neg hNpos.le]
        congr 1; norm_num
      calc
        C_grh * Real.sqrt (N : ℝ) * (Real.log (2 * (N : ℝ))) ^ 2 / (N : ℝ)
          = C_grh * (Real.log (2 * (N : ℝ))) ^ 2 * (Real.sqrt (N : ℝ) / (N : ℝ)) := by ring
        _ ≤ C_grh * (2 * Real.log (N : ℝ)) ^ 2 * (Real.sqrt (N : ℝ) / (N : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hC_grh.le) (by positivity)
        _ = (4 * C_grh) * ((Real.log (N : ℝ)) ^ 2 / (N : ℝ) ^ (1 / 2 : ℝ)) := by
            rw [hdiv_sqrt, div_eq_mul_inv]; ring
  have hev : ∀ᶠ N : ℕ in atTop,
      64 ≤ N ∧ N_eh ≤ N ∧
      (1 ≤ R2fn N ∧ (R2fn N : ℝ) ≤ (N : ℝ) ^ (4999 / 10000 : ℝ) ∧
        (1 / 4 : ℝ) * (N : ℝ) ^ (4999 / 10000 : ℝ) ≤ (R2fn N : ℝ) ∧
        (4999 / 10000 : ℝ) * Real.log (N : ℝ) - 2 ≤ Real.log (R2fn N : ℝ)) ∧
      (4 ≤ ellfn N ∧ ((2 ^ (ellfn N) : ℕ) : ℝ) ≤ (N : ℝ) / (16 * (Real.log (N : ℝ)) ^ 2) ∧
        3 * 2 ^ (ellfn N) < N ∧ 2 * 2 ^ (ellfn N) ≤ N) ∧
      (1200000 : ℝ) ≤ (ellfn N : ℝ) ∧
      (200 : ℝ) ≤ Real.log (N : ℝ) ∧
      (Real.log (N : ℝ) / (ellfn N : ℝ) ≤ 694 / 1000) ∧
      (errGG N / (N : ℝ) ≤ η) ∧
      (errFG C_grh N / (N : ℝ) ≤ η) ∧
      (C_grh * Real.sqrt (N : ℝ) * (Real.log (2 * (N : ℝ))) ^ 2 / (N : ℝ) ≤ η) ∧
      (∀ m : ℕ, 1 ≤ m → m ≤ N → Even m →
        |singTrunc (R2fn N) m - 2 * K3OS.Goldbach.Linnik.C₂ * singFactor m| ≤ η) ∧
      (2 / (ellfn N : ℝ) ≤ η) := by
    have h2div : Tendsto (fun N : ℕ => (2 : ℝ) / (ellfn N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ell_tendsto_atTop
    have hlog_div_ev : ∀ᶠ N : ℕ in atTop, Real.log (N : ℝ) / (ellfn N : ℝ) ≤ 694 / 1000 :=
      (log_div_ell_tendsto_log2.eventually (gt_mem_nhds hlog2_hi)).mono fun _ h => h.le
    filter_upwards
      [eventually_ge_atTop (max 64 (max N_eh 100000)),
       R2_eventually_bounds,
       ell_eventually_bounds,
       ell_tendsto_atTop.eventually_ge_atTop 1200000,
       hlog_top.eventually_ge_atTop 200,
       hlog_div_ev,
       errGG_div_N_tendsto_zero.eventually_le_const hη,
       (errFG_div_N_tendsto_zero C_grh hC_grh).eventually_le_const hη,
       hpsi_err.eventually_le_const hη,
       singTrunc_uniform_eventually η hη,
       h2div.eventually_le_const hη]
      with N hNbig hR hL hLbig hLogbig hLdiv hEGG hEFG hPsi hSing h2ell
    exact ⟨(le_max_left _ _).trans hNbig,
      ((le_max_left _ _).trans (le_max_right _ _)).trans hNbig,
      hR, hL, hLbig, hLogbig, hLdiv, hEGG, hEFG, hPsi, hSing, h2ell⟩
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  refine ⟨max N₀ 64, le_max_right _ _, fun N hN hEven => ?_⟩
  obtain ⟨hN64, hNeh, ⟨hR1, hRle, hRge, hlogR⟩, ⟨hL4, h2L_le, h3L_lt, h2L_leN⟩,
    hLbig, hLogbig, hLdiv, hEGG_div, hEFG_div, hPsi_div, hSing, h2ell⟩ :=
    hN₀ N ((le_max_left _ _).trans hN)
  set R₂ := R2fn N
  set ℓ := ellfn N
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  have hEGG : errGG N ≤ η * (N : ℝ) := (div_le_iff₀ hNpos).mp hEGG_div
  have hEFG : errFG C_grh N ≤ η * (N : ℝ) := (div_le_iff₀ hNpos).mp hEFG_div
  have hPsi : C_grh * Real.sqrt (N : ℝ) * (Real.log (2 * (N : ℝ))) ^ 2 ≤ η * (N : ℝ) :=
    (div_le_iff₀ hNpos).mp hPsi_div
  have h2L_tiny : ((2 ^ ℓ : ℕ) : ℝ) ≤ (1 / 640000 : ℝ) * (N : ℝ) := by
    have h16L : (640000 : ℝ) ≤ 16 * (Real.log (N : ℝ)) ^ 2 := by nlinarith
    have h1 : (N : ℝ) / (16 * (Real.log (N : ℝ)) ^ 2) ≤ (N : ℝ) / 640000 :=
      div_le_div_of_nonneg_left hNpos.le (by norm_num) h16L
    linarith
  have hProg_mod : ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |Finset.sum ((Finset.range (X + 1)).filter (fun k => HMod.hMod k q = HMod.hMod a q))
        ArithmeticFunction.vonMangoldt - (X : ℝ) / (Nat.totient q : ℝ)| ≤
        C_grh * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2 := hProg
  -- Helper: monotone bound for fg/gf error when X ≤ N
  have hfg_sub_le : ∀ M : ℕ, 3 ≤ M → M ≤ N →
      |Finset.sum (Finset.Icc 1 (M - 1)) (fun k => f2 R₂ k * g2 R₂ (M - k))| ≤ errFG C_grh N := by
    intro M hM3 hMN
    have h1 := fg_conv_sub_bound hC_grh hProg_mod R₂ M hR1 hM3
    refine h1.trans ?_
    unfold errFG
    have hWnn : 0 ≤ (R₂ : ℝ) * (Real.log ((R₂ : ℝ) + 1) + 2) ^ 3 := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ (R₂ : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) R₂])
      positivity
    refine mul_le_mul_of_nonneg_left ?_ hWnn
    have hM1le : ((M - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show M - 1 ≤ N by omega)
    have hM1pos : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M - 1)
    have hsq : Real.sqrt ((M - 1 : ℕ) : ℝ) ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt hM1le
    have hlog1 : Real.log ((M - 1 : ℕ) : ℝ) ≤ Real.log (N : ℝ) := Real.log_le_log hM1pos hM1le
    have hlog1_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    have h2RM_pos : (0 : ℝ) < 2 * (R₂ : ℝ) * ((M - 1 : ℕ) : ℝ) := by
      have : (0 : ℝ) < (R₂ : ℝ) := by exact_mod_cast (by omega : 0 < R₂)
      positivity
    have h2RM_ge1 : (1 : ℝ) ≤ 2 * (R₂ : ℝ) * ((M - 1 : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ (R₂ : ℝ) := by exact_mod_cast hR1
      have : (1 : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ M - 1 by omega)
      nlinarith
    have hlog2 : Real.log (2 * (R₂ : ℝ) * ((M - 1 : ℕ) : ℝ)) ≤ Real.log (2 * (R₂ : ℝ) * (N : ℝ)) :=
      Real.log_le_log h2RM_pos (by nlinarith [show (0 : ℝ) ≤ (R₂ : ℝ) by positivity])
    have hlog2_sq := pow_le_pow_left₀ (Real.log_nonneg h2RM_ge1) hlog2 2
    have hterm1 : C_grh * Real.sqrt ((M - 1 : ℕ) : ℝ) * (Real.log (2 * (R₂ : ℝ) * ((M - 1 : ℕ) : ℝ))) ^ 2 ≤
        2 * C_grh * Real.sqrt (N : ℝ) * (Real.log (2 * (R₂ : ℝ) * (N : ℝ))) ^ 2 := by
      have hA : C_grh * Real.sqrt ((M - 1 : ℕ) : ℝ) * (Real.log (2 * (R₂ : ℝ) * ((M - 1 : ℕ) : ℝ))) ^ 2 ≤
          C_grh * Real.sqrt (N : ℝ) * (Real.log (2 * (R₂ : ℝ) * (N : ℝ))) ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsq hC_grh.le) hlog2_sq (sq_nonneg _) (by positivity)
      have hB : 0 ≤ C_grh * Real.sqrt (N : ℝ) * (Real.log (2 * (R₂ : ℝ) * (N : ℝ))) ^ 2 := by positivity
      linarith
    linarith
  have hfg_add_le : ∀ X h : ℕ, 2 ≤ X → X ≤ N →
      |Finset.sum (Finset.Icc 1 X) (fun k => f2 R₂ k * g2 R₂ (k + h))| ≤ errFG C_grh N := by
    intro X h hX2 hXN
    have h1 := fg_conv_add_bound hC_grh hProg_mod R₂ X h hR1 hX2
    refine h1.trans ?_
    unfold errFG
    have hWnn : 0 ≤ (R₂ : ℝ) * (Real.log ((R₂ : ℝ) + 1) + 2) ^ 3 := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ (R₂ : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) R₂])
      positivity
    refine mul_le_mul_of_nonneg_left ?_ hWnn
    have hXle : (X : ℝ) ≤ (N : ℝ) := by exact_mod_cast hXN
    have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hsq : Real.sqrt (X : ℝ) ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt hXle
    have hlog1 : Real.log (X : ℝ) ≤ Real.log (N : ℝ) := Real.log_le_log hXpos hXle
    have hlog1_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    have h2RX_pos : (0 : ℝ) < 2 * (R₂ : ℝ) * (X : ℝ) := by
      have : (0 : ℝ) < (R₂ : ℝ) := by exact_mod_cast (by omega : 0 < R₂)
      positivity
    have h2RX_ge1 : (1 : ℝ) ≤ 2 * (R₂ : ℝ) * (X : ℝ) := by
      have hR1' : (1 : ℝ) ≤ (R₂ : ℝ) := by exact_mod_cast hR1
      have hX1' : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
      nlinarith only [hR1', hX1']
    have hlog2 : Real.log (2 * (R₂ : ℝ) * (X : ℝ)) ≤ Real.log (2 * (R₂ : ℝ) * (N : ℝ)) := by
      have hRnn : (0 : ℝ) ≤ (R₂ : ℝ) := Nat.cast_nonneg R₂
      exact Real.log_le_log h2RX_pos (by nlinarith only [hXle, hRnn])
    have hlog2_sq := pow_le_pow_left₀ (Real.log_nonneg h2RX_ge1) hlog2 2
    have hterm1 : C_grh * Real.sqrt (X : ℝ) * (Real.log (2 * (R₂ : ℝ) * (X : ℝ))) ^ 2 ≤
        2 * C_grh * Real.sqrt (N : ℝ) * (Real.log (2 * (R₂ : ℝ) * (N : ℝ))) ^ 2 := by
      have hA : C_grh * Real.sqrt (X : ℝ) * (Real.log (2 * (R₂ : ℝ) * (X : ℝ))) ^ 2 ≤
          C_grh * Real.sqrt (N : ℝ) * (Real.log (2 * (R₂ : ℝ) * (N : ℝ))) ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsq hC_grh.le) hlog2_sq (sq_nonneg _) (by positivity)
      have hB : 0 ≤ C_grh * Real.sqrt (N : ℝ) * (Real.log (2 * (R₂ : ℝ) * (N : ℝ))) ^ 2 := by positivity
      linarith
    linarith
  have hgf_add_le : ∀ X h : ℕ, 2 ≤ X → 2 ≤ h → X + h = N →
      |Finset.sum (Finset.Icc 1 X) (fun k => g2 R₂ k * f2 R₂ (k + h))| ≤ errFG C_grh N := by
    intro X h hX2 hh2 hsum
    have h1 := gf_conv_add_bound hC_grh hProg_mod R₂ X h hR1 hX2 hh2
    rwa [hsum] at h1
  -- =========================================================================
  -- CONJUNCT 1: (881 / 1000 - ε) * (2 * N * ℓ^3) ≤ S_gg
  -- =========================================================================
  have hConj1 :
      (881 / 1000 - ε) * (2 * (N : ℝ) * (ℓ : ℝ) ^ 3) ≤
      Finset.sum (Finset.Icc 1 ℓ) (fun ν₁ => Finset.sum (Finset.Icc 1 ℓ) (fun ν₂ =>
        Finset.sum (Finset.Icc 1 ℓ) (fun ν₃ =>
          let M := N - 2 ^ ν₁ - 2 ^ ν₂ - 2 ^ ν₃;
          Finset.sum (Finset.Icc 1 (M - 1)) (fun k => g2 R₂ k * g2 R₂ (M - k))))) := by
    have hpt : ∀ ν₁ ∈ Finset.Icc 1 ℓ, ∀ ν₂ ∈ Finset.Icc 1 ℓ, ∀ ν₃ ∈ Finset.Icc 1 ℓ,
        (1 - 1 / 100000 : ℝ) * (N : ℝ) * (2 * (6601 / 10000 : ℝ) * singFactor (N - 2 ^ ν₁ - 2 ^ ν₂ - 2 ^ ν₃)) -
          2 * η * (N : ℝ) ≤
        Finset.sum (Finset.Icc 1 ((N - 2 ^ ν₁ - 2 ^ ν₂ - 2 ^ ν₃) - 1))
          (fun k => g2 R₂ k * g2 R₂ ((N - 2 ^ ν₁ - 2 ^ ν₂ - 2 ^ ν₃) - k)) := by
      intro ν₁ h1 ν₂ h2 ν₃ h3
      set M := N - 2 ^ ν₁ - 2 ^ ν₂ - 2 ^ ν₃
      have hν1_lo : 1 ≤ ν₁ := (Finset.mem_Icc.mp h1).1
      have hν2_lo : 1 ≤ ν₂ := (Finset.mem_Icc.mp h2).1
      have hν3_lo : 1 ≤ ν₃ := (Finset.mem_Icc.mp h3).1
      have hp1 : 2 ^ ν₁ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by decide) (Finset.mem_Icc.mp h1).2
      have hp2 : 2 ^ ν₂ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by decide) (Finset.mem_Icc.mp h2).2
      have hp3 : 2 ^ ν₃ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by decide) (Finset.mem_Icc.mp h3).2
      have hM1 : 1 ≤ M := by omega
      have hMN : M ≤ N := by
        dsimp only [M]
        exact (Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans (Nat.sub_le _ _))
      have hMeven : Even M := by
        obtain ⟨kN, hkN⟩ := even_iff_two_dvd.mp hEven
        have hd1 : 2 ∣ 2 ^ ν₁ := dvd_pow_self 2 (by omega)
        have hd2 : 2 ∣ 2 ^ ν₂ := dvd_pow_self 2 (by omega)
        have hd3 : 2 ∣ 2 ^ ν₃ := dvd_pow_self 2 (by omega)
        obtain ⟨a1, ha1⟩ := hd1; obtain ⟨a2, ha2⟩ := hd2; obtain ⟨a3, ha3⟩ := hd3
        rw [even_iff_two_dvd]
        refine ⟨kN - a1 - a2 - a3, ?_⟩
        omega
      have hM1_ge : (1 - 1 / 100000 : ℝ) * (N : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := by
        have hsum_le : 2 ^ ν₁ + 2 ^ ν₂ + 2 ^ ν₃ + 1 ≤ 3 * 2 ^ ℓ + 1 := by omega
        have hMeq : (M - 1 : ℕ) + (2 ^ ν₁ + 2 ^ ν₂ + 2 ^ ν₃ + 1) = N := by omega
        have hcast : ((M - 1 : ℕ) : ℝ) + (((2 ^ ν₁ : ℕ) : ℝ) + ((2 ^ ν₂ : ℕ) : ℝ) + ((2 ^ ν₃ : ℕ) : ℝ) + 1) = (N : ℝ) := by
          exact_mod_cast hMeq
        have hle3 : ((2 ^ ν₁ : ℕ) : ℝ) + ((2 ^ ν₂ : ℕ) : ℝ) + ((2 ^ ν₃ : ℕ) : ℝ) ≤ 3 * ((2 ^ ℓ : ℕ) : ℝ) := by
          exact_mod_cast (show 2 ^ ν₁ + 2 ^ ν₂ + 2 ^ ν₃ ≤ 3 * 2 ^ ℓ by omega)
        have hN640r : (640000 : ℝ) ≤ (N : ℝ) := by
          have h2pos : (1 : ℝ) ≤ ((2 ^ ℓ : ℕ) : ℝ) := by exact_mod_cast (Nat.one_le_pow ℓ 2 (by decide))
          linarith only [h2pos, h2L_tiny]
        linarith only [hcast, hle3, h2L_tiny, hN640r]
      have hM1_le : ((M - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show M - 1 ≤ N by omega)
      have hgg := g2_conv_sub_bound R₂ M hM1
      have hgg_lo : ((M - 1 : ℕ) : ℝ) * singTrunc R₂ M - errGG N ≤
          ∑ k ∈ Finset.Icc 1 (M - 1), g2 R₂ k * g2 R₂ (M - k) := by
        unfold errGG; linarith [(abs_le.mp hgg).1]
      have hsing_lo : 2 * (6601 / 10000 : ℝ) * singFactor M - η ≤ singTrunc R₂ M := by
        have hs := (abs_le.mp (hSing M hM1 hMN hMeven)).1
        have hsf := singFactor_nonneg M
        nlinarith [hC2_lo]
      have hmul_lo :
          ((M - 1 : ℕ) : ℝ) * (2 * (6601 / 10000 : ℝ) * singFactor M - η) ≤
          ((M - 1 : ℕ) : ℝ) * singTrunc R₂ M :=
        mul_le_mul_of_nonneg_left hsing_lo (Nat.cast_nonneg _)
      have hmain_lo :
          (1 - 1 / 100000 : ℝ) * (N : ℝ) * (2 * (6601 / 10000 : ℝ) * singFactor M) ≤
          ((M - 1 : ℕ) : ℝ) * (2 * (6601 / 10000 : ℝ) * singFactor M) :=
        mul_le_mul_of_nonneg_right hM1_ge (mul_nonneg (by norm_num) (singFactor_nonneg M))
      have hη_lo : ((M - 1 : ℕ) : ℝ) * η ≤ η * (N : ℝ) := by nlinarith
      linarith
    have hsum_lo := Finset.sum_le_sum fun ν₁ h1 => Finset.sum_le_sum fun ν₂ h2 =>
      Finset.sum_le_sum fun ν₃ h3 => hpt ν₁ h1 ν₂ h2 ν₃ h3
    have havg := avg_singFactor_three_powers_ge N ℓ hL4 h3L_lt
    have hsum_sf :
        ((961 / 720 : ℝ) - 12 / (ℓ : ℝ)) * (ℓ : ℝ) ^ 3 ≤
        ∑ ν₁ ∈ Finset.Icc 1 ℓ, ∑ ν₂ ∈ Finset.Icc 1 ℓ, ∑ ν₃ ∈ Finset.Icc 1 ℓ,
          singFactor (N - 2 ^ ν₁ - 2 ^ ν₂ - 2 ^ ν₃) := by
      have hmul := mul_le_mul_of_nonneg_left havg (by positivity : (0 : ℝ) ≤ (ℓ : ℝ) ^ 3)
      have hlhs : (ℓ : ℝ) ^ 3 * (1 / (ℓ : ℝ) ^ 3 *
          ∑ ν₁ ∈ Finset.Icc 1 ℓ, ∑ ν₂ ∈ Finset.Icc 1 ℓ, ∑ ν₃ ∈ Finset.Icc 1 ℓ,
            singFactor (N - 2 ^ ν₁ - 2 ^ ν₂ - 2 ^ ν₃)) =
          ∑ ν₁ ∈ Finset.Icc 1 ℓ, ∑ ν₂ ∈ Finset.Icc 1 ℓ, ∑ ν₃ ∈ Finset.Icc 1 ℓ,
            singFactor (N - 2 ^ ν₁ - 2 ^ ν₂ - 2 ^ ν₃) := by
        field_simp [hLpos.ne']
      linarith
    have h12ell : 12 / (ℓ : ℝ) ≤ 1 / 100000 := by
      rw [div_le_iff₀ hLpos]; linarith
    have hsum_expand :
        ∑ ν₁ ∈ Finset.Icc 1 ℓ, ∑ ν₂ ∈ Finset.Icc 1 ℓ, ∑ ν₃ ∈ Finset.Icc 1 ℓ,
          ((1 - 1 / 100000 : ℝ) * (N : ℝ) * (2 * (6601 / 10000 : ℝ) * singFactor (N - 2 ^ ν₁ - 2 ^ ν₂ - 2 ^ ν₃)) -
            2 * η * (N : ℝ)) =
        (1 - 1 / 100000 : ℝ) * (N : ℝ) * (2 * (6601 / 10000 : ℝ)) *
          (∑ ν₁ ∈ Finset.Icc 1 ℓ, ∑ ν₂ ∈ Finset.Icc 1 ℓ, ∑ ν₃ ∈ Finset.Icc 1 ℓ,
            singFactor (N - 2 ^ ν₁ - 2 ^ ν₂ - 2 ^ ν₃)) -
        2 * η * (N : ℝ) * (ℓ : ℝ) ^ 3 := by
      simp only [Finset.sum_sub_distrib, ← mul_assoc, ← Finset.mul_sum, Finset.sum_const,
        Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      ring
    rw [hsum_expand] at hsum_lo
    have hcoeff : (881 / 1000 - ε) * (2 * (N : ℝ) * (ℓ : ℝ) ^ 3) ≤
        (1 - 1 / 100000 : ℝ) * (N : ℝ) * (2 * (6601 / 10000 : ℝ)) *
          (((961 / 720 : ℝ) - 1 / 100000) * (ℓ : ℝ) ^ 3) -
        2 * η * (N : ℝ) * (ℓ : ℝ) ^ 3 := by
      have hNℓ : 0 ≤ (N : ℝ) * (ℓ : ℝ) ^ 3 := by positivity
      have hnum : (881 / 1000 - ε) * 2 ≤
          (1 - 1 / 100000 : ℝ) * (2 * (6601 / 10000 : ℝ)) * ((961 / 720 : ℝ) - 1 / 100000) - 2 * η := by
        linarith
      nlinarith
    have hsf_ge : ((961 / 720 : ℝ) - 1 / 100000) * (ℓ : ℝ) ^ 3 ≤
        ∑ ν₁ ∈ Finset.Icc 1 ℓ, ∑ ν₂ ∈ Finset.Icc 1 ℓ, ∑ ν₃ ∈ Finset.Icc 1 ℓ,
          singFactor (N - 2 ^ ν₁ - 2 ^ ν₂ - 2 ^ ν₃) := by
      nlinarith [pow_nonneg hLpos.le 3]
    have hstep := mul_le_mul_of_nonneg_left hsf_ge
      (by positivity : (0 : ℝ) ≤ (1 - 1 / 100000 : ℝ) * (N : ℝ) * (2 * (6601 / 10000 : ℝ)))
    linarith
  -- =========================================================================
  -- CONJUNCT 2: |S_fg| ≤ ε * (2 * N * ℓ^3)
  -- =========================================================================
  have hConj2 :
      |Finset.sum (Finset.Icc 1 ℓ) (fun ν₁ => Finset.sum (Finset.Icc 1 ℓ) (fun ν₂ =>
        Finset.sum (Finset.Icc 1 ℓ) (fun ν₃ =>
          let M := N - 2 ^ ν₁ - 2 ^ ν₂ - 2 ^ ν₃;
          Finset.sum (Finset.Icc 1 (M - 1)) (fun k => f2 R₂ k * g2 R₂ (M - k)))))| ≤
      ε * (2 * (N : ℝ) * (ℓ : ℝ) ^ 3) := by
    have htri :
        |Finset.sum (Finset.Icc 1 ℓ) (fun ν₁ => Finset.sum (Finset.Icc 1 ℓ) (fun ν₂ =>
          Finset.sum (Finset.Icc 1 ℓ) (fun ν₃ =>
            Finset.sum (Finset.Icc 1 ((N - 2 ^ ν₁ - 2 ^ ν₂ - 2 ^ ν₃) - 1))
              (fun k => f2 R₂ k * g2 R₂ ((N - 2 ^ ν₁ - 2 ^ ν₂ - 2 ^ ν₃) - k)))))| ≤
        ∑ ν₁ ∈ Finset.Icc 1 ℓ, ∑ ν₂ ∈ Finset.Icc 1 ℓ, ∑ ν₃ ∈ Finset.Icc 1 ℓ, errFG C_grh N := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ν₁ h1 => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ν₂ h2 => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ν₃ h3 => ?_)
      have hp1 : 2 ^ ν₁ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by decide) (Finset.mem_Icc.mp h1).2
      have hp2 : 2 ^ ν₂ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by decide) (Finset.mem_Icc.mp h2).2
      have hp3 : 2 ^ ν₃ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by decide) (Finset.mem_Icc.mp h3).2
      have hM3 : 3 ≤ N - 2 ^ ν₁ - 2 ^ ν₂ - 2 ^ ν₃ := by
        have h2pos : (1 : ℝ) ≤ ((2 ^ ℓ : ℕ) : ℝ) := by exact_mod_cast (Nat.one_le_pow ℓ 2 (by decide))
        have hN640 : 640000 ≤ N := by exact_mod_cast (show (640000 : ℝ) ≤ (N : ℝ) by linarith)
        have h3le : 3 * 2 ^ ℓ ≤ N / 100 := by
          have : (3 : ℝ) * ((2 ^ ℓ : ℕ) : ℝ) ≤ (3 / 640000 : ℝ) * (N : ℝ) := by linarith
          have h1 : 300 * (3 * 2 ^ ℓ) ≤ N := by
            have : (300 : ℝ) * (3 * ((2 ^ ℓ : ℕ) : ℝ)) ≤ (N : ℝ) := by linarith
            exact_mod_cast this
          omega
        omega
      exact hfg_sub_le (N - 2 ^ ν₁ - 2 ^ ν₂ - 2 ^ ν₃) hM3
        ((Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans (Nat.sub_le _ _)))
    have hconst : ∑ _ν₁ ∈ Finset.Icc 1 ℓ, ∑ _ν₂ ∈ Finset.Icc 1 ℓ, ∑ _ν₃ ∈ Finset.Icc 1 ℓ, errFG C_grh N =
        (ℓ : ℝ) ^ 3 * errFG C_grh N := by
      simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
    rw [hconst] at htri
    have h1 : (ℓ : ℝ) ^ 3 * errFG C_grh N ≤ (ℓ : ℝ) ^ 3 * (η * (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hEFG (by positivity)
    have hNℓ : 0 ≤ (N : ℝ) * (ℓ : ℝ) ^ 3 := by positivity
    nlinarith
  -- =========================================================================
  -- CONJUNCT 3: ∫_0^1 ‖F₂ α‖² ‖z α‖² dα ≤ (1463 / 1000 + ε) * (2 * N)
  -- =========================================================================
  have hConj3 :
      intervalIntegral (fun α : ℝ =>
        ‖Finset.sum (Finset.Icc 1 N) (fun n => (f2 R₂ n : ℂ) *
          Complex.exp (((2 * Real.pi * ((n : ℝ) * α) : ℝ) : ℂ) * Complex.I))‖ ^ 2 *
        ‖((ℓ : ℝ) : ℂ)⁻¹ * Finset.sum (Finset.Icc 1 ℓ) (fun ν =>
          Complex.exp (((2 * Real.pi * (((2 ^ ν : ℕ) : ℝ) * α) : ℝ) : ℂ) * Complex.I))‖ ^ 2)
        (0 : ℝ) 1 MeasureTheory.volume ≤
      (1463 / 1000 + ε) * (2 * (N : ℝ)) := by
    rw [parseval_pair_energy N ℓ (by omega) (f2 R₂)]
    -- Split double sum over ν₁, ν₂ into diagonal (ν₁ = ν₂) + off-diagonal (ν₂ ∈ erase ν₁)
    have hsplit_diag :
        (1 / ((ℓ : ℝ) ^ 2)) *
          Finset.sum (Finset.Icc 1 ℓ) (fun ν₁ => Finset.sum (Finset.Icc 1 ℓ) (fun ν₂ =>
            if ν₁ = ν₂ then Finset.sum (Finset.Icc 1 N) (fun k => (f2 R₂ k) ^ 2)
            else Finset.sum (Finset.Icc 1 (N - Nat.dist (2 ^ ν₁) (2 ^ ν₂)))
              (fun k => f2 R₂ k * f2 R₂ (k + Nat.dist (2 ^ ν₁) (2 ^ ν₂))))) =
        (1 / (ℓ : ℝ)) * Finset.sum (Finset.Icc 1 N) (fun k => (f2 R₂ k) ^ 2) +
        (1 / ((ℓ : ℝ) ^ 2)) *
          Finset.sum (Finset.Icc 1 ℓ) (fun ν₁ => Finset.sum ((Finset.Icc 1 ℓ).erase ν₁) (fun ν₂ =>
            Finset.sum (Finset.Icc 1 (N - Nat.dist (2 ^ ν₁) (2 ^ ν₂)))
              (fun k => f2 R₂ k * f2 R₂ (k + Nat.dist (2 ^ ν₁) (2 ^ ν₂))))) := by
      have hinner : ∀ ν₁ ∈ Finset.Icc 1 ℓ,
          Finset.sum (Finset.Icc 1 ℓ) (fun ν₂ =>
            if ν₁ = ν₂ then Finset.sum (Finset.Icc 1 N) (fun k => (f2 R₂ k) ^ 2)
            else Finset.sum (Finset.Icc 1 (N - Nat.dist (2 ^ ν₁) (2 ^ ν₂)))
              (fun k => f2 R₂ k * f2 R₂ (k + Nat.dist (2 ^ ν₁) (2 ^ ν₂)))) =
          Finset.sum (Finset.Icc 1 N) (fun k => (f2 R₂ k) ^ 2) +
          Finset.sum ((Finset.Icc 1 ℓ).erase ν₁) (fun ν₂ =>
            Finset.sum (Finset.Icc 1 (N - Nat.dist (2 ^ ν₁) (2 ^ ν₂)))
              (fun k => f2 R₂ k * f2 R₂ (k + Nat.dist (2 ^ ν₁) (2 ^ ν₂)))) := by
        intro ν₁ hν₁
        rw [← Finset.add_sum_erase _ _ hν₁, if_pos rfl]
        congr 1
        refine Finset.sum_congr rfl fun ν₂ hν₂ => ?_
        have hne : ν₁ ≠ ν₂ := (Finset.mem_erase.mp hν₂).1.symm
        rw [if_neg hne]
      rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, mul_add]
      congr 1
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      field_simp [hLpos.ne']
    rw [hsplit_diag]
    -- Part 3A: Diagonal bound
    have hDiag :
        (1 / (ℓ : ℝ)) * Finset.sum (Finset.Icc 1 N) (fun k => (f2 R₂ k) ^ 2) ≤
        ((5001 / 20000 : ℝ) * (694 / 1000) + 3 * η) * (2 * (N : ℝ)) := by
      have hid : Finset.sum (Finset.Icc 1 N) (fun k => (f2 R₂ k) ^ 2) =
          Finset.sum (Finset.Icc 1 N) (fun k => (ArithmeticFunction.vonMangoldt k) ^ 2) -
          Finset.sum (Finset.Icc 1 N) (fun k => (g2 R₂ k) ^ 2) -
          2 * Finset.sum (Finset.Icc 1 N) (fun k => f2 R₂ k * g2 R₂ k) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        unfold f2; ring
      rw [hid]
      -- ψ(N) bound from GrhProgressionError at q = 1, a = 0
      have hpsi_le : Finset.sum (Finset.Icc 1 N) ArithmeticFunction.vonMangoldt ≤
          (N : ℝ) + C_grh * Real.sqrt (N : ℝ) * (Real.log (2 * (N : ℝ))) ^ 2 := by
        have h1 := hProg 1 0 N (by decide) (by decide) (by omega)
        have hfilt : (Finset.range (N + 1)).filter (fun k => HMod.hMod k 1 = HMod.hMod 0 1) =
            Finset.range (N + 1) := by
          ext k; simp [Nat.mod_one]
        have hsum_eq : ∑ k ∈ Finset.range (N + 1), ArithmeticFunction.vonMangoldt k =
            ∑ k ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt k := by
          symm
          refine Finset.sum_subset (fun k hk => Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hk).2; omega))
            (fun k hk hnot => ?_)
          have hk0 : k = 0 := by
            by_contra hne
            exact hnot (Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩)
          subst hk0; exact ArithmeticFunction.map_zero
        rw [hfilt, hsum_eq, Nat.totient_one, Nat.cast_one, div_one, mul_one] at h1
        linarith [(abs_le.mp h1).2]
      have hlam2 : Finset.sum (Finset.Icc 1 N) (fun k => (ArithmeticFunction.vonMangoldt k) ^ 2) ≤
          Real.log (N : ℝ) * ((1 + η) * (N : ℝ)) := by
        calc
          _ ≤ Real.log (N : ℝ) * Finset.sum (Finset.Icc 1 N) ArithmeticFunction.vonMangoldt :=
              sum_vonMangoldt_sq_le N
          _ ≤ Real.log (N : ℝ) * ((1 + η) * (N : ℝ)) :=
              mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have hg2_sq :
          (N : ℝ) * ((4999 / 10000 : ℝ) * Real.log (N : ℝ) - 2) - errGG N ≤
          Finset.sum (Finset.Icc 1 N) (fun k => (g2 R₂ k) ^ 2) := by
        have h1 := g2_conv_add_bound R₂ N 0
        have heq : Finset.sum (Finset.Icc 1 N) (fun k => g2 R₂ k * g2 R₂ (k + 0)) =
            Finset.sum (Finset.Icc 1 N) (fun k => (g2 R₂ k) ^ 2) := by
          refine Finset.sum_congr rfl fun k _ => by simp [sq]
        rw [heq] at h1
        have h2 := singTrunc_zero_ge_log R₂ hR1
        have h3 : (N : ℝ) * ((4999 / 10000 : ℝ) * Real.log (N : ℝ) - 2) ≤ (N : ℝ) * singTrunc R₂ 0 :=
          mul_le_mul_of_nonneg_left (hlogR.trans h2) hNpos.le
        unfold errGG
        linarith [(abs_le.mp h1).1, h3]
      have hfg_zero : |Finset.sum (Finset.Icc 1 N) (fun k => f2 R₂ k * g2 R₂ k)| ≤ errFG C_grh N := by
        have h1 := hfg_add_le N 0 (by omega) le_rfl
        simpa only [add_zero] using h1
      have hfg_hi : - (2 * Finset.sum (Finset.Icc 1 N) (fun k => f2 R₂ k * g2 R₂ k)) ≤ 2 * errFG C_grh N := by
        linarith only [(abs_le.mp hfg_zero).1]
      have hnum_le :
          Finset.sum (Finset.Icc 1 N) (fun k => (ArithmeticFunction.vonMangoldt k) ^ 2) -
          Finset.sum (Finset.Icc 1 N) (fun k => (g2 R₂ k) ^ 2) -
          2 * Finset.sum (Finset.Icc 1 N) (fun k => f2 R₂ k * g2 R₂ k) ≤
          ((5001 / 10000 : ℝ) + η) * Real.log (N : ℝ) * (N : ℝ) + (2 + 3 * η) * (N : ℝ) := by
        linarith only [hlam2, hg2_sq, hfg_hi, hEGG, hEFG]
      have hdiv := mul_le_mul_of_nonneg_left hnum_le (show (0 : ℝ) ≤ 1 / (ℓ : ℝ) by positivity)
      have hlhs_simp :
          (1 / (ℓ : ℝ)) * (((5001 / 10000 : ℝ) + η) * Real.log (N : ℝ) * (N : ℝ) + (2 + 3 * η) * (N : ℝ)) =
          (((5001 / 10000 : ℝ) + η) * (Real.log (N : ℝ) / (ℓ : ℝ)) + 2 / (ℓ : ℝ) + 3 * η / (ℓ : ℝ)) * (N : ℝ) := by
        field_simp [hLpos.ne']; ring
      rw [hlhs_simp] at hdiv
      refine hdiv.trans ?_
      have h3ell : 3 * η / (ℓ : ℝ) ≤ η := by
        rw [div_le_iff₀ hLpos]; nlinarith
      have hcoeff : ((5001 / 10000 : ℝ) + η) * (Real.log (N : ℝ) / (ℓ : ℝ)) + 2 / (ℓ : ℝ) + 3 * η / (ℓ : ℝ) ≤
          ((5001 / 20000 : ℝ) * (694 / 1000) + 3 * η) * 2 := by
        have hprod : ((5001 / 10000 : ℝ) + η) * (Real.log (N : ℝ) / (ℓ : ℝ)) ≤
            ((5001 / 10000 : ℝ) + η) * (694 / 1000) :=
          mul_le_mul_of_nonneg_left hLdiv (by positivity)
        linarith [hprod, h2ell, h3ell]
      nlinarith
    -- Part 3B: Off-diagonal bound
    have hOffDiag :
        (1 / ((ℓ : ℝ) ^ 2)) *
          Finset.sum (Finset.Icc 1 ℓ) (fun ν₁ => Finset.sum ((Finset.Icc 1 ℓ).erase ν₁) (fun ν₂ =>
            Finset.sum (Finset.Icc 1 (N - Nat.dist (2 ^ ν₁) (2 ^ ν₂)))
              (fun k => f2 R₂ k * f2 R₂ (k + Nat.dist (2 ^ ν₁) (2 ^ ν₂))))) ≤
        (((4 + 1 / 10000 : ℝ) * (6602 / 10000) - (1 - 1 / 100000) * 2 * (6601 / 10000)) / 2 *
          (1952 / 1000) + 2 * η) * (2 * (N : ℝ)) := by
      have hpt : ∀ ν₁ ∈ Finset.Icc 1 ℓ, ∀ ν₂ ∈ (Finset.Icc 1 ℓ).erase ν₁,
          Finset.sum (Finset.Icc 1 (N - Nat.dist (2 ^ ν₁) (2 ^ ν₂)))
            (fun k => f2 R₂ k * f2 R₂ (k + Nat.dist (2 ^ ν₁) (2 ^ ν₂))) ≤
          ((4 + 1 / 10000 : ℝ) * (6602 / 10000) - (1 - 1 / 100000) * 2 * (6601 / 10000)) *
            (N : ℝ) * K3OS.Goldbach.Linnik.localMass (Nat.dist (2 ^ ν₁) (2 ^ ν₂)) +
          4 * η * (N : ℝ) := by
        intro ν₁ h1 ν₂ h2
        have hne : ν₂ ≠ ν₁ := (Finset.mem_erase.mp h2).1
        have h2mem : ν₂ ∈ Finset.Icc 1 ℓ := (Finset.mem_erase.mp h2).2
        set h := Nat.dist (2 ^ ν₁) (2 ^ ν₂)
        have hν1_lo : 1 ≤ ν₁ := (Finset.mem_Icc.mp h1).1
        have hν2_lo : 1 ≤ ν₂ := (Finset.mem_Icc.mp h2mem).1
        have hp1 : 2 ^ ν₁ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by decide) (Finset.mem_Icc.mp h1).2
        have hp2 : 2 ^ ν₂ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by decide) (Finset.mem_Icc.mp h2mem).2
        have hh_le : h ≤ 2 ^ ℓ := by
          dsimp only [h]
          rcases le_total (2 ^ ν₁) (2 ^ ν₂) with hle | hle
          · rw [Nat.dist_eq_sub_of_le hle]; exact (Nat.sub_le _ _).trans hp2
          · rw [Nat.dist_eq_sub_of_le_right hle]; exact (Nat.sub_le _ _).trans hp1
        have hh_even : Even h := by
          have hd1 : 2 ∣ 2 ^ ν₁ := dvd_pow_self 2 (by omega)
          have hd2 : 2 ∣ 2 ^ ν₂ := dvd_pow_self 2 (by omega)
          obtain ⟨a1, ha1⟩ := hd1; obtain ⟨a2, ha2⟩ := hd2
          rw [even_iff_two_dvd]
          dsimp only [h]
          rcases le_total (2 ^ ν₁) (2 ^ ν₂) with hle | hle
          · rw [Nat.dist_eq_sub_of_le hle]; exact ⟨a2 - a1, by omega⟩
          · rw [Nat.dist_eq_sub_of_le_right hle]; exact ⟨a1 - a2, by omega⟩
        have hh_ge2 : 2 ≤ h := by
          have hpow_ne : 2 ^ ν₁ ≠ 2 ^ ν₂ := fun heq =>
            hne ((Nat.pow_right_injective (by decide : 2 ≤ 2) heq).symm)
          have hh_pos : 0 < h := Nat.dist_pos_of_ne hpow_ne
          obtain ⟨k, hk⟩ := even_iff_two_dvd.mp hh_even
          omega
        have h2hN : 2 * h ≤ N := by omega
        have hNh2 : 2 ≤ N - h := by omega
        have hNh_ge : (1 - 1 / 100000 : ℝ) * (N : ℝ) ≤ ((N - h : ℕ) : ℝ) := by
          have hcast : ((N - h : ℕ) : ℝ) + (h : ℝ) = (N : ℝ) := by exact_mod_cast (Nat.sub_add_cancel (by omega))
          have hle : (h : ℝ) ≤ ((2 ^ ℓ : ℕ) : ℝ) := by exact_mod_cast hh_le
          linarith
        have hNh_le : ((N - h : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show N - h ≤ N by omega)
        have hlocal : K3OS.Goldbach.Linnik.localMass h = singFactor h := by
          rw [K3OS.Goldbach.Linnik.localMass_eq_shiftFactor (by omega), singFactor_eq_K3OS]
        rw [hlocal]
        have hid : Finset.sum (Finset.Icc 1 (N - h)) (fun k => f2 R₂ k * f2 R₂ (k + h)) =
            Finset.sum (Finset.Icc 1 (N - h)) (fun k => ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (k + h)) -
            Finset.sum (Finset.Icc 1 (N - h)) (fun k => g2 R₂ k * g2 R₂ (k + h)) -
            Finset.sum (Finset.Icc 1 (N - h)) (fun k => f2 R₂ k * g2 R₂ (k + h)) -
            Finset.sum (Finset.Icc 1 (N - h)) (fun k => g2 R₂ k * f2 R₂ (k + h)) := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          unfold f2; ring
        rw [hid]
        have hsieve := hPairSieve N h hNeh hh_even (by omega) h2hN
        have hgg := g2_conv_add_bound R₂ (N - h) h
        have hgg_lo : ((N - h : ℕ) : ℝ) * singTrunc R₂ h - errGG N ≤
            Finset.sum (Finset.Icc 1 (N - h)) (fun k => g2 R₂ k * g2 R₂ (k + h)) := by
          unfold errGG; linarith [(abs_le.mp hgg).1]
        have hsing_lo : 2 * (6601 / 10000 : ℝ) * singFactor h - η ≤ singTrunc R₂ h := by
          have hs := (abs_le.mp (hSing h (by omega) (by omega) hh_even)).1
          have hsf := singFactor_nonneg h
          nlinarith [hC2_lo]
        have hgg_main : (1 - 1 / 100000 : ℝ) * (N : ℝ) * (2 * (6601 / 10000 : ℝ) * singFactor h) -
            2 * η * (N : ℝ) ≤
            Finset.sum (Finset.Icc 1 (N - h)) (fun k => g2 R₂ k * g2 R₂ (k + h)) := by
          have hA : ((N - h : ℕ) : ℝ) * (2 * (6601 / 10000 : ℝ) * singFactor h - η) ≤
              ((N - h : ℕ) : ℝ) * singTrunc R₂ h :=
            mul_le_mul_of_nonneg_left hsing_lo (Nat.cast_nonneg _)
          have hB : (1 - 1 / 100000 : ℝ) * (N : ℝ) * (2 * (6601 / 10000 : ℝ) * singFactor h) ≤
              ((N - h : ℕ) : ℝ) * (2 * (6601 / 10000 : ℝ) * singFactor h) :=
            mul_le_mul_of_nonneg_right hNh_ge (mul_nonneg (by norm_num) (singFactor_nonneg h))
          have hC : ((N - h : ℕ) : ℝ) * η ≤ η * (N : ℝ) := by nlinarith
          linarith
        have hfg_bd := (abs_le.mp (hfg_add_le (N - h) h hNh2 (by omega))).1
        have hgf_bd := (abs_le.mp (hgf_add_le (N - h) h hNh2 hh_ge2 (Nat.sub_add_cancel (by omega)))).1
        have hsieve' : Finset.sum (Finset.Icc 1 (N - h))
              (fun k => ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (k + h)) ≤
            (4 + 1 / 10000 : ℝ) * (6602 / 10000 : ℝ) * (N : ℝ) * singFactor h := hsieve
        linarith
      have hsum_le := Finset.sum_le_sum fun ν₁ h1 => Finset.sum_le_sum fun ν₂ h2 => hpt ν₁ h1 ν₂ h2
      have havg := K3OS.Goldbach.lk_order_avg_of ℓ (by omega)
      have hsum_mass :
          ∑ ν₁ ∈ Finset.Icc 1 ℓ, ∑ ν₂ ∈ (Finset.Icc 1 ℓ).erase ν₁,
            K3OS.Goldbach.Linnik.localMass (Nat.dist (2 ^ ν₁) (2 ^ ν₂)) ≤
          (ℓ : ℝ) ^ 2 * (1952 / 1000 : ℝ) :=
        havg.trans (mul_le_mul_of_nonneg_left hsig_hi.le (sq_nonneg _))
      have hcard_off :
          ∑ ν₁ ∈ Finset.Icc 1 ℓ, ∑ _ν₂ ∈ (Finset.Icc 1 ℓ).erase ν₁, (4 * η * (N : ℝ)) ≤
          (ℓ : ℝ) ^ 2 * (4 * η * (N : ℝ)) := by
        have h1 : ∀ ν₁ ∈ Finset.Icc 1 ℓ,
            ∑ _ν₂ ∈ (Finset.Icc 1 ℓ).erase ν₁, (4 * η * (N : ℝ)) ≤
            ∑ _ν₂ ∈ Finset.Icc 1 ℓ, (4 * η * (N : ℝ)) := fun ν₁ _ =>
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => by positivity)
        refine (Finset.sum_le_sum h1).trans_eq ?_
        simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
      have hcoeff_nn : 0 ≤ ((4 + 1 / 10000 : ℝ) * (6602 / 10000) - (1 - 1 / 100000) * 2 * (6601 / 10000)) * (N : ℝ) := by
        have : (0 : ℝ) ≤ (4 + 1 / 10000 : ℝ) * (6602 / 10000) - (1 - 1 / 100000) * 2 * (6601 / 10000) := by norm_num
        exact mul_nonneg this hNpos.le
      have htotal_off :
          Finset.sum (Finset.Icc 1 ℓ) (fun ν₁ => Finset.sum ((Finset.Icc 1 ℓ).erase ν₁) (fun ν₂ =>
            Finset.sum (Finset.Icc 1 (N - Nat.dist (2 ^ ν₁) (2 ^ ν₂)))
              (fun k => f2 R₂ k * f2 R₂ (k + Nat.dist (2 ^ ν₁) (2 ^ ν₂))))) ≤
          ((4 + 1 / 10000 : ℝ) * (6602 / 10000) - (1 - 1 / 100000) * 2 * (6601 / 10000)) *
            (N : ℝ) * ((ℓ : ℝ) ^ 2 * (1952 / 1000 : ℝ)) +
          (ℓ : ℝ) ^ 2 * (4 * η * (N : ℝ)) := by
        have hA := mul_le_mul_of_nonneg_left hsum_mass hcoeff_nn
        have hrew :
            ∑ ν₁ ∈ Finset.Icc 1 ℓ, ∑ ν₂ ∈ (Finset.Icc 1 ℓ).erase ν₁,
              (((4 + 1 / 10000 : ℝ) * (6602 / 10000) - (1 - 1 / 100000) * 2 * (6601 / 10000)) *
                (N : ℝ) * K3OS.Goldbach.Linnik.localMass (Nat.dist (2 ^ ν₁) (2 ^ ν₂)) +
               4 * η * (N : ℝ)) =
            ((4 + 1 / 10000 : ℝ) * (6602 / 10000) - (1 - 1 / 100000) * 2 * (6601 / 10000)) * (N : ℝ) *
              (∑ ν₁ ∈ Finset.Icc 1 ℓ, ∑ ν₂ ∈ (Finset.Icc 1 ℓ).erase ν₁,
                K3OS.Goldbach.Linnik.localMass (Nat.dist (2 ^ ν₁) (2 ^ ν₂))) +
            ∑ ν₁ ∈ Finset.Icc 1 ℓ, ∑ _ν₂ ∈ (Finset.Icc 1 ℓ).erase ν₁, (4 * η * (N : ℝ)) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hrew] at hsum_le
        linarith only [hsum_le, hA, hcard_off]
      have hdiv := mul_le_mul_of_nonneg_left htotal_off (show (0 : ℝ) ≤ 1 / ((ℓ : ℝ) ^ 2) by positivity)
      refine hdiv.trans_eq ?_
      field_simp [hLpos.ne']
      ring
    -- Combine Diagonal + Off-Diagonal
    have hnum : (5001 / 20000 : ℝ) * (694 / 1000) + 3 * η +
        (((4 + 1 / 10000 : ℝ) * (6602 / 10000) - (1 - 1 / 100000) * 2 * (6601 / 10000)) / 2 *
          (1952 / 1000) + 2 * η) ≤ 1463 / 1000 + ε := by
      linarith
    have hsum := add_le_add hDiag hOffDiag
    nlinarith
  exact ⟨hConj1, hConj2, hConj3⟩

end Conjectures.Goldbach.LinnikK3GrhModelAndPairEnergy

theorem Conjectures.Goldbach.LinnikK3GrhModelAndPairEnergy : ((∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) → (∀ θ A : ℝ, 0 < θ → θ < 1 → 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X → ∀ a : ℕ → ℕ, (∀ d : ℕ, 1 ≤ d → Nat.Coprime (a d) d) → Finset.sum (Finset.Icc 1 ⌊(X : ℝ) ^ θ⌋₊) (fun d => |((((Finset.Icc 1 X).filter (fun p => Nat.Prime p ∧ p % d = a d % d)).card : ℝ) - (((Finset.Icc 1 X).filter Nat.Prime).card : ℝ) / (Nat.totient d : ℝ))|) ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ A) → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 64 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N → let e : ℝ → ℂ := fun t => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I); let R₂ : ℕ := ⌊((N / 2 : ℕ) : ℝ) ^ (4999 / 10000 : ℝ)⌋₊; let c_ram : ℕ → ℕ → ℤ := fun q n => Finset.sum (Nat.divisors (Nat.gcd q n)) (fun d => (d : ℤ) * (ArithmeticFunction.moebius (q / d) : ℤ)); let g₂ : ℕ → ℝ := fun n => Finset.sum (Finset.Icc 1 R₂) (fun q => ((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) * (c_ram q n : ℝ)); let f₂ : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n - g₂ n; let F₂ : ℝ → ℂ := fun α => Finset.sum (Finset.Icc 1 N) (fun n => (f₂ n : ℂ) * e ((n : ℝ) * α)); let ℓ : ℕ := ⌊Real.log ((N : ℝ) / (16 * (Real.log (N : ℝ)) ^ 2)) / Real.log 2⌋₊; let z : ℝ → ℂ := fun α => ((ℓ : ℝ) : ℂ)⁻¹ * Finset.sum (Finset.Icc 1 ℓ) (fun ν => e (((2 ^ ν : ℕ) : ℝ) * α)); let S_gg : ℝ := Finset.sum (Finset.Icc 1 ℓ) (fun ν₁ => Finset.sum (Finset.Icc 1 ℓ) (fun ν₂ => Finset.sum (Finset.Icc 1 ℓ) (fun ν₃ => let M := N - 2 ^ ν₁ - 2 ^ ν₂ - 2 ^ ν₃; Finset.sum (Finset.Icc 1 (M - 1)) (fun k => g₂ k * g₂ (M - k))))); let S_fg : ℝ := Finset.sum (Finset.Icc 1 ℓ) (fun ν₁ => Finset.sum (Finset.Icc 1 ℓ) (fun ν₂ => Finset.sum (Finset.Icc 1 ℓ) (fun ν₃ => let M := N - 2 ^ ν₁ - 2 ^ ν₂ - 2 ^ ν₃; Finset.sum (Finset.Icc 1 (M - 1)) (fun k => f₂ k * g₂ (M - k))))); ((881 / 1000 - ε) * (2 * (N : ℝ) * (ℓ : ℝ) ^ 3) ≤ S_gg) ∧ (|S_fg| ≤ ε * (2 * (N : ℝ) * (ℓ : ℝ) ^ 3)) ∧ (intervalIntegral (fun α : ℝ => ‖F₂ α‖ ^ 2 * ‖z α‖ ^ 2) (0 : ℝ) 1 MeasureTheory.volume ≤ (1463 / 1000 + ε) * (2 * (N : ℝ)))) :=
  Conjectures.Goldbach.LinnikK3GrhModelAndPairEnergy.main_assembly
