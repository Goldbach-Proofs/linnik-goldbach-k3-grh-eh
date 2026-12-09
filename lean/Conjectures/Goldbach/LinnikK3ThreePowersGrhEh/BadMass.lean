import Conjectures.Goldbach.LinnikK3ThreePowersGrhEh.CutoffTransfer
import Conjectures.Goldbach.LinnikK3ThreePowersGrhEh.RamanujanCenters
import Conjectures.Goldbach.LinnikK3ThreePowersGrhEh.PolytopeMeasure


namespace Conjectures.Goldbach.LinnikK3ThreePowersGrhEh.BundledOutside

open Finset Filter MeasureTheory
open scoped Interval

namespace LinnikK3Outside

private theorem rotation_re (w : ℂ) (s : ℝ) :
    (Complex.exp ((-s : ℝ) * (1 : ℂ) * Complex.I) * w).re =
      ‖w‖ * Real.cos (w.arg - s) := by
  have hphase : Complex.exp ((-s : ℝ) * (1 : ℂ) * Complex.I) * w =
      (‖w‖ : ℂ) * Complex.exp (((w.arg - s : ℝ) : ℂ) * Complex.I) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hphase, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  congr 1
  exact Complex.exp_ofReal_mul_I_re _

theorem outside_polytope_of_norm {w : ℂ} (hw : 59 / 100 < ‖w‖) :
    ∃ m : Fin 24, (59 / 100 : ℝ) * Real.cos (Real.pi / 24) <
      (Complex.exp ((-(2 * Real.pi * (m : ℝ) / 24 : ℝ) : ℂ) * Complex.I) * w).re := by
  let δ := Real.pi / 12
  let k : ℤ := round (w.arg / δ)
  let j : ℤ := k % 24
  have hj0 : 0 ≤ j := Int.emod_nonneg _ (by norm_num)
  have hj24 : j < 24 := Int.emod_lt_of_pos _ (by norm_num)
  let m : Fin 24 := ⟨j.toNat, by omega⟩
  have hm : (m : ℝ) = (j : ℝ) := by
    change (j.toNat : ℝ) = (j : ℝ)
    exact_mod_cast Int.toNat_of_nonneg hj0
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hnear : |w.arg - (k : ℝ) * δ| ≤ Real.pi / 24 := by
    have hh := abs_sub_round (w.arg / δ)
    change |w.arg / δ - (k : ℝ)| ≤ 1 / 2 at hh
    rw [show w.arg / δ - (k : ℝ) = (w.arg - (k : ℝ) * δ) / δ by field_simp,
      abs_div, abs_of_pos hδ] at hh
    have h := (div_le_iff₀ hδ).mp hh
    dsimp [δ] at h
    linarith
  have hadd : (j : ℝ) + 24 * ((k / 24 : ℤ) : ℝ) = (k : ℝ) := by
    exact_mod_cast Int.emod_add_mul_ediv k 24
  have harg : w.arg - (2 * Real.pi * (m : ℝ) / 24) =
      w.arg - (k : ℝ) * δ + ((k / 24 : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [hm, ← hadd]
    dsimp [δ]
    ring
  have hcos : Real.cos (Real.pi / 24) ≤ Real.cos (w.arg - (2 * Real.pi * (m : ℝ) / 24)) := by
    rw [harg, Real.cos_add_int_mul_two_pi,
      ← Real.cos_abs (w.arg - (k : ℝ) * δ)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hnear
  have hcospos : 0 < Real.cos (Real.pi / 24) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith [Real.pi_pos]
  refine ⟨m, ?_⟩
  have hr := rotation_re w (2 * Real.pi * (m : ℝ) / 24)
  simp only [mul_one, Complex.ofReal_neg] at hr
  rw [hr]
  exact (mul_lt_mul_of_pos_right hw hcospos).trans_le (mul_le_mul_of_nonneg_left hcos (norm_nonneg _))

noncomputable def zZero (l : ℕ) (α : ℝ) : ℂ :=
  ((l : ℝ) : ℂ)⁻¹ * ∑ i ∈ range l, e (((2 ^ i : ℕ) : ℝ) * α)

def badZero (l : ℕ) : Set ℝ := {α | (5901 / 10000 : ℝ) < ‖zZero l α‖}

theorem continuous_zZero (l : ℕ) : Continuous (zZero l) := by
  unfold zZero
  exact continuous_const.mul (continuous_finsetSum _ fun _ _ =>
    continuous_e.comp (continuous_const.mul continuous_id))

theorem measurableSet_badZero (l : ℕ) : MeasurableSet (badZero l) :=
  (isOpen_lt continuous_const (continuous_zZero l).norm).measurableSet

theorem zZero_periodic (l : ℕ) : Function.Periodic (zZero l) 1 := by
  intro x
  unfold zZero
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [mul_add, mul_one, e_add, show ((2 ^ i : ℕ) : ℝ) = (((2 ^ i : ℕ) : ℤ) : ℝ) by simp,
    e_int, mul_one]

theorem z_eq_zZero (N : ℕ) (x : ℝ) : z N x = zZero (ell N) (2 * x) := by
  unfold z zZero
  congr 1
  rw [show Icc 1 (ell N) = Ico 1 (ell N + 1) by
    ext n
    simp only [mem_Icc, mem_Ico]
    omega, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  refine sum_congr rfl fun i _ => ?_
  congr 1
  rw [show 1 + i = i + 1 by omega, pow_succ, Nat.cast_mul]
  push_cast
  ring


theorem real_mass_eq_volume {A : Set ℝ} (hA : MeasurableSet A) :
    mass A = (volume (A ∩ Set.Ioc (0 : ℝ) 1)).toReal := by
  unfold mass
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    integral_indicator hA]
  simp [Measure.restrict_apply, hA, measureReal_def]

set_option maxHeartbeats 500000 in
theorem mass_bad_eq_zero_shift (N : ℕ) : mass (bad N) = mass (badZero (ell N)) := by
  classical
  let l := ell N
  let u : ℝ → ℝ := (badZero l).indicator (fun _ => 1)
  have hp : Function.Periodic u 1 := by
    intro t
    simp only [u, Set.indicator, badZero, Set.mem_ofPred, zZero_periodic l t]
  have hi {a b : ℝ} (hab : a ≤ b) : IntervalIntegrable u volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
      ((continuous_const (y := (1 : ℝ))).intervalIntegrable (μ := volume) a b)).indicator (measurableSet_badZero l)
  have heq :
      ∫ t in (1 : ℝ)..2, u t = ∫ t in (0 : ℝ)..1, u t := by
    have h := intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := 1) u 1
    have haux : (fun x : ℝ => u (x + 1)) = u := funext hp
    change (∫ x in (0 : ℝ)..1, (fun x : ℝ => u (x + 1)) x) = _ at h
    rw [haux] at h
    simpa only [zero_add, one_add_one_eq_two] using h.symm
  have hd : (∫ t in (0 : ℝ)..1, u (2 * t)) = ∫ t in (0 : ℝ)..1, u t := by
    rw [intervalIntegral.integral_comp_mul_left u (by norm_num : (2 : ℝ) ≠ 0), mul_zero, mul_one,
      ← intervalIntegral.integral_add_adjacent_intervals (hi (by norm_num : (0 : ℝ) ≤ 1))
        (hi (by norm_num : (1 : ℝ) ≤ 2)), heq]
    simp [smul_eq_mul, ← two_mul]
  unfold mass
  rw [← hd]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [u, l, Set.indicator, bad, badZero, Set.mem_ofPred, z_eq_zZero]

theorem finite_bad_mass :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < ell N →
      mass (bad N) ≤ C * (2 : ℝ) ^ (-(67 / 200 : ℝ) * (ell N : ℝ)) := by
  obtain ⟨C, hC, hPoly⟩ := polytopeMeasure
  refine ⟨C, hC, ?_⟩
  intro N hN
  let l := ell N
  let A := badZero l ∩ Set.Ioc (0 : ℝ) 1
  let J := Set.Icc (0 : ℝ) 1
  have hA : MeasurableSet A := (measurableSet_badZero l).inter measurableSet_Ioc
  have hM := hPoly 0 l (by omega : 1 ≤ 0 + l)
  dsimp only at hM
  simp only [zero_add, range_zero, sum_empty] at hM
  have hsub : J ×ˢ A ⊆ {p : ℝ × ℝ | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 ∧
    ¬ ∀ m : Fin 24, (Complex.exp ((-(2 * Real.pi * (m : ℝ) / 24 : ℝ) : ℂ) * Complex.I) *
      zZero l p.2).re ≤ (59 / 100 : ℝ) * Real.cos (Real.pi / 24)} := by
    intro p hp
    refine ⟨hp.1, Set.Ioc_subset_Icc_self hp.2.2, ?_⟩
    intro h
    have hnorm : (5901 / 10000 : ℝ) < ‖zZero l p.2‖ := hp.2.1
    obtain ⟨m, hm⟩ := outside_polytope_of_norm (by linarith : (59 / 100 : ℝ) < ‖zZero l p.2‖)
    exact (not_lt_of_ge (h m)) hm
  have hbound : volume (J ×ˢ A) ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-(67 / 200 : ℝ) * (l : ℝ))) :=
    (measure_mono hsub).trans hM
  rw [Measure.volume_eq_prod, Measure.prod_prod, show volume J = 1 by simp [J, Real.volume_Icc],
    one_mul] at hbound
  rw [mass_bad_eq_zero_shift, real_mass_eq_volume (measurableSet_badZero l)]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_eq (ENNReal.toReal_ofReal (by positivity))


theorem mass_bound : MassBound := by
  let a : ℝ := 67 / 200
  obtain ⟨C, hC, hmass⟩ := finite_bad_mass
  refine ⟨C * (32 : ℝ) ^ a, by positivity, ?_⟩
  have hlog := (Real.isLittleO_pow_log_id_atTop (n := 2)).def (by norm_num : (0 : ℝ) < 1 / 64)
  filter_upwards [hlog.natCast_atTop, eventually_ge_atTop (4 : ℕ)] with N hlogN hN
  let X : ℝ := N
  let L := Real.log X
  let Y := X / (16 * L ^ 2)
  have hX4 : 4 ≤ X := by dsimp [X]; exact_mod_cast hN
  have hX : 0 < X := by linarith
  have hL : 1 ≤ L := by
    have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h4 : 1 ≤ Real.log 4 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith
    exact h4.trans (Real.log_le_log (by norm_num) hX4)
  have hL0 : 0 < L := by linarith
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  change ‖L ^ 2‖ ≤ (1 / 64 : ℝ) * ‖X‖ at hlogN
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), abs_of_pos hX] at hlogN
  have hY : 4 ≤ Y :=
    (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * L ^ 2)).mpr (by linarith)
  have hY0 : 0 < Y := by linarith
  have hE : 0 < ell N := by
    have h : (1 : ℝ) ≤ Real.log Y / Real.log 2 := by
      apply (le_div_iff₀ h2).mpr
      simpa using Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith : (2 : ℝ) ≤ Y)
    exact Nat.le_floor (by simpa using h)
  have hpow : Y = (2 : ℝ) ^ (Real.log Y / Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [mul_comm (Real.log 2), div_mul_cancel₀ _ h2.ne', Real.exp_log hY0]
  have hfloor : Real.log Y / Real.log 2 < (ell N : ℝ) + 1 := Nat.lt_floor_add_one _
  have hP : Y / 2 ≤ (2 : ℝ) ^ (ell N : ℝ) := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hfloor.le
    rw [← hpow, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one] at h
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr h
  have hY2 : Y / 2 = X / (32 * L ^ 2) := by unfold Y; ring
  have hsave :
      (2 : ℝ) ^ (-a * (ell N : ℝ)) ≤ (X / (32 * L ^ 2)) ^ (-a) := by
    rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hY2] at hP
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hP (by norm_num [a])
  have hp :
      (X / (32 * L ^ 2)) ^ (-a) = X ^ (-a) * (32 : ℝ) ^ a * L ^ (2 * a) := by
    rw [Real.div_rpow hX.le (by positivity), Real.rpow_neg (show (0 : ℝ) ≤ 32 * L ^ 2 by positivity),
      div_inv_eq_mul, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 32) (by positivity),
      ← Real.rpow_natCast L 2, ← Real.rpow_mul hL0.le]
    push_cast
    ring
  have hl : L ^ (2 * a) ≤ L ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num [a])
  have hm := hmass N hE
  change mass (bad N) ≤ C * (32 : ℝ) ^ a * X ^ (-a) * L^2
  calc
    _ ≤ C * (2 : ℝ) ^ (-a * (ell N : ℝ)) := hm
    _ ≤ C * (X / (32 * L ^ 2)) ^ (-a) := mul_le_mul_of_nonneg_left hsave hC.le
    _ = C * X ^ (-a) * (32 : ℝ) ^ a * L ^ (2 * a) := by rw [hp]; ring
    _ ≤ C * X ^ (-a) * (32 : ℝ) ^ a * L ^ 2 := mul_le_mul_of_nonneg_left hl (by positivity)
    _ = _ := by ring

end LinnikK3Outside
