import Conjectures.Goldbach.LinnikK3ThreePowersGrhEh.HeathBrownMinorDecomposition
import Conjectures.Goldbach.LinnikK3ThreePowersGrhEh.HyperbolicCutoffFourier
import Conjectures.Goldbach.LinnikK3ThreePowersGrhEh.MinorModelAndAmplitudeCut


namespace Conjectures.Goldbach.LinnikK3ThreePowersGrhEh.BundledOutside

open Filter Finset

namespace LinnikK3Outside.Type1SlotBound

open HyperbolicCutoffFourier

noncomputable def slotSum (N D : ℕ) (a w : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ k ∈ Icc 1 (N / D), a k * ∑ n ∈ cutoffWindow D N k, w n * e (((k * n : ℕ) : ℝ) * t)

theorem continuous_slotSum (N D : ℕ) (a w : ℕ → ℂ) : Continuous (slotSum N D a w) := by
  unfold slotSum
  exact continuous_finsetSum _ (fun k _ => continuous_const.mul
    (continuous_finsetSum _ fun n _ =>
      continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))))

theorem cutoffWindow_translate (D N k : ℕ) (f : ℕ → ℂ) :
    (∑ n ∈ cutoffWindow D N k, f n) =
      ∑ j ∈ range (min (2 * D) (N / k + 1) - D), f (D + j) := by
  rw [cutoffWindow, sum_Ico_eq_sum_range]

private theorem sum_Icc_to_int (K : ℕ) (f : ℕ → ℂ) :
    (∑ k ∈ Icc 1 K, f k) = ∑ d ∈ Icc 1 (K : ℤ), f d.toNat := by
  refine sum_bij (fun k _ => (k : ℤ)) (fun k hk => ?_) (fun k _ j _ h => ?_)
    (fun d hd => ?_) (fun k _ => ?_)
  · obtain ⟨hl, hu⟩ := mem_Icc.mp hk
    exact mem_Icc.mpr ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩
  · exact_mod_cast h
  · obtain ⟨hl, hu⟩ := mem_Icc.mp hd
    have he : (d.toNat : ℤ) = d := Int.toNat_of_nonneg (by omega)
    refine ⟨d.toNat, mem_Icc.mpr ⟨?_, ?_⟩, he⟩
    · exact_mod_cast (show (1 : ℤ) ≤ (d.toNat : ℤ) by rw [he]; exact hl)
    · exact_mod_cast (show (d.toNat : ℤ) ≤ (K : ℤ) by rw [he]; exact hu)
  · simp

private theorem denominator_bounds {N q : ℕ} (hN : 2 ≤ N)
    (hqR : R₁ N < q) (hqQ : q ≤ Q N) :
    (N : ℝ) / q ≤ (N : ℝ) ^ (2 / 3 : ℝ) ∧
      (q : ℝ) ≤ 5 * (N : ℝ) ^ (2 / 3 + 1 / 10000 : ℝ) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN0 : (0 : ℝ) < N := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hqLower : (N : ℝ) ^ (1 / 3 : ℝ) ≤ q :=
    (Nat.lt_floor_add_one ((N : ℝ) ^ (1 / 3 : ℝ))).le.trans (by
      exact_mod_cast Nat.succ_le_of_lt hqR)
  let B := (N : ℝ) ^ (2 / 3 + 1 / 10000 : ℝ)
  have hB : 1 ≤ B := Real.one_le_rpow hN1 (by norm_num)
  have hqUpper : (q : ℝ) ≤ Q N := by exact_mod_cast hqQ
  have hQ : (Q N : ℝ) < 4 * B + 1 :=
    Nat.ceil_lt_add_one (by linarith : 0 ≤ 4 * B)
  refine ⟨(div_le_iff₀ hq0).mpr ?_, (show (q : ℝ) ≤ 5 * B by linarith)⟩
  calc
    (N : ℝ) = (N : ℝ) ^ (2 / 3 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_add hN0]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left hqLower (by positivity)

/-- The last translated coefficient is sampled inside the sharp hyperbola. -/
private theorem window_lengths {D N k : ℕ} (hD : 0 < D) (hk : k ∈ Icc 1 (N / D)) :
    let m := min (2 * D) (N / k + 1) - D
    m ≤ N / k ∧ D + (m - 1) ≤ N := by
  have hk0 : 0 < k := (mem_Icc.mp hk).1
  have hprod := (Nat.le_div_iff_mul_le hD).mp (mem_Icc.mp hk).2
  have hDk : D ≤ N / k := (Nat.le_div_iff_mul_le hk0).mpr (by simpa [Nat.mul_comm] using hprod)
  have hKN : N / k ≤ N := Nat.div_le_self _ _
  have hmin := min_le_right (2 * D) (N / k + 1)
  dsimp
  omega

/-- Abel summation in the translated window with nonnegative increasing weights. -/
theorem typeI_slot_bound_of_monotone
    {N D : ℕ} (hN : 2 ≤ N) (hD : (N : ℝ) ^ (3326 / 10000 : ℝ) ≤ D)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (htminor : t ∉ major N)
    {J : ℝ} (hJ : 0 ≤ J) (a : ℕ → ℂ) (w : ℕ → ℝ)
    (ha : ∀ k ∈ Icc 1 (N / D), ‖a k‖ ≤ J * (N : ℝ) ^ (1 / 100000 : ℝ))
    (hw : MonotoneOn w (Set.Ici 1)) (hw0 : ∀ n : ℕ, 1 ≤ n → 0 ≤ w n)
    (hwN : ∀ n ∈ Icc 1 N, w n ≤ 2 * Real.log (N : ℝ)) :
    ‖slotSum N D a (fun n => (w n : ℂ)) t‖ ≤
      1408 * J * (N : ℝ) ^ (66741 / 100000 : ℝ) * Real.log (N : ℝ) ^ 2 := by
  have hNpos : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hDpos : 0 < D := by
    exact_mod_cast (Real.rpow_pos_of_pos hNr (3326 / 10000 : ℝ)).trans_le hD
  let K := N / D
  let C := J * (N : ℝ) ^ (1 / 100000 : ℝ)
  let W := 2 * Real.log (N : ℝ)
  let m := fun d : ℤ => min (2 * D) (N / d.toNat + 1) - D
  obtain ⟨q, r, hqR, hqQ, _, hc, herr, hsq⟩ := minor_reduced_approximation hNpos ht htminor
  have hq : 0 < q := by omega
  have hcZ : IsCoprime (r : ℤ) (q : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast]
    exact hc
  have happ : |t - ((r : ℤ) : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 := by
    simpa only [Int.cast_natCast] using herr.trans hsq
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hK : (K : ℝ) ≤ (N : ℝ) ^ (6674 / 10000 : ℝ) :=
    HeathBrown.typeI_complement_bound N D K hNpos hD
      (by simpa only [mul_comm] using Nat.div_mul_le_self N D)
  obtain ⟨hq₁, hq₂⟩ := denominator_bounds hN hqR hqQ
  have hScalar := HeathBrown.typeI_scalar_at_cutoff N K q hN hq hK hq₁ hq₂
  have hAbel := HeathBrown.typeI_box_bound t (r : ℤ) q hq hcZ happ N K C W hC hW
    (fun d => a d.toNat) (fun _ => (D : ℝ)) m (fun _ j => w (D + j))
  have hterm (d : ℤ) (hd : d ∈ Icc 1 (K : ℤ)) :
      ‖a d.toNat‖ ≤ C ∧ (m d : ℝ) ≤ (N : ℝ) / d ∧
        Monotone (fun j : ℕ => w (D + j)) ∧
        (∀ j : ℕ, 0 ≤ w (D + j)) ∧ w (D + (m d - 1)) ≤ W := by
    obtain ⟨hdl, hdu⟩ := mem_Icc.mp hd
    have hdN : (d.toNat : ℤ) = d := Int.toNat_of_nonneg (by omega)
    have hk : d.toNat ∈ Icc 1 K := by
      exact mem_Icc.mpr ⟨by exact_mod_cast (show (1 : ℤ) ≤ (d.toNat : ℤ) from hdN ▸ hdl),
        by exact_mod_cast (show (d.toNat : ℤ) ≤ (K : ℤ) from hdN ▸ hdu)⟩
    have hdpos : (0 : ℝ) < d := by exact_mod_cast (show (0 : ℤ) < d by omega)
    obtain ⟨hcap, hlast⟩ := window_lengths hDpos hk
    refine ⟨ha _ hk, (le_div_iff₀ hdpos).mpr ?_, ?_, fun j => hw0 _ (by omega),
      hwN _ (mem_Icc.mpr ⟨by omega, hlast⟩)⟩
    · have hm : m d * d.toNat ≤ N :=
        (Nat.mul_le_mul_right _ hcap).trans (Nat.div_mul_le_self N d.toNat)
      rw [← hdN, Int.cast_natCast]
      exact_mod_cast hm
    · intro i j hij
      exact hw (by simp; omega) (by simp; omega) (by omega)
  have hreindex :
      slotSum N D a (fun n => (w n : ℂ)) t =
        ∑ d ∈ Icc 1 (K : ℤ), a d.toNat * ∑ j ∈ range (m d),
          w (D + j) • MinorScalar.RealPhase.phase ((t * d) * ((D : ℝ) + j)) := by
    unfold slotSum
    rw [sum_Icc_to_int]
    apply sum_congr rfl
    intro d hd
    have hh : (d.toNat : ℤ) = d := Int.toNat_of_nonneg (by have := (mem_Icc.mp hd).1; omega)
    apply congrArg (fun u : ℂ => a d.toNat * u)
    rw [cutoffWindow_translate]
    apply sum_congr rfl
    intro j _
    have harg : (((d.toNat * (D + j) : ℕ) : ℝ) * t) = (t * (d : ℝ)) * ((D : ℝ) + j) := by
      rw [Nat.cast_mul, Nat.cast_add, show (d.toNat : ℝ) = (d : ℝ) by exact_mod_cast hh]
      ring
    rw [Complex.real_smul, harg, e, MinorScalar.RealPhase.phase, mul_comm Complex.I _]
  rw [hreindex]
  calc
    _ ≤ (C * (2 * W)) * MinorScalar.RealTypeI.hyperbolicCost (N : ℝ) K q := hAbel hterm
    _ ≤ (C * (2 * W)) * (352 * (N : ℝ) ^ (6674 / 10000 : ℝ) * Real.log (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hScalar (by positivity)
    _ = _ := by
      rw [show (66741 / 100000 : ℝ) = 1 / 100000 + 6674 / 10000 by norm_num,
        Real.rpow_add hNr]
      dsimp [C, W]
      ring

/-- The two smooth Heath–Brown slots share the same pointwise minor-arc bound. -/
theorem typeI_slot_bound
    {N D : ℕ} (hN : 2 ≤ N) (hD : (N : ℝ) ^ (3326 / 10000 : ℝ) ≤ D)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (htminor : t ∉ major N)
    {J : ℝ} (hJ : 0 ≤ J) (a w : ℕ → ℂ)
    (ha : ∀ k ∈ Icc 1 (N / D), ‖a k‖ ≤ J * (N : ℝ) ^ (1 / 100000 : ℝ))
    (hw : w = (fun _ => 1) ∨ w = (fun n : ℕ => (Real.log (n : ℝ) : ℂ))) :
    ‖slotSum N D a w t‖ ≤
      1408 * J * (N : ℝ) ^ (66741 / 100000 : ℝ) * Real.log (N : ℝ) ^ 2 := by
  rcases hw with rfl | rfl
  · simpa only [Complex.ofReal_one] using
      (typeI_slot_bound_of_monotone hN hD ht htminor hJ a (fun _ => 1) ha
        (fun _ _ _ _ _ => le_rfl) (fun _ _ => zero_le_one) (fun _ _ => by
          have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (show (2 : ℝ) ≤ N by exact_mod_cast hN)
          linarith [Real.log_two_gt_d9]))
  · refine typeI_slot_bound_of_monotone hN hD ht htminor hJ a (fun n => Real.log (n : ℝ))
      ha ?_ ?_ ?_
    · intro i hi j _ hij
      have hi' : 1 ≤ i := hi
      exact Real.log_le_log (by exact_mod_cast (by omega : 0 < i)) (by exact_mod_cast hij)
    · intro n hn
      exact Real.log_nonneg (by exact_mod_cast hn)
    · intro n hn
      obtain ⟨hlo, hhi⟩ := mem_Icc.mp hn
      have h := Real.log_le_log
        (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast hhi : (n : ℝ) ≤ N)
      have hnonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg
        (by exact_mod_cast (by omega : 1 ≤ N))
      linarith

/-- Only positive indices contribute, including for the arithmetic zeta weight. -/
theorem slotSum_congr_pos {N D : ℕ} (hD : 0 < D) (a : ℕ → ℂ) {w v : ℕ → ℂ}
    (h : ∀ n : ℕ, 0 < n → w n = v n) : slotSum N D a w = slotSum N D a v := by
  funext t
  unfold slotSum
  apply sum_congr rfl
  intro k _
  apply congrArg (fun u : ℂ => a k * u)
  apply sum_congr rfl
  intro n hn
  rw [h n (hD.trans_le (mem_Ico.mp hn).1)]

theorem typeI_slot_bound_of_pos
    {N D : ℕ} (hN : 2 ≤ N) (hD : (N : ℝ) ^ (3326 / 10000 : ℝ) ≤ D)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (htminor : t ∉ major N)
    {J : ℝ} (hJ : 0 ≤ J) (a w : ℕ → ℂ)
    (ha : ∀ k ∈ Icc 1 (N / D), ‖a k‖ ≤ J * (N : ℝ) ^ (1 / 100000 : ℝ))
    (hw : (∀ n : ℕ, 0 < n → w n = 1) ∨ (∀ n : ℕ, 0 < n → w n = (Real.log (n : ℝ) : ℂ))) :
    ‖slotSum N D a w t‖ ≤
      1408 * J * (N : ℝ) ^ (66741 / 100000 : ℝ) * Real.log (N : ℝ) ^ 2 := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hDpos : 0 < D := by
    exact_mod_cast (Real.rpow_pos_of_pos hNr (3326 / 10000 : ℝ)).trans_le hD
  rcases hw with h | h
  · rw [slotSum_congr_pos hDpos a h]
    exact typeI_slot_bound hN hD ht htminor hJ a _ ha (Or.inl rfl)
  · rw [slotSum_congr_pos hDpos a h]
    exact typeI_slot_bound hN hD ht htminor hJ a _ ha (Or.inr rfl)

theorem small_typeI_slot_energy {G : ℕ → Set ℝ} {D : ℕ → ℕ} {a w : ℕ → ℕ → ℂ} {J : ℝ}
    (hJ : 0 < J) (hG : ∀ N, MeasurableSet (G N)) (hsub : ∀ N, G N ⊆ bad N \ major N)
    (hdata : ∀ᶠ N : ℕ in atTop,
      (N : ℝ) ^ (3326 / 10000 : ℝ) ≤ D N ∧
        (∀ k ∈ Icc 1 (N / D N), ‖a N k‖ ≤ J * (N : ℝ) ^ (1 / 100000 : ℝ)) ∧
        ((∀ n : ℕ, 0 < n → w N n = 1) ∨
          (∀ n : ℕ, 0 < n → w N n = (Real.log (n : ℝ) : ℂ)))) :
    Small (fun N => energy (G N) (slotSum N (D N) (a N) (w N))) := by
  refine small_energy_of_bad_sup hG (fun N _ ht => (hsub N ht).1)
    (fun _ => continuous_slotSum ..) (show 2 * (66741 / 100000 : ℝ) - 67 / 200 < 1 by norm_num)
    (show 0 < 1408 * J by positivity) 2 ?_
  filter_upwards [hdata, eventually_ge_atTop (2 : ℕ)] with N hN hN2
  exact fun t ht htG =>
    typeI_slot_bound_of_pos hN2 hN.1 ht (hsub N htG).2 hJ.le (a N) (w N) hN.2.1 hN.2.2

end LinnikK3Outside.Type1SlotBound
