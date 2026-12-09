import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace Conjectures.Goldbach.LinnikK3GrhModelAndPairEnergy

def cRam (q n : ℕ) : ℤ :=
  Finset.sum (Nat.divisors (Nat.gcd q n))
    (fun d => (d : ℤ) * (ArithmeticFunction.moebius (q / d) : ℤ))

noncomputable def g2 (R n : ℕ) : ℝ :=
  Finset.sum (Finset.Icc 1 R)
    (fun q => ((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) * (cRam q n : ℝ))

noncomputable def f2 (R n : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt n - g2 R n

noncomputable def singTrunc (R n : ℕ) : ℝ :=
  Finset.sum (Finset.Icc 1 R)
    (fun q => (((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ)) ^ 2 * (cRam q n : ℝ))

noncomputable def singFactor (n : ℕ) : ℝ :=
  Finset.prod (n.primeFactors.filter (fun p => 2 < p))
    (fun p => ((p : ℝ) - 1) / ((p : ℝ) - 2))

private lemma abs_intCast_eq (z : ℤ) : |(z : ℝ)| = ((|z| : ℤ) : ℝ) := by
  exact (Int.cast_abs (R := ℝ) (a := z)).symm

/-! ## Section 1: Periodicity counting for congruences -/

lemma card_mod_eq_Icc_bound (X L r : ℕ) (hL : 1 ≤ L) (hr : r < L) :
    |(((Finset.Icc 1 X).filter (fun k => HMod.hMod k L = r)).card : ℝ) - (X : ℝ) / (L : ℝ)| ≤ 1 := by
  have hstep : ∀ a : ℕ,
      (((Finset.Icc (a + 1) (a + L)).filter (fun k => HMod.hMod k L = r)).card) = 1 := by
    intro a
    let k0 : ℕ := a + 1 + HMod.hMod (r + L - HMod.hMod (a + 1) L) L
    have hk0_mem : k0 ∈ (Finset.Icc (a + 1) (a + L)).filter (fun k => HMod.hMod k L = r) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩, ?_⟩
      · have hlt : HMod.hMod (r + L - HMod.hMod (a + 1) L) L < L := Nat.mod_lt _ (by omega)
        omega
      · have h1 : HMod.hMod (a + 1) L < L := Nat.mod_lt _ (by omega)
        have h2 : HMod.hMod (a + 1 + HMod.hMod (r + L - HMod.hMod (a + 1) L) L) L =
            HMod.hMod (HMod.hMod (a + 1) L + (r + L - HMod.hMod (a + 1) L)) L := by
          rw [Nat.add_mod, Nat.mod_mod]
          symm
          rw [Nat.add_mod, Nat.mod_mod]
        rw [show k0 = a + 1 + HMod.hMod (r + L - HMod.hMod (a + 1) L) L from rfl, h2]
        have h3 : HMod.hMod (a + 1) L + (r + L - HMod.hMod (a + 1) L) = r + L := by omega
        rw [h3, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
    refine Finset.card_eq_one.mpr ⟨k0, Finset.eq_singleton_iff_unique_mem.mpr ⟨hk0_mem, ?_⟩⟩
    intro k hk
    have hk_icc := (Finset.mem_filter.mp hk).1
    have hk_mod := (Finset.mem_filter.mp hk).2
    have hk0_icc := (Finset.mem_filter.mp hk0_mem).1
    have hk0_mod := (Finset.mem_filter.mp hk0_mem).2
    have hk_lo := (Finset.mem_Icc.mp hk_icc).1
    have hk_hi := (Finset.mem_Icc.mp hk_icc).2
    have hk0_lo := (Finset.mem_Icc.mp hk0_icc).1
    have hk0_hi := (Finset.mem_Icc.mp hk0_icc).2
    have hdiv_k : k = L * (k / L) + r := by
      have h := (Nat.div_add_mod k L).symm
      rw [hk_mod] at h
      exact h
    have hdiv_k0 : k0 = L * (k0 / L) + r := by
      have h := (Nat.div_add_mod k0 L).symm
      rw [hk0_mod] at h
      exact h
    by_cases hlt : k / L < k0 / L
    · have h1 : k / L + 1 ≤ k0 / L := by omega
      have h2 : L * (k / L) + L ≤ L * (k0 / L) := by
        calc L * (k / L) + L = L * (k / L + 1) := by ring
          _ ≤ L * (k0 / L) := Nat.mul_le_mul_left L h1
      omega
    · by_cases hgt : k0 / L < k / L
      · have h1 : k0 / L + 1 ≤ k / L := by omega
        have h2 : L * (k0 / L) + L ≤ L * (k / L) := by
          calc L * (k0 / L) + L = L * (k0 / L + 1) := by ring
            _ ≤ L * (k / L) := Nat.mul_le_mul_left L h1
        omega
      · have heq : k / L = k0 / L := by omega
        rw [hdiv_k, hdiv_k0, heq]
  have hfull : ∀ q : ℕ,
      (((Finset.Icc 1 (q * L)).filter (fun k => HMod.hMod k L = r)).card) = q := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      have hsplit : Finset.Icc 1 ((q + 1) * L) =
          Finset.Icc 1 (q * L) ∪ Finset.Icc (q * L + 1) (q * L + L) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_union]
        have hmul : (q + 1) * L = q * L + L := by ring
        omega
      have hdisj : Disjoint (Finset.Icc 1 (q * L)) (Finset.Icc (q * L + 1) (q * L + L)) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        have := (Finset.mem_Icc.mp hk1).2
        have := (Finset.mem_Icc.mp hk2).1
        omega
      rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint
        (Finset.disjoint_filter_filter hdisj), ih, hstep (q * L)]
  set q := X / L
  set s := HMod.hMod X L
  have hXeq : X = q * L + s := by
    have h : L * q + s = X := Nat.div_add_mod X L
    have hcomm : L * q = q * L := Nat.mul_comm L q
    linarith
  have hs_lt : s < L := Nat.mod_lt X (by omega)
  have hle_lo : q ≤ ((Finset.Icc 1 X).filter (fun k => HMod.hMod k L = r)).card := by
    rw [← hfull q]
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right (by omega)))
  have hle_hi : ((Finset.Icc 1 X).filter (fun k => HMod.hMod k L = r)).card ≤ q + 1 := by
    have hsub : Finset.Icc 1 X ⊆ Finset.Icc 1 ((q + 1) * L) :=
      Finset.Icc_subset_Icc_right (by nlinarith)
    have hcard := Finset.card_le_card (Finset.filter_subset_filter (fun k => HMod.hMod k L = r) hsub)
    rw [hfull (q + 1)] at hcard
    exact hcard
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hq_le : (q : ℝ) ≤ (X : ℝ) / (L : ℝ) := by
    rw [le_div_iff₀ hLpos]
    exact_mod_cast (show q * L ≤ X by omega)
  have hX_le : (X : ℝ) / (L : ℝ) ≤ (q : ℝ) + 1 := by
    rw [div_le_iff₀ hLpos]
    have h1 : X ≤ (q + 1) * L := by nlinarith
    have h2 : (X : ℝ) ≤ ((q + 1 : ℕ) : ℝ) * (L : ℝ) := by exact_mod_cast h1
    push_cast at h2
    linarith
  have hlo_r : (q : ℝ) ≤ (((Finset.Icc 1 X).filter (fun k => HMod.hMod k L = r)).card : ℝ) := by
    exact_mod_cast hle_lo
  have hhi_r : (((Finset.Icc 1 X).filter (fun k => HMod.hMod k L = r)).card : ℝ) ≤ (q : ℝ) + 1 := by
    exact_mod_cast hle_hi
  rw [abs_le]
  constructor <;> linarith

lemma card_two_div_sub (X M d₁ d₂ : ℕ) (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (hXM : X ≤ M) :
    |(((Finset.Icc 1 X).filter (fun k => d₁ ∣ k ∧ d₂ ∣ (M - k))).card : ℝ) -
      (X : ℝ) * (if Nat.gcd d₁ d₂ ∣ M then (Nat.gcd d₁ d₂ : ℝ) / ((d₁ : ℝ) * (d₂ : ℝ)) else 0)| ≤ 1 := by
  by_cases hg : Nat.gcd d₁ d₂ ∣ M
  · simp only [hg, ↓reduceIte]
    set g := Nat.gcd d₁ d₂
    set L := Nat.lcm d₁ d₂
    have hLpos : 1 ≤ L := Nat.succ_le_of_lt (Nat.lcm_pos (by omega) (by omega))
    have hgl : g * L = d₁ * d₂ := Nat.gcd_mul_lcm d₁ d₂
    have hfrac : (g : ℝ) / ((d₁ : ℝ) * (d₂ : ℝ)) = 1 / (L : ℝ) := by
      have hg0 : (g : ℝ) ≠ 0 := by exact_mod_cast (Nat.gcd_pos_of_pos_left d₂ (by omega)).ne'
      have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
      have hd10 : (d₁ : ℝ) ≠ 0 := by exact_mod_cast (by omega : d₁ ≠ 0)
      have hd20 : (d₂ : ℝ) ≠ 0 := by exact_mod_cast (by omega : d₂ ≠ 0)
      have hglr : (g : ℝ) * (L : ℝ) = (d₁ : ℝ) * (d₂ : ℝ) := by exact_mod_cast hgl
      field_simp
      linarith
    rw [hfrac, mul_one_div]
    rcases hg with ⟨t, ht⟩
    let k0 : ℤ := (d₁ : ℤ) * Nat.gcdA d₁ d₂ * (t : ℤ)
    let r : ℕ := (HMod.hMod k0 (L : ℤ)).toNat
    have hL_zpos : (0 : ℤ) < (L : ℤ) := by exact_mod_cast (by omega : 0 < L)
    have hr_lt : r < L := by
      have h1 : 0 ≤ HMod.hMod k0 (L : ℤ) := Int.emod_nonneg k0 hL_zpos.ne'
      have h2 : HMod.hMod k0 (L : ℤ) < (L : ℤ) := Int.emod_lt_of_pos k0 hL_zpos
      omega
    have hr_cast : (r : ℤ) = HMod.hMod k0 (L : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg k0 hL_zpos.ne')
    have hL_dvd_r : (L : ℤ) ∣ (r : ℤ) - k0 := by
      rw [hr_cast]
      refine ⟨-(k0 / (L : ℤ)), ?_⟩
      have h := Int.emod_add_mul_ediv k0 (L : ℤ)
      linarith
    have hd1_L : (d₁ : ℤ) ∣ (L : ℤ) := by exact_mod_cast Nat.dvd_lcm_left d₁ d₂
    have hd2_L : (d₂ : ℤ) ∣ (L : ℤ) := by exact_mod_cast Nat.dvd_lcm_right d₁ d₂
    have hd1_r : (d₁ : ℤ) ∣ (r : ℤ) := by
      have hk0 : (d₁ : ℤ) ∣ k0 := ⟨Nat.gcdA d₁ d₂ * (t : ℤ), by dsimp [k0]; ring⟩
      have hsub : (d₁ : ℤ) ∣ (r : ℤ) - k0 := dvd_trans hd1_L hL_dvd_r
      have := dvd_add hsub hk0
      simpa using this
    have hd2_Mr : (d₂ : ℤ) ∣ (M : ℤ) - (r : ℤ) := by
      have hbez : (g : ℤ) = (d₁ : ℤ) * Nat.gcdA d₁ d₂ + (d₂ : ℤ) * Nat.gcdB d₁ d₂ :=
        Nat.gcd_eq_gcd_ab d₁ d₂
      have hMk0 : (M : ℤ) - k0 = (d₂ : ℤ) * (Nat.gcdB d₁ d₂ * (t : ℤ)) := by
        have hMt : (M : ℤ) = (g : ℤ) * (t : ℤ) := by exact_mod_cast ht
        rw [hMt, hbez]
        dsimp [k0]
        ring
      have h1 : (d₂ : ℤ) ∣ (M : ℤ) - k0 := ⟨Nat.gcdB d₁ d₂ * (t : ℤ), hMk0⟩
      have h2 : (d₂ : ℤ) ∣ (r : ℤ) - k0 := dvd_trans hd2_L hL_dvd_r
      have h3 := dvd_sub h1 h2
      simpa using h3
    have hfilt_eq :
        (Finset.Icc 1 X).filter (fun k => d₁ ∣ k ∧ d₂ ∣ (M - k)) =
        (Finset.Icc 1 X).filter (fun k => HMod.hMod k L = r) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine and_congr_right fun hk => ?_
      have hkM : k ≤ M := hk.2.trans hXM
      constructor
      · rintro ⟨h1, h2⟩
        have h1z : (d₁ : ℤ) ∣ (k : ℤ) - (r : ℤ) := dvd_sub (by exact_mod_cast h1) hd1_r
        have h2z : (d₂ : ℤ) ∣ (k : ℤ) - (r : ℤ) := by
          have h2' : (d₂ : ℤ) ∣ (M : ℤ) - (k : ℤ) := by
            have : ((M - k : ℕ) : ℤ) = (M : ℤ) - (k : ℤ) := Int.ofNat_sub hkM
            rw [← this]
            exact_mod_cast h2
          have hsub := dvd_sub hd2_Mr h2'
          simpa using hsub
        have hLz : (L : ℤ) ∣ (k : ℤ) - (r : ℤ) := by
          have hnat : L ∣ ((k : ℤ) - (r : ℤ)).natAbs :=
            Nat.lcm_dvd (Int.natCast_dvd.mp h1z) (Int.natCast_dvd.mp h2z)
          exact Int.natCast_dvd.mpr hnat
        rcases hLz with ⟨m, hm⟩
        have hmodz : HMod.hMod (k : ℤ) (L : ℤ) = (r : ℤ) := by
          have hkr : (k : ℤ) = (r : ℤ) + (L : ℤ) * m := by linarith
          rw [hkr, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
        have hnat_cast : ((HMod.hMod k L : ℕ) : ℤ) = (r : ℤ) := by
          simpa [Int.natCast_emod] using hmodz
        exact_mod_cast hnat_cast
      · intro hmod
        have hLz : (L : ℤ) ∣ (k : ℤ) - (r : ℤ) := by
          refine ⟨(k / L : ℕ), ?_⟩
          have h := Nat.div_add_mod k L
          have hz : (L : ℤ) * (k / L : ℕ) + (HMod.hMod k L : ℤ) = (k : ℤ) := by exact_mod_cast h
          rw [hmod] at hz
          linarith
        have h1z : (d₁ : ℤ) ∣ (k : ℤ) := by
          have := dvd_add (dvd_trans hd1_L hLz) hd1_r
          simpa using this
        have h2z : (d₂ : ℤ) ∣ (M : ℤ) - (k : ℤ) := by
          have := dvd_sub hd2_Mr (dvd_trans hd2_L hLz)
          simpa using this
        refine ⟨Int.natCast_dvd_natCast.mp h1z, ?_⟩
        have hsub : ((M - k : ℕ) : ℤ) = (M : ℤ) - (k : ℤ) := Int.ofNat_sub hkM
        rw [← hsub] at h2z
        exact Int.natCast_dvd_natCast.mp h2z
    rw [hfilt_eq]
    exact card_mod_eq_Icc_bound X L r hLpos hr_lt
  · simp only [hg, ↓reduceIte, mul_zero, sub_zero]
    have hempty : (Finset.Icc 1 X).filter (fun k => d₁ ∣ k ∧ d₂ ∣ (M - k)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro k hk ⟨h1, h2⟩
      have hkM : k ≤ M := (Finset.mem_Icc.mp hk).2.trans hXM
      have hg1 : Nat.gcd d₁ d₂ ∣ k := dvd_trans (Nat.gcd_dvd_left d₁ d₂) h1
      have hg2 : Nat.gcd d₁ d₂ ∣ M - k := dvd_trans (Nat.gcd_dvd_right d₁ d₂) h2
      have hsum := dvd_add hg1 hg2
      rw [Nat.add_sub_of_le hkM] at hsum
      exact hg hsum
    rw [hempty, Finset.card_empty]
    norm_num

lemma card_two_div_add (X h d₁ d₂ : ℕ) (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) :
    |(((Finset.Icc 1 X).filter (fun k => d₁ ∣ k ∧ d₂ ∣ (k + h))).card : ℝ) -
      (X : ℝ) * (if Nat.gcd d₁ d₂ ∣ h then (Nat.gcd d₁ d₂ : ℝ) / ((d₁ : ℝ) * (d₂ : ℝ)) else 0)| ≤ 1 := by
  by_cases hg : Nat.gcd d₁ d₂ ∣ h
  · simp only [hg, ↓reduceIte]
    set g := Nat.gcd d₁ d₂
    set L := Nat.lcm d₁ d₂
    have hLpos : 1 ≤ L := Nat.succ_le_of_lt (Nat.lcm_pos (by omega) (by omega))
    have hgl : g * L = d₁ * d₂ := Nat.gcd_mul_lcm d₁ d₂
    have hfrac : (g : ℝ) / ((d₁ : ℝ) * (d₂ : ℝ)) = 1 / (L : ℝ) := by
      have hg0 : (g : ℝ) ≠ 0 := by exact_mod_cast (Nat.gcd_pos_of_pos_left d₂ (by omega)).ne'
      have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
      have hd10 : (d₁ : ℝ) ≠ 0 := by exact_mod_cast (by omega : d₁ ≠ 0)
      have hd20 : (d₂ : ℝ) ≠ 0 := by exact_mod_cast (by omega : d₂ ≠ 0)
      have hglr : (g : ℝ) * (L : ℝ) = (d₁ : ℝ) * (d₂ : ℝ) := by exact_mod_cast hgl
      field_simp
      linarith
    rw [hfrac, mul_one_div]
    rcases hg with ⟨t, ht⟩
    let k0 : ℤ := -((d₁ : ℤ) * Nat.gcdA d₁ d₂ * (t : ℤ))
    let r : ℕ := (HMod.hMod k0 (L : ℤ)).toNat
    have hL_zpos : (0 : ℤ) < (L : ℤ) := by exact_mod_cast (by omega : 0 < L)
    have hr_lt : r < L := by
      have h1 : 0 ≤ HMod.hMod k0 (L : ℤ) := Int.emod_nonneg k0 hL_zpos.ne'
      have h2 : HMod.hMod k0 (L : ℤ) < (L : ℤ) := Int.emod_lt_of_pos k0 hL_zpos
      omega
    have hr_cast : (r : ℤ) = HMod.hMod k0 (L : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg k0 hL_zpos.ne')
    have hL_dvd_r : (L : ℤ) ∣ (r : ℤ) - k0 := by
      rw [hr_cast]
      refine ⟨-(k0 / (L : ℤ)), ?_⟩
      have h := Int.emod_add_mul_ediv k0 (L : ℤ)
      linarith
    have hd1_L : (d₁ : ℤ) ∣ (L : ℤ) := by exact_mod_cast Nat.dvd_lcm_left d₁ d₂
    have hd2_L : (d₂ : ℤ) ∣ (L : ℤ) := by exact_mod_cast Nat.dvd_lcm_right d₁ d₂
    have hd1_r : (d₁ : ℤ) ∣ (r : ℤ) := by
      have hk0 : (d₁ : ℤ) ∣ k0 := ⟨-(Nat.gcdA d₁ d₂ * (t : ℤ)), by dsimp [k0]; ring⟩
      have hsub : (d₁ : ℤ) ∣ (r : ℤ) - k0 := dvd_trans hd1_L hL_dvd_r
      have := dvd_add hsub hk0
      simpa using this
    have hd2_hr : (d₂ : ℤ) ∣ (r : ℤ) + (h : ℤ) := by
      have hbez : (g : ℤ) = (d₁ : ℤ) * Nat.gcdA d₁ d₂ + (d₂ : ℤ) * Nat.gcdB d₁ d₂ :=
        Nat.gcd_eq_gcd_ab d₁ d₂
      have hk0h : k0 + (h : ℤ) = (d₂ : ℤ) * (Nat.gcdB d₁ d₂ * (t : ℤ)) := by
        have hht : (h : ℤ) = (g : ℤ) * (t : ℤ) := by exact_mod_cast ht
        rw [hht, hbez]
        dsimp [k0]
        ring
      have h1 : (d₂ : ℤ) ∣ k0 + (h : ℤ) := ⟨Nat.gcdB d₁ d₂ * (t : ℤ), hk0h⟩
      have h2 : (d₂ : ℤ) ∣ (r : ℤ) - k0 := dvd_trans hd2_L hL_dvd_r
      have h3 := dvd_add h2 h1
      have h4 : (r : ℤ) - k0 + (k0 + (h : ℤ)) = (r : ℤ) + (h : ℤ) := by ring
      rwa [h4] at h3
    have hfilt_eq :
        (Finset.Icc 1 X).filter (fun k => d₁ ∣ k ∧ d₂ ∣ (k + h)) =
        (Finset.Icc 1 X).filter (fun k => HMod.hMod k L = r) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine and_congr_right fun _ => ?_
      constructor
      · rintro ⟨h1, h2⟩
        have h1z : (d₁ : ℤ) ∣ (k : ℤ) - (r : ℤ) := dvd_sub (by exact_mod_cast h1) hd1_r
        have h2z : (d₂ : ℤ) ∣ (k : ℤ) - (r : ℤ) := by
          have h2' : (d₂ : ℤ) ∣ (k : ℤ) + (h : ℤ) := by exact_mod_cast h2
          have hsub := dvd_sub h2' hd2_hr
          have h4 : (k : ℤ) + (h : ℤ) - ((r : ℤ) + (h : ℤ)) = (k : ℤ) - (r : ℤ) := by ring
          rwa [h4] at hsub
        have hLz : (L : ℤ) ∣ (k : ℤ) - (r : ℤ) := by
          have hnat : L ∣ ((k : ℤ) - (r : ℤ)).natAbs :=
            Nat.lcm_dvd (Int.natCast_dvd.mp h1z) (Int.natCast_dvd.mp h2z)
          exact Int.natCast_dvd.mpr hnat
        rcases hLz with ⟨m, hm⟩
        have hmodz : HMod.hMod (k : ℤ) (L : ℤ) = (r : ℤ) := by
          have hkr : (k : ℤ) = (r : ℤ) + (L : ℤ) * m := by linarith
          rw [hkr, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
        have hnat_cast : ((HMod.hMod k L : ℕ) : ℤ) = (r : ℤ) := by
          simpa [Int.natCast_emod] using hmodz
        exact_mod_cast hnat_cast
      · intro hmod
        have hLz : (L : ℤ) ∣ (k : ℤ) - (r : ℤ) := by
          refine ⟨(k / L : ℕ), ?_⟩
          have h := Nat.div_add_mod k L
          have hz : (L : ℤ) * (k / L : ℕ) + (HMod.hMod k L : ℤ) = (k : ℤ) := by exact_mod_cast h
          rw [hmod] at hz
          linarith
        have h1z : (d₁ : ℤ) ∣ (k : ℤ) := by
          have := dvd_add (dvd_trans hd1_L hLz) hd1_r
          simpa using this
        have h2z : (d₂ : ℤ) ∣ (k : ℤ) + (h : ℤ) := by
          have h3 := dvd_add (dvd_trans hd2_L hLz) hd2_hr
          have h4 : (k : ℤ) - (r : ℤ) + ((r : ℤ) + (h : ℤ)) = (k : ℤ) + (h : ℤ) := by ring
          rwa [h4] at h3
        exact ⟨Int.natCast_dvd_natCast.mp h1z, by exact_mod_cast h2z⟩
    rw [hfilt_eq]
    exact card_mod_eq_Icc_bound X L r hLpos hr_lt
  · simp only [hg, ↓reduceIte, mul_zero, sub_zero]
    have hempty : (Finset.Icc 1 X).filter (fun k => d₁ ∣ k ∧ d₂ ∣ (k + h)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro k _ ⟨h1, h2⟩
      have hg1 : Nat.gcd d₁ d₂ ∣ k := dvd_trans (Nat.gcd_dvd_left d₁ d₂) h1
      have hg2 : Nat.gcd d₁ d₂ ∣ k + h := dvd_trans (Nat.gcd_dvd_right d₁ d₂) h2
      exact hg ((Nat.dvd_add_right hg1).mp hg2)
    rw [hempty, Finset.card_empty]
    norm_num

/-! ## Section 2: Squarefree Ramanujan identities (pure prime peeling) -/

lemma cRam_eq_sum_divisors {q : ℕ} (hq : q ≠ 0) (n : ℕ) :
    cRam q n = Finset.sum q.divisors
      (fun d => if d ∣ n then (d : ℤ) * (ArithmeticFunction.moebius (q / d) : ℤ) else 0) := by
  unfold cRam
  rw [← Finset.sum_filter]
  congr 1
  ext d
  simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff]
  constructor
  · rintro ⟨⟨hdq, hdn⟩, _⟩
    exact ⟨⟨hdq, hq⟩, hdn⟩
  · rintro ⟨⟨hdq, _⟩, hdn⟩
    have hgcd0 : Nat.gcd q n ≠ 0 := by
      intro h0
      exact hq (Nat.gcd_eq_zero_iff.mp h0).1
    exact ⟨⟨hdq, hdn⟩, hgcd0⟩

lemma cRam_one (n : ℕ) : cRam 1 n = 1 := by
  unfold cRam
  simp

lemma divisors_prime_mul {p q : ℕ} (hp : p.Prime) (hpq : ¬ p ∣ q) (hq : q ≠ 0) :
    (p * q).divisors = q.divisors ∪ q.divisors.image (p * ·) := by
  ext d
  simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
  have hpq0 : p * q ≠ 0 := mul_ne_zero hp.ne_zero hq
  constructor
  · rintro ⟨hd, _⟩
    by_cases hpd : p ∣ d
    · rcases hpd with ⟨r, rfl⟩
      right
      refine ⟨r, ⟨?_, hq⟩, rfl⟩
      exact (mul_dvd_mul_iff_left hp.ne_zero).mp hd
    · left
      refine ⟨?_, hq⟩
      exact (hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left hd
  · rintro (⟨hd, _⟩ | ⟨r, ⟨hr, _⟩, rfl⟩)
    · exact ⟨dvd_mul_of_dvd_right hd p, hpq0⟩
    · exact ⟨mul_dvd_mul_left p hr, hpq0⟩

lemma divisors_prime_mul_disjoint {p q : ℕ} (hpq : ¬ p ∣ q) :
    Disjoint q.divisors (q.divisors.image (p * ·)) := by
  rw [Finset.disjoint_left]
  intro d hd1 hd2
  rcases Finset.mem_image.mp hd2 with ⟨r, _, rfl⟩
  exact hpq (dvd_trans (dvd_mul_right p r) (Nat.mem_divisors.mp hd1).1)

lemma cRam_prime_mul {p q : ℕ} (hp : p.Prime) (hpq : ¬ p ∣ q) (hq : q ≠ 0) (n : ℕ) :
    cRam (p * q) n = (if p ∣ n then (p : ℤ) - 1 else -1) * cRam q n := by
  rw [cRam_eq_sum_divisors (mul_ne_zero hp.ne_zero hq), cRam_eq_sum_divisors hq,
    divisors_prime_mul hp hpq hq,
    Finset.sum_union (divisors_prime_mul_disjoint hpq),
    Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp.pos h)]
  have hcop_div : ∀ r ∈ q.divisors, Nat.Coprime p (q / r) := fun r hr =>
    hp.coprime_iff_not_dvd.mpr fun h => hpq (dvd_trans h (Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hr).1))
  have h1 : ∑ r ∈ q.divisors,
      (if r ∣ n then (r : ℤ) * (ArithmeticFunction.moebius (p * q / r) : ℤ) else 0) =
      - ∑ r ∈ q.divisors,
        (if r ∣ n then (r : ℤ) * (ArithmeticFunction.moebius (q / r) : ℤ) else 0) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrq : r ∣ q := (Nat.mem_divisors.mp hr).1
    have hdiv : p * q / r = p * (q / r) := Nat.mul_div_assoc p hrq
    rw [hdiv, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (hcop_div r hr),
      ArithmeticFunction.moebius_apply_prime hp]
    split_ifs <;> ring
  have h2 : ∑ r ∈ q.divisors,
      (if p * r ∣ n then ((p * r : ℕ) : ℤ) * (ArithmeticFunction.moebius (p * q / (p * r)) : ℤ) else 0) =
      (if p ∣ n then (p : ℤ) else 0) * ∑ r ∈ q.divisors,
        (if r ∣ n then (r : ℤ) * (ArithmeticFunction.moebius (q / r) : ℤ) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hdiv : p * q / (p * r) = q / r := Nat.mul_div_mul_left q r hp.pos
    have hcop_pr : Nat.Coprime p r :=
      hp.coprime_iff_not_dvd.mpr fun h => hpq (dvd_trans h (Nat.mem_divisors.mp hr).1)
    have hiff : p * r ∣ n ↔ p ∣ n ∧ r ∣ n :=
      ⟨fun h => ⟨dvd_trans (dvd_mul_right p r) h, dvd_trans (dvd_mul_left r p) h⟩,
        fun ⟨h1, h2⟩ => hcop_pr.mul_dvd_of_dvd_of_dvd h1 h2⟩
    rw [hdiv]
    by_cases hpn : p ∣ n <;> by_cases hrn : r ∣ n
    · have hprn : p * r ∣ n := hiff.mpr ⟨hpn, hrn⟩
      simp only [hpn, hrn, hprn, ↓reduceIte, Nat.cast_mul]
      ring
    · have hprn : ¬ p * r ∣ n := fun h => hrn (hiff.mp h).2
      simp only [hpn, hrn, hprn, ↓reduceIte, mul_zero]
    · have hprn : ¬ p * r ∣ n := fun h => hpn (hiff.mp h).1
      simp only [hpn, hrn, hprn, ↓reduceIte, zero_mul]
    · have hprn : ¬ p * r ∣ n := fun h => hpn (hiff.mp h).1
      simp only [hpn, hrn, hprn, ↓reduceIte, zero_mul]
  rw [h1, h2]
  split_ifs <;> ring

lemma squarefree_peel {q : ℕ} (hq : Squarefree q) (hq1 : 1 < q) :
    ∃ p r : ℕ, p.Prime ∧ ¬ p ∣ r ∧ Squarefree r ∧ r ≠ 0 ∧ r < q ∧ q = p * r := by
  have hq0 : q ≠ 0 := hq.ne_zero
  set p := q.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpdvd : p ∣ q := Nat.minFac_dvd q
  rcases hpdvd with ⟨r, hr⟩
  have hr0 : r ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hr
    exact hq0 hr
  have hpr : ¬ p ∣ r := by
    intro h
    rcases h with ⟨k, rfl⟩
    have hsq : p * p ∣ q := ⟨k, by rw [hr]; ring⟩
    exact hp.ne_one (Nat.isUnit_iff.mp (hq p hsq))
  have hsr : Squarefree r := hq.squarefree_of_dvd ⟨p, by rw [hr, mul_comm]⟩
  have hrlt : r < q := by
    have hp2 : 2 ≤ p := hp.two_le
    nlinarith
  exact ⟨p, r, hp, hpr, hsr, hr0, hrlt, hr⟩

lemma cRam_eq_prod_of_squarefree {q : ℕ} (hq : Squarefree q) (n : ℕ) :
    cRam q n = Finset.prod q.primeFactors (fun p => if p ∣ n then (p : ℤ) - 1 else -1) := by
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    by_cases hq1 : q = 1
    · subst hq1; simp [cRam_one]
    · have hqgt : 1 < q := by
        have := hq.ne_zero
        omega
      obtain ⟨p, r, hp, hpr, hsr, hr0, hrlt, hqeq⟩ := squarefree_peel hq hqgt
      subst hqeq
      rw [cRam_prime_mul hp hpr hr0, ih r hrlt hsr]
      have hpf : (p * r).primeFactors = insert p r.primeFactors := by
        ext x
        simp only [Nat.mem_primeFactors, Finset.mem_insert, mul_ne_zero_iff, ne_eq]
        constructor
        · rintro ⟨hx, hxdvd, _, _⟩
          rcases hx.dvd_mul.mp hxdvd with hxp | hxr
          · left; exact (hp.eq_one_or_self_of_dvd x hxp).resolve_left hx.ne_one
          · right; exact ⟨hx, hxr, hr0⟩
        · rintro (hxp | ⟨hx, hxr, _⟩)
          · rw [hxp]; exact ⟨hp, dvd_mul_right p r, hp.ne_zero, hr0⟩
          · exact ⟨hx, dvd_mul_of_dvd_right hxr p, hp.ne_zero, hr0⟩
      have hpnot : p ∉ r.primeFactors := by
        intro hmem
        exact hpr (Nat.mem_primeFactors.mp hmem).2.1
      rw [hpf, Finset.prod_insert hpnot]

lemma squarefree_ker_sum_fixed {q d : ℕ} (hq : Squarefree q) (hd : 1 ≤ d) (M : ℕ) :
    Finset.sum q.divisors
      (fun d₂ => ((ArithmeticFunction.moebius (q / d₂) : ℤ) : ℝ) *
        (if Nat.gcd d₂ d ∣ M then (Nat.gcd d₂ d : ℝ) else 0)) =
    if q ∣ d then (cRam q M : ℝ) else 0 := by
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    by_cases hq1 : q = 1
    · subst hq1
      simp [cRam_one]
    · have hqgt : 1 < q := by
        have := hq.ne_zero
        omega
      obtain ⟨p, r, hp, hpr, hsr, hr0, hrlt, hqeq⟩ := squarefree_peel hq hqgt
      subst hqeq
      rw [divisors_prime_mul hp hpr hr0,
        Finset.sum_union (divisors_prime_mul_disjoint hpr),
        Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp.pos h)]
      have hcop_div : ∀ a ∈ r.divisors, Nat.Coprime p (r / a) := fun a ha =>
        hp.coprime_iff_not_dvd.mpr fun h => hpr (dvd_trans h (Nat.div_dvd_of_dvd (Nat.mem_divisors.mp ha).1))
      have h1 : ∑ a ∈ r.divisors,
          ((ArithmeticFunction.moebius (p * r / a) : ℤ) : ℝ) *
            (if Nat.gcd a d ∣ M then (Nat.gcd a d : ℝ) else 0) =
          - ∑ a ∈ r.divisors,
            ((ArithmeticFunction.moebius (r / a) : ℤ) : ℝ) *
              (if Nat.gcd a d ∣ M then (Nat.gcd a d : ℝ) else 0) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a ha => ?_
        have har : a ∣ r := (Nat.mem_divisors.mp ha).1
        rw [Nat.mul_div_assoc p har,
          ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (hcop_div a ha),
          ArithmeticFunction.moebius_apply_prime hp]
        push_cast
        ring
      by_cases hpd : p ∣ d
      · have h2 : ∑ a ∈ r.divisors,
            ((ArithmeticFunction.moebius (p * r / (p * a)) : ℤ) : ℝ) *
              (if Nat.gcd (p * a) d ∣ M then (Nat.gcd (p * a) d : ℝ) else 0) =
            (if p ∣ M then (p : ℝ) else 0) * ∑ a ∈ r.divisors,
              ((ArithmeticFunction.moebius (r / a) : ℤ) : ℝ) *
                (if Nat.gcd a d ∣ M then (Nat.gcd a d : ℝ) else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a ha => ?_
          rw [Nat.mul_div_mul_left r a hp.pos]
          have hcop_pa : Nat.Coprime p a :=
            hp.coprime_iff_not_dvd.mpr fun h => hpr (dvd_trans h (Nat.mem_divisors.mp ha).1)
          have hgcd_eq : Nat.gcd (p * a) d = p * Nat.gcd a d := by
            rcases hpd with ⟨d', rfl⟩
            rw [Nat.gcd_mul_left p a d', Nat.gcd_comm a (p * d'), hcop_pa.gcd_mul_left_cancel d', Nat.gcd_comm]
          have hcop_pg : Nat.Coprime p (Nat.gcd a d) :=
            hp.coprime_iff_not_dvd.mpr fun h => hpr (dvd_trans (dvd_trans h (Nat.gcd_dvd_left a d))
              (Nat.mem_divisors.mp ha).1)
          rw [hgcd_eq]
          have hiff : p * Nat.gcd a d ∣ M ↔ p ∣ M ∧ Nat.gcd a d ∣ M :=
            ⟨fun h => ⟨dvd_trans (dvd_mul_right p _) h, dvd_trans (dvd_mul_left _ p) h⟩,
              fun ⟨ha1, ha2⟩ => hcop_pg.mul_dvd_of_dvd_of_dvd ha1 ha2⟩
          by_cases hpM : p ∣ M <;> by_cases hgM : Nat.gcd a d ∣ M
          · have hpm : p * Nat.gcd a d ∣ M := hiff.mpr ⟨hpM, hgM⟩
            simp only [hpM, hgM, hpm, ↓reduceIte, Nat.cast_mul]
            ring
          · have hpm : ¬ p * Nat.gcd a d ∣ M := fun h => hgM (hiff.mp h).2
            simp only [hpM, hgM, hpm, ↓reduceIte, mul_zero]
          · have hpm : ¬ p * Nat.gcd a d ∣ M := fun h => hpM (hiff.mp h).1
            simp only [hpM, hgM, hpm, ↓reduceIte, mul_zero, zero_mul]
          · have hpm : ¬ p * Nat.gcd a d ∣ M := fun h => hpM (hiff.mp h).1
            simp only [hpM, hgM, hpm, ↓reduceIte, mul_zero, zero_mul]
        rw [h1, h2, ih r hrlt hsr]
        have hcop_pr : Nat.Coprime p r := hp.coprime_iff_not_dvd.mpr hpr
        have hprd_iff : p * r ∣ d ↔ r ∣ d :=
          ⟨fun h => dvd_trans (dvd_mul_left r p) h, fun h => hcop_pr.mul_dvd_of_dvd_of_dvd hpd h⟩
        rw [cRam_prime_mul hp hpr hr0]
        by_cases hrd : r ∣ d
        · have hprd : p * r ∣ d := hprd_iff.mpr hrd
          simp only [hrd, hprd, ↓reduceIte, Int.cast_mul]
          split_ifs <;> push_cast <;> ring
        · have hprd : ¬ p * r ∣ d := fun h => hrd (hprd_iff.mp h)
          simp only [hrd, hprd, ↓reduceIte, mul_zero, neg_zero, add_zero]
      · have hcop_pd : Nat.Coprime p d := hp.coprime_iff_not_dvd.mpr hpd
        have h2 : ∑ a ∈ r.divisors,
            ((ArithmeticFunction.moebius (p * r / (p * a)) : ℤ) : ℝ) *
              (if Nat.gcd (p * a) d ∣ M then (Nat.gcd (p * a) d : ℝ) else 0) =
            ∑ a ∈ r.divisors,
              ((ArithmeticFunction.moebius (r / a) : ℤ) : ℝ) *
                (if Nat.gcd a d ∣ M then (Nat.gcd a d : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Nat.mul_div_mul_left r a hp.pos, hcop_pd.gcd_mul_left_cancel a]
        have hnot : ¬ p * r ∣ d := fun h => hpd (dvd_trans (dvd_mul_right p r) h)
        rw [h1, h2, neg_add_cancel]
        simp [hnot]

lemma squarefree_ker_sum {q₁ q₂ : ℕ} (hq₁ : Squarefree q₁) (hq₂ : Squarefree q₂) (M : ℕ) :
    Finset.sum q₁.divisors (fun d₁ => Finset.sum q₂.divisors (fun d₂ =>
      ((ArithmeticFunction.moebius (q₁ / d₁) : ℤ) : ℝ) *
      ((ArithmeticFunction.moebius (q₂ / d₂) : ℤ) : ℝ) *
      (if Nat.gcd d₁ d₂ ∣ M then (Nat.gcd d₁ d₂ : ℝ) else 0))) =
    if q₁ = q₂ then (cRam q₁ M : ℝ) else 0 := by
  have hrewrite :
      ∑ d₁ ∈ q₁.divisors, ∑ d₂ ∈ q₂.divisors,
        ((ArithmeticFunction.moebius (q₁ / d₁) : ℤ) : ℝ) *
        ((ArithmeticFunction.moebius (q₂ / d₂) : ℤ) : ℝ) *
        (if Nat.gcd d₁ d₂ ∣ M then (Nat.gcd d₁ d₂ : ℝ) else 0) =
      ∑ d₁ ∈ q₁.divisors, ((ArithmeticFunction.moebius (q₁ / d₁) : ℤ) : ℝ) *
        (if q₂ ∣ d₁ then (cRam q₂ M : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun d₁ hd₁ => ?_
    have hd1pos : 1 ≤ d₁ := Nat.pos_of_mem_divisors hd₁
    rw [← squarefree_ker_sum_fixed hq₂ hd1pos M, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d₂ _ => ?_
    rw [Nat.gcd_comm d₁ d₂]
    ring
  rw [hrewrite]
  by_cases hq2q1 : q₂ ∣ q₁
  · rcases hq2q1 with ⟨m, hm⟩
    have hm0 : m ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hm
      exact hq₁.ne_zero hm
    have hq20 : q₂ ≠ 0 := hq₂.ne_zero
    have hsum_eq :
        ∑ d₁ ∈ q₁.divisors, ((ArithmeticFunction.moebius (q₁ / d₁) : ℤ) : ℝ) *
          (if q₂ ∣ d₁ then (cRam q₂ M : ℝ) else 0) =
        (cRam q₂ M : ℝ) * ∑ t ∈ m.divisors, ((ArithmeticFunction.moebius t : ℤ) : ℝ) := by
      rw [Finset.mul_sum]
      simp_rw [mul_ite, mul_zero]
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun d₁ _ => q₁ / d₁) ?_ ?_ ?_ ?_
      · intro d₁ hd₁
        obtain ⟨hd1_div, hq2_d1⟩ := Finset.mem_filter.mp hd₁
        rcases hq2_d1 with ⟨k, rfl⟩
        have hq1_dvd : q₂ * k ∣ q₂ * m := by rw [← hm]; exact (Nat.mem_divisors.mp hd1_div).1
        have hkm : k ∣ m := (mul_dvd_mul_iff_left hq20).mp hq1_dvd
        have hdiv : q₁ / (q₂ * k) = m / k := by rw [hm, Nat.mul_div_mul_left m k (Nat.pos_of_ne_zero hq20)]
        rw [hdiv]
        exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hkm, hm0⟩
      · intro a ha b hb hab
        have ha1 : a ∣ q₁ := (Nat.mem_divisors.mp (Finset.mem_filter.mp ha).1).1
        have hb1 : b ∣ q₁ := (Nat.mem_divisors.mp (Finset.mem_filter.mp hb).1).1
        have hq1_ne : q₁ ≠ 0 := hq₁.ne_zero
        have ha_pos : 0 < a := Nat.pos_of_mem_divisors (Finset.mem_filter.mp ha).1
        have hq1a : q₁ / a * a = q₁ := Nat.div_mul_cancel ha1
        have hq1b : q₁ / b * b = q₁ := Nat.div_mul_cancel hb1
        have hdiv_pos : 0 < q₁ / a := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hq1_ne) ha1) ha_pos
        rw [hab] at hq1a
        exact Nat.eq_of_mul_eq_mul_left (by rw [← hab]; exact hdiv_pos) (hq1a.trans hq1b.symm)
      · intro t ht
        have htm : t ∣ m := (Nat.mem_divisors.mp ht).1
        refine ⟨q₂ * (m / t), Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, hq₁.ne_zero⟩,
          dvd_mul_right q₂ _⟩, ?_⟩
        · rw [hm]
          exact mul_dvd_mul_left q₂ (Nat.div_dvd_of_dvd htm)
        · rw [hm, Nat.mul_div_mul_left m (m / t) (Nat.pos_of_ne_zero hq20),
            Nat.div_div_self htm hm0]
      · intro d₁ _
        ring
    rw [hsum_eq]
    have hmob : ∑ t ∈ m.divisors, (ArithmeticFunction.moebius t : ℤ) = if m = 1 then 1 else 0 := by
      have h := ArithmeticFunction.moebius_mul_coe_zeta
      have hm_app := congrArg (fun f => f m) h
      simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.natCoe_apply,
        ArithmeticFunction.one_apply] at hm_app
      rw [Nat.sum_divisorsAntidiagonal (fun a b => ArithmeticFunction.moebius a * (ArithmeticFunction.zeta b : ℤ))] at hm_app
      have heq : ∑ d ∈ m.divisors, ArithmeticFunction.moebius d * (ArithmeticFunction.zeta (m / d) : ℤ) =
          ∑ d ∈ m.divisors, ArithmeticFunction.moebius d := by
        refine Finset.sum_congr rfl fun d hd => ?_
        have hdm : d ∣ m := (Nat.mem_divisors.mp hd).1
        have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
        have hdiv_pos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdm) hd0
        simp [ArithmeticFunction.zeta_apply, hdiv_pos.ne']
      rw [heq] at hm_app
      exact hm_app
    have hmob_r : ∑ t ∈ m.divisors, ((ArithmeticFunction.moebius t : ℤ) : ℝ) =
        if m = 1 then 1 else 0 := by
      have := congrArg (fun z : ℤ => (z : ℝ)) hmob
      push_cast at this
      simpa using this
    rw [hmob_r]
    by_cases hm1 : m = 1
    · subst hm1
      simp only [mul_one] at hm
      subst hm
      simp
    · have hne : q₁ ≠ q₂ := by
        intro heq
        subst heq
        have : q₁ * 1 = q₁ * m := by linarith
        exact hm1 (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hq20) this).symm
      simp [hm1, hne]
  · have hne : q₁ ≠ q₂ := fun h => hq2q1 (h ▸ dvd_refl q₁)
    simp only [hne, ↓reduceIte]
    refine Finset.sum_eq_zero fun d₁ hd₁ => ?_
    have hnot : ¬ q₂ ∣ d₁ := fun h => hq2q1 (dvd_trans h (Nat.mem_divisors.mp hd₁).1)
    simp [hnot]

lemma sum_moebius_div_totient_cRam_divisors {d : ℕ} (hd : Squarefree d) (M : ℕ) :
    Finset.sum d.divisors
      (fun q => ((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) * (cRam q M : ℝ)) =
    if Nat.Coprime d M then (d : ℝ) / (Nat.totient d : ℝ) else 0 := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases hd1 : d = 1
    · subst hd1
      simp [cRam_one]
    · have hdgt : 1 < d := by
        have := hd.ne_zero
        omega
      obtain ⟨p, r, hp, hpr, hsr, hr0, hrlt, hdeq⟩ := squarefree_peel hd hdgt
      subst hdeq
      rw [divisors_prime_mul hp hpr hr0,
        Finset.sum_union (divisors_prime_mul_disjoint hpr),
        Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp.pos h)]
      have hcop_pr : Nat.Coprime p r := hp.coprime_iff_not_dvd.mpr hpr
      have h2 : ∑ a ∈ r.divisors,
          ((ArithmeticFunction.moebius (p * a) : ℤ) : ℝ) / (Nat.totient (p * a) : ℝ) * (cRam (p * a) M : ℝ) =
          ((-1 : ℝ) / ((p : ℝ) - 1) * (if p ∣ M then (p : ℝ) - 1 else -1)) *
          ∑ a ∈ r.divisors,
            ((ArithmeticFunction.moebius a : ℤ) : ℝ) / (Nat.totient a : ℝ) * (cRam a M : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a ha => ?_
        have ha0 : a ≠ 0 := (Nat.pos_of_mem_divisors ha).ne'
        have hpa : ¬ p ∣ a := fun h => hpr (dvd_trans h (Nat.mem_divisors.mp ha).1)
        have hcop_pa : Nat.Coprime p a := hp.coprime_iff_not_dvd.mpr hpa
        rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_pa,
          ArithmeticFunction.moebius_apply_prime hp,
          Nat.totient_mul hcop_pa, Nat.totient_prime hp,
          cRam_prime_mul hp hpa ha0]
        have hpm1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := Nat.cast_sub hp.one_le
        have hpm1_ne' : (p : ℝ) - 1 ≠ 0 := by
          have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
          linarith
        have htot_a : (Nat.totient a : ℝ) ≠ 0 := by
          exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero ha0)).ne'
        by_cases hpM' : p ∣ M
        · simp only [hpM', ↓reduceIte]
          push_cast
          rw [hpm1]
          field_simp [hpm1_ne', htot_a]
        · simp only [hpM', ↓reduceIte]
          push_cast
          rw [hpm1]
          field_simp [hpm1_ne', htot_a]
      rw [h2, ih r hrlt hsr]
      have hpm1_ne : (p : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        linarith
      by_cases hpM : p ∣ M
      · have hnotcop : ¬ Nat.Coprime (p * r) M := by
          intro h
          have := (Nat.coprime_mul_iff_left.mp h).1
          exact hp.not_dvd_one ((Nat.coprime_iff_gcd_eq_one.mp this) ▸ Nat.dvd_gcd (dvd_refl p) hpM)
        simp only [hpM, hnotcop, ↓reduceIte]
        have hcancel : (-1 : ℝ) / ((p : ℝ) - 1) * ((p : ℝ) - 1) = -1 := by
          field_simp [hpm1_ne]
        rw [hcancel]
        ring
      · have hcop_pM : Nat.Coprime p M := hp.coprime_iff_not_dvd.mpr hpM
        simp only [hpM, ↓reduceIte]
        by_cases hrM : Nat.Coprime r M
        · have hprM : Nat.Coprime (p * r) M := hcop_pM.mul_left hrM
          rw [if_pos hrM, if_pos hprM, Nat.totient_mul hcop_pr, Nat.totient_prime hp]
          have hpm1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := Nat.cast_sub hp.one_le
          have htot_r : (Nat.totient r : ℝ) ≠ 0 := by
            exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hr0)).ne'
          push_cast
          rw [hpm1]
          field_simp [hpm1_ne, htot_r]
          ring
        · have hnotcop : ¬ Nat.Coprime (p * r) M := fun h => hrM (Nat.coprime_mul_iff_left.mp h).2
          rw [if_neg hrM, if_neg hnotcop]
          ring

/-! ## Section 3: Divisor-totient weight bound `W₁(R) ≤ R (log (R + 1) + 2)^3` -/

lemma harmonic_sum_le_log_add_two (n : ℕ) :
    Finset.sum (Finset.Icc 1 n) (fun k => (1 : ℝ) / (k : ℝ)) ≤ Real.log ((n : ℝ) + 1) + 2 := by
  have h1 : ∀ m : ℕ, 1 ≤ m →
      Finset.sum (Finset.Icc 1 m) (fun k => (1 : ℝ) / (k : ℝ)) ≤ Real.log (m : ℝ) + 1 := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0; simp
      · have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp)]
        have hm1 : 1 ≤ m := by omega
        have ih' := ih hm1
        have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        have hmp1pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
        have hexp : (m : ℝ) / ((m : ℝ) + 1) ≤ Real.exp (-(1 : ℝ) / ((m : ℝ) + 1)) := by
          have h := Real.add_one_le_exp (-(1 : ℝ) / ((m : ℝ) + 1))
          have heq : -(1 : ℝ) / ((m : ℝ) + 1) + 1 = (m : ℝ) / ((m : ℝ) + 1) := by
            field_simp [hmp1pos.ne']; ring
          linarith
        have hlog_step : Real.log ((m : ℝ) / ((m : ℝ) + 1)) ≤ -(1 : ℝ) / ((m : ℝ) + 1) := by
          have h := Real.log_le_log (by positivity) hexp
          rwa [Real.log_exp] at h
        rw [Real.log_div hmpos.ne' hmp1pos.ne'] at hlog_step
        have hneg : -(1 : ℝ) / ((m : ℝ) + 1) = -((1 : ℝ) / ((m : ℝ) + 1)) := neg_div _ _
        rw [hneg] at hlog_step
        push_cast
        linarith
  by_cases hn : n = 0
  · subst hn; simp
  · have h := h1 n (by omega)
    have hlog : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) + 1) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by linarith)
    linarith

lemma sigma_div_totient_le_cube_sum_inv {q : ℕ} (hq : Squarefree q) :
    (Finset.sum q.divisors (fun d => (d : ℝ))) / (Nat.totient q : ℝ) ≤
      (Finset.sum q.divisors (fun d => (1 : ℝ) / (d : ℝ))) ^ 3 := by
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    by_cases hq1 : q = 1
    · subst hq1; simp
    · have hqgt : 1 < q := by
        have := hq.ne_zero
        omega
      obtain ⟨p, r, hp, hpr, hsr, hr0, hrlt, hqeq⟩ := squarefree_peel hq hqgt
      subst hqeq
      have hcop : Nat.Coprime p r := hp.coprime_iff_not_dvd.mpr hpr
      have hsig : ∑ d ∈ (p * r).divisors, (d : ℝ) = ((p : ℝ) + 1) * ∑ d ∈ r.divisors, (d : ℝ) := by
        rw [divisors_prime_mul hp hpr hr0,
          Finset.sum_union (divisors_prime_mul_disjoint hpr),
          Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp.pos h)]
        have hmul : ∑ a ∈ r.divisors, ((p * a : ℕ) : ℝ) = (p : ℝ) * ∑ a ∈ r.divisors, (a : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by push_cast; ring
        rw [hmul]
        ring
      have hinv : ∑ d ∈ (p * r).divisors, (1 : ℝ) / (d : ℝ) =
          (1 + 1 / (p : ℝ)) * ∑ d ∈ r.divisors, (1 : ℝ) / (d : ℝ) := by
        rw [divisors_prime_mul hp hpr hr0,
          Finset.sum_union (divisors_prime_mul_disjoint hpr),
          Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp.pos h)]
        have hmul : ∑ a ∈ r.divisors, (1 : ℝ) / ((p * a : ℕ) : ℝ) =
            (1 / (p : ℝ)) * ∑ a ∈ r.divisors, (1 : ℝ) / (a : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by push_cast; ring
        rw [hmul]
        ring
      rw [hsig, hinv, Nat.totient_mul hcop, Nat.totient_prime hp, mul_pow]
      have hpm1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := Nat.cast_sub hp.one_le
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      have hp_fac : ((p : ℝ) + 1) / ((p : ℝ) - 1) ≤ (1 + 1 / (p : ℝ)) ^ 3 := by
        have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
        have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        rw [div_le_iff₀ hpm1_pos]
        have hexp : (1 + 1 / (p : ℝ)) ^ 3 * ((p : ℝ) - 1) - ((p : ℝ) + 1) =
            ((p : ℝ) + 1) * ((p : ℝ) ^ 2 - (p : ℝ) - 1) / (p : ℝ) ^ 3 := by
          field_simp [hp_pos.ne']
          ring
        have hnum : 0 ≤ ((p : ℝ) + 1) * ((p : ℝ) ^ 2 - (p : ℝ) - 1) := by nlinarith
        have : 0 ≤ ((p : ℝ) + 1) * ((p : ℝ) ^ 2 - (p : ℝ) - 1) / (p : ℝ) ^ 3 := by positivity
        linarith
      have hsplit : (((p : ℝ) + 1) * ∑ d ∈ r.divisors, (d : ℝ)) /
          (((p - 1 : ℕ) * Nat.totient r : ℕ) : ℝ) =
          (((p : ℝ) + 1) / ((p : ℝ) - 1)) * ((∑ d ∈ r.divisors, (d : ℝ)) / (Nat.totient r : ℝ)) := by
        rw [Nat.cast_mul, hpm1]
        have hpm1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
        have htot_r : (Nat.totient r : ℝ) ≠ 0 := by
          exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hr0)).ne'
        field_simp [hpm1_ne, htot_r]
      rw [hsplit]
      have hr_nn : 0 ≤ (∑ d ∈ r.divisors, (d : ℝ)) / (Nat.totient r : ℝ) := by positivity
      exact mul_le_mul hp_fac (ih r hrlt hsr) hr_nn (by positivity)

noncomputable def W1 (R : ℕ) : ℝ :=
  Finset.sum (Finset.Icc 1 R)
    (fun q => (|(ArithmeticFunction.moebius q : ℤ)| : ℝ) / (Nat.totient q : ℝ) *
      Finset.sum q.divisors (fun d => (d : ℝ) * (|(ArithmeticFunction.moebius (q / d) : ℤ)| : ℝ)))

lemma W1_nonneg (R : ℕ) : 0 ≤ W1 R := by
  unfold W1
  refine Finset.sum_nonneg fun q _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun d _ => by positivity)

lemma W1_le (R : ℕ) : W1 R ≤ (R : ℝ) * (Real.log ((R : ℝ) + 1) + 2) ^ 3 := by
  unfold W1
  calc
    ∑ q ∈ Finset.Icc 1 R,
        (|(ArithmeticFunction.moebius q : ℤ)| : ℝ) / (Nat.totient q : ℝ) *
          ∑ d ∈ q.divisors, (d : ℝ) * (|(ArithmeticFunction.moebius (q / d) : ℤ)| : ℝ)
      ≤ ∑ q ∈ Finset.Icc 1 R, (Real.log ((R : ℝ) + 1) + 2) ^ 3 := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
        have hqR : q ≤ R := (Finset.mem_Icc.mp hq).2
        by_cases hsq : Squarefree q
        · have hmob_le : (|(ArithmeticFunction.moebius q : ℤ)| : ℝ) ≤ 1 := by
            rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
            have h1 : |(-1 : ℤ) ^ ArithmeticFunction.cardFactors q| = 1 := by simp
            exact_mod_cast h1.le
          have hinner : ∑ d ∈ q.divisors, (d : ℝ) * (|(ArithmeticFunction.moebius (q / d) : ℤ)| : ℝ) ≤
              ∑ d ∈ q.divisors, (d : ℝ) := by
            refine Finset.sum_le_sum fun d hd => ?_
            have hsq_div : Squarefree (q / d) := hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1)
            have hm : (|(ArithmeticFunction.moebius (q / d) : ℤ)| : ℝ) ≤ 1 := by
              rw [ArithmeticFunction.moebius_apply_of_squarefree hsq_div]
              have h1 : |(-1 : ℤ) ^ ArithmeticFunction.cardFactors (q / d)| = 1 := by simp
              exact_mod_cast h1.le
            nlinarith [Nat.cast_nonneg (α := ℝ) d]
          have hsub : q.divisors ⊆ Finset.Icc 1 R := by
            intro d hd
            have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
            have hdq : d ≤ q := Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hd).1
            exact Finset.mem_Icc.mpr ⟨hd1, hdq.trans hqR⟩
          have hinv_le : ∑ d ∈ q.divisors, (1 : ℝ) / (d : ℝ) ≤ Real.log ((R : ℝ) + 1) + 2 :=
            (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
              (harmonic_sum_le_log_add_two R)
          calc
            (|(ArithmeticFunction.moebius q : ℤ)| : ℝ) / (Nat.totient q : ℝ) *
                ∑ d ∈ q.divisors, (d : ℝ) * (|(ArithmeticFunction.moebius (q / d) : ℤ)| : ℝ)
              ≤ (1 / (Nat.totient q : ℝ)) * ∑ d ∈ q.divisors, (d : ℝ) := by
                refine mul_le_mul (div_le_div_of_nonneg_right hmob_le (Nat.cast_nonneg _)) hinner
                  (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
            _ = (∑ d ∈ q.divisors, (d : ℝ)) / (Nat.totient q : ℝ) := by ring
            _ ≤ (∑ d ∈ q.divisors, (1 : ℝ) / (d : ℝ)) ^ 3 := sigma_div_totient_le_cube_sum_inv hsq
            _ ≤ (Real.log ((R : ℝ) + 1) + 2) ^ 3 :=
                pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hinv_le 3
        · have hmob0 : ArithmeticFunction.moebius q = 0 :=
            ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq
          simp only [hmob0, abs_zero, Int.cast_zero, zero_div, zero_mul]
          have hlog_nn : 0 ≤ Real.log ((R : ℝ) + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) R])
          positivity
    _ = (R : ℝ) * (Real.log ((R : ℝ) + 1) + 2) ^ 3 := by
        rw [Finset.sum_const, Nat.card_Icc]
        simp only [Nat.add_sub_cancel, nsmul_eq_mul]

/-! ## Section 4: Master `g2 * g2`, `g2` progression, and `f2 * g2` bounds -/

private lemma g2_expand (R n : ℕ) :
    g2 R n = ∑ q ∈ Finset.Icc 1 R,
      ((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) *
      ∑ d ∈ q.divisors, if d ∣ n then (d : ℝ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℝ) else 0 := by
  unfold g2
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq0 : q ≠ 0 := by
    have := (Finset.mem_Icc.mp hq).1
    omega
  rw [cRam_eq_sum_divisors hq0]
  congr 1
  push_cast
  refine Finset.sum_congr rfl fun d _ => ?_
  split_ifs <;> push_cast <;> rfl

lemma g2_conv_sub_bound (R M : ℕ) (hM : 1 ≤ M) :
    |Finset.sum (Finset.Icc 1 (M - 1)) (fun k => g2 R k * g2 R (M - k)) -
      ((M - 1 : ℕ) : ℝ) * singTrunc R M| ≤
      ((R : ℝ) * (Real.log ((R : ℝ) + 1) + 2) ^ 3) ^ 2 := by
  have hexp :
      ∑ k ∈ Finset.Icc 1 (M - 1), g2 R k * g2 R (M - k) =
      ∑ q₁ ∈ Finset.Icc 1 R, ∑ q₂ ∈ Finset.Icc 1 R,
        ((ArithmeticFunction.moebius q₁ : ℤ) : ℝ) / (Nat.totient q₁ : ℝ) *
        (((ArithmeticFunction.moebius q₂ : ℤ) : ℝ) / (Nat.totient q₂ : ℝ)) *
        ∑ d₁ ∈ q₁.divisors, ∑ d₂ ∈ q₂.divisors,
          ((d₁ : ℝ) * ((ArithmeticFunction.moebius (q₁ / d₁) : ℤ) : ℝ)) *
          ((d₂ : ℝ) * ((ArithmeticFunction.moebius (q₂ / d₂) : ℤ) : ℝ)) *
          (((Finset.Icc 1 (M - 1)).filter (fun k => d₁ ∣ k ∧ d₂ ∣ (M - k))).card : ℝ) := by
    simp_rw [g2_expand]
    calc
      ∑ k ∈ Finset.Icc 1 (M - 1),
          (∑ q₁ ∈ Finset.Icc 1 R, ((ArithmeticFunction.moebius q₁ : ℤ) : ℝ) / (Nat.totient q₁ : ℝ) *
            ∑ d₁ ∈ q₁.divisors, if d₁ ∣ k then (d₁ : ℝ) * ((ArithmeticFunction.moebius (q₁ / d₁) : ℤ) : ℝ) else 0) *
          (∑ q₂ ∈ Finset.Icc 1 R, ((ArithmeticFunction.moebius q₂ : ℤ) : ℝ) / (Nat.totient q₂ : ℝ) *
            ∑ d₂ ∈ q₂.divisors, if d₂ ∣ (M - k) then (d₂ : ℝ) * ((ArithmeticFunction.moebius (q₂ / d₂) : ℤ) : ℝ) else 0)
        = ∑ k ∈ Finset.Icc 1 (M - 1), ∑ q₁ ∈ Finset.Icc 1 R, ∑ q₂ ∈ Finset.Icc 1 R,
            ((ArithmeticFunction.moebius q₁ : ℤ) : ℝ) / (Nat.totient q₁ : ℝ) *
            (((ArithmeticFunction.moebius q₂ : ℤ) : ℝ) / (Nat.totient q₂ : ℝ)) *
            ∑ d₁ ∈ q₁.divisors, ∑ d₂ ∈ q₂.divisors,
              if d₁ ∣ k ∧ d₂ ∣ (M - k) then
                ((d₁ : ℝ) * ((ArithmeticFunction.moebius (q₁ / d₁) : ℤ) : ℝ)) *
                ((d₂ : ℝ) * ((ArithmeticFunction.moebius (q₂ / d₂) : ℤ) : ℝ))
              else 0 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun q₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q₂ _ => ?_
          have hprod : (∑ d₁ ∈ q₁.divisors, if d₁ ∣ k then (d₁ : ℝ) * ((ArithmeticFunction.moebius (q₁ / d₁) : ℤ) : ℝ) else 0) *
              (∑ d₂ ∈ q₂.divisors, if d₂ ∣ (M - k) then (d₂ : ℝ) * ((ArithmeticFunction.moebius (q₂ / d₂) : ℤ) : ℝ) else 0) =
              ∑ d₁ ∈ q₁.divisors, ∑ d₂ ∈ q₂.divisors,
                if d₁ ∣ k ∧ d₂ ∣ (M - k) then
                  ((d₁ : ℝ) * ((ArithmeticFunction.moebius (q₁ / d₁) : ℤ) : ℝ)) *
                  ((d₂ : ℝ) * ((ArithmeticFunction.moebius (q₂ / d₂) : ℤ) : ℝ))
                else 0 := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun d₁ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun d₂ _ => ?_
            by_cases h1 : d₁ ∣ k <;> by_cases h2 : d₂ ∣ (M - k) <;> simp [h1, h2]
          rw [← hprod]
          ring
      _ = ∑ q₁ ∈ Finset.Icc 1 R, ∑ q₂ ∈ Finset.Icc 1 R,
            ((ArithmeticFunction.moebius q₁ : ℤ) : ℝ) / (Nat.totient q₁ : ℝ) *
            (((ArithmeticFunction.moebius q₂ : ℤ) : ℝ) / (Nat.totient q₂ : ℝ)) *
            ∑ d₁ ∈ q₁.divisors, ∑ d₂ ∈ q₂.divisors,
              ((d₁ : ℝ) * ((ArithmeticFunction.moebius (q₁ / d₁) : ℤ) : ℝ)) *
              ((d₂ : ℝ) * ((ArithmeticFunction.moebius (q₂ / d₂) : ℤ) : ℝ)) *
              (((Finset.Icc 1 (M - 1)).filter (fun k => d₁ ∣ k ∧ d₂ ∣ (M - k))).card : ℝ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q₂ _ => ?_
          rw [← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d₂ _ => ?_
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hmain :
      ((M - 1 : ℕ) : ℝ) * singTrunc R M =
      ∑ q₁ ∈ Finset.Icc 1 R, ∑ q₂ ∈ Finset.Icc 1 R,
        ((ArithmeticFunction.moebius q₁ : ℤ) : ℝ) / (Nat.totient q₁ : ℝ) *
        (((ArithmeticFunction.moebius q₂ : ℤ) : ℝ) / (Nat.totient q₂ : ℝ)) *
        ∑ d₁ ∈ q₁.divisors, ∑ d₂ ∈ q₂.divisors,
          ((d₁ : ℝ) * ((ArithmeticFunction.moebius (q₁ / d₁) : ℤ) : ℝ)) *
          ((d₂ : ℝ) * ((ArithmeticFunction.moebius (q₂ / d₂) : ℤ) : ℝ)) *
          (((M - 1 : ℕ) : ℝ) *
            (if Nat.gcd d₁ d₂ ∣ M then (Nat.gcd d₁ d₂ : ℝ) / ((d₁ : ℝ) * (d₂ : ℝ)) else 0)) := by
    unfold singTrunc
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q₁ hq₁ => ?_
    by_cases hsq₁ : Squarefree q₁
    · have hinner_q₂ : ∀ q₂ ∈ Finset.Icc 1 R,
          ((ArithmeticFunction.moebius q₁ : ℤ) : ℝ) / (Nat.totient q₁ : ℝ) *
          (((ArithmeticFunction.moebius q₂ : ℤ) : ℝ) / (Nat.totient q₂ : ℝ)) *
          ∑ d₁ ∈ q₁.divisors, ∑ d₂ ∈ q₂.divisors,
            ((d₁ : ℝ) * ((ArithmeticFunction.moebius (q₁ / d₁) : ℤ) : ℝ)) *
            ((d₂ : ℝ) * ((ArithmeticFunction.moebius (q₂ / d₂) : ℤ) : ℝ)) *
            (((M - 1 : ℕ) : ℝ) *
              (if Nat.gcd d₁ d₂ ∣ M then (Nat.gcd d₁ d₂ : ℝ) / ((d₁ : ℝ) * (d₂ : ℝ)) else 0)) =
          if q₁ = q₂ then
            ((M - 1 : ℕ) : ℝ) * ((((ArithmeticFunction.moebius q₁ : ℤ) : ℝ) / (Nat.totient q₁ : ℝ)) ^ 2 * (cRam q₁ M : ℝ))
          else 0 := by
        intro q₂ _
        by_cases hsq₂ : Squarefree q₂
        · have hcancel :
              ∑ d₁ ∈ q₁.divisors, ∑ d₂ ∈ q₂.divisors,
                ((d₁ : ℝ) * ((ArithmeticFunction.moebius (q₁ / d₁) : ℤ) : ℝ)) *
                ((d₂ : ℝ) * ((ArithmeticFunction.moebius (q₂ / d₂) : ℤ) : ℝ)) *
                (((M - 1 : ℕ) : ℝ) *
                  (if Nat.gcd d₁ d₂ ∣ M then (Nat.gcd d₁ d₂ : ℝ) / ((d₁ : ℝ) * (d₂ : ℝ)) else 0)) =
              ((M - 1 : ℕ) : ℝ) * ∑ d₁ ∈ q₁.divisors, ∑ d₂ ∈ q₂.divisors,
                ((ArithmeticFunction.moebius (q₁ / d₁) : ℤ) : ℝ) *
                ((ArithmeticFunction.moebius (q₂ / d₂) : ℤ) : ℝ) *
                (if Nat.gcd d₁ d₂ ∣ M then (Nat.gcd d₁ d₂ : ℝ) else 0) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun d₁ hd₁ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun d₂ hd₂ => ?_
            have hd1_ne : (d₁ : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd₁).ne'
            have hd2_ne : (d₂ : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd₂).ne'
            split_ifs
            · field_simp [hd1_ne, hd2_ne]
            · ring
          rw [hcancel, squarefree_ker_sum hsq₁ hsq₂ M]
          split_ifs with heq
          · subst heq; ring
          · ring
        · have hmob2 : ArithmeticFunction.moebius q₂ = 0 :=
            ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq₂
          have hne : q₁ ≠ q₂ := fun h => hsq₂ (h ▸ hsq₁)
          simp [hmob2, hne]
      rw [Finset.sum_congr rfl hinner_q₂, Finset.sum_ite_eq]
      simp [hq₁]
    · have hmob1 : ArithmeticFunction.moebius q₁ = 0 :=
        ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq₁
      simp [hmob1]
  rw [hexp, hmain]
  have hdiff_le :
      |∑ q₁ ∈ Finset.Icc 1 R, ∑ q₂ ∈ Finset.Icc 1 R,
          ((ArithmeticFunction.moebius q₁ : ℤ) : ℝ) / (Nat.totient q₁ : ℝ) *
          (((ArithmeticFunction.moebius q₂ : ℤ) : ℝ) / (Nat.totient q₂ : ℝ)) *
          ∑ d₁ ∈ q₁.divisors, ∑ d₂ ∈ q₂.divisors,
            ((d₁ : ℝ) * ((ArithmeticFunction.moebius (q₁ / d₁) : ℤ) : ℝ)) *
            ((d₂ : ℝ) * ((ArithmeticFunction.moebius (q₂ / d₂) : ℤ) : ℝ)) *
            (((Finset.Icc 1 (M - 1)).filter (fun k => d₁ ∣ k ∧ d₂ ∣ (M - k))).card : ℝ) -
        ∑ q₁ ∈ Finset.Icc 1 R, ∑ q₂ ∈ Finset.Icc 1 R,
          ((ArithmeticFunction.moebius q₁ : ℤ) : ℝ) / (Nat.totient q₁ : ℝ) *
          (((ArithmeticFunction.moebius q₂ : ℤ) : ℝ) / (Nat.totient q₂ : ℝ)) *
          ∑ d₁ ∈ q₁.divisors, ∑ d₂ ∈ q₂.divisors,
            ((d₁ : ℝ) * ((ArithmeticFunction.moebius (q₁ / d₁) : ℤ) : ℝ)) *
            ((d₂ : ℝ) * ((ArithmeticFunction.moebius (q₂ / d₂) : ℤ) : ℝ)) *
            (((M - 1 : ℕ) : ℝ) *
              (if Nat.gcd d₁ d₂ ∣ M then (Nat.gcd d₁ d₂ : ℝ) / ((d₁ : ℝ) * (d₂ : ℝ)) else 0))| ≤
      (W1 R) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hW1sq : (W1 R) ^ 2 =
        ∑ q₁ ∈ Finset.Icc 1 R, ∑ q₂ ∈ Finset.Icc 1 R,
          (|(ArithmeticFunction.moebius q₁ : ℤ)| : ℝ) / (Nat.totient q₁ : ℝ) *
          ((|(ArithmeticFunction.moebius q₂ : ℤ)| : ℝ) / (Nat.totient q₂ : ℝ)) *
          ∑ d₁ ∈ q₁.divisors, ∑ d₂ ∈ q₂.divisors,
            ((d₁ : ℝ) * (|(ArithmeticFunction.moebius (q₁ / d₁) : ℤ)| : ℝ)) *
            ((d₂ : ℝ) * (|(ArithmeticFunction.moebius (q₂ / d₂) : ℤ)| : ℝ)) := by
      unfold W1
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q₂ _ => ?_
      have hinner :
          (∑ d₁ ∈ q₁.divisors, (d₁ : ℝ) * (|(ArithmeticFunction.moebius (q₁ / d₁) : ℤ)| : ℝ)) *
          (∑ d₂ ∈ q₂.divisors, (d₂ : ℝ) * (|(ArithmeticFunction.moebius (q₂ / d₂) : ℤ)| : ℝ)) =
          ∑ d₁ ∈ q₁.divisors, ∑ d₂ ∈ q₂.divisors,
            ((d₁ : ℝ) * (|(ArithmeticFunction.moebius (q₁ / d₁) : ℤ)| : ℝ)) *
            ((d₂ : ℝ) * (|(ArithmeticFunction.moebius (q₂ / d₂) : ℤ)| : ℝ)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun d₁ _ => Finset.mul_sum _ _ _
      rw [← hinner]
      ring
    rw [hW1sq]
    refine Finset.sum_le_sum fun q₁ _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q₂ _ => ?_)
    rw [← mul_sub, abs_mul, abs_mul, abs_div, abs_div,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.totient q₁)),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.totient q₂)),
      abs_intCast_eq, abs_intCast_eq]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d₁ hd₁ => ?_)
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d₂ hd₂ => ?_)
    rw [← mul_sub, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d₁),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d₂), abs_intCast_eq, abs_intCast_eq]
    have hcnt := card_two_div_sub (M - 1) M d₁ d₂
      (Nat.pos_of_mem_divisors hd₁) (Nat.pos_of_mem_divisors hd₂) (Nat.sub_le M 1)
    exact mul_le_of_le_one_right (by positivity) hcnt
  exact hdiff_le.trans (pow_le_pow_left₀ (W1_nonneg R) (W1_le R) 2)

lemma g2_conv_add_bound (R X h : ℕ) :
    |Finset.sum (Finset.Icc 1 X) (fun k => g2 R k * g2 R (k + h)) -
      (X : ℝ) * singTrunc R h| ≤
      ((R : ℝ) * (Real.log ((R : ℝ) + 1) + 2) ^ 3) ^ 2 := by
  have hexp :
      ∑ k ∈ Finset.Icc 1 X, g2 R k * g2 R (k + h) =
      ∑ q₁ ∈ Finset.Icc 1 R, ∑ q₂ ∈ Finset.Icc 1 R,
        ((ArithmeticFunction.moebius q₁ : ℤ) : ℝ) / (Nat.totient q₁ : ℝ) *
        (((ArithmeticFunction.moebius q₂ : ℤ) : ℝ) / (Nat.totient q₂ : ℝ)) *
        ∑ d₁ ∈ q₁.divisors, ∑ d₂ ∈ q₂.divisors,
          ((d₁ : ℝ) * ((ArithmeticFunction.moebius (q₁ / d₁) : ℤ) : ℝ)) *
          ((d₂ : ℝ) * ((ArithmeticFunction.moebius (q₂ / d₂) : ℤ) : ℝ)) *
          (((Finset.Icc 1 X).filter (fun k => d₁ ∣ k ∧ d₂ ∣ (k + h))).card : ℝ) := by
    simp_rw [g2_expand]
    calc
      ∑ k ∈ Finset.Icc 1 X,
          (∑ q₁ ∈ Finset.Icc 1 R, ((ArithmeticFunction.moebius q₁ : ℤ) : ℝ) / (Nat.totient q₁ : ℝ) *
            ∑ d₁ ∈ q₁.divisors, if d₁ ∣ k then (d₁ : ℝ) * ((ArithmeticFunction.moebius (q₁ / d₁) : ℤ) : ℝ) else 0) *
          (∑ q₂ ∈ Finset.Icc 1 R, ((ArithmeticFunction.moebius q₂ : ℤ) : ℝ) / (Nat.totient q₂ : ℝ) *
            ∑ d₂ ∈ q₂.divisors, if d₂ ∣ (k + h) then (d₂ : ℝ) * ((ArithmeticFunction.moebius (q₂ / d₂) : ℤ) : ℝ) else 0)
        = ∑ k ∈ Finset.Icc 1 X, ∑ q₁ ∈ Finset.Icc 1 R, ∑ q₂ ∈ Finset.Icc 1 R,
            ((ArithmeticFunction.moebius q₁ : ℤ) : ℝ) / (Nat.totient q₁ : ℝ) *
            (((ArithmeticFunction.moebius q₂ : ℤ) : ℝ) / (Nat.totient q₂ : ℝ)) *
            ∑ d₁ ∈ q₁.divisors, ∑ d₂ ∈ q₂.divisors,
              if d₁ ∣ k ∧ d₂ ∣ (k + h) then
                ((d₁ : ℝ) * ((ArithmeticFunction.moebius (q₁ / d₁) : ℤ) : ℝ)) *
                ((d₂ : ℝ) * ((ArithmeticFunction.moebius (q₂ / d₂) : ℤ) : ℝ))
              else 0 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun q₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q₂ _ => ?_
          have hprod : (∑ d₁ ∈ q₁.divisors, if d₁ ∣ k then (d₁ : ℝ) * ((ArithmeticFunction.moebius (q₁ / d₁) : ℤ) : ℝ) else 0) *
              (∑ d₂ ∈ q₂.divisors, if d₂ ∣ (k + h) then (d₂ : ℝ) * ((ArithmeticFunction.moebius (q₂ / d₂) : ℤ) : ℝ) else 0) =
              ∑ d₁ ∈ q₁.divisors, ∑ d₂ ∈ q₂.divisors,
                if d₁ ∣ k ∧ d₂ ∣ (k + h) then
                  ((d₁ : ℝ) * ((ArithmeticFunction.moebius (q₁ / d₁) : ℤ) : ℝ)) *
                  ((d₂ : ℝ) * ((ArithmeticFunction.moebius (q₂ / d₂) : ℤ) : ℝ))
                else 0 := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun d₁ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun d₂ _ => ?_
            by_cases h1 : d₁ ∣ k <;> by_cases h2 : d₂ ∣ (k + h) <;> simp [h1, h2]
          rw [← hprod]; ring
      _ = ∑ q₁ ∈ Finset.Icc 1 R, ∑ q₂ ∈ Finset.Icc 1 R,
            ((ArithmeticFunction.moebius q₁ : ℤ) : ℝ) / (Nat.totient q₁ : ℝ) *
            (((ArithmeticFunction.moebius q₂ : ℤ) : ℝ) / (Nat.totient q₂ : ℝ)) *
            ∑ d₁ ∈ q₁.divisors, ∑ d₂ ∈ q₂.divisors,
              ((d₁ : ℝ) * ((ArithmeticFunction.moebius (q₁ / d₁) : ℤ) : ℝ)) *
              ((d₂ : ℝ) * ((ArithmeticFunction.moebius (q₂ / d₂) : ℤ) : ℝ)) *
              (((Finset.Icc 1 X).filter (fun k => d₁ ∣ k ∧ d₂ ∣ (k + h))).card : ℝ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q₂ _ => ?_
          rw [← Finset.mul_sum]; congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d₂ _ => ?_
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hmain :
      (X : ℝ) * singTrunc R h =
      ∑ q₁ ∈ Finset.Icc 1 R, ∑ q₂ ∈ Finset.Icc 1 R,
        ((ArithmeticFunction.moebius q₁ : ℤ) : ℝ) / (Nat.totient q₁ : ℝ) *
        (((ArithmeticFunction.moebius q₂ : ℤ) : ℝ) / (Nat.totient q₂ : ℝ)) *
        ∑ d₁ ∈ q₁.divisors, ∑ d₂ ∈ q₂.divisors,
          ((d₁ : ℝ) * ((ArithmeticFunction.moebius (q₁ / d₁) : ℤ) : ℝ)) *
          ((d₂ : ℝ) * ((ArithmeticFunction.moebius (q₂ / d₂) : ℤ) : ℝ)) *
          ((X : ℝ) *
            (if Nat.gcd d₁ d₂ ∣ h then (Nat.gcd d₁ d₂ : ℝ) / ((d₁ : ℝ) * (d₂ : ℝ)) else 0)) := by
    unfold singTrunc
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q₁ hq₁ => ?_
    by_cases hsq₁ : Squarefree q₁
    · have hinner_q₂ : ∀ q₂ ∈ Finset.Icc 1 R,
          ((ArithmeticFunction.moebius q₁ : ℤ) : ℝ) / (Nat.totient q₁ : ℝ) *
          (((ArithmeticFunction.moebius q₂ : ℤ) : ℝ) / (Nat.totient q₂ : ℝ)) *
          ∑ d₁ ∈ q₁.divisors, ∑ d₂ ∈ q₂.divisors,
            ((d₁ : ℝ) * ((ArithmeticFunction.moebius (q₁ / d₁) : ℤ) : ℝ)) *
            ((d₂ : ℝ) * ((ArithmeticFunction.moebius (q₂ / d₂) : ℤ) : ℝ)) *
            ((X : ℝ) *
              (if Nat.gcd d₁ d₂ ∣ h then (Nat.gcd d₁ d₂ : ℝ) / ((d₁ : ℝ) * (d₂ : ℝ)) else 0)) =
          if q₁ = q₂ then
            (X : ℝ) * ((((ArithmeticFunction.moebius q₁ : ℤ) : ℝ) / (Nat.totient q₁ : ℝ)) ^ 2 * (cRam q₁ h : ℝ))
          else 0 := by
        intro q₂ _
        by_cases hsq₂ : Squarefree q₂
        · have hcancel :
              ∑ d₁ ∈ q₁.divisors, ∑ d₂ ∈ q₂.divisors,
                ((d₁ : ℝ) * ((ArithmeticFunction.moebius (q₁ / d₁) : ℤ) : ℝ)) *
                ((d₂ : ℝ) * ((ArithmeticFunction.moebius (q₂ / d₂) : ℤ) : ℝ)) *
                ((X : ℝ) *
                  (if Nat.gcd d₁ d₂ ∣ h then (Nat.gcd d₁ d₂ : ℝ) / ((d₁ : ℝ) * (d₂ : ℝ)) else 0)) =
              (X : ℝ) * ∑ d₁ ∈ q₁.divisors, ∑ d₂ ∈ q₂.divisors,
                ((ArithmeticFunction.moebius (q₁ / d₁) : ℤ) : ℝ) *
                ((ArithmeticFunction.moebius (q₂ / d₂) : ℤ) : ℝ) *
                (if Nat.gcd d₁ d₂ ∣ h then (Nat.gcd d₁ d₂ : ℝ) else 0) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun d₁ hd₁ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun d₂ hd₂ => ?_
            have hd1_ne : (d₁ : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd₁).ne'
            have hd2_ne : (d₂ : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd₂).ne'
            split_ifs
            · field_simp [hd1_ne, hd2_ne]
            · ring
          rw [hcancel, squarefree_ker_sum hsq₁ hsq₂ h]
          split_ifs with heq
          · subst heq; ring
          · ring
        · have hmob2 : ArithmeticFunction.moebius q₂ = 0 :=
            ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq₂
          have hne : q₁ ≠ q₂ := fun heq => hsq₂ (heq ▸ hsq₁)
          simp [hmob2, hne]
      rw [Finset.sum_congr rfl hinner_q₂, Finset.sum_ite_eq]
      simp [hq₁]
    · have hmob1 : ArithmeticFunction.moebius q₁ = 0 :=
        ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq₁
      simp [hmob1]
  rw [hexp, hmain]
  have hdiff_le :
      |∑ q₁ ∈ Finset.Icc 1 R, ∑ q₂ ∈ Finset.Icc 1 R,
          ((ArithmeticFunction.moebius q₁ : ℤ) : ℝ) / (Nat.totient q₁ : ℝ) *
          (((ArithmeticFunction.moebius q₂ : ℤ) : ℝ) / (Nat.totient q₂ : ℝ)) *
          ∑ d₁ ∈ q₁.divisors, ∑ d₂ ∈ q₂.divisors,
            ((d₁ : ℝ) * ((ArithmeticFunction.moebius (q₁ / d₁) : ℤ) : ℝ)) *
            ((d₂ : ℝ) * ((ArithmeticFunction.moebius (q₂ / d₂) : ℤ) : ℝ)) *
            (((Finset.Icc 1 X).filter (fun k => d₁ ∣ k ∧ d₂ ∣ (k + h))).card : ℝ) -
        ∑ q₁ ∈ Finset.Icc 1 R, ∑ q₂ ∈ Finset.Icc 1 R,
          ((ArithmeticFunction.moebius q₁ : ℤ) : ℝ) / (Nat.totient q₁ : ℝ) *
          (((ArithmeticFunction.moebius q₂ : ℤ) : ℝ) / (Nat.totient q₂ : ℝ)) *
          ∑ d₁ ∈ q₁.divisors, ∑ d₂ ∈ q₂.divisors,
            ((d₁ : ℝ) * ((ArithmeticFunction.moebius (q₁ / d₁) : ℤ) : ℝ)) *
            ((d₂ : ℝ) * ((ArithmeticFunction.moebius (q₂ / d₂) : ℤ) : ℝ)) *
            ((X : ℝ) *
              (if Nat.gcd d₁ d₂ ∣ h then (Nat.gcd d₁ d₂ : ℝ) / ((d₁ : ℝ) * (d₂ : ℝ)) else 0))| ≤
      (W1 R) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hW1sq : (W1 R) ^ 2 =
        ∑ q₁ ∈ Finset.Icc 1 R, ∑ q₂ ∈ Finset.Icc 1 R,
          (|(ArithmeticFunction.moebius q₁ : ℤ)| : ℝ) / (Nat.totient q₁ : ℝ) *
          ((|(ArithmeticFunction.moebius q₂ : ℤ)| : ℝ) / (Nat.totient q₂ : ℝ)) *
          ∑ d₁ ∈ q₁.divisors, ∑ d₂ ∈ q₂.divisors,
            ((d₁ : ℝ) * (|(ArithmeticFunction.moebius (q₁ / d₁) : ℤ)| : ℝ)) *
            ((d₂ : ℝ) * (|(ArithmeticFunction.moebius (q₂ / d₂) : ℤ)| : ℝ)) := by
      unfold W1
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q₂ _ => ?_
      have hinner :
          (∑ d₁ ∈ q₁.divisors, (d₁ : ℝ) * (|(ArithmeticFunction.moebius (q₁ / d₁) : ℤ)| : ℝ)) *
          (∑ d₂ ∈ q₂.divisors, (d₂ : ℝ) * (|(ArithmeticFunction.moebius (q₂ / d₂) : ℤ)| : ℝ)) =
          ∑ d₁ ∈ q₁.divisors, ∑ d₂ ∈ q₂.divisors,
            ((d₁ : ℝ) * (|(ArithmeticFunction.moebius (q₁ / d₁) : ℤ)| : ℝ)) *
            ((d₂ : ℝ) * (|(ArithmeticFunction.moebius (q₂ / d₂) : ℤ)| : ℝ)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun d₁ _ => Finset.mul_sum _ _ _
      rw [← hinner]; ring
    rw [hW1sq]
    refine Finset.sum_le_sum fun q₁ _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q₂ _ => ?_)
    rw [← mul_sub, abs_mul, abs_mul, abs_div, abs_div,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.totient q₁)),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.totient q₂)),
      abs_intCast_eq, abs_intCast_eq]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d₁ hd₁ => ?_)
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d₂ hd₂ => ?_)
    rw [← mul_sub, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d₁),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d₂), abs_intCast_eq, abs_intCast_eq]
    have hcnt := card_two_div_add X h d₁ d₂
      (Nat.pos_of_mem_divisors hd₁) (Nat.pos_of_mem_divisors hd₂)
    exact mul_le_of_le_one_right (by positivity) hcnt
  exact hdiff_le.trans (pow_le_pow_left₀ (W1_nonneg R) (W1_le R) 2)

lemma g2_prog_sub_bound (R X M d : ℕ) (hd : Squarefree d) (hdR : d ≤ R) (hXM : X ≤ M) :
    |Finset.sum ((Finset.Icc 1 X).filter (fun k => d ∣ (M - k))) (fun k => g2 R k) -
      (if Nat.Coprime d M then (X : ℝ) / (Nat.totient d : ℝ) else 0)| ≤ W1 R := by
  have hdpos : 1 ≤ d := Nat.pos_of_ne_zero hd.ne_zero
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne_zero
  have hexp :
      ∑ k ∈ (Finset.Icc 1 X).filter (fun k => d ∣ (M - k)), g2 R k =
      ∑ q ∈ Finset.Icc 1 R,
        ((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) *
        ∑ d₂ ∈ q.divisors, (d₂ : ℝ) * ((ArithmeticFunction.moebius (q / d₂) : ℤ) : ℝ) *
          (((Finset.Icc 1 X).filter (fun k => d₂ ∣ k ∧ d ∣ (M - k))).card : ℝ) := by
    simp_rw [g2_expand]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.mul_sum]; congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₂ _ => ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm,
      Finset.filter_filter]
    have hset : (Finset.Icc 1 X).filter (fun k => d ∣ (M - k) ∧ d₂ ∣ k) =
        (Finset.Icc 1 X).filter (fun k => d₂ ∣ k ∧ d ∣ (M - k)) := by
      ext k; simp only [Finset.mem_filter]; tauto
    rw [hset]
  have hmain :
      (if Nat.Coprime d M then (X : ℝ) / (Nat.totient d : ℝ) else 0) =
      ∑ q ∈ Finset.Icc 1 R,
        ((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) *
        ∑ d₂ ∈ q.divisors, (d₂ : ℝ) * ((ArithmeticFunction.moebius (q / d₂) : ℤ) : ℝ) *
          ((X : ℝ) * (if Nat.gcd d₂ d ∣ M then (Nat.gcd d₂ d : ℝ) / ((d₂ : ℝ) * (d : ℝ)) else 0)) := by
    have hstep : ∀ q ∈ Finset.Icc 1 R,
        ((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) *
        ∑ d₂ ∈ q.divisors, (d₂ : ℝ) * ((ArithmeticFunction.moebius (q / d₂) : ℤ) : ℝ) *
          ((X : ℝ) * (if Nat.gcd d₂ d ∣ M then (Nat.gcd d₂ d : ℝ) / ((d₂ : ℝ) * (d : ℝ)) else 0)) =
        if q ∣ d then
          ((X : ℝ) / (d : ℝ)) * (((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) * (cRam q M : ℝ))
        else 0 := by
      intro q _
      by_cases hsq : Squarefree q
      · have hcancel :
            ∑ d₂ ∈ q.divisors, (d₂ : ℝ) * ((ArithmeticFunction.moebius (q / d₂) : ℤ) : ℝ) *
              ((X : ℝ) * (if Nat.gcd d₂ d ∣ M then (Nat.gcd d₂ d : ℝ) / ((d₂ : ℝ) * (d : ℝ)) else 0)) =
            ((X : ℝ) / (d : ℝ)) * ∑ d₂ ∈ q.divisors, ((ArithmeticFunction.moebius (q / d₂) : ℤ) : ℝ) *
              (if Nat.gcd d₂ d ∣ M then (Nat.gcd d₂ d : ℝ) else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d₂ hd₂ => ?_
          have hd2_ne : (d₂ : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd₂).ne'
          split_ifs
          · field_simp [hd2_ne, hd_ne]
          · ring
        rw [hcancel, squarefree_ker_sum_fixed hsq hdpos M]
        split_ifs <;> ring
      · have hmob0 : ArithmeticFunction.moebius q = 0 :=
          ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq
        simp [hmob0]
    rw [Finset.sum_congr rfl hstep, ← Finset.sum_filter, ← Finset.mul_sum]
    have hfilt : (Finset.Icc 1 R).filter (fun q => q ∣ d) = d.divisors := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨_, hqd⟩; exact ⟨hqd, hd.ne_zero⟩
      · rintro ⟨hqd, _⟩
        have hqpos : 1 ≤ q := Nat.pos_of_dvd_of_pos hqd (Nat.pos_of_ne_zero hd.ne_zero)
        have hqle : q ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hd.ne_zero) hqd
        exact ⟨⟨hqpos, hqle.trans hdR⟩, hqd⟩
    rw [hfilt, sum_moebius_div_totient_cRam_divisors hd M]
    split_ifs
    · field_simp [hd_ne]
    · ring
  rw [hexp, hmain, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  unfold W1
  refine Finset.sum_le_sum fun q _ => ?_
  rw [← mul_sub, abs_mul, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.totient q)),
    abs_intCast_eq]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d₂ hd₂ => ?_)
  rw [← mul_sub, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d₂), abs_intCast_eq]
  have hcnt := card_two_div_sub X M d₂ d (Nat.pos_of_mem_divisors hd₂) hdpos hXM
  exact mul_le_of_le_one_right (by positivity) hcnt

lemma g2_prog_add_bound (R X h d : ℕ) (hd : Squarefree d) (hdR : d ≤ R) :
    |Finset.sum ((Finset.Icc 1 X).filter (fun k => d ∣ (k + h))) (fun k => g2 R k) -
      (if Nat.Coprime d h then (X : ℝ) / (Nat.totient d : ℝ) else 0)| ≤ W1 R := by
  have hdpos : 1 ≤ d := Nat.pos_of_ne_zero hd.ne_zero
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne_zero
  have hexp :
      ∑ k ∈ (Finset.Icc 1 X).filter (fun k => d ∣ (k + h)), g2 R k =
      ∑ q ∈ Finset.Icc 1 R,
        ((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) *
        ∑ d₂ ∈ q.divisors, (d₂ : ℝ) * ((ArithmeticFunction.moebius (q / d₂) : ℤ) : ℝ) *
          (((Finset.Icc 1 X).filter (fun k => d₂ ∣ k ∧ d ∣ (k + h))).card : ℝ) := by
    simp_rw [g2_expand]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.mul_sum]; congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₂ _ => ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm,
      Finset.filter_filter]
    have hset : (Finset.Icc 1 X).filter (fun k => d ∣ (k + h) ∧ d₂ ∣ k) =
        (Finset.Icc 1 X).filter (fun k => d₂ ∣ k ∧ d ∣ (k + h)) := by
      ext k; simp only [Finset.mem_filter]; tauto
    rw [hset]
  have hmain :
      (if Nat.Coprime d h then (X : ℝ) / (Nat.totient d : ℝ) else 0) =
      ∑ q ∈ Finset.Icc 1 R,
        ((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) *
        ∑ d₂ ∈ q.divisors, (d₂ : ℝ) * ((ArithmeticFunction.moebius (q / d₂) : ℤ) : ℝ) *
          ((X : ℝ) * (if Nat.gcd d₂ d ∣ h then (Nat.gcd d₂ d : ℝ) / ((d₂ : ℝ) * (d : ℝ)) else 0)) := by
    have hstep : ∀ q ∈ Finset.Icc 1 R,
        ((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) *
        ∑ d₂ ∈ q.divisors, (d₂ : ℝ) * ((ArithmeticFunction.moebius (q / d₂) : ℤ) : ℝ) *
          ((X : ℝ) * (if Nat.gcd d₂ d ∣ h then (Nat.gcd d₂ d : ℝ) / ((d₂ : ℝ) * (d : ℝ)) else 0)) =
        if q ∣ d then
          ((X : ℝ) / (d : ℝ)) * (((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) * (cRam q h : ℝ))
        else 0 := by
      intro q _
      by_cases hsq : Squarefree q
      · have hcancel :
            ∑ d₂ ∈ q.divisors, (d₂ : ℝ) * ((ArithmeticFunction.moebius (q / d₂) : ℤ) : ℝ) *
              ((X : ℝ) * (if Nat.gcd d₂ d ∣ h then (Nat.gcd d₂ d : ℝ) / ((d₂ : ℝ) * (d : ℝ)) else 0)) =
            ((X : ℝ) / (d : ℝ)) * ∑ d₂ ∈ q.divisors, ((ArithmeticFunction.moebius (q / d₂) : ℤ) : ℝ) *
              (if Nat.gcd d₂ d ∣ h then (Nat.gcd d₂ d : ℝ) else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d₂ hd₂ => ?_
          have hd2_ne : (d₂ : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd₂).ne'
          split_ifs
          · field_simp [hd2_ne, hd_ne]
          · ring
        rw [hcancel, squarefree_ker_sum_fixed hsq hdpos h]
        split_ifs <;> ring
      · have hmob0 : ArithmeticFunction.moebius q = 0 :=
          ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq
        simp [hmob0]
    rw [Finset.sum_congr rfl hstep, ← Finset.sum_filter, ← Finset.mul_sum]
    have hfilt : (Finset.Icc 1 R).filter (fun q => q ∣ d) = d.divisors := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨_, hqd⟩; exact ⟨hqd, hd.ne_zero⟩
      · rintro ⟨hqd, _⟩
        have hqpos : 1 ≤ q := Nat.pos_of_dvd_of_pos hqd (Nat.pos_of_ne_zero hd.ne_zero)
        have hqle : q ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hd.ne_zero) hqd
        exact ⟨⟨hqpos, hqle.trans hdR⟩, hqd⟩
    rw [hfilt, sum_moebius_div_totient_cRam_divisors hd h]
    split_ifs
    · field_simp [hd_ne]
    · ring
  rw [hexp, hmain, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  unfold W1
  refine Finset.sum_le_sum fun q _ => ?_
  rw [← mul_sub, abs_mul, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.totient q)),
    abs_intCast_eq]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d₂ hd₂ => ?_)
  rw [← mul_sub, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d₂), abs_intCast_eq]
  have hcnt := card_two_div_add X h d₂ d (Nat.pos_of_mem_divisors hd₂) hdpos
  exact mul_le_of_le_one_right (by positivity) hcnt

/-! ## Section 5: `Λ` progression error for coprime & non-coprime classes, and `f2 * g2` bounds -/

lemma vonMangoldt_sum_dvd_prime_le (X p : ℕ) (hp : p.Prime) (hX : 1 ≤ X) :
    Finset.sum ((Finset.Icc 1 X).filter (fun k => p ∣ k)) ArithmeticFunction.vonMangoldt ≤
      Real.log (X : ℝ) := by
  have hsub : ((Finset.Icc 1 X).filter (fun k => p ∣ k ∧ ArithmeticFunction.vonMangoldt k ≠ 0)) ⊆
      (Finset.Icc 1 (Nat.log p X)).image (fun m => p ^ m) := by
    intro k hk
    obtain ⟨hk_icc, hpk, hlam⟩ := Finset.mem_filter.mp hk
    have hkX : k ≤ X := (Finset.mem_Icc.mp hk_icc).2
    have hpp : IsPrimePow k := by
      by_contra h
      exact hlam (by simp [ArithmeticFunction.vonMangoldt_apply, h])
    rcases hpp with ⟨r, m, hr, hm, rfl⟩
    have hr_nat : r.Prime := Nat.prime_iff.mpr hr
    have hpr : p ∣ r := hp.dvd_of_dvd_pow hpk
    have hreq : p = r := (hr_nat.eq_one_or_self_of_dvd p hpr).resolve_left hp.ne_one
    subst hreq
    refine Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨by omega, ?_⟩, rfl⟩
    exact Nat.le_log_of_pow_le hp.one_lt hkX
  have hsum_eq :
      ∑ k ∈ (Finset.Icc 1 X).filter (fun k => p ∣ k), ArithmeticFunction.vonMangoldt k =
      ∑ k ∈ (Finset.Icc 1 X).filter (fun k => p ∣ k ∧ ArithmeticFunction.vonMangoldt k ≠ 0),
        ArithmeticFunction.vonMangoldt k := by
    symm
    refine Finset.sum_subset (fun k hk => ?_) (fun k hk hnot => ?_)
    · obtain ⟨h1, h2, _⟩ := Finset.mem_filter.mp hk
      exact Finset.mem_filter.mpr ⟨h1, h2⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hk
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨h1, h2, hne⟩)
  rw [hsum_eq]
  calc
    ∑ k ∈ (Finset.Icc 1 X).filter (fun k => p ∣ k ∧ ArithmeticFunction.vonMangoldt k ≠ 0),
        ArithmeticFunction.vonMangoldt k
      ≤ ∑ k ∈ (Finset.Icc 1 (Nat.log p X)).image (fun m => p ^ m), ArithmeticFunction.vonMangoldt k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ ≤ ∑ m ∈ Finset.Icc 1 (Nat.log p X), Real.log (p : ℝ) := by
        rw [Finset.sum_image (fun a _ b _ h => Nat.pow_right_injective hp.two_le h)]
        refine Finset.sum_le_sum fun m hm => ?_
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega : m ≠ 0),
          ArithmeticFunction.vonMangoldt_apply_prime hp]
    _ = (Nat.log p X : ℝ) * Real.log (p : ℝ) := by
        rw [Finset.sum_const, Nat.card_Icc]
        simp only [Nat.add_sub_cancel, nsmul_eq_mul]
    _ = Real.log (((p ^ Nat.log p X : ℕ) : ℝ)) := by
        rw [Nat.cast_pow, Real.log_pow]
    _ ≤ Real.log (X : ℝ) := by
        refine Real.log_le_log (by exact_mod_cast pow_pos hp.pos _) ?_
        exact_mod_cast Nat.pow_log_le_self p (by omega : X ≠ 0)

lemma vonMangoldt_prog_bound_gen {C : ℝ} (hC : 0 < C)
    (hProg : ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |Finset.sum ((Finset.range (X + 1)).filter (fun k => HMod.hMod k q = HMod.hMod a q))
        ArithmeticFunction.vonMangoldt - (X : ℝ) / (Nat.totient q : ℝ)| ≤
        C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2)
    (X d a : ℕ) (hd : 1 ≤ d) (hX : 2 ≤ X) :
    |Finset.sum ((Finset.Icc 1 X).filter (fun k => HMod.hMod k d = HMod.hMod a d))
        ArithmeticFunction.vonMangoldt -
      (if Nat.Coprime d a then (X : ℝ) / (Nat.totient d : ℝ) else 0)| ≤
      C * Real.sqrt (X : ℝ) * (Real.log (2 * (d : ℝ) * (X : ℝ))) ^ 2 + Real.log (X : ℝ) := by
  have hrange_eq :
      ∑ k ∈ (Finset.Icc 1 X).filter (fun k => HMod.hMod k d = HMod.hMod a d), ArithmeticFunction.vonMangoldt k =
      ∑ k ∈ (Finset.range (X + 1)).filter (fun k => HMod.hMod k d = HMod.hMod a d), ArithmeticFunction.vonMangoldt k := by
    refine Finset.sum_subset (fun k hk => ?_) (fun k hk hnot => ?_)
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hk
      have hle := (Finset.mem_Icc.mp h1).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h2⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hk
      have hk0 : k = 0 := by
        by_contra hne
        have hlt := Finset.mem_range.mp h1
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, h2⟩)
      subst hk0
      exact ArithmeticFunction.map_zero
  by_cases hcop : Nat.Coprime d a
  · rw [if_pos hcop, hrange_eq]
    have h := hProg d a X (by omega) hcop.symm hX
    have hlog_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
    linarith
  · rw [if_neg hcop, sub_zero]
    have hnn : 0 ≤ ∑ k ∈ (Finset.Icc 1 X).filter (fun k => HMod.hMod k d = HMod.hMod a d),
        ArithmeticFunction.vonMangoldt k :=
      Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
    rw [abs_of_nonneg hnn]
    have hgcd_gt : 1 < Nat.gcd d a := by
      have hpos : 0 < Nat.gcd d a := Nat.gcd_pos_of_pos_left a (by omega)
      have hne1 : Nat.gcd d a ≠ 1 := hcop
      omega
    set p := (Nat.gcd d a).minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpd : p ∣ d := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left d a)
    have hpa : p ∣ a := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right d a)
    have hsub : (Finset.Icc 1 X).filter (fun k => HMod.hMod k d = HMod.hMod a d) ⊆
        (Finset.Icc 1 X).filter (fun k => p ∣ k) := by
      intro k hk
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hk
      refine Finset.mem_filter.mpr ⟨h1, ?_⟩
      have hkp : HMod.hMod k p = HMod.hMod a p := by
        rw [← Nat.mod_mod_of_dvd k hpd, h2, Nat.mod_mod_of_dvd a hpd]
      exact Nat.dvd_of_mod_eq_zero (hkp.trans (Nat.mod_eq_zero_of_dvd hpa))
    have hle := (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)).trans
      (vonMangoldt_sum_dvd_prime_le X p hp (by omega))
    have hCnn : 0 ≤ C * Real.sqrt (X : ℝ) * (Real.log (2 * (d : ℝ) * (X : ℝ))) ^ 2 := by positivity
    linarith

lemma fg_conv_sub_bound {C : ℝ} (hC : 0 < C)
    (hProg : ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |Finset.sum ((Finset.range (X + 1)).filter (fun k => HMod.hMod k q = HMod.hMod a q))
        ArithmeticFunction.vonMangoldt - (X : ℝ) / (Nat.totient q : ℝ)| ≤
        C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2)
    (R M : ℕ) (hR : 1 ≤ R) (hM : 3 ≤ M) :
    |Finset.sum (Finset.Icc 1 (M - 1)) (fun k => f2 R k * g2 R (M - k))| ≤
      ((R : ℝ) * (Real.log ((R : ℝ) + 1) + 2) ^ 3) *
        (C * Real.sqrt ((M - 1 : ℕ) : ℝ) * (Real.log (2 * (R : ℝ) * ((M - 1 : ℕ) : ℝ))) ^ 2 +
          Real.log ((M - 1 : ℕ) : ℝ) + (R : ℝ) * (Real.log ((R : ℝ) + 1) + 2) ^ 3) := by
  have hexp :
      ∑ k ∈ Finset.Icc 1 (M - 1), f2 R k * g2 R (M - k) =
      ∑ q ∈ Finset.Icc 1 R,
        ((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) *
        ∑ d ∈ q.divisors, (d : ℝ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℝ) *
          ∑ k ∈ (Finset.Icc 1 (M - 1)).filter (fun k => d ∣ (M - k)), f2 R k := by
    have hstep1 :
        ∑ k ∈ Finset.Icc 1 (M - 1), f2 R k * g2 R (M - k) =
        ∑ k ∈ Finset.Icc 1 (M - 1), ∑ q ∈ Finset.Icc 1 R,
          ((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) *
          ∑ d ∈ q.divisors, if d ∣ (M - k) then
            (d : ℝ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℝ) * f2 R k else 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [g2_expand, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← mul_assoc, mul_comm (f2 R k), mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun d _ => by split_ifs <;> ring
    rw [hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.mul_sum]; congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, ← Finset.mul_sum]
  rw [hexp]
  set E : ℝ := C * Real.sqrt ((M - 1 : ℕ) : ℝ) * (Real.log (2 * (R : ℝ) * ((M - 1 : ℕ) : ℝ))) ^ 2 +
    Real.log ((M - 1 : ℕ) : ℝ) + W1 R
  have hE_nn : 0 ≤ E := by
    have h1 : 0 ≤ Real.log ((M - 1 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M - 1))
    have h2 : 0 ≤ W1 R := W1_nonneg R
    dsimp only [E]; positivity
  have hbound :
      |∑ q ∈ Finset.Icc 1 R,
        ((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) *
        ∑ d ∈ q.divisors, (d : ℝ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℝ) *
          ∑ k ∈ (Finset.Icc 1 (M - 1)).filter (fun k => d ∣ (M - k)), f2 R k| ≤ W1 R * E := by
    rw [W1, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hq => ?_)
    have hqR : q ≤ R := (Finset.mem_Icc.mp hq).2
    by_cases hsq : Squarefree q
    · rw [abs_mul, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.totient q)),
        abs_intCast_eq, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hd => ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d), abs_intCast_eq]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hsq_d : Squarefree d := hsq.squarefree_of_dvd (Nat.mem_divisors.mp hd).1
      have hdpos : 1 ≤ d := Nat.pos_of_mem_divisors hd
      have hdR : d ≤ R := (Nat.le_of_dvd (Nat.pos_of_ne_zero hsq.ne_zero) (Nat.mem_divisors.mp hd).1).trans hqR
      have hfilt_eq :
          (Finset.Icc 1 (M - 1)).filter (fun k => d ∣ (M - k)) =
          (Finset.Icc 1 (M - 1)).filter (fun k => HMod.hMod k d = HMod.hMod M d) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_Icc]
        refine and_congr_right fun hk => ?_
        have hkM : k ≤ M := by omega
        constructor
        · rintro ⟨t, ht⟩
          have hMeq : M = k + d * t := by omega
          rw [hMeq, Nat.add_mul_mod_self_left]
        · intro hmod
          have hdivM := Nat.div_add_mod M d
          have hdivk := Nat.div_add_mod k d
          rw [hmod] at hdivk
          refine ⟨M / d - k / d, ?_⟩
          have hle : k / d ≤ M / d := Nat.div_le_div_right hkM
          rw [Nat.mul_sub_left_distrib]
          omega
      have hf2_split :
          ∑ k ∈ (Finset.Icc 1 (M - 1)).filter (fun k => d ∣ (M - k)), f2 R k =
          (∑ k ∈ (Finset.Icc 1 (M - 1)).filter (fun k => HMod.hMod k d = HMod.hMod M d),
            ArithmeticFunction.vonMangoldt k -
            if Nat.Coprime d M then ((M - 1 : ℕ) : ℝ) / (Nat.totient d : ℝ) else 0) -
          (∑ k ∈ (Finset.Icc 1 (M - 1)).filter (fun k => d ∣ (M - k)), g2 R k -
            if Nat.Coprime d M then ((M - 1 : ℕ) : ℝ) / (Nat.totient d : ℝ) else 0) := by
        unfold f2
        rw [Finset.sum_sub_distrib, ← hfilt_eq]
        ring
      rw [hf2_split]
      have hlam := vonMangoldt_prog_bound_gen hC hProg (M - 1) d M hdpos (by omega)
      have hg2 := g2_prog_sub_bound R (M - 1) M d hsq_d hdR (Nat.sub_le M 1)
      have hM1pos : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M - 1)
      have hdpos_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hlog_mono : Real.log (2 * (d : ℝ) * ((M - 1 : ℕ) : ℝ)) ≤
          Real.log (2 * (R : ℝ) * ((M - 1 : ℕ) : ℝ)) := by
        refine Real.log_le_log (by positivity) ?_
        have hdR' : (d : ℝ) ≤ (R : ℝ) := by exact_mod_cast hdR
        nlinarith
      have hlog_nn : 0 ≤ Real.log (2 * (d : ℝ) * ((M - 1 : ℕ) : ℝ)) := by
        refine Real.log_nonneg ?_
        have hd1r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdpos
        have hM1r : (2 : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ M - 1 by omega)
        nlinarith
      have hlog_sq := pow_le_pow_left₀ hlog_nn hlog_mono 2
      have hlam' : |∑ k ∈ (Finset.Icc 1 (M - 1)).filter (fun k => HMod.hMod k d = HMod.hMod M d),
            ArithmeticFunction.vonMangoldt k -
            if Nat.Coprime d M then ((M - 1 : ℕ) : ℝ) / (Nat.totient d : ℝ) else 0| ≤
          C * Real.sqrt ((M - 1 : ℕ) : ℝ) * (Real.log (2 * (R : ℝ) * ((M - 1 : ℕ) : ℝ))) ^ 2 +
            Real.log ((M - 1 : ℕ) : ℝ) := by
        calc
          _ ≤ C * Real.sqrt ((M - 1 : ℕ) : ℝ) * (Real.log (2 * (d : ℝ) * ((M - 1 : ℕ) : ℝ))) ^ 2 +
                Real.log ((M - 1 : ℕ) : ℝ) := hlam
          _ ≤ _ := by
              have hCsq : 0 ≤ C * Real.sqrt ((M - 1 : ℕ) : ℝ) := by positivity
              linarith [mul_le_mul_of_nonneg_left hlog_sq hCsq]
      exact (abs_sub _ _).trans (by dsimp only [E]; linarith)
    · have hmob0 : ArithmeticFunction.moebius q = 0 :=
        ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq
      simp [hmob0]
  have hE_le : E ≤ C * Real.sqrt ((M - 1 : ℕ) : ℝ) * (Real.log (2 * (R : ℝ) * ((M - 1 : ℕ) : ℝ))) ^ 2 +
      Real.log ((M - 1 : ℕ) : ℝ) + (R : ℝ) * (Real.log ((R : ℝ) + 1) + 2) ^ 3 := by
    dsimp only [E]
    linarith [W1_le R]
  exact hbound.trans (mul_le_mul (W1_le R) hE_le hE_nn (by
    have hlog_nn : 0 ≤ Real.log ((R : ℝ) + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) R])
    positivity))

private lemma coprime_neg_mod (d h : ℕ) (hd : 1 ≤ d) :
    Nat.Coprime d (HMod.hMod (d - HMod.hMod h d) d) ↔ Nat.Coprime d h := by
  have hmod_lt : HMod.hMod h d < d := Nat.mod_lt h (by omega)
  by_cases hm0 : HMod.hMod h d = 0
  · have ha0 : HMod.hMod (d - HMod.hMod h d) d = 0 := by rw [hm0, Nat.sub_zero, Nat.mod_self]
    have hdh : d ∣ h := Nat.dvd_of_mod_eq_zero hm0
    rw [ha0]
    simp only [Nat.coprime_zero_right]
    exact ⟨fun h1 => h1 ▸ Nat.coprime_one_left h,
      fun hcop => Nat.dvd_one.mp ((Nat.coprime_iff_gcd_eq_one.mp hcop) ▸ Nat.dvd_gcd (dvd_refl d) hdh)⟩
  · have ha_eq : HMod.hMod (d - HMod.hMod h d) d = d - HMod.hMod h d := Nat.mod_eq_of_lt (by omega)
    have hsum : (d - HMod.hMod h d) + HMod.hMod h d = d := by omega
    have hgcd1 : Nat.gcd d (d - HMod.hMod h d) = Nat.gcd d (HMod.hMod h d) := by
      have h1 : Nat.gcd d (d - HMod.hMod h d) ∣ HMod.hMod h d :=
        (Nat.dvd_add_right (Nat.gcd_dvd_right _ _)).mp (hsum.symm ▸ Nat.gcd_dvd_left _ _)
      have h2 : Nat.gcd d (HMod.hMod h d) ∣ d - HMod.hMod h d :=
        (Nat.dvd_add_left (Nat.gcd_dvd_right _ _)).mp (hsum.symm ▸ Nat.gcd_dvd_left _ _)
      exact Nat.dvd_antisymm (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) h1)
        (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) h2)
    rw [ha_eq, Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_gcd_eq_one, hgcd1,
      Nat.gcd_comm d (HMod.hMod h d), ← Nat.gcd_rec d h, Nat.gcd_comm]

lemma fg_conv_add_bound {C : ℝ} (hC : 0 < C)
    (hProg : ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |Finset.sum ((Finset.range (X + 1)).filter (fun k => HMod.hMod k q = HMod.hMod a q))
        ArithmeticFunction.vonMangoldt - (X : ℝ) / (Nat.totient q : ℝ)| ≤
        C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2)
    (R X h : ℕ) (hR : 1 ≤ R) (hX : 2 ≤ X) :
    |Finset.sum (Finset.Icc 1 X) (fun k => f2 R k * g2 R (k + h))| ≤
      ((R : ℝ) * (Real.log ((R : ℝ) + 1) + 2) ^ 3) *
        (C * Real.sqrt (X : ℝ) * (Real.log (2 * (R : ℝ) * (X : ℝ))) ^ 2 +
          Real.log (X : ℝ) + (R : ℝ) * (Real.log ((R : ℝ) + 1) + 2) ^ 3) := by
  have hexp :
      ∑ k ∈ Finset.Icc 1 X, f2 R k * g2 R (k + h) =
      ∑ q ∈ Finset.Icc 1 R,
        ((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) *
        ∑ d ∈ q.divisors, (d : ℝ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℝ) *
          ∑ k ∈ (Finset.Icc 1 X).filter (fun k => d ∣ (k + h)), f2 R k := by
    have hstep1 :
        ∑ k ∈ Finset.Icc 1 X, f2 R k * g2 R (k + h) =
        ∑ k ∈ Finset.Icc 1 X, ∑ q ∈ Finset.Icc 1 R,
          ((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) *
          ∑ d ∈ q.divisors, if d ∣ (k + h) then
            (d : ℝ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℝ) * f2 R k else 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [g2_expand, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← mul_assoc, mul_comm (f2 R k), mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun d _ => by split_ifs <;> ring
    rw [hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.mul_sum]; congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, ← Finset.mul_sum]
  rw [hexp]
  set E : ℝ := C * Real.sqrt (X : ℝ) * (Real.log (2 * (R : ℝ) * (X : ℝ))) ^ 2 +
    Real.log (X : ℝ) + W1 R
  have hE_nn : 0 ≤ E := by
    have h1 : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
    have h2 : 0 ≤ W1 R := W1_nonneg R
    dsimp only [E]; positivity
  have hbound :
      |∑ q ∈ Finset.Icc 1 R,
        ((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) *
        ∑ d ∈ q.divisors, (d : ℝ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℝ) *
          ∑ k ∈ (Finset.Icc 1 X).filter (fun k => d ∣ (k + h)), f2 R k| ≤ W1 R * E := by
    rw [W1, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hq => ?_)
    have hqR : q ≤ R := (Finset.mem_Icc.mp hq).2
    by_cases hsq : Squarefree q
    · rw [abs_mul, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.totient q)),
        abs_intCast_eq, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hd => ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d), abs_intCast_eq]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hsq_d : Squarefree d := hsq.squarefree_of_dvd (Nat.mem_divisors.mp hd).1
      have hdpos : 1 ≤ d := Nat.pos_of_mem_divisors hd
      have hdR : d ≤ R := (Nat.le_of_dvd (Nat.pos_of_ne_zero hsq.ne_zero) (Nat.mem_divisors.mp hd).1).trans hqR
      let a : ℕ := HMod.hMod (d - HMod.hMod h d) d
      have hcop_iff : Nat.Coprime d a ↔ Nat.Coprime d h := coprime_neg_mod d h hdpos
      have hfilt_eq :
          (Finset.Icc 1 X).filter (fun k => d ∣ (k + h)) =
          (Finset.Icc 1 X).filter (fun k => HMod.hMod k d = HMod.hMod a d) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_Icc]
        refine and_congr_right fun _ => ?_
        have hlt_k : HMod.hMod k d < d := Nat.mod_lt k (by omega)
        have hlt_h : HMod.hMod h d < d := Nat.mod_lt h (by omega)
        have hmod_a : HMod.hMod a d = a := Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))
        rw [hmod_a]
        constructor
        · intro hdvd
          have h0 : HMod.hMod (k + h) d = 0 := Nat.mod_eq_zero_of_dvd hdvd
          rw [Nat.add_mod] at h0
          dsimp only [a]
          by_cases hm0 : HMod.hMod h d = 0
          · rw [hm0, add_zero, Nat.mod_mod] at h0
            rw [hm0, Nat.sub_zero, Nat.mod_self, h0]
          · have hsum : HMod.hMod k d + HMod.hMod h d = d := by
              by_contra hne
              by_cases hlt : HMod.hMod k d + HMod.hMod h d < d
              · rw [Nat.mod_eq_of_lt hlt] at h0; omega
              · have hlt2 : HMod.hMod k d + HMod.hMod h d - d < d := by omega
                have hsubm : HMod.hMod (HMod.hMod k d + HMod.hMod h d) d =
                    HMod.hMod k d + HMod.hMod h d - d := by
                  rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2]
                rw [hsubm] at h0; omega
            rw [Nat.mod_eq_of_lt (by omega : d - HMod.hMod h d < d)]
            omega
        · intro hkm
          have h0 : HMod.hMod (k + h) d = 0 := by
            rw [Nat.add_mod, hkm]
            dsimp only [a]
            by_cases hm0 : HMod.hMod h d = 0
            · simp [hm0]
            · rw [Nat.mod_eq_of_lt (by omega : d - HMod.hMod h d < d)]
              have : d - HMod.hMod h d + HMod.hMod h d = d := by omega
              rw [this, Nat.mod_self]
          exact Nat.dvd_of_mod_eq_zero h0
      have hite_eq :
          (if Nat.Coprime d a then (X : ℝ) / (Nat.totient d : ℝ) else 0) =
          (if Nat.Coprime d h then (X : ℝ) / (Nat.totient d : ℝ) else 0) := by
        by_cases hc : Nat.Coprime d h
        · rw [if_pos (hcop_iff.mpr hc), if_pos hc]
        · have hc' : ¬ Nat.Coprime d a := fun h1 => hc (hcop_iff.mp h1)
          rw [if_neg hc', if_neg hc]
      have hf2_split :
          ∑ k ∈ (Finset.Icc 1 X).filter (fun k => d ∣ (k + h)), f2 R k =
          (∑ k ∈ (Finset.Icc 1 X).filter (fun k => HMod.hMod k d = HMod.hMod a d),
            ArithmeticFunction.vonMangoldt k -
            if Nat.Coprime d a then (X : ℝ) / (Nat.totient d : ℝ) else 0) -
          (∑ k ∈ (Finset.Icc 1 X).filter (fun k => d ∣ (k + h)), g2 R k -
            if Nat.Coprime d h then (X : ℝ) / (Nat.totient d : ℝ) else 0) := by
        unfold f2
        rw [Finset.sum_sub_distrib, ← hfilt_eq, hite_eq]
        ring
      rw [hf2_split]
      have hlam := vonMangoldt_prog_bound_gen hC hProg X d a hdpos hX
      have hg2 := g2_prog_add_bound R X h d hsq_d hdR
      have hdpos_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hXpos_r : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
      have hlog_mono : Real.log (2 * (d : ℝ) * (X : ℝ)) ≤ Real.log (2 * (R : ℝ) * (X : ℝ)) := by
        refine Real.log_le_log (by positivity) ?_
        have hdR' : (d : ℝ) ≤ (R : ℝ) := by exact_mod_cast hdR
        nlinarith
      have hlog_nn : 0 ≤ Real.log (2 * (d : ℝ) * (X : ℝ)) := by
        refine Real.log_nonneg ?_
        have hd1r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdpos
        have hXr : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
        nlinarith
      have hlog_sq := pow_le_pow_left₀ hlog_nn hlog_mono 2
      have hlam' : |∑ k ∈ (Finset.Icc 1 X).filter (fun k => HMod.hMod k d = HMod.hMod a d),
            ArithmeticFunction.vonMangoldt k -
            if Nat.Coprime d a then (X : ℝ) / (Nat.totient d : ℝ) else 0| ≤
          C * Real.sqrt (X : ℝ) * (Real.log (2 * (R : ℝ) * (X : ℝ))) ^ 2 + Real.log (X : ℝ) := by
        calc
          _ ≤ C * Real.sqrt (X : ℝ) * (Real.log (2 * (d : ℝ) * (X : ℝ))) ^ 2 + Real.log (X : ℝ) := hlam
          _ ≤ _ := by
              have hCsq : 0 ≤ C * Real.sqrt (X : ℝ) := by positivity
              linarith [mul_le_mul_of_nonneg_left hlog_sq hCsq]
      exact (abs_sub _ _).trans (by dsimp only [E]; linarith)
    · have hmob0 : ArithmeticFunction.moebius q = 0 :=
        ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq
      simp [hmob0]
  have hE_le : E ≤ C * Real.sqrt (X : ℝ) * (Real.log (2 * (R : ℝ) * (X : ℝ))) ^ 2 +
      Real.log (X : ℝ) + (R : ℝ) * (Real.log ((R : ℝ) + 1) + 2) ^ 3 := by
    dsimp only [E]; linarith [W1_le R]
  exact hbound.trans (mul_le_mul (W1_le R) hE_le hE_nn (by
    have hlog_nn : 0 ≤ Real.log ((R : ℝ) + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) R])
    positivity))

lemma gf_conv_add_bound {C : ℝ} (hC : 0 < C)
    (hProg : ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |Finset.sum ((Finset.range (X + 1)).filter (fun k => HMod.hMod k q = HMod.hMod a q))
        ArithmeticFunction.vonMangoldt - (X : ℝ) / (Nat.totient q : ℝ)| ≤
        C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2)
    (R X h : ℕ) (hR : 1 ≤ R) (hX : 2 ≤ X) (hh : 2 ≤ h) :
    |Finset.sum (Finset.Icc 1 X) (fun k => g2 R k * f2 R (k + h))| ≤
      ((R : ℝ) * (Real.log ((R : ℝ) + 1) + 2) ^ 3) *
        (2 * C * Real.sqrt ((X + h : ℕ) : ℝ) * (Real.log (2 * (R : ℝ) * ((X + h : ℕ) : ℝ))) ^ 2 +
          2 * Real.log ((X + h : ℕ) : ℝ) + 2 * (R : ℝ) * (Real.log ((R : ℝ) + 1) + 2) ^ 3) := by
  have hexp :
      ∑ k ∈ Finset.Icc 1 X, g2 R k * f2 R (k + h) =
      ∑ q ∈ Finset.Icc 1 R,
        ((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) *
        ∑ d ∈ q.divisors, (d : ℝ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℝ) *
          ∑ k ∈ (Finset.Icc 1 X).filter (fun k => d ∣ k), f2 R (k + h) := by
    have hstep1 :
        ∑ k ∈ Finset.Icc 1 X, g2 R k * f2 R (k + h) =
        ∑ k ∈ Finset.Icc 1 X, ∑ q ∈ Finset.Icc 1 R,
          ((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) *
          ∑ d ∈ q.divisors, if d ∣ k then
            (d : ℝ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℝ) * f2 R (k + h) else 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [g2_expand, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun d _ => by split_ifs <;> ring
    rw [hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.mul_sum]; congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, ← Finset.mul_sum]
  rw [hexp]
  set E1 : ℝ := C * Real.sqrt ((X + h : ℕ) : ℝ) * (Real.log (2 * (R : ℝ) * ((X + h : ℕ) : ℝ))) ^ 2 +
    Real.log ((X + h : ℕ) : ℝ) + W1 R
  have hE1_nn : 0 ≤ E1 := by
    have h1 : 0 ≤ Real.log ((X + h : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X + h))
    have h2 : 0 ≤ W1 R := W1_nonneg R
    dsimp only [E1]; positivity
  have hbound :
      |∑ q ∈ Finset.Icc 1 R,
        ((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) *
        ∑ d ∈ q.divisors, (d : ℝ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℝ) *
          ∑ k ∈ (Finset.Icc 1 X).filter (fun k => d ∣ k), f2 R (k + h)| ≤ W1 R * (2 * E1) := by
    rw [W1, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hq => ?_)
    have hqR : q ≤ R := (Finset.mem_Icc.mp hq).2
    by_cases hsq : Squarefree q
    · rw [abs_mul, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.totient q)),
        abs_intCast_eq, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hd => ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d), abs_intCast_eq]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hsq_d : Squarefree d := hsq.squarefree_of_dvd (Nat.mem_divisors.mp hd).1
      have hdpos : 1 ≤ d := Nat.pos_of_mem_divisors hd
      have hdR : d ≤ R := (Nat.le_of_dvd (Nat.pos_of_ne_zero hsq.ne_zero) (Nat.mem_divisors.mp hd).1).trans hqR
      have hreindex :
          ∑ k ∈ (Finset.Icc 1 X).filter (fun k => d ∣ k), f2 R (k + h) =
          ∑ m ∈ (Finset.Icc 1 (X + h)).filter (fun m => HMod.hMod m d = HMod.hMod h d), f2 R m -
          ∑ m ∈ (Finset.Icc 1 h).filter (fun m => HMod.hMod m d = HMod.hMod h d), f2 R m := by
        have hsub_icc : Finset.Icc 1 (X + h) = Finset.Icc 1 h ∪ Finset.Icc (h + 1) (X + h) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hdisj : Disjoint (Finset.Icc 1 h) (Finset.Icc (h + 1) (X + h)) := by
          rw [Finset.disjoint_left]
          intro m h1 h2
          have := (Finset.mem_Icc.mp h1).2
          have := (Finset.mem_Icc.mp h2).1
          omega
        rw [hsub_icc, Finset.filter_union,
          Finset.sum_union (Finset.disjoint_filter_filter hdisj), add_sub_cancel_left]
        refine Finset.sum_bij (fun k _ => k + h) ?_ ?_ ?_ ?_
        · intro k hk
          obtain ⟨hk_icc, hdk⟩ := Finset.mem_filter.mp hk
          have hk1 := (Finset.mem_Icc.mp hk_icc).1
          have hkX := (Finset.mem_Icc.mp hk_icc).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
          rcases hdk with ⟨t, rfl⟩
          rw [Nat.mul_add_mod]
        · intro a _ b _ hab; omega
        · intro m hm
          obtain ⟨hm_icc, hm_mod⟩ := Finset.mem_filter.mp hm
          have hm1 := (Finset.mem_Icc.mp hm_icc).1
          have hm2 := (Finset.mem_Icc.mp hm_icc).2
          refine ⟨m - h, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, by omega⟩
          have hdivM := Nat.div_add_mod m d
          have hdivh := Nat.div_add_mod h d
          rw [hm_mod] at hdivM
          refine ⟨m / d - h / d, ?_⟩
          have hle : h / d ≤ m / d := Nat.div_le_div_right (by omega)
          rw [Nat.mul_sub_left_distrib]
          omega
        · intro k _; rfl
      have hprog_f2 : ∀ Y : ℕ, 2 ≤ Y → Y ≤ X + h →
          |∑ m ∈ (Finset.Icc 1 Y).filter (fun m => HMod.hMod m d = HMod.hMod h d), f2 R m| ≤ E1 := by
        intro Y hY2 hYle
        let a' : ℕ := HMod.hMod (d - HMod.hMod h d) d
        have hcop_iff : Nat.Coprime d a' ↔ Nat.Coprime d h := coprime_neg_mod d h hdpos
        have hfilt_a' :
            (Finset.Icc 1 Y).filter (fun m => HMod.hMod m d = HMod.hMod h d) =
            (Finset.Icc 1 Y).filter (fun m => d ∣ (m + a')) := by
          ext m
          simp only [Finset.mem_filter, Finset.mem_Icc]
          refine and_congr_right fun _ => ?_
          have hlt_m : HMod.hMod m d < d := Nat.mod_lt m (by omega)
          have hlt_h : HMod.hMod h d < d := Nat.mod_lt h (by omega)
          constructor
          · intro hmh
            have h0 : HMod.hMod (m + a') d = 0 := by
              rw [Nat.add_mod, hmh]
              dsimp only [a']
              by_cases hm0 : HMod.hMod h d = 0
              · simp [hm0]
              · rw [Nat.mod_mod, Nat.mod_eq_of_lt (by omega : d - HMod.hMod h d < d)]
                have : HMod.hMod h d + (d - HMod.hMod h d) = d := by omega
                rw [this, Nat.mod_self]
            exact Nat.dvd_of_mod_eq_zero h0
          · intro hdvd
            have h0 : HMod.hMod (m + a') d = 0 := Nat.mod_eq_zero_of_dvd hdvd
            rw [Nat.add_mod] at h0
            dsimp only [a'] at h0
            by_cases hm0 : HMod.hMod h d = 0
            · rw [hm0, Nat.sub_zero, Nat.mod_self, Nat.zero_mod, add_zero, Nat.mod_mod] at h0
              exact h0.trans hm0.symm
            · rw [Nat.mod_mod, Nat.mod_eq_of_lt (by omega : d - HMod.hMod h d < d)] at h0
              by_contra hne
              by_cases hlt : HMod.hMod m d + (d - HMod.hMod h d) < d
              · rw [Nat.mod_eq_of_lt hlt] at h0; omega
              · by_cases heq : HMod.hMod m d + (d - HMod.hMod h d) = d
                · omega
                · have hlt2 : HMod.hMod m d + (d - HMod.hMod h d) - d < d := by omega
                  have hsubm : HMod.hMod (HMod.hMod m d + (d - HMod.hMod h d)) d =
                      HMod.hMod m d + (d - HMod.hMod h d) - d := by
                    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2]
                  rw [hsubm] at h0; omega
        have hite_eq :
            (if Nat.Coprime d a' then (Y : ℝ) / (Nat.totient d : ℝ) else 0) =
            (if Nat.Coprime d h then (Y : ℝ) / (Nat.totient d : ℝ) else 0) := by
          by_cases hc : Nat.Coprime d h
          · rw [if_pos (hcop_iff.mpr hc), if_pos hc]
          · have hc' : ¬ Nat.Coprime d a' := fun h1 => hc (hcop_iff.mp h1)
            rw [if_neg hc', if_neg hc]
        have hsplit :
            ∑ m ∈ (Finset.Icc 1 Y).filter (fun m => HMod.hMod m d = HMod.hMod h d), f2 R m =
            (∑ m ∈ (Finset.Icc 1 Y).filter (fun m => HMod.hMod m d = HMod.hMod h d),
              ArithmeticFunction.vonMangoldt m -
              if Nat.Coprime d h then (Y : ℝ) / (Nat.totient d : ℝ) else 0) -
            (∑ m ∈ (Finset.Icc 1 Y).filter (fun m => d ∣ (m + a')), g2 R m -
              if Nat.Coprime d a' then (Y : ℝ) / (Nat.totient d : ℝ) else 0) := by
          unfold f2
          rw [Finset.sum_sub_distrib, ← hfilt_a', hite_eq]
          ring
        rw [hsplit]
        have hlam := vonMangoldt_prog_bound_gen hC hProg Y d h hdpos hY2
        have hg2 := g2_prog_add_bound R Y a' d hsq_d hdR
        have hYr : (Y : ℝ) ≤ ((X + h : ℕ) : ℝ) := by exact_mod_cast hYle
        have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
        have hdpos_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
        have hsqrt_le : Real.sqrt (Y : ℝ) ≤ Real.sqrt ((X + h : ℕ) : ℝ) := Real.sqrt_le_sqrt hYr
        have hlog1 : Real.log (Y : ℝ) ≤ Real.log ((X + h : ℕ) : ℝ) := Real.log_le_log hYpos hYr
        have hlog2 : Real.log (2 * (d : ℝ) * (Y : ℝ)) ≤
            Real.log (2 * (R : ℝ) * ((X + h : ℕ) : ℝ)) := by
          refine Real.log_le_log (by positivity) ?_
          have hdR' : (d : ℝ) ≤ (R : ℝ) := by exact_mod_cast hdR
          nlinarith
        have hlog_nn : 0 ≤ Real.log (2 * (d : ℝ) * (Y : ℝ)) := by
          refine Real.log_nonneg ?_
          have hd1r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdpos
          have hY2r : (2 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY2
          nlinarith
        have hlog_sq := pow_le_pow_left₀ hlog_nn hlog2 2
        have hCterm : C * Real.sqrt (Y : ℝ) * (Real.log (2 * (d : ℝ) * (Y : ℝ))) ^ 2 ≤
            C * Real.sqrt ((X + h : ℕ) : ℝ) * (Real.log (2 * (R : ℝ) * ((X + h : ℕ) : ℝ))) ^ 2 := by
          calc
            C * Real.sqrt (Y : ℝ) * (Real.log (2 * (d : ℝ) * (Y : ℝ))) ^ 2
              ≤ C * Real.sqrt ((X + h : ℕ) : ℝ) * (Real.log (2 * (d : ℝ) * (Y : ℝ))) ^ 2 :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_le hC.le) (sq_nonneg _)
            _ ≤ C * Real.sqrt ((X + h : ℕ) : ℝ) * (Real.log (2 * (R : ℝ) * ((X + h : ℕ) : ℝ))) ^ 2 :=
                mul_le_mul_of_nonneg_left hlog_sq (by positivity)
        exact (abs_sub _ _).trans (by dsimp only [E1]; linarith)
      rw [hreindex]
      exact (abs_sub _ _).trans (by linarith [hprog_f2 (X + h) (by omega) le_rfl, hprog_f2 h hh (by omega)])
    · have hmob0 : ArithmeticFunction.moebius q = 0 :=
        ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq
      simp [hmob0]
  have hE_le : 2 * E1 ≤
      2 * C * Real.sqrt ((X + h : ℕ) : ℝ) * (Real.log (2 * (R : ℝ) * ((X + h : ℕ) : ℝ))) ^ 2 +
      2 * Real.log ((X + h : ℕ) : ℝ) + 2 * (R : ℝ) * (Real.log ((R : ℝ) + 1) + 2) ^ 3 := by
    dsimp only [E1]; linarith [W1_le R]
  exact hbound.trans (mul_le_mul (W1_le R) hE_le (by linarith) (by
    have hlog_nn : 0 ≤ Real.log ((R : ℝ) + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) R])
    positivity))

end Conjectures.Goldbach.LinnikK3GrhModelAndPairEnergy
