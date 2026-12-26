-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Group.Prod

/-!
# Section 2: Cone Geometry, Bad-Set Bound, Logarithmic Capacity Cutoffs, and Radial Mollification

Formalizes the analytic and metric core of Section 2 (Lemmas 2.1, 2.2, 2.3, 2.4, 2.5):
*Weak Mixing Equals Ergodicity for Bounded Polyhedral Billiards in Every Dimension,
Classifying 1D Hard-Point Gases*

1. **Lemma 2.1 (`lem:cone-dist`)**: Exact distance minimization in Euclidean and spherical cones.
2. **Lemma 2.2 (`lem:cone-geometry`)**: Inductive quadratic tube integral bounds, concavity of `sin`,
   spherical isometric-ball radius lower bound, and half-ball shortcut exclusion.
3. **Lemma 2.3 (`lem:full-measure-flow`)**: Discretized singular-avoidance bad-set estimate and
   zero measure of finite exit times.
4. **Lemma 2.4 (`lem:log-cutoff`)**: Dyadic-shell `L^2` gradient energy bound and Rademacher
   differentiability / pointwise gradient bound for unmollified logarithmic capacity cutoffs on `ℝ^d`.
5. **Lemma 2.5 (`lem:mollifier`)**: Young `L^1 * L^2 → L^2` convolution bound, spatial mollification
   `L^2` contraction and gradient bound, and `ε ‖∇ S_ε w‖_{L^2} → 0` as `ε → 0⁺`.
-/

@[expose] public section

namespace PolyhedralBilliards

open scoped BigOperators ENNReal NNReal Topology ContDiff Convolution
open MeasureTheory Set Metric Filter

/-! ## Section 1: Lemma 2.1 — Exact Cone Distance Minimization (`lem:cone-dist`) -/

/-- Lemma 2.1 (Euclidean cone): Exact minimization of `euclideanConeDistFormula ρ ρ' dL`
over `ρ' ≥ 0`, attained at `ρ' = ρ * cos (min dL (π / 2)) ∈ [0, ρ]`. -/
theorem euclidean_cone_dist_min (ρ dL : ℝ) (hρ : 0 ≤ ρ) (hdL : 0 ≤ dL) :
    (∀ ρ' : ℝ, 0 ≤ ρ' →
      ρ * Real.sin (min dL (Real.pi / 2)) ≤ euclideanConeDistFormula ρ ρ' dL) ∧
    (∃ ρ' ∈ Set.Icc 0 ρ,
      euclideanConeDistFormula ρ ρ' dL = ρ * Real.sin (min dL (Real.pi / 2))) := by
  by_cases hle : dL ≤ Real.pi / 2
  · have hmin1 : min dL (Real.pi / 2) = dL := min_eq_left hle
    have hmin2 : min dL Real.pi = dL := min_eq_left (hle.trans (half_le_self Real.pi_pos.le))
    have hsin_nn : 0 ≤ Real.sin dL := Real.sin_nonneg_of_nonneg_of_le_pi hdL
      (hle.trans (half_le_self Real.pi_pos.le))
    have hcos_nn : 0 ≤ Real.cos dL := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [Real.pi_pos], hle⟩
    have hcos_le : Real.cos dL ≤ 1 := Real.cos_le_one dL
    have hid : ∀ ρ' : ℝ,
        ρ ^ 2 + ρ' ^ 2 - 2 * ρ * ρ' * Real.cos dL =
          (ρ' - ρ * Real.cos dL) ^ 2 + (ρ * Real.sin dL) ^ 2 := fun ρ' => by
      have hsc := Real.sin_sq_add_cos_sq dL
      nlinarith
    refine ⟨fun ρ' _ => ?_, ⟨ρ * Real.cos dL, ⟨mul_nonneg hρ hcos_nn,
      mul_le_of_le_one_right hρ hcos_le⟩, ?_⟩⟩
    · rw [hmin1, euclideanConeDistFormula, hmin2, hid ρ']
      calc ρ * Real.sin dL
          = Real.sqrt ((ρ * Real.sin dL) ^ 2) := (Real.sqrt_sq (mul_nonneg hρ hsin_nn)).symm
        _ ≤ Real.sqrt ((ρ' - ρ * Real.cos dL) ^ 2 + (ρ * Real.sin dL) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith)
    · rw [hmin1, euclideanConeDistFormula, hmin2, hid (ρ * Real.cos dL)]
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
      exact Real.sqrt_sq (mul_nonneg hρ hsin_nn)
  · push Not at hle
    have hmin1 : min dL (Real.pi / 2) = Real.pi / 2 := min_eq_right hle.le
    have hcos_np : Real.cos (min dL Real.pi) ≤ 0 := by
      apply Real.cos_nonpos_of_pi_div_two_le_of_le
      · exact le_min hle.le (half_le_self Real.pi_pos.le)
      · exact (min_le_right dL Real.pi).trans (by linarith [Real.pi_pos])
    refine ⟨fun ρ' hρ' => ?_, ⟨0, ⟨le_rfl, hρ⟩, ?_⟩⟩
    · rw [hmin1, Real.sin_pi_div_two, mul_one, euclideanConeDistFormula]
      calc ρ = Real.sqrt (ρ ^ 2) := (Real.sqrt_sq hρ).symm
        _ ≤ Real.sqrt (ρ ^ 2 + ρ' ^ 2 - 2 * ρ * ρ' * Real.cos (min dL Real.pi)) := by
            apply Real.sqrt_le_sqrt
            have h1 : 0 ≤ ρ' ^ 2 := sq_nonneg ρ'
            have h2 : 0 ≤ -(2 * ρ * ρ' * Real.cos (min dL Real.pi)) := by
              have : 2 * ρ * ρ' * Real.cos (min dL Real.pi) ≤ 0 :=
                mul_nonpos_of_nonneg_of_nonpos (by positivity) hcos_np
              linarith
            linarith
    · rw [hmin1, Real.sin_pi_div_two, mul_one, euclideanConeDistFormula]
      simp [Real.sqrt_sq hρ]

/-- Helper: `arccos` is antitone on `ℝ`. -/
private lemma arccos_antitone {a b : ℝ} (h : a ≤ b) : Real.arccos b ≤ Real.arccos a := by
  rw [Real.arccos_eq_pi_div_two_sub_arcsin, Real.arccos_eq_pi_div_two_sub_arcsin]
  linarith [Real.arcsin_le_arcsin h]

/-- Helper: for `0 ≤ x ≤ 1`, `Real.arccos (Real.sqrt (1 - x ^ 2)) = Real.arcsin x`. -/
private lemma arccos_sqrt_one_sub_sq {x : ℝ} (hx0 : 0 ≤ x) (_hx1 : x ≤ 1) :
    Real.arccos (Real.sqrt (1 - x ^ 2)) = Real.arcsin x := by
  rw [← Real.cos_arcsin x]
  exact Real.arccos_cos (Real.arcsin_nonneg.mpr hx0)
    ((Real.arcsin_le_pi_div_two x).trans (half_le_self Real.pi_pos.le))

/-- Lemma 2.1 (Spherical cone): Exact minimization of `sphericalConeDistFormula ρ ρ' dL`
over `0 ≤ ρ' < π / 2`, attained at `ρ' = arctan (tan ρ * cos (min dL (π / 2))) ∈ [0, ρ]`. -/
theorem spherical_cone_dist_min (ρ dL : ℝ) (hρ0 : 0 ≤ ρ) (hρ : ρ < Real.pi / 2) (hdL : 0 ≤ dL) :
    (∀ ρ' : ℝ, 0 ≤ ρ' → ρ' < Real.pi / 2 →
      Real.arcsin (Real.sin ρ * Real.sin (min dL (Real.pi / 2))) ≤
        sphericalConeDistFormula ρ ρ' dL) ∧
    (∃ ρ' ∈ Set.Icc 0 ρ,
      sphericalConeDistFormula ρ ρ' dL =
        Real.arcsin (Real.sin ρ * Real.sin (min dL (Real.pi / 2)))) := by
  have hcosρ_pos : 0 < Real.cos ρ := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos], hρ⟩
  have hsinρ_nn : 0 ≤ Real.sin ρ := Real.sin_nonneg_of_nonneg_of_le_pi hρ0
    (hρ.le.trans (half_le_self Real.pi_pos.le))
  by_cases hle : dL ≤ Real.pi / 2
  · have hmin1 : min dL (Real.pi / 2) = dL := min_eq_left hle
    have hmin2 : min dL Real.pi = dL := min_eq_left (hle.trans (half_le_self Real.pi_pos.le))
    have hsin_dL_nn : 0 ≤ Real.sin dL := Real.sin_nonneg_of_nonneg_of_le_pi hdL
      (hle.trans (half_le_self Real.pi_pos.le))
    have hcos_dL_nn : 0 ≤ Real.cos dL := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [Real.pi_pos], hle⟩
    have hx0 : 0 ≤ Real.sin ρ * Real.sin dL := mul_nonneg hsinρ_nn hsin_dL_nn
    have hx1 : Real.sin ρ * Real.sin dL ≤ 1 := by
      calc Real.sin ρ * Real.sin dL ≤ 1 * 1 :=
            mul_le_mul (Real.sin_le_one ρ) (Real.sin_le_one dL) hsin_dL_nn zero_le_one
        _ = 1 := one_mul 1
    have h1mx : 1 - (Real.sin ρ * Real.sin dL) ^ 2 =
        Real.cos ρ ^ 2 + (Real.sin ρ * Real.cos dL) ^ 2 := by
      have h1 := Real.sin_sq_add_cos_sq ρ
      have h2 := Real.sin_sq_add_cos_sq dL
      nlinarith
    have h1mx_pos : 0 < 1 - (Real.sin ρ * Real.sin dL) ^ 2 := by
      rw [h1mx]; positivity
    refine ⟨fun ρ' _ _ => ?_, ?_⟩
    · rw [hmin1, sphericalConeDistFormula, hmin2, ← arccos_sqrt_one_sub_sq hx0 hx1]
      apply arccos_antitone
      have hcs : (Real.cos ρ * Real.cos ρ' + Real.sin ρ * Real.sin ρ' * Real.cos dL) ^ 2 ≤
          1 - (Real.sin ρ * Real.sin dL) ^ 2 := by
        rw [h1mx]
        have hsc' := Real.sin_sq_add_cos_sq ρ'
        have hdiff :
            (Real.cos ρ ^ 2 + (Real.sin ρ * Real.cos dL) ^ 2) * (Real.cos ρ' ^ 2 + Real.sin ρ' ^ 2) -
            (Real.cos ρ * Real.cos ρ' + Real.sin ρ * Real.sin ρ' * Real.cos dL) ^ 2 =
            (Real.cos ρ * Real.sin ρ' - Real.sin ρ * Real.cos dL * Real.cos ρ') ^ 2 := by ring
        have hsq : 0 ≤ (Real.cos ρ * Real.sin ρ' - Real.sin ρ * Real.cos dL * Real.cos ρ') ^ 2 :=
          sq_nonneg _
        nlinarith
      calc Real.cos ρ * Real.cos ρ' + Real.sin ρ * Real.sin ρ' * Real.cos dL
          ≤ |Real.cos ρ * Real.cos ρ' + Real.sin ρ * Real.sin ρ' * Real.cos dL| := le_abs_self _
        _ = Real.sqrt ((Real.cos ρ * Real.cos ρ' + Real.sin ρ * Real.sin ρ' * Real.cos dL) ^ 2) :=
            (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt (1 - (Real.sin ρ * Real.sin dL) ^ 2) := Real.sqrt_le_sqrt hcs
    · set t : ℝ := Real.tan ρ * Real.cos dL
      set ρ' : ℝ := Real.arctan t
      have htan_nn : 0 ≤ Real.tan ρ := by
        rw [Real.tan_eq_sin_div_cos]; exact div_nonneg hsinρ_nn hcosρ_pos.le
      have ht_nn : 0 ≤ t := mul_nonneg htan_nn hcos_dL_nn
      have ht_le : t ≤ Real.tan ρ := mul_le_of_le_one_right htan_nn (Real.cos_le_one dL)
      have hρ'_mem : ρ' ∈ Set.Icc 0 ρ := by
        constructor
        · exact Real.arctan_nonneg.mpr ht_nn
        · calc Real.arctan t ≤ Real.arctan (Real.tan ρ) := Real.arctan_mono ht_le
            _ = ρ := Real.arctan_tan (by linarith [Real.pi_pos]) hρ
      refine ⟨ρ', hρ'_mem, ?_⟩
      rw [hmin1, sphericalConeDistFormula, hmin2, ← arccos_sqrt_one_sub_sq hx0 hx1]
      congr 1
      rw [Real.cos_arctan, Real.sin_arctan]
      have h1pt : 1 + t ^ 2 = (1 - (Real.sin ρ * Real.sin dL) ^ 2) / Real.cos ρ ^ 2 := by
        rw [h1mx]
        simp only [t, Real.tan_eq_sin_div_cos]
        field_simp [hcosρ_pos.ne']
      have hsqrt_1pt : Real.sqrt (1 + t ^ 2) =
          Real.sqrt (1 - (Real.sin ρ * Real.sin dL) ^ 2) / Real.cos ρ := by
        rw [h1pt, Real.sqrt_div h1mx_pos.le, Real.sqrt_sq hcosρ_pos.le]
      rw [hsqrt_1pt]
      set s : ℝ := Real.sqrt (1 - (Real.sin ρ * Real.sin dL) ^ 2)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr h1mx_pos
      have hs_sq : s ^ 2 = Real.cos ρ ^ 2 + (Real.sin ρ * Real.cos dL) ^ 2 := by
        rw [Real.sq_sqrt h1mx_pos.le, h1mx]
      simp only [t, Real.tan_eq_sin_div_cos]
      have hnum : Real.cos ρ * (1 / (s / Real.cos ρ)) +
          Real.sin ρ * (Real.sin ρ / Real.cos ρ * Real.cos dL / (s / Real.cos ρ)) * Real.cos dL =
          (Real.cos ρ ^ 2 + (Real.sin ρ * Real.cos dL) ^ 2) / s := by
        field_simp [hcosρ_pos.ne', hs_pos.ne']
      rw [hnum, ← hs_sq, sq, mul_div_cancel_right₀ s hs_pos.ne']
  · push Not at hle
    have hmin1 : min dL (Real.pi / 2) = Real.pi / 2 := min_eq_right hle.le
    have hcos_np : Real.cos (min dL Real.pi) ≤ 0 := by
      apply Real.cos_nonpos_of_pi_div_two_le_of_le
      · exact le_min hle.le (half_le_self Real.pi_pos.le)
      · exact (min_le_right dL Real.pi).trans (by linarith [Real.pi_pos])
    have harcsin_eq : Real.arcsin (Real.sin ρ * Real.sin (Real.pi / 2)) = ρ := by
      rw [Real.sin_pi_div_two, mul_one]
      exact Real.arcsin_sin (by linarith [Real.pi_pos]) hρ.le
    have harccos_eq : Real.arccos (Real.cos ρ) = ρ :=
      Real.arccos_cos hρ0 (hρ.le.trans (half_le_self Real.pi_pos.le))
    refine ⟨fun ρ' hρ'0 hρ' => ?_, ⟨0, ⟨le_rfl, hρ0⟩, ?_⟩⟩
    · rw [hmin1, harcsin_eq, sphericalConeDistFormula]
      nth_rw 1 [← harccos_eq]
      apply arccos_antitone
      have hsinρ'_nn : 0 ≤ Real.sin ρ' := Real.sin_nonneg_of_nonneg_of_le_pi hρ'0
        (hρ'.le.trans (half_le_self Real.pi_pos.le))
      have hterm1 : Real.cos ρ * Real.cos ρ' ≤ Real.cos ρ :=
        mul_le_of_le_one_right hcosρ_pos.le (Real.cos_le_one ρ')
      have hterm2 : Real.sin ρ * Real.sin ρ' * Real.cos (min dL Real.pi) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hsinρ_nn hsinρ'_nn) hcos_np
      linarith
    · rw [hmin1, harcsin_eq, sphericalConeDistFormula]
      simp [harccos_eq]

/-! ## Section 2: Lemma 2.2 — Tube Integrals, Sin Concavity, Spherical Ball Radius, Half-Ball -/

/-- Lemma 2.2(a): Spherical cone tube integral bound for `k ≥ 3` and `0 < t ≤ R ≤ π / 4`. -/
theorem spherical_tube_integral_bound {k : ℕ} (hk : 3 ≤ k) {R t : ℝ}
    (ht : 0 < t) (htR : t ≤ R) (hR : R ≤ Real.pi / 4) :
    ∫ ρ in t..R, (Real.pi * t / (2 * Real.sin ρ)) ^ 2 * (Real.sin ρ) ^ (k - 1) ≤
      (Real.pi ^ 2 / 4) * R * t ^ 2 := by
  have hint_lhs : IntervalIntegrable
      (fun ρ => (Real.pi * t / (2 * Real.sin ρ)) ^ 2 * (Real.sin ρ) ^ (k - 1)) volume t R := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le htR]
    refine ContinuousOn.mul ?_ (Real.continuous_sin.continuousOn.pow _)
    refine ContinuousOn.pow (ContinuousOn.div continuousOn_const
      (continuousOn_const.mul Real.continuous_sin.continuousOn) fun ρ hρ => ?_) 2
    have hρ_pos : 0 < ρ := lt_of_lt_of_le ht hρ.1
    have hρ_lt_pi : ρ < Real.pi := lt_of_le_of_lt (hρ.2.trans hR) (by linarith [Real.pi_pos])
    exact mul_ne_zero two_ne_zero (Real.sin_pos_of_pos_of_lt_pi hρ_pos hρ_lt_pi).ne'
  have hle : ∫ ρ in t..R, (Real.pi * t / (2 * Real.sin ρ)) ^ 2 * (Real.sin ρ) ^ (k - 1) ≤
      ∫ _ρ in t..R, (Real.pi ^ 2 / 4) * t ^ 2 := by
    refine intervalIntegral.integral_mono_on htR hint_lhs intervalIntegrable_const fun ρ hρ => ?_
    have hρ_pos : 0 < ρ := lt_of_lt_of_le ht hρ.1
    have hρ_lt_pi : ρ < Real.pi := lt_of_le_of_lt (hρ.2.trans hR) (by linarith [Real.pi_pos])
    have hsin_pos : 0 < Real.sin ρ := Real.sin_pos_of_pos_of_lt_pi hρ_pos hρ_lt_pi
    have hsin_le : Real.sin ρ ≤ 1 := Real.sin_le_one ρ
    have hk_eq : k - 1 = (k - 3) + 2 := by omega
    rw [hk_eq, pow_add]
    have hsimp : (Real.pi * t / (2 * Real.sin ρ)) ^ 2 * (Real.sin ρ ^ (k - 3) * Real.sin ρ ^ 2) =
        (Real.pi ^ 2 / 4) * t ^ 2 * Real.sin ρ ^ (k - 3) := by
      field_simp [hsin_pos.ne']
      ring
    rw [hsimp]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hsin_pos.le hsin_le)
  calc ∫ ρ in t..R, (Real.pi * t / (2 * Real.sin ρ)) ^ 2 * (Real.sin ρ) ^ (k - 1)
      ≤ ∫ _ρ in t..R, (Real.pi ^ 2 / 4) * t ^ 2 := hle
    _ = (R - t) * ((Real.pi ^ 2 / 4) * t ^ 2) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ R * ((Real.pi ^ 2 / 4) * t ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith
    _ = (Real.pi ^ 2 / 4) * R * t ^ 2 := by ring

/-- Lemma 2.2(b): Euclidean cone tube integral bound for `d ≥ 3` and `0 < t ≤ R`. -/
theorem euclidean_tube_integral_bound {d : ℕ} (hd : 3 ≤ d) {R t : ℝ}
    (ht : 0 < t) (htR : t ≤ R) :
    ∫ ρ in t..R, (Real.pi * t / (2 * ρ)) ^ 2 * ρ ^ (d - 1) ≤
      (Real.pi ^ 2 / (4 * (d - 2))) * R ^ (d - 2) * t ^ 2 := by
  have heq : Set.EqOn
      (fun ρ : ℝ => (Real.pi * t / (2 * ρ)) ^ 2 * ρ ^ (d - 1))
      (fun ρ : ℝ => (Real.pi ^ 2 / 4 * t ^ 2) * ρ ^ (d - 3))
      (Set.uIcc t R) := fun ρ hρ => by
    rw [Set.uIcc_of_le htR] at hρ
    dsimp only
    have hρ_pos : 0 < ρ := lt_of_lt_of_le ht hρ.1
    have hd_eq : d - 1 = (d - 3) + 2 := by omega
    rw [hd_eq, pow_add]
    field_simp [hρ_pos.ne']
    ring
  rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul, integral_pow]
  have hd_sub : d - 3 + 1 = d - 2 := by omega
  rw [hd_sub]
  have hd_cast : ((d - 3 : ℕ) : ℝ) + 1 = (d : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 3 ≤ d)]
    norm_num
    ring
  rw [hd_cast]
  have hd2_pos : (0 : ℝ) < (d : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have ht_pow_nn : 0 ≤ t ^ (d - 2) := pow_nonneg ht.le _
  have h1 : (R ^ (d - 2) - t ^ (d - 2)) / ((d : ℝ) - 2) ≤ R ^ (d - 2) / ((d : ℝ) - 2) :=
    div_le_div_of_nonneg_right (by linarith) hd2_pos.le
  calc (Real.pi ^ 2 / 4 * t ^ 2) * ((R ^ (d - 2) - t ^ (d - 2)) / ((d : ℝ) - 2))
      ≤ (Real.pi ^ 2 / 4 * t ^ 2) * (R ^ (d - 2) / ((d : ℝ) - 2)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (Real.pi ^ 2 / (4 * ((d : ℝ) - 2))) * R ^ (d - 2) * t ^ 2 := by
        field_simp [hd2_pos.ne']

/-- Lemma 2.2(c): Concavity scaling inequality `c * sin θ ≤ sin (c * θ)` for `c ∈ [0, 1]`,
`θ ∈ [0, π / 2]`. -/
theorem sin_concavity_scale {c θ : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hθ0 : 0 ≤ θ) (hθ : θ ≤ Real.pi / 2) :
    c * Real.sin θ ≤ Real.sin (c * θ) := by
  have hconc := strictConcaveOn_sin_Icc.concaveOn
  have h := hconc.2
    (⟨le_rfl, Real.pi_pos.le⟩ : (0 : ℝ) ∈ Set.Icc 0 Real.pi)
    (⟨hθ0, hθ.trans (half_le_self Real.pi_pos.le)⟩ : θ ∈ Set.Icc 0 Real.pi)
    (by linarith : (0 : ℝ) ≤ 1 - c) hc0 (by ring)
  simpa [Real.sin_zero] using h

/-- Lemma 2.2(d): Spherical isometric-ball radius lower bound via concavity of `sin` and
`2 / π ≤ sin u / u ≤ 1` on `(0, π / 2]`. -/
theorem spherical_ball_radius_lower {c ρ θ : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ Real.pi / 2)
    (hθ0 : 0 ≤ θ) (hθ : θ ≤ Real.pi / 2) :
    (2 / Real.pi) * c * Real.arcsin (Real.sin ρ * Real.sin θ) ≤
      Real.arcsin (Real.sin ρ * Real.sin (c * θ)) := by
  have hsinρ_nn : 0 ≤ Real.sin ρ := Real.sin_nonneg_of_nonneg_of_le_pi hρ0
    (hρ.trans (half_le_self Real.pi_pos.le))
  have hsinθ_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0
    (hθ.trans (half_le_self Real.pi_pos.le))
  have hcθ_nn : 0 ≤ c * θ := mul_nonneg hc0 hθ0
  have hcθ_le : c * θ ≤ Real.pi / 2 :=
    (mul_le_of_le_one_left hθ0 hc1).trans hθ
  have hsin_cθ_nn : 0 ≤ Real.sin (c * θ) := Real.sin_nonneg_of_nonneg_of_le_pi hcθ_nn
    (hcθ_le.trans (half_le_self Real.pi_pos.le))
  set x := Real.sin ρ * Real.sin θ
  set y := Real.sin ρ * Real.sin (c * θ)
  have hx0 : 0 ≤ x := mul_nonneg hsinρ_nn hsinθ_nn
  have hx1 : x ≤ 1 := by
    calc x ≤ 1 * 1 := mul_le_mul (Real.sin_le_one ρ) (Real.sin_le_one θ) hsinθ_nn zero_le_one
      _ = 1 := one_mul 1
  have hy0 : 0 ≤ y := mul_nonneg hsinρ_nn hsin_cθ_nn
  have hy1 : y ≤ 1 := by
    calc y ≤ 1 * 1 := mul_le_mul (Real.sin_le_one ρ) (Real.sin_le_one (c * θ))
          hsin_cθ_nn zero_le_one
      _ = 1 := one_mul 1
  have h1 : (2 / Real.pi) * Real.arcsin x ≤ x := by
    have hmul := Real.mul_le_sin (Real.arcsin_nonneg.mpr hx0) (Real.arcsin_le_pi_div_two x)
    rwa [Real.sin_arcsin (by linarith) hx1] at hmul
  have h2 : c * x ≤ y := by
    change c * (Real.sin ρ * Real.sin θ) ≤ Real.sin ρ * Real.sin (c * θ)
    calc c * (Real.sin ρ * Real.sin θ)
        = Real.sin ρ * (c * Real.sin θ) := by ring
      _ ≤ Real.sin ρ * Real.sin (c * θ) :=
          mul_le_mul_of_nonneg_left (sin_concavity_scale hc0 hc1 hθ0 hθ) hsinρ_nn
  have h3 : y ≤ Real.arcsin y := by
    have hsin_le := Real.sin_le (Real.arcsin_nonneg.mpr hy0)
    rwa [Real.sin_arcsin (by linarith) hy1] at hsin_le
  calc (2 / Real.pi) * c * Real.arcsin x
      = c * ((2 / Real.pi) * Real.arcsin x) := by ring
    _ ≤ c * x := mul_le_mul_of_nonneg_left h1 hc0
    _ ≤ y := h2
    _ ≤ Real.arcsin y := h3

/-- Lemma 2.2(e): No path between two points in `B(y, R / 2)` can pass through `w` with
`dist y w ≥ R` without strictly increasing length. -/
theorem half_ball_no_shortcut {X : Type*} [PseudoMetricSpace X]
    (y z₁ z₂ : X) (R : ℝ)
    (hz₁ : dist y z₁ < R / 2) (hz₂ : dist y z₂ < R / 2)
    (w : X) (hw : R ≤ dist y w) :
    dist z₁ z₂ < dist z₁ w + dist w z₂ := by
  have h1 : dist z₁ z₂ ≤ dist z₁ y + dist y z₂ := dist_triangle z₁ y z₂
  have h2 : dist y w ≤ dist y z₁ + dist z₁ w := dist_triangle y z₁ w
  have h3 : dist y w ≤ dist y z₂ + dist z₂ w := dist_triangle y z₂ w
  rw [dist_comm z₁ y] at h1
  rw [dist_comm z₂ w] at h3
  linarith

/-! ## Section 3: Lemma 2.3 — Singular-Avoidance Bad-Set Estimate & Full-Measure Flow -/

/-- The `(Λ, ε, T)` singular-approach bad set `B_{Λ, ε}(T)`: points whose forward trajectory
enters `{r ≤ Λ * ε}` at some time `t ∈ [0, T]` strictly before the exit time `Tplus`. -/
def badSet {SM : Type*} (r : SM → ℝ) (Tplus : SM → ℝ≥0∞) (Ψ : ℝ → SM → SM)
    (Λ ε T : ℝ) : Set SM :=
  { z | ∃ t : ℝ, 0 ≤ t ∧ t ≤ T ∧ ENNReal.ofReal t < Tplus z ∧ r (Ψ t z) ≤ Λ * ε }

/-- Lemma 2.3(a): Exact discretization bound on `ν(B_{Λ, ε}(T))` via the time grid `j * ε`
for `j ∈ Finset.range (⌊T / ε⌋₊ + 1)`. -/
theorem badSet_measure_le {SM : Type*} [MeasurableSpace SM]
    (ν : Measure SM) (r : SM → ℝ) (Tplus : SM → ℝ≥0∞) (Ψ : ℝ → SM → SM)
    (C : ℝ) (hC : 0 ≤ C)
    (hr_meas : Measurable r)
    (hr_lip : ∀ z : SM, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      ENNReal.ofReal s < Tplus z → ENNReal.ofReal t < Tplus z →
      |r (Ψ s z) - r (Ψ t z)| ≤ |s - t|)
    (hvol : ∀ t : ℝ, 0 < t → ν { z | r z ≤ t } ≤ ENNReal.ofReal (C * t ^ 2))
    (hpres : ∀ s : ℝ, 0 ≤ s → ∀ A : Set SM, MeasurableSet A →
      ν { z | ENNReal.ofReal s < Tplus z ∧ Ψ s z ∈ A } ≤ ν A)
    {T Λ ε : ℝ} (hT : 0 < T) (hΛ : 0 < Λ) (hε : 0 < ε) :
    ν (badSet r Tplus Ψ Λ ε T) ≤ ENNReal.ofReal (C * (Λ + 1) ^ 2 * (T * ε + ε ^ 2)) := by
  let N : ℕ := ⌊T / ε⌋₊ + 1
  have hcover : badSet r Tplus Ψ Λ ε T ⊆
      ⋃ j ∈ Finset.range N,
        { z | ENNReal.ofReal ((j : ℝ) * ε) < Tplus z ∧
              r (Ψ ((j : ℝ) * ε) z) ≤ (Λ + 1) * ε } := by
    intro z hz
    rcases hz with ⟨t, ht0, htT, htExit, hrt⟩
    let j : ℕ := ⌊t / ε⌋₊
    have hj_mem : j ∈ Finset.range N := by
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right htT hε.le))
    refine Set.mem_biUnion hj_mem ⟨?_, ?_⟩
    · have hs_le_t : (j : ℝ) * ε ≤ t := by
        have h1 : (j : ℝ) ≤ t / ε := Nat.floor_le (div_nonneg ht0 hε.le)
        calc (j : ℝ) * ε ≤ (t / ε) * ε := mul_le_mul_of_nonneg_right h1 hε.le
          _ = t := div_mul_cancel₀ t hε.ne'
      exact (ENNReal.ofReal_le_ofReal hs_le_t).trans_lt htExit
    · have hs_nn : 0 ≤ (j : ℝ) * ε := mul_nonneg (Nat.cast_nonneg j) hε.le
      have hs_le_t : (j : ℝ) * ε ≤ t := by
        have h1 : (j : ℝ) ≤ t / ε := Nat.floor_le (div_nonneg ht0 hε.le)
        calc (j : ℝ) * ε ≤ (t / ε) * ε := mul_le_mul_of_nonneg_right h1 hε.le
          _ = t := div_mul_cancel₀ t hε.ne'
      have ht_lt_s : t < (j : ℝ) * ε + ε := by
        have h1 : t / ε < (j : ℝ) + 1 := Nat.lt_floor_add_one (t / ε)
        have h2 : (t / ε) * ε < ((j : ℝ) + 1) * ε := mul_lt_mul_of_pos_right h1 hε
        rw [div_mul_cancel₀ t hε.ne'] at h2
        linarith
      have hdist : |(j : ℝ) * ε - t| ≤ ε := by
        rw [abs_le]
        constructor <;> linarith
      have hlip := hr_lip z ((j : ℝ) * ε) t hs_nn ht0
        ((ENNReal.ofReal_le_ofReal hs_le_t).trans_lt htExit) htExit
      have hdiff : r (Ψ ((j : ℝ) * ε) z) - r (Ψ t z) ≤ ε :=
        (le_abs_self _).trans (hlip.trans hdist)
      linarith
  have hA_meas : MeasurableSet { w : SM | r w ≤ (Λ + 1) * ε } :=
    measurableSet_le hr_meas measurable_const
  have hterm : ∀ j ∈ Finset.range N,
      ν { z | ENNReal.ofReal ((j : ℝ) * ε) < Tplus z ∧
              r (Ψ ((j : ℝ) * ε) z) ≤ (Λ + 1) * ε } ≤
        ENNReal.ofReal (C * ((Λ + 1) * ε) ^ 2) := fun j _ => by
    calc ν { z | ENNReal.ofReal ((j : ℝ) * ε) < Tplus z ∧
                 r (Ψ ((j : ℝ) * ε) z) ≤ (Λ + 1) * ε }
        ≤ ν { w : SM | r w ≤ (Λ + 1) * ε } :=
          hpres ((j : ℝ) * ε) (mul_nonneg (Nat.cast_nonneg j) hε.le) _ hA_meas
      _ ≤ ENNReal.ofReal (C * ((Λ + 1) * ε) ^ 2) := hvol _ (by positivity)
  have hN_le : (N : ℝ) ≤ T / ε + 1 := by
    simp only [N, Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le (div_nonneg hT.le hε.le)]
  calc ν (badSet r Tplus Ψ Λ ε T)
      ≤ ν (⋃ j ∈ Finset.range N,
          { z | ENNReal.ofReal ((j : ℝ) * ε) < Tplus z ∧
                r (Ψ ((j : ℝ) * ε) z) ≤ (Λ + 1) * ε }) := measure_mono hcover
    _ ≤ ∑ j ∈ Finset.range N,
          ν { z | ENNReal.ofReal ((j : ℝ) * ε) < Tplus z ∧
                  r (Ψ ((j : ℝ) * ε) z) ≤ (Λ + 1) * ε } := measure_biUnion_finset_le _ _
    _ ≤ ∑ _j ∈ Finset.range N, ENNReal.ofReal (C * ((Λ + 1) * ε) ^ 2) :=
        Finset.sum_le_sum hterm
    _ = (N : ℝ≥0∞) * ENNReal.ofReal (C * ((Λ + 1) * ε) ^ 2) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = ENNReal.ofReal ((N : ℝ) * (C * ((Λ + 1) * ε) ^ 2)) := by
        rw [← ENNReal.ofReal_natCast N, ENNReal.ofReal_mul (Nat.cast_nonneg N)]
    _ ≤ ENNReal.ofReal (C * (Λ + 1) ^ 2 * (T * ε + ε ^ 2)) := by
        apply ENNReal.ofReal_le_ofReal
        have hcalc : (T / ε + 1) * (C * ((Λ + 1) * ε) ^ 2) =
            C * (Λ + 1) ^ 2 * (T * ε + ε ^ 2) := by
          field_simp [hε.ne']
        rw [← hcalc]
        exact mul_le_mul_of_nonneg_right hN_le (by positivity)

/-- Lemma 2.3(b): The set `{z | Tplus z < ⊤}` of trajectories terminating in finite time has
`ν`-measure zero. -/
theorem finite_exit_time_measure_zero {SM : Type*} [MeasurableSpace SM]
    (ν : Measure SM) (r : SM → ℝ) (Tplus : SM → ℝ≥0∞) (Ψ : ℝ → SM → SM)
    (C : ℝ) (hC : 0 ≤ C)
    (hr_meas : Measurable r)
    (hr_lip : ∀ z : SM, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      ENNReal.ofReal s < Tplus z → ENNReal.ofReal t < Tplus z →
      |r (Ψ s z) - r (Ψ t z)| ≤ |s - t|)
    (hvol : ∀ t : ℝ, 0 < t → ν { z | r z ≤ t } ≤ ENNReal.ofReal (C * t ^ 2))
    (hpres : ∀ s : ℝ, 0 ≤ s → ∀ A : Set SM, MeasurableSet A →
      ν { z | ENNReal.ofReal s < Tplus z ∧ Ψ s z ∈ A } ≤ ν A)
    (hZero : ∀ z : SM, Tplus z = 0 → r z ≤ 0)
    (hExit : ∀ z : SM, 0 < Tplus z → Tplus z < ⊤ →
      ∀ δ : ℝ, 0 < δ → ∃ t : ℝ, 0 ≤ t ∧ ENNReal.ofReal t < Tplus z ∧ r (Ψ t z) ≤ δ) :
    ν { z | Tplus z < ⊤ } = 0 := by
  have hzero_null : ν { z | Tplus z = 0 } = 0 := by
    apply le_antisymm _ zero_le
    have hle : ∀ n : ℕ, ν { z | Tplus z = 0 } ≤ ENNReal.ofReal (C * (1 / ((n : ℝ) + 1)) ^ 2) := by
      intro n
      have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      calc ν { z | Tplus z = 0 }
          ≤ ν { z | r z ≤ 1 / ((n : ℝ) + 1) } := measure_mono fun z hz => (hZero z hz).trans hn.le
        _ ≤ ENNReal.ofReal (C * (1 / ((n : ℝ) + 1)) ^ 2) := hvol _ hn
    have htend : Tendsto (fun n : ℕ => ENNReal.ofReal (C * (1 / ((n : ℝ) + 1)) ^ 2))
        atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      apply ENNReal.tendsto_ofReal
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using (h1.pow 2).const_mul C
    exact ge_of_tendsto' htend hle
  have hN_null : ∀ N : ℕ,
      ν { z | 0 < Tplus z ∧ Tplus z ≤ ENNReal.ofReal ((N : ℝ) + 1) } = 0 := by
    intro N
    apply le_antisymm _ zero_le
    have hle : ∀ n : ℕ,
        ν { z | 0 < Tplus z ∧ Tplus z ≤ ENNReal.ofReal ((N : ℝ) + 1) } ≤
          ENNReal.ofReal (C * ((1 : ℝ) + 1) ^ 2 *
            (((N : ℝ) + 1) * (1 / ((n : ℝ) + 1)) + (1 / ((n : ℝ) + 1)) ^ 2)) := by
      intro n
      set ε : ℝ := 1 / ((n : ℝ) + 1)
      have hε : 0 < ε := by positivity
      have hT : 0 < (N : ℝ) + 1 := by positivity
      have hsub : { z | 0 < Tplus z ∧ Tplus z ≤ ENNReal.ofReal ((N : ℝ) + 1) } ⊆
          badSet r Tplus Ψ 1 ε ((N : ℝ) + 1) := by
        intro z ⟨hz_pos, hz_le⟩
        have hz_lt_top : Tplus z < ⊤ := lt_of_le_of_lt hz_le ENNReal.ofReal_lt_top
        obtain ⟨t, ht0, htExit, hrt⟩ := hExit z hz_pos hz_lt_top ε hε
        have ht_le : t ≤ (N : ℝ) + 1 := by
          have hof : ENNReal.ofReal t ≤ ENNReal.ofReal ((N : ℝ) + 1) := htExit.le.trans hz_le
          exact (ENNReal.ofReal_le_ofReal_iff hT.le).mp hof
        exact ⟨t, ht0, ht_le, htExit, by simpa using hrt⟩
      exact (measure_mono hsub).trans
        (badSet_measure_le ν r Tplus Ψ C hC hr_meas hr_lip hvol hpres hT one_pos hε)
    have htend : Tendsto (fun n : ℕ =>
        ENNReal.ofReal (C * ((1 : ℝ) + 1) ^ 2 *
          (((N : ℝ) + 1) * (1 / ((n : ℝ) + 1)) + (1 / ((n : ℝ) + 1)) ^ 2))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      apply ENNReal.tendsto_ofReal
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using ((h1.const_mul ((N : ℝ) + 1)).add (h1.pow 2)).const_mul (C * ((1 : ℝ) + 1) ^ 2)
    exact ge_of_tendsto' htend hle
  have hsub : { z | Tplus z < ⊤ } ⊆
      { z | Tplus z = 0 } ∪ ⋃ N : ℕ, { z | 0 < Tplus z ∧ Tplus z ≤ ENNReal.ofReal ((N : ℝ) + 1) } := by
    intro z hz
    rcases eq_or_ne (Tplus z) 0 with h0 | hne
    · exact Or.inl h0
    · right
      rw [Set.mem_iUnion]
      obtain ⟨N, hN⟩ := exists_nat_gt (Tplus z).toReal
      refine ⟨N, pos_iff_ne_zero.mpr hne, ?_⟩
      calc Tplus z = ENNReal.ofReal (Tplus z).toReal := (ENNReal.ofReal_toReal hz.ne).symm
        _ ≤ ENNReal.ofReal ((N : ℝ) + 1) := ENNReal.ofReal_le_ofReal (by linarith)
  refine measure_mono_null hsub ?_
  rw [measure_union_null_iff]
  exact ⟨hzero_null, measure_iUnion_null hN_null⟩

/-! ## Section 4: Lemma 2.4 — Logarithmic Capacity Cutoffs Near `Σ` (`lem:log-cutoff`) -/

/-- Helper: Dyadic cover of `[a, a * 2^n]` by `n` intervals `[a * 2^k, a * 2^(k+1)]`. -/
private lemma Icc_subset_dyadic_union (a : ℝ) :
    ∀ n : ℕ, 1 ≤ n →
      Set.Icc a (a * (2 : ℝ) ^ n) ⊆
        ⋃ k ∈ Finset.range n, Set.Icc (a * (2 : ℝ) ^ k) (a * (2 : ℝ) ^ (k + 1)) := by
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      intro x hx
      refine Set.mem_biUnion (Finset.mem_range.mpr zero_lt_one) ?_
      simpa using hx
    | succ m' =>
      intro x ⟨hx1, hx2⟩
      by_cases hle : x ≤ a * (2 : ℝ) ^ (m' + 1)
      · have hmem := ih (by omega) ⟨hx1, hle⟩
        rcases Set.mem_iUnion₂.mp hmem with ⟨k, hk, hxk⟩
        exact Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk))) hxk
      · push Not at hle
        exact Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_self _)) ⟨hle.le, hx2⟩

/-- Helper: finite subadditivity of `lintegral` over a `Finset` union. -/
private lemma lintegral_biUnion_finset_le' {M ι : Type*} [MeasurableSpace M]
    (vol : Measure M) (s : Finset ι) (S : ι → Set M) (f : M → ℝ≥0∞) :
    ∫⁻ x in ⋃ k ∈ s, S k, f x ∂vol ≤ ∑ k ∈ s, ∫⁻ x in S k, f x ∂vol := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (lintegral_union_le _ _ _).trans (by gcongr)

/-- Lemma 2.4(a) (lintegral): Exact dyadic-shell `L^2` bound for a function supported in
`{η² ≤ r ≤ η}` with `0 ≤ g ≤ (r * log (1 / η))⁻¹` a.e. -/
theorem dyadic_shell_lintegral_bound {M : Type*} [MeasurableSpace M]
    (vol : Measure M) (r g : M → ℝ) (C₁ η : ℝ)
    (_hC₁ : 0 ≤ C₁) (hη0 : 0 < η) (hη : η < 1 / 4)
    (hr_meas : Measurable r)
    (hvol : ∀ t : ℝ, 0 < t → vol { x | r x ≤ t } ≤ ENNReal.ofReal (C₁ * t ^ 2))
    (hg_supp : ∀ᵐ x ∂vol, g x ≠ 0 → η ^ 2 ≤ r x ∧ r x ≤ η)
    (hg_bound : ∀ᵐ x ∂vol, 0 ≤ g x ∧ g x ≤ (r x * Real.log (1 / η))⁻¹) :
    ∫⁻ x, ENNReal.ofReal ((g x) ^ 2) ∂vol ≤
      ENNReal.ofReal ((4 * C₁ * (⌈Real.logb 2 (1 / η)⌉₊ : ℝ)) / (Real.log (1 / η)) ^ 2) := by
  set N : ℕ := ⌈Real.logb 2 (1 / η)⌉₊
  have hinv_gt_4 : (4 : ℝ) < 1 / η := by
    rw [lt_div_iff₀ hη0]; linarith
  have hlog_pos : 0 < Real.log (1 / η) := Real.log_pos (by linarith)
  have hlogb_gt_2 : (2 : ℝ) < Real.logb 2 (1 / η) := by
    rw [Real.lt_logb_iff_rpow_lt one_lt_two (by positivity)]
    have h2 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
    rw [h2]
    exact hinv_gt_4
  have hN_ge_1 : 1 ≤ N := by
    have h0 : (0 : ℝ) < Real.logb 2 (1 / η) := by linarith
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr h0).ne'
  have hpow_ge : 1 / η ≤ (2 : ℝ) ^ N := by
    have hle : Real.logb 2 (1 / η) ≤ (N : ℝ) := Nat.le_ceil _
    calc 1 / η = (2 : ℝ) ^ (Real.logb 2 (1 / η)) :=
          (Real.rpow_logb zero_lt_two (by norm_num) (by positivity)).symm
      _ ≤ (2 : ℝ) ^ (N : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hle
      _ = (2 : ℝ) ^ N := Real.rpow_natCast 2 N
  have hη_le_pow : η ≤ η ^ 2 * (2 : ℝ) ^ N := by
    have h1 := mul_le_mul_of_nonneg_left hpow_ge (sq_nonneg η)
    have h2 : η ^ 2 * (1 / η) = η := by field_simp [hη0.ne']
    linarith
  let S : ℕ → Set M := fun k => { x | η ^ 2 * (2 : ℝ) ^ k ≤ r x ∧ r x ≤ η ^ 2 * (2 : ℝ) ^ (k + 1) }
  have hS_meas : ∀ k, MeasurableSet (S k) := fun k =>
    (measurableSet_le measurable_const hr_meas).inter (measurableSet_le hr_meas measurable_const)
  have hU_meas : MeasurableSet (⋃ k ∈ Finset.range N, S k) :=
    Finset.measurableSet_biUnion _ fun k _ => hS_meas k
  have hae_eq : (fun x => ENNReal.ofReal ((g x) ^ 2)) =ᵐ[vol]
      (⋃ k ∈ Finset.range N, S k).indicator (fun x => ENNReal.ofReal ((g x) ^ 2)) := by
    filter_upwards [hg_supp] with x hxs
    by_cases hx : x ∈ ⋃ k ∈ Finset.range N, S k
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      have hgx : g x = 0 := by
        by_contra hne
        obtain ⟨hr1, hr2⟩ := hxs hne
        have hmem := Icc_subset_dyadic_union (η ^ 2) N hN_ge_1
          ⟨hr1, hr2.trans hη_le_pow⟩
        rcases Set.mem_iUnion₂.mp hmem with ⟨k, hk, hxk⟩
        exact hx (Set.mem_biUnion hk hxk)
      simp [hgx]
  have hshell : ∀ k ∈ Finset.range N,
      ∫⁻ x in S k, ENNReal.ofReal ((g x) ^ 2) ∂vol ≤
        ENNReal.ofReal (4 * C₁ / (Real.log (1 / η)) ^ 2) := fun k _ => by
    have hpos_k : 0 < η ^ 2 * (2 : ℝ) ^ k := by positivity
    have hpos_k1 : 0 < η ^ 2 * (2 : ℝ) ^ (k + 1) := by positivity
    have hbound_ae : ∀ᵐ x ∂(vol.restrict (S k)),
        ENNReal.ofReal ((g x) ^ 2) ≤
          ENNReal.ofReal (((η ^ 2 * (2 : ℝ) ^ k) * Real.log (1 / η))⁻¹ ^ 2) := by
      rw [ae_restrict_iff' (hS_meas k)]
      filter_upwards [hg_bound] with x ⟨hg0, hgle⟩ ⟨hx1, _⟩
      apply ENNReal.ofReal_le_ofReal
      have hinv_le : (r x * Real.log (1 / η))⁻¹ ≤ ((η ^ 2 * (2 : ℝ) ^ k) * Real.log (1 / η))⁻¹ :=
        inv_anti₀ (mul_pos hpos_k hlog_pos) (mul_le_mul_of_nonneg_right hx1 hlog_pos.le)
      exact pow_le_pow_left₀ hg0 (hgle.trans hinv_le) 2
    have hvol_k : vol (S k) ≤ ENNReal.ofReal (C₁ * (η ^ 2 * (2 : ℝ) ^ (k + 1)) ^ 2) :=
      (measure_mono (fun x (hx : x ∈ S k) => hx.2)).trans (hvol _ hpos_k1)
    calc ∫⁻ x in S k, ENNReal.ofReal ((g x) ^ 2) ∂vol
        ≤ ∫⁻ _x in S k, ENNReal.ofReal (((η ^ 2 * (2 : ℝ) ^ k) * Real.log (1 / η))⁻¹ ^ 2) ∂vol :=
          lintegral_mono_ae hbound_ae
      _ = ENNReal.ofReal (((η ^ 2 * (2 : ℝ) ^ k) * Real.log (1 / η))⁻¹ ^ 2) * vol (S k) := by
          rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal (((η ^ 2 * (2 : ℝ) ^ k) * Real.log (1 / η))⁻¹ ^ 2) *
            ENNReal.ofReal (C₁ * (η ^ 2 * (2 : ℝ) ^ (k + 1)) ^ 2) := by
          gcongr
      _ = ENNReal.ofReal ((((η ^ 2 * (2 : ℝ) ^ k) * Real.log (1 / η))⁻¹ ^ 2) *
            (C₁ * (η ^ 2 * (2 : ℝ) ^ (k + 1)) ^ 2)) :=
          (ENNReal.ofReal_mul (sq_nonneg _)).symm
      _ = ENNReal.ofReal (4 * C₁ / (Real.log (1 / η)) ^ 2) := by
          congr 1
          rw [pow_succ]
          field_simp [hη0.ne', hlog_pos.ne']
          ring
  calc ∫⁻ x, ENNReal.ofReal ((g x) ^ 2) ∂vol
      = ∫⁻ x, (⋃ k ∈ Finset.range N, S k).indicator
          (fun x => ENNReal.ofReal ((g x) ^ 2)) x ∂vol := lintegral_congr_ae hae_eq
    _ = ∫⁻ x in ⋃ k ∈ Finset.range N, S k, ENNReal.ofReal ((g x) ^ 2) ∂vol :=
        lintegral_indicator hU_meas _
    _ ≤ ∑ k ∈ Finset.range N, ∫⁻ x in S k, ENNReal.ofReal ((g x) ^ 2) ∂vol :=
        lintegral_biUnion_finset_le' vol (Finset.range N) S _
    _ ≤ ∑ _k ∈ Finset.range N, ENNReal.ofReal (4 * C₁ / (Real.log (1 / η)) ^ 2) :=
        Finset.sum_le_sum hshell
    _ = (N : ℝ≥0∞) * ENNReal.ofReal (4 * C₁ / (Real.log (1 / η)) ^ 2) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = ENNReal.ofReal ((4 * C₁ * (N : ℝ)) / (Real.log (1 / η)) ^ 2) := by
        rw [← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
        congr 1
        ring

/-- Lemma 2.4(a): Exact dyadic-shell Bochner integral energy bound. -/
theorem dyadic_shell_energy_bound {M : Type*} [MeasurableSpace M]
    (vol : Measure M) (r g : M → ℝ) (C₁ η : ℝ)
    (hC₁ : 0 ≤ C₁) (hη0 : 0 < η) (hη : η < 1 / 4)
    (hr_meas : Measurable r) (hg_meas : AEStronglyMeasurable g vol)
    (hvol : ∀ t : ℝ, 0 < t → vol { x | r x ≤ t } ≤ ENNReal.ofReal (C₁ * t ^ 2))
    (hg_supp : ∀ᵐ x ∂vol, g x ≠ 0 → η ^ 2 ≤ r x ∧ r x ≤ η)
    (hg_bound : ∀ᵐ x ∂vol, 0 ≤ g x ∧ g x ≤ (r x * Real.log (1 / η))⁻¹) :
    Integrable (fun x => (g x) ^ 2) vol ∧
      ∫ x, (g x) ^ 2 ∂vol ≤
        (4 * C₁ * (⌈Real.logb 2 (1 / η)⌉₊ : ℝ)) / (Real.log (1 / η)) ^ 2 := by
  have hlint := dyadic_shell_lintegral_bound vol r g C₁ η hC₁ hη0 hη hr_meas hvol hg_supp hg_bound
  have hmeas2 : AEStronglyMeasurable (fun x => (g x) ^ 2) vol := hg_meas.pow 2
  have hfin : ∫⁻ x, ‖(g x) ^ 2‖ₑ ∂vol < ⊤ := by
    have heq : (fun x => ‖(g x) ^ 2‖ₑ) = fun x => ENNReal.ofReal ((g x) ^ 2) := by
      ext x
      rw [Real.eNorm_eq_ofReal (sq_nonneg (g x))]
    rw [heq]
    exact lt_of_le_of_lt hlint ENNReal.ofReal_lt_top
  have hint : Integrable (fun x => (g x) ^ 2) vol := ⟨hmeas2, hfin⟩
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun x => sq_nonneg (g x)) hmeas2]
  have hnn : 0 ≤ (4 * C₁ * (⌈Real.logb 2 (1 / η)⌉₊ : ℝ)) / (Real.log (1 / η)) ^ 2 := by positivity
  calc (∫⁻ x, ENNReal.ofReal ((g x) ^ 2) ∂vol).toReal
      ≤ (ENNReal.ofReal ((4 * C₁ * (⌈Real.logb 2 (1 / η)⌉₊ : ℝ)) /
          (Real.log (1 / η)) ^ 2)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint
    _ = (4 * C₁ * (⌈Real.logb 2 (1 / η)⌉₊ : ℝ)) / (Real.log (1 / η)) ^ 2 :=
        ENNReal.toReal_ofReal hnn

/-- Lemma 2.4(b): Explicit `O(1 / log (1 / η))` energy bound with constant `C₂ = 8 * C₁ / log 2`
independent of `η ∈ (0, 1 / 4)`. -/
theorem dyadic_shell_energy_bound_inv_log {M : Type*} [MeasurableSpace M]
    (vol : Measure M) (r g : M → ℝ) (C₁ η : ℝ)
    (hC₁ : 0 ≤ C₁) (hη0 : 0 < η) (hη : η < 1 / 4)
    (hr_meas : Measurable r) (hg_meas : AEStronglyMeasurable g vol)
    (hvol : ∀ t : ℝ, 0 < t → vol { x | r x ≤ t } ≤ ENNReal.ofReal (C₁ * t ^ 2))
    (hg_supp : ∀ᵐ x ∂vol, g x ≠ 0 → η ^ 2 ≤ r x ∧ r x ≤ η)
    (hg_bound : ∀ᵐ x ∂vol, 0 ≤ g x ∧ g x ≤ (r x * Real.log (1 / η))⁻¹) :
    ∫ x, (g x) ^ 2 ∂vol ≤ (8 * C₁ / Real.log 2) / Real.log (1 / η) := by
  have h1 := (dyadic_shell_energy_bound vol r g C₁ η hC₁ hη0 hη hr_meas hg_meas
    hvol hg_supp hg_bound).2
  have hinv_gt_4 : (4 : ℝ) < 1 / η := by rw [lt_div_iff₀ hη0]; linarith
  have hlog_pos : 0 < Real.log (1 / η) := Real.log_pos (by linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogb_gt_2 : (2 : ℝ) < Real.logb 2 (1 / η) := by
    rw [Real.lt_logb_iff_rpow_lt one_lt_two (by positivity)]
    have h2 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
    rw [h2]
    exact hinv_gt_4
  have hceil_le : (⌈Real.logb 2 (1 / η)⌉₊ : ℝ) ≤ 2 * Real.logb 2 (1 / η) := by
    have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ Real.logb 2 (1 / η) by linarith)
    linarith
  have hceil_log : (⌈Real.logb 2 (1 / η)⌉₊ : ℝ) ≤ (2 / Real.log 2) * Real.log (1 / η) := by
    calc (⌈Real.logb 2 (1 / η)⌉₊ : ℝ)
        ≤ 2 * Real.logb 2 (1 / η) := hceil_le
      _ = (2 / Real.log 2) * Real.log (1 / η) := by rw [Real.logb]; ring
  calc ∫ x, (g x) ^ 2 ∂vol
      ≤ (4 * C₁ * (⌈Real.logb 2 (1 / η)⌉₊ : ℝ)) / (Real.log (1 / η)) ^ 2 := h1
    _ ≤ (4 * C₁ * ((2 / Real.log 2) * Real.log (1 / η))) / (Real.log (1 / η)) ^ 2 := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        exact mul_le_mul_of_nonneg_left hceil_log (by positivity)
    _ = (8 * C₁ / Real.log 2) / Real.log (1 / η) := by
        field_simp [hlog_pos.ne', hlog2_pos.ne']
        ring

/-- Unmollified logarithmic capacity cutoff `ψ̃_η(x) = min 1 (max 0 (log(r(x) / η²) / log(1 / η)))`. -/
noncomputable def logCutoff {d : ℕ} (r : EuclideanVec d → ℝ) (η : ℝ) (x : EuclideanVec d) : ℝ :=
  min 1 (max 0 (Real.log (r x / η ^ 2) / Real.log (1 / η)))

/-- Scalar profile `φ_η(t) = min 1 (max 0 (log(t / η²) / log(1 / η)))`. -/
private noncomputable def logProfile (η t : ℝ) : ℝ :=
  min 1 (max 0 (Real.log (t / η ^ 2) / Real.log (1 / η)))

private lemma logProfile_eq_zero_of_le {η t : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (ht0 : 0 ≤ t) (ht : t ≤ η ^ 2) : logProfile η t = 0 := by
  have hlog_pos : 0 < Real.log (1 / η) := Real.log_pos (one_lt_one_div hη0 hη1)
  have hlog_le : Real.log (t / η ^ 2) ≤ 0 := by
    rcases eq_or_lt_of_le ht0 with rfl | _
    · simp
    · apply Real.log_nonpos (div_nonneg ht0 (sq_nonneg η))
      exact (div_le_one (sq_pos_of_pos hη0)).mpr ht
  have hdiv_le : Real.log (t / η ^ 2) / Real.log (1 / η) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hlog_le hlog_pos.le
  rw [logProfile, max_eq_left hdiv_le, min_eq_right zero_le_one]

private lemma logProfile_eq_one_of_ge {η t : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (ht : η ≤ t) : logProfile η t = 1 := by
  have hlog_pos : 0 < Real.log (1 / η) := Real.log_pos (one_lt_one_div hη0 hη1)
  have h1 : 1 / η ≤ t / η ^ 2 := by
    rw [div_le_div_iff₀ hη0 (sq_pos_of_pos hη0)]
    nlinarith
  have hlog_ge : Real.log (1 / η) ≤ Real.log (t / η ^ 2) :=
    Real.log_le_log (by positivity) h1
  have hdiv_ge : 1 ≤ Real.log (t / η ^ 2) / Real.log (1 / η) :=
    (one_le_div hlog_pos).mpr hlog_ge
  rw [logProfile, max_eq_right (zero_le_one.trans hdiv_ge), min_eq_left hdiv_ge]

private lemma logProfile_eq_log_of_mem {η t : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (ht1 : η ^ 2 ≤ t) (ht2 : t ≤ η) :
    logProfile η t = Real.log (t / η ^ 2) / Real.log (1 / η) := by
  have hlog_pos : 0 < Real.log (1 / η) := Real.log_pos (one_lt_one_div hη0 hη1)
  have hge0 : 0 ≤ Real.log (t / η ^ 2) / Real.log (1 / η) := by
    apply div_nonneg _ hlog_pos.le
    exact Real.log_nonneg ((one_le_div (sq_pos_of_pos hη0)).mpr ht1)
  have hle1 : Real.log (t / η ^ 2) / Real.log (1 / η) ≤ 1 := by
    rw [div_le_one hlog_pos]
    apply Real.log_le_log (div_pos (lt_of_lt_of_le (sq_pos_of_pos hη0) ht1) (sq_pos_of_pos hη0))
    rw [div_le_div_iff₀ (sq_pos_of_pos hη0) hη0]
    nlinarith
  rw [logProfile, max_eq_right hge0, min_eq_right hle1]

/-- Key local Lipschitz inequality for `logProfile`: for any `0 ≤ s, t`,
`|φ_η(t) - φ_η(s)| ≤ |t - s| / (min (max (η²) s) (max (η²) t) * log (1 / η))`. -/
private lemma abs_logProfile_sub_le {η s t : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hs0 : 0 ≤ s) (ht0 : 0 ≤ t) :
    |logProfile η t - logProfile η s| ≤
      |t - s| / (min (max (η ^ 2) s) (max (η ^ 2) t) * Real.log (1 / η)) := by
  have hlog_pos : 0 < Real.log (1 / η) := Real.log_pos (one_lt_one_div hη0 hη1)
  have hη2_lt_η : η ^ 2 < η := by nlinarith
  let clamp : ℝ → ℝ := fun u => max (η ^ 2) (min η u)
  have hclamp_mem : ∀ u, η ^ 2 ≤ clamp u ∧ clamp u ≤ η := fun u =>
    ⟨le_max_left _ _, max_le hη2_lt_η.le (min_le_left _ _)⟩
  have hφ_clamp : ∀ u, 0 ≤ u → logProfile η u = logProfile η (clamp u) := fun u hu0 => by
    by_cases h1 : u ≤ η ^ 2
    · have hc : clamp u = η ^ 2 := by
        simp only [clamp, min_eq_right (h1.trans hη2_lt_η.le), max_eq_left h1]
      rw [hc, logProfile_eq_zero_of_le hη0 hη1 hu0 h1,
        logProfile_eq_zero_of_le hη0 hη1 (sq_nonneg η) le_rfl]
    · push Not at h1
      by_cases h2 : η ≤ u
      · have hc : clamp u = η := by
          simp only [clamp, min_eq_left h2, max_eq_right hη2_lt_η.le]
        rw [hc, logProfile_eq_one_of_ge hη0 hη1 h2, logProfile_eq_one_of_ge hη0 hη1 le_rfl]
      · push Not at h2
        have hc : clamp u = u := by
          simp only [clamp, min_eq_right h2.le, max_eq_right h1.le]
        rw [hc]
  have hclamp_lip : |clamp t - clamp s| ≤ |t - s| := by
    have hmin_lip : |min η t - min η s| ≤ |t - s| := by
      simp only [min_def]
      split_ifs <;> rw [abs_le] <;> constructor <;>
        linarith [le_abs_self (t - s), neg_le_abs (t - s)]
    have hmax_lip : |max (η ^ 2) (min η t) - max (η ^ 2) (min η s)| ≤ |min η t - min η s| := by
      simp only [max_def]
      split_ifs <;> rw [abs_le] <;> constructor <;>
        linarith [le_abs_self (min η t - min η s), neg_le_abs (min η t - min η s)]
    exact hmax_lip.trans hmin_lip
  have hAux : ∀ u v : ℝ, η ^ 2 ≤ u → u ≤ v → v ≤ η →
      |logProfile η v - logProfile η u| ≤ (v - u) / (u * Real.log (1 / η)) := by
    intro u v hu1 huv hv2
    have hu_pos : 0 < u := lt_of_lt_of_le (sq_pos_of_pos hη0) hu1
    have hv_pos : 0 < v := lt_of_lt_of_le hu_pos huv
    rw [logProfile_eq_log_of_mem hη0 hη1 hu1 (huv.trans hv2),
      logProfile_eq_log_of_mem hη0 hη1 (hu1.trans huv) hv2]
    have hsub : Real.log (v / η ^ 2) / Real.log (1 / η) -
        Real.log (u / η ^ 2) / Real.log (1 / η) =
        Real.log (v / u) / Real.log (1 / η) := by
      rw [← sub_div, ← Real.log_div (div_pos hv_pos (sq_pos_of_pos hη0)).ne'
        (div_pos hu_pos (sq_pos_of_pos hη0)).ne']
      congr 2
      field_simp [hη0.ne', hu_pos.ne']
    rw [hsub, abs_of_nonneg (div_nonneg (Real.log_nonneg ((one_le_div hu_pos).mpr huv)) hlog_pos.le)]
    have hlog_le : Real.log (v / u) ≤ (v - u) / u := by
      calc Real.log (v / u) ≤ v / u - 1 := Real.log_le_sub_one_of_pos (div_pos hv_pos hu_pos)
        _ = (v - u) / u := by field_simp [hu_pos.ne']
    calc Real.log (v / u) / Real.log (1 / η)
        ≤ ((v - u) / u) / Real.log (1 / η) := div_le_div_of_nonneg_right hlog_le hlog_pos.le
      _ = (v - u) / (u * Real.log (1 / η)) := div_div _ _ _
  rw [hφ_clamp t ht0, hφ_clamp s hs0]
  by_cases hboth : η ≤ s ∧ η ≤ t
  · have hcs : clamp s = η := by simp [clamp, min_eq_left hboth.1, max_eq_right hη2_lt_η.le]
    have hct : clamp t = η := by simp [clamp, min_eq_left hboth.2, max_eq_right hη2_lt_η.le]
    rw [hcs, hct, sub_self, abs_zero]
    positivity
  · have hmin_eq : min (clamp s) (clamp t) = min (max (η ^ 2) s) (max (η ^ 2) t) := by
      have h1 : ∀ u, u ≤ η → clamp u = max (η ^ 2) u := fun u hu => by
        simp [clamp, min_eq_right hu]
      by_cases hs : s ≤ η
      · by_cases ht : t ≤ η
        · rw [h1 s hs, h1 t ht]
        · push Not at ht
          have hct : clamp t = η := by simp [clamp, min_eq_left ht.le, max_eq_right hη2_lt_η.le]
          rw [h1 s hs, hct]
          have hms : max (η ^ 2) s ≤ η := max_le hη2_lt_η.le hs
          have hmt : η ≤ max (η ^ 2) t := le_max_of_le_right ht.le
          rw [min_eq_left hms, min_eq_left (hms.trans hmt)]
      · push Not at hs
        have ht : t ≤ η := by
          by_contra h
          push Not at h
          exact hboth ⟨hs.le, h.le⟩
        have hcs : clamp s = η := by simp [clamp, min_eq_left hs.le, max_eq_right hη2_lt_η.le]
        rw [hcs, h1 t ht]
        have hmt : max (η ^ 2) t ≤ η := max_le hη2_lt_η.le ht
        have hms : η ≤ max (η ^ 2) s := le_max_of_le_right hs.le
        rw [min_eq_right hmt, min_eq_right (hmt.trans hms)]
    rw [← hmin_eq]
    rcases le_total (clamp s) (clamp t) with hst | hts
    · rw [min_eq_left hst]
      calc |logProfile η (clamp t) - logProfile η (clamp s)|
          ≤ (clamp t - clamp s) / (clamp s * Real.log (1 / η)) :=
            hAux (clamp s) (clamp t) (hclamp_mem s).1 hst (hclamp_mem t).2
        _ ≤ |clamp t - clamp s| / (clamp s * Real.log (1 / η)) := by
            apply div_le_div_of_nonneg_right (le_abs_self _)
            exact mul_nonneg (le_trans (sq_nonneg η) (hclamp_mem s).1) hlog_pos.le
        _ ≤ |t - s| / (clamp s * Real.log (1 / η)) := by
            apply div_le_div_of_nonneg_right hclamp_lip
            exact mul_nonneg (le_trans (sq_nonneg η) (hclamp_mem s).1) hlog_pos.le
    · rw [min_eq_right hts, abs_sub_comm]
      calc |logProfile η (clamp s) - logProfile η (clamp t)|
          ≤ (clamp s - clamp t) / (clamp t * Real.log (1 / η)) :=
            hAux (clamp t) (clamp s) (hclamp_mem t).1 hts (hclamp_mem s).2
        _ ≤ |clamp t - clamp s| / (clamp t * Real.log (1 / η)) := by
            apply div_le_div_of_nonneg_right (by rw [abs_sub_comm]; exact le_abs_self _)
            exact mul_nonneg (le_trans (sq_nonneg η) (hclamp_mem t).1) hlog_pos.le
        _ ≤ |t - s| / (clamp t * Real.log (1 / η)) := by
            apply div_le_div_of_nonneg_right hclamp_lip
            exact mul_nonneg (le_trans (sq_nonneg η) (hclamp_mem t).1) hlog_pos.le

/-- Lemma 2.4(c): For any nonnegative `1`-Lipschitz function `r : EuclideanVec d → ℝ` and
`0 < η < 1`, the unmollified logarithmic cutoff `ψ̃_η` is globally Lipschitz with constant
`(η² * log (1 / η))⁻¹`. -/
theorem lipschitzWith_logCutoff {d : ℕ} {r : EuclideanVec d → ℝ} {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1)
    (hr_nn : ∀ x, 0 ≤ r x) (hr_lip : LipschitzWith 1 r) :
    LipschitzWith (Real.toNNReal (η ^ 2 * Real.log (1 / η))⁻¹) (logCutoff r η) := by
  have hlog_pos : 0 < Real.log (1 / η) := Real.log_pos (one_lt_one_div hη0 hη1)
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [Real.coe_toNNReal _ (by positivity)]
  change |logProfile η (r x) - logProfile η (r y)| ≤
    (η ^ 2 * Real.log (1 / η))⁻¹ * dist x y
  have h1 := abs_logProfile_sub_le hη0 hη1 (hr_nn y) (hr_nn x)
  have hden_ge : η ^ 2 * Real.log (1 / η) ≤
      min (max (η ^ 2) (r y)) (max (η ^ 2) (r x)) * Real.log (1 / η) :=
    mul_le_mul_of_nonneg_right (le_min (le_max_left _ _) (le_max_left _ _)) hlog_pos.le
  have h2 : |r x - r y| ≤ dist x y := by
    have := hr_lip.dist_le_mul x y
    simpa [Real.dist_eq] using this
  calc |logProfile η (r x) - logProfile η (r y)|
      ≤ |r x - r y| / (min (max (η ^ 2) (r y)) (max (η ^ 2) (r x)) * Real.log (1 / η)) := h1
    _ ≤ |r x - r y| / (η ^ 2 * Real.log (1 / η)) :=
        div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos (sq_pos_of_pos hη0) hlog_pos) hden_ge
    _ ≤ dist x y / (η ^ 2 * Real.log (1 / η)) :=
        div_le_div_of_nonneg_right h2 (mul_pos (sq_pos_of_pos hη0) hlog_pos).le
    _ = (η ^ 2 * Real.log (1 / η))⁻¹ * dist x y := by rw [div_eq_inv_mul]

/-- Lemma 2.4(c'): `logCutoff r η` is locally Lipschitz on `ℝ^d`. -/
theorem locallyLipschitz_logCutoff {d : ℕ} {r : EuclideanVec d → ℝ} {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1)
    (hr_nn : ∀ x, 0 ≤ r x) (hr_lip : LipschitzWith 1 r) :
    LocallyLipschitz (logCutoff r η) :=
  (lipschitzWith_logCutoff hη0 hη1 hr_nn hr_lip).locallyLipschitz

/-- Lemma 2.4(d): `logCutoff r η` is a.e. Fréchet differentiable on `ℝ^d` by Rademacher's theorem. -/
theorem ae_differentiableAt_logCutoff {d : ℕ} {r : EuclideanVec d → ℝ} {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1)
    (hr_nn : ∀ x, 0 ≤ r x) (hr_lip : LipschitzWith 1 r) :
    ∀ᵐ x ∂(volume : Measure (EuclideanVec d)), DifferentiableAt ℝ (logCutoff r η) x :=
  (lipschitzWith_logCutoff hη0 hη1 hr_nn hr_lip).ae_differentiableAt

/-- Lemma 2.4(e): `fderiv ℝ (logCutoff r η) x = 0` on `{r < η²}`. -/
theorem fderiv_logCutoff_eq_zero_of_lt {d : ℕ} {r : EuclideanVec d → ℝ} {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1)
    (hr_nn : ∀ x, 0 ≤ r x) (hr_lip : LipschitzWith 1 r)
    {x : EuclideanVec d} (hx : r x < η ^ 2) :
    fderiv ℝ (logCutoff r η) x = 0 := by
  have hev : logCutoff r η =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    have hopen : IsOpen { y : EuclideanVec d | r y < η ^ 2 } :=
      isOpen_lt hr_lip.continuous continuous_const
    filter_upwards [hopen.mem_nhds hx] with y hy
    exact logProfile_eq_zero_of_le hη0 hη1 (hr_nn y) hy.le
  rw [hev.fderiv_eq, fderiv_const_apply]

/-- Lemma 2.4(f): `fderiv ℝ (logCutoff r η) x = 0` on `{η < r}`. -/
theorem fderiv_logCutoff_eq_zero_of_gt {d : ℕ} {r : EuclideanVec d → ℝ} {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1)
    (hr_lip : LipschitzWith 1 r)
    {x : EuclideanVec d} (hx : η < r x) :
    fderiv ℝ (logCutoff r η) x = 0 := by
  have hev : logCutoff r η =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
    have hopen : IsOpen { y : EuclideanVec d | η < r y } :=
      isOpen_lt continuous_const hr_lip.continuous
    filter_upwards [hopen.mem_nhds hx] with y hy
    exact logProfile_eq_one_of_ge hη0 hη1 hy.le
  rw [hev.fderiv_eq, fderiv_const_apply]

/-- Lemma 2.4(g): Pointwise Fréchet derivative norm bound `‖fderiv ℝ ψ̃_η x‖ ≤ (r x * log (1 / η))⁻¹`
at every point of differentiability in `{η² ≤ r ≤ η}` (in particular on `{η² < r < η}`). -/
theorem norm_fderiv_logCutoff_le {d : ℕ} {r : EuclideanVec d → ℝ} {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1)
    (hr_nn : ∀ x, 0 ≤ r x) (hr_lip : LipschitzWith 1 r)
    {x : EuclideanVec d} (hdiff : DifferentiableAt ℝ (logCutoff r η) x)
    (hx1 : η ^ 2 ≤ r x) (_hx2 : r x ≤ η) :
    ‖fderiv ℝ (logCutoff r η) x‖ ≤ (r x * Real.log (1 / η))⁻¹ := by
  have hlog_pos : 0 < Real.log (1 / η) := Real.log_pos (one_lt_one_div hη0 hη1)
  have hrx_pos : 0 < r x := lt_of_lt_of_le (sq_pos_of_pos hη0) hx1
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have hcurve : HasDerivAt (fun t : ℝ => logCutoff r η (x + t • v))
      ((fderiv ℝ (logCutoff r η) x) v) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add x
    have h2 : HasFDerivAt (logCutoff r η) (fderiv ℝ (logCutoff r η) x) (x + (0 : ℝ) • v) := by
      simpa using hdiff.hasFDerivAt
    exact h2.comp_hasDerivAt 0 h1
  have htend_lhs : Tendsto (fun t : ℝ => ‖(t⁻¹ : ℝ) • (logCutoff r η (x + t • v) - logCutoff r η x)‖)
      (𝓝[>] 0) (𝓝 ‖(fderiv ℝ (logCutoff r η) x) v‖) := by
    have hslope := hcurve.tendsto_slope_zero_right
    simpa [slope_def_module, zero_smul, add_zero] using hslope.norm
  have htend_rhs : Tendsto
      (fun t : ℝ => ‖v‖ / (min (r x) (max (η ^ 2) (r (x + t • v))) * Real.log (1 / η)))
      (𝓝[>] 0) (𝓝 ((r x * Real.log (1 / η))⁻¹ * ‖v‖)) := by
    have hcont : Continuous (fun t : ℝ => min (r x) (max (η ^ 2) (r (x + t • v)))) :=
      continuous_const.min (continuous_const.max
        (hr_lip.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))))
    have hlim0 : Tendsto (fun t : ℝ => min (r x) (max (η ^ 2) (r (x + t • v))))
        (𝓝[>] 0) (𝓝 (r x)) := by
      have h0 := (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa [zero_smul, add_zero, max_eq_right hx1] using h0
    have hden := (hlim0.mul tendsto_const_nhds).inv₀ (mul_pos hrx_pos hlog_pos).ne'
    have hmul := hden.mul_const ‖v‖
    refine hmul.congr fun t => ?_
    ring
  have hle_ev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ‖(t⁻¹ : ℝ) • (logCutoff r η (x + t • v) - logCutoff r η x)‖ ≤
        ‖v‖ / (min (r x) (max (η ^ 2) (r (x + t • v))) * Real.log (1 / η)) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have habs := abs_logProfile_sub_le hη0 hη1 (hr_nn x) (hr_nn (x + t • v))
    rw [max_eq_right hx1] at habs
    have hlip_t : |r (x + t • v) - r x| ≤ t * ‖v‖ := by
      have h := hr_lip.dist_le_mul (x + t • v) x
      rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le] at h
      simpa using h
    have hden_pos : 0 < min (r x) (max (η ^ 2) (r (x + t • v))) * Real.log (1 / η) :=
      mul_pos (lt_min hrx_pos (lt_of_lt_of_le (sq_pos_of_pos hη0) (le_max_left _ _))) hlog_pos
    rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr ht)]
    calc t⁻¹ * |logCutoff r η (x + t • v) - logCutoff r η x|
        ≤ t⁻¹ * (|r (x + t • v) - r x| /
            (min (r x) (max (η ^ 2) (r (x + t • v))) * Real.log (1 / η))) :=
          mul_le_mul_of_nonneg_left habs (inv_nonneg.mpr ht.le)
      _ ≤ t⁻¹ * ((t * ‖v‖) /
            (min (r x) (max (η ^ 2) (r (x + t • v))) * Real.log (1 / η))) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlip_t hden_pos.le)
            (inv_nonneg.mpr ht.le)
      _ = ‖v‖ / (min (r x) (max (η ^ 2) (r (x + t • v))) * Real.log (1 / η)) := by
          field_simp [ht.ne']
  exact le_of_tendsto_of_tendsto htend_lhs htend_rhs hle_ev

/-- Lemma 2.4 (combined on `ℝ^d`): Rademacher differentiability + dyadic-shell `L^2` gradient
energy bound for `logCutoff r η` on `EuclideanVec d`. -/
theorem logCutoff_energy_bound {d : ℕ} {r : EuclideanVec d → ℝ} {C₁ η : ℝ}
    (hC₁ : 0 ≤ C₁) (hη0 : 0 < η) (hη : η < 1 / 4)
    (hr_nn : ∀ x, 0 ≤ r x) (hr_lip : LipschitzWith 1 r)
    (hvol : ∀ t : ℝ, 0 < t →
      (volume : Measure (EuclideanVec d)) { x | r x ≤ t } ≤ ENNReal.ofReal (C₁ * t ^ 2)) :
    Integrable (fun x => ‖fderiv ℝ (logCutoff r η) x‖ ^ 2) volume ∧
      ∫ x, ‖fderiv ℝ (logCutoff r η) x‖ ^ 2 ≤ (8 * C₁ / Real.log 2) / Real.log (1 / η) := by
  have hη1 : η < 1 := by linarith
  have hlog_pos : 0 < Real.log (1 / η) := Real.log_pos (one_lt_one_div hη0 hη1)
  have hg_meas : AEStronglyMeasurable (fun x => ‖fderiv ℝ (logCutoff r η) x‖) volume :=
    (measurable_fderiv ℝ (logCutoff r η)).norm.aestronglyMeasurable
  have hg_supp : ∀ᵐ x ∂(volume : Measure (EuclideanVec d)),
      ‖fderiv ℝ (logCutoff r η) x‖ ≠ 0 → η ^ 2 ≤ r x ∧ r x ≤ η := by
    refine Filter.Eventually.of_forall fun x hne => ⟨?_, ?_⟩
    · by_contra hlt
      push Not at hlt
      exact hne (by rw [fderiv_logCutoff_eq_zero_of_lt hη0 hη1 hr_nn hr_lip hlt, norm_zero])
    · by_contra hgt
      push Not at hgt
      exact hne (by rw [fderiv_logCutoff_eq_zero_of_gt hη0 hη1 hr_lip hgt, norm_zero])
  have hg_bound : ∀ᵐ x ∂(volume : Measure (EuclideanVec d)),
      0 ≤ ‖fderiv ℝ (logCutoff r η) x‖ ∧
        ‖fderiv ℝ (logCutoff r η) x‖ ≤ (r x * Real.log (1 / η))⁻¹ := by
    filter_upwards [ae_differentiableAt_logCutoff hη0 hη1 hr_nn hr_lip] with x hdiff
    refine ⟨norm_nonneg _, ?_⟩
    by_cases h1 : r x < η ^ 2
    · rw [fderiv_logCutoff_eq_zero_of_lt hη0 hη1 hr_nn hr_lip h1, norm_zero]
      exact inv_nonneg.mpr (mul_nonneg (hr_nn x) hlog_pos.le)
    · push Not at h1
      by_cases h2 : η < r x
      · rw [fderiv_logCutoff_eq_zero_of_gt hη0 hη1 hr_lip h2, norm_zero]
        exact inv_nonneg.mpr (mul_nonneg (hr_nn x) hlog_pos.le)
      · push Not at h2
        exact norm_fderiv_logCutoff_le hη0 hη1 hr_nn hr_lip hdiff h1 h2
  exact ⟨(dyadic_shell_energy_bound volume r _ C₁ η hC₁ hη0 hη hr_lip.continuous.measurable
      hg_meas hvol hg_supp hg_bound).1,
    dyadic_shell_energy_bound_inv_log volume r _ C₁ η hC₁ hη0 hη hr_lip.continuous.measurable
      hg_meas hvol hg_supp hg_bound⟩

/-! ## Section 5: Lemma 2.5 — Radial Spatial Mollification on `ℝ^d` (`lem:mollifier`) -/

/-- Rescaled mollifier kernel `ρ_ε(z) = ε⁻ᵈ * ρ(ε⁻¹ • z)`. -/
noncomputable def mollifierKernel {d : ℕ} (ρ : EuclideanVec d → ℝ) (ε : ℝ)
    (z : EuclideanVec d) : ℝ :=
  (ε ^ d)⁻¹ * ρ (ε⁻¹ • z)

/-- Spatial mollification `(S_ε w)(x) = ∫ z, ρ_ε(z) * w(x - z)`. -/
noncomputable def spatialMollify {d : ℕ} (ρ : EuclideanVec d → ℝ) (ε : ℝ)
    (w : EuclideanVec d → ℝ) (x : EuclideanVec d) : ℝ :=
  ∫ z, mollifierKernel ρ ε z * w (x - z)

lemma spatialMollify_eq_convolution {d : ℕ} (ρ : EuclideanVec d → ℝ) (ε : ℝ)
    (w : EuclideanVec d → ℝ) :
    spatialMollify ρ ε w =
      MeasureTheory.convolution (mollifierKernel ρ ε) w (ContinuousLinearMap.mul ℝ ℝ) volume := by
  ext x
  rfl

/-- General Young `L^1 * L^2 → L^2` convolution inequality on `ℝ^d` via Cauchy–Schwarz and Tonelli. -/
theorem eLpNorm_convolution_two_le {d : ℕ}
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : E →L[ℝ] F →L[ℝ] G) (C : ℝ≥0∞)
    (hL : ∀ a b, ‖L a b‖ₑ ≤ C * ‖a‖ₑ * ‖b‖ₑ)
    {K : EuclideanVec d → E} {w : EuclideanVec d → F}
    (hK : AEStronglyMeasurable K volume) (hw : AEStronglyMeasurable w volume)
    (hconv : AEStronglyMeasurable (MeasureTheory.convolution K w L volume) volume) :
    eLpNorm (MeasureTheory.convolution K w L volume) 2 volume ≤
      C * eLpNorm K 1 volume * eLpNorm w 2 volume := by
  have h20 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2t : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h20 h2t hconv,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal h20 h2t hw,
    eLpNorm_one_eq_lintegral_eNorm hK]
  simp only [ENNReal.toReal_ofNat]
  have hpt : ∀ x : EuclideanVec d,
      ‖(MeasureTheory.convolution K w L volume) x‖ₑ ^ (2 : ℝ) ≤
        (C ^ (2 : ℝ)) * (∫⁻ z, ‖K z‖ₑ) * (∫⁻ z, ‖K z‖ₑ * ‖w (x - z)‖ₑ ^ (2 : ℝ)) := by
    intro x
    have h1 : ‖(MeasureTheory.convolution K w L volume) x‖ₑ ≤
        C * ∫⁻ z, ‖K z‖ₑ * ‖w (x - z)‖ₑ := by
      have hsub_m : AEMeasurable (fun z => ‖w (x - z)‖ₑ) volume :=
        hw.eNorm.comp_quasiMeasurePreserving
          (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving
      calc ‖∫ z, L (K z) (w (x - z))‖ₑ
          ≤ ∫⁻ z, ‖L (K z) (w (x - z))‖ₑ := eNorm_integral_le_lintegral_eNorm _
        _ ≤ ∫⁻ z, C * (‖K z‖ₑ * ‖w (x - z)‖ₑ) := by
            refine lintegral_mono fun z => ?_
            calc ‖L (K z) (w (x - z))‖ₑ
                ≤ C * ‖K z‖ₑ * ‖w (x - z)‖ₑ := hL (K z) (w (x - z))
              _ = C * (‖K z‖ₑ * ‖w (x - z)‖ₑ) := mul_assoc _ _ _
        _ = C * ∫⁻ z, ‖K z‖ₑ * ‖w (x - z)‖ₑ := lintegral_const_mul'' C (hK.eNorm.mul hsub_m)
    have hcs : ∫⁻ z, ‖K z‖ₑ * ‖w (x - z)‖ₑ ≤
        (∫⁻ z, ‖K z‖ₑ) ^ (1 / 2 : ℝ) *
          (∫⁻ z, ‖K z‖ₑ * ‖w (x - z)‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
      have hsplit : (fun z => ‖K z‖ₑ * ‖w (x - z)‖ₑ) =
          fun z => (‖K z‖ₑ ^ (1 / 2 : ℝ)) * (‖K z‖ₑ ^ (1 / 2 : ℝ) * ‖w (x - z)‖ₑ) := by
        ext z
        have hk1 : ‖K z‖ₑ ^ (1 / 2 : ℝ) * ‖K z‖ₑ ^ (1 / 2 : ℝ) = ‖K z‖ₑ := by
          rw [← ENNReal.rpow_add_of_nonneg (1 / 2 : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num)]
          norm_num
        rw [← mul_assoc, hk1]
      rw [hsplit]
      have hconj : Real.HolderConjugate 2 2 := Real.HolderConjugate.two_two
      have hK_m : AEMeasurable (fun z => ‖K z‖ₑ ^ (1 / 2 : ℝ)) volume :=
        hK.eNorm.pow_const _
      have hw_m : AEMeasurable (fun z => ‖K z‖ₑ ^ (1 / 2 : ℝ) * ‖w (x - z)‖ₑ) volume := by
        have hsub : AEMeasurable (fun z => ‖w (x - z)‖ₑ) volume :=
          hw.eNorm.comp_quasiMeasurePreserving
            (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving
        exact hK_m.mul hsub
      have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj hK_m hw_m
      refine hH.trans_eq ?_
      congr 1
      · congr 1
        refine lintegral_congr fun z => ?_
        rw [← ENNReal.rpow_mul]
        norm_num
      · congr 1
        refine lintegral_congr fun z => ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
        norm_num
    have h2 : ‖(MeasureTheory.convolution K w L volume) x‖ₑ ≤
        C * ((∫⁻ z, ‖K z‖ₑ) ^ (1 / 2 : ℝ) *
          (∫⁻ z, ‖K z‖ₑ * ‖w (x - z)‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) :=
      h1.trans (by gcongr)
    calc ‖(MeasureTheory.convolution K w L volume) x‖ₑ ^ (2 : ℝ)
        ≤ (C * ((∫⁻ z, ‖K z‖ₑ) ^ (1 / 2 : ℝ) *
            (∫⁻ z, ‖K z‖ₑ * ‖w (x - z)‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ))) ^ (2 : ℝ) :=
          ENNReal.rpow_le_rpow h2 (by norm_num)
      _ = C ^ (2 : ℝ) * (∫⁻ z, ‖K z‖ₑ) * (∫⁻ z, ‖K z‖ₑ * ‖w (x - z)‖ₑ ^ (2 : ℝ)) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
            ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
            ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
          norm_num
          ring
  have hprod_meas : AEMeasurable (fun p : EuclideanVec d × EuclideanVec d =>
      ‖K p.2‖ₑ * ‖w (p.1 - p.2)‖ₑ ^ (2 : ℝ)) (volume.prod volume) := by
    have h1 : AEMeasurable (fun p : EuclideanVec d × EuclideanVec d => ‖K p.2‖ₑ)
        (volume.prod volume) := hK.eNorm.comp_snd
    have h2 : AEMeasurable (fun p : EuclideanVec d × EuclideanVec d => ‖w (p.1 - p.2)‖ₑ ^ (2 : ℝ))
        (volume.prod volume) := by
      have hmp : MeasurePreserving (fun p : EuclideanVec d × EuclideanVec d => (p.1 - p.2, p.2))
          (volume.prod volume) (volume.prod volume) :=
        MeasureTheory.measurePreserving_sub_prod volume volume
      exact (hw.eNorm.pow_const (2 : ℝ)).comp_fst.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
    exact h1.mul h2
  have hinner_meas : AEMeasurable
      (fun x : EuclideanVec d => ∫⁻ z, ‖K z‖ₑ * ‖w (x - z)‖ₑ ^ (2 : ℝ)) volume :=
    hprod_meas.lintegral_prod_right'
  have htonelli : ∫⁻ x, ∫⁻ z, ‖K z‖ₑ * ‖w (x - z)‖ₑ ^ (2 : ℝ) =
      (∫⁻ z, ‖K z‖ₑ) * (∫⁻ y, ‖w y‖ₑ ^ (2 : ℝ)) := by
    rw [lintegral_lintegral_swap hprod_meas]
    calc ∫⁻ z, ∫⁻ x, ‖K z‖ₑ * ‖w (x - z)‖ₑ ^ (2 : ℝ)
        = ∫⁻ z, ‖K z‖ₑ * ∫⁻ x, ‖w (x - z)‖ₑ ^ (2 : ℝ) := by
          refine lintegral_congr fun z => lintegral_const_mul' _ _ (by simp)
      _ = ∫⁻ z, ‖K z‖ₑ * ∫⁻ y, ‖w y‖ₑ ^ (2 : ℝ) := by
          refine lintegral_congr fun z => ?_
          congr 1
          exact MeasureTheory.lintegral_sub_right_eq_self (fun y => ‖w y‖ₑ ^ (2 : ℝ)) z
      _ = (∫⁻ z, ‖K z‖ₑ) * (∫⁻ y, ‖w y‖ₑ ^ (2 : ℝ)) :=
          lintegral_mul_const'' _ hK.eNorm
  have hint_x : ∫⁻ x, ‖(MeasureTheory.convolution K w L volume) x‖ₑ ^ (2 : ℝ) ≤
      (C * (∫⁻ z, ‖K z‖ₑ)) ^ (2 : ℝ) * (∫⁻ y, ‖w y‖ₑ ^ (2 : ℝ)) := by
    calc ∫⁻ x, ‖(MeasureTheory.convolution K w L volume) x‖ₑ ^ (2 : ℝ)
        ≤ ∫⁻ x, (C ^ (2 : ℝ) * (∫⁻ z, ‖K z‖ₑ)) *
            (∫⁻ z, ‖K z‖ₑ * ‖w (x - z)‖ₑ ^ (2 : ℝ)) := lintegral_mono hpt
      _ = (C ^ (2 : ℝ) * (∫⁻ z, ‖K z‖ₑ)) *
            ∫⁻ x, ∫⁻ z, ‖K z‖ₑ * ‖w (x - z)‖ₑ ^ (2 : ℝ) :=
          lintegral_const_mul'' _ hinner_meas
      _ = (C * (∫⁻ z, ‖K z‖ₑ)) ^ (2 : ℝ) * (∫⁻ y, ‖w y‖ₑ ^ (2 : ℝ)) := by
          rw [htonelli, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
          have hsq : (∫⁻ z, ‖K z‖ₑ) ^ (2 : ℝ) = (∫⁻ z, ‖K z‖ₑ) * (∫⁻ z, ‖K z‖ₑ) := by
            rw [ENNReal.rpow_two, sq]
          rw [hsq]; ring
  calc (∫⁻ x, ‖(MeasureTheory.convolution K w L volume) x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
      ≤ ((C * (∫⁻ z, ‖K z‖ₑ)) ^ (2 : ℝ) * (∫⁻ y, ‖w y‖ₑ ^ (2 : ℝ))) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow hint_x (by norm_num)
    _ = C * (∫⁻ z, ‖K z‖ₑ) * (∫⁻ y, ‖w y‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
        norm_num

/-! ### Helper scaling & operator-norm lemmas for `mollifierKernel` -/

private lemma support_mollifierKernel_subset_ball {d : ℕ} {ρ : EuclideanVec d → ℝ}
    (hρ_supp : Function.support ρ ⊆ Metric.ball 0 1) {ε : ℝ} (hε : 0 < ε) :
    Function.support (mollifierKernel ρ ε) ⊆ Metric.ball 0 ε := by
  intro z hz
  simp only [Function.mem_support, mollifierKernel, mul_ne_zero_iff] at hz
  have hmem : ε⁻¹ • z ∈ Metric.ball (0 : EuclideanVec d) 1 := hρ_supp hz.2
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)] at hmem
  rw [Metric.mem_ball, dist_zero_right]
  have h1 := mul_lt_mul_of_pos_left hmem hε
  rwa [← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul, mul_one] at h1

private lemma hasCompactSupport_mollifierKernel {d : ℕ} {ρ : EuclideanVec d → ℝ}
    (hρ_supp : Function.support ρ ⊆ Metric.ball 0 1) {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (mollifierKernel ρ ε) := by
  rw [HasCompactSupport]
  refine (isCompact_closedBall (0 : EuclideanVec d) ε).of_isClosed_subset isClosed_closure ?_
  exact closure_minimal
    ((support_mollifierKernel_subset_ball hρ_supp hε).trans Metric.ball_subset_closedBall)
    Metric.isClosed_closedBall

private lemma contDiff_mollifierKernel {d : ℕ} {ρ : EuclideanVec d → ℝ}
    (hρ_smooth : ContDiff ℝ 1 ρ) (ε : ℝ) :
    ContDiff ℝ 1 (mollifierKernel ρ ε) :=
  contDiff_const.mul (hρ_smooth.comp (contDiff_id.const_smul ε⁻¹))

private lemma integral_comp_inv_smul {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : EuclideanVec d → F) {ε : ℝ} (hε : 0 < ε) :
    ∫ z : EuclideanVec d, f (ε⁻¹ • z) = (ε ^ d) • ∫ z : EuclideanVec d, f z := by
  rw [Measure.integral_comp_smul (μ := volume) f ε⁻¹, finrank_euclideanSpace_fin,
    inv_pow, inv_inv, abs_of_nonneg (pow_nonneg hε.le d)]

private lemma integral_mollifierKernel {d : ℕ} {ρ : EuclideanVec d → ℝ}
    (hρ_int : ∫ z, ρ z = 1) {ε : ℝ} (hε : 0 < ε) :
    ∫ z, mollifierKernel ρ ε z = 1 := by
  simp only [mollifierKernel, integral_const_mul, integral_comp_inv_smul ρ hε,
    smul_eq_mul, hρ_int, mul_one]
  exact inv_mul_cancel₀ (pow_pos hε d).ne'

private lemma eLpNorm_mollifierKernel_one {d : ℕ} {ρ : EuclideanVec d → ℝ}
    (hρ_cont : Continuous ρ) (hρ_nonneg : ∀ z, 0 ≤ ρ z)
    (hρ_supp : Function.support ρ ⊆ Metric.ball 0 1)
    (hρ_int : ∫ z, ρ z = 1) {ε : ℝ} (hε : 0 < ε) :
    eLpNorm (mollifierKernel ρ ε) 1 volume = 1 := by
  have hcont : Continuous (mollifierKernel ρ ε) :=
    continuous_const.mul (hρ_cont.comp (continuous_id.const_smul ε⁻¹))
  have hint : Integrable (mollifierKernel ρ ε) volume :=
    hcont.integrable_of_hasCompactSupport (hasCompactSupport_mollifierKernel hρ_supp hε)
  have hnn : ∀ z, 0 ≤ mollifierKernel ρ ε z := fun z =>
    mul_nonneg (inv_nonneg.mpr (pow_nonneg hε.le d)) (hρ_nonneg _)
  rw [eLpNorm_one_eq_lintegral_eNorm hcont.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hint]
  have hnorm : (fun z => ‖mollifierKernel ρ ε z‖) = mollifierKernel ρ ε := by
    ext z; exact Real.norm_of_nonneg (hnn z)
  rw [hnorm, integral_mollifierKernel hρ_int hε, ENNReal.ofReal_one]

private lemma fderiv_mollifierKernel {d : ℕ} {ρ : EuclideanVec d → ℝ}
    (hρ_smooth : ContDiff ℝ 1 ρ) {ε : ℝ} (z : EuclideanVec d) :
    fderiv ℝ (mollifierKernel ρ ε) z = ((ε ^ d)⁻¹ * ε⁻¹) • fderiv ℝ ρ (ε⁻¹ • z) := by
  have h1 : HasFDerivAt (fun y : EuclideanVec d => ε⁻¹ • y)
      (ε⁻¹ • ContinuousLinearMap.id ℝ (EuclideanVec d)) z :=
    (hasFDerivAt_id z).const_smul ε⁻¹
  have h2 : HasFDerivAt ρ (fderiv ℝ ρ (ε⁻¹ • z)) (ε⁻¹ • z) :=
    ((hρ_smooth.differentiable one_ne_zero) (ε⁻¹ • z)).hasFDerivAt
  have h3 : HasFDerivAt (mollifierKernel ρ ε)
      ((ε ^ d)⁻¹ • ((fderiv ℝ ρ (ε⁻¹ • z)).comp (ε⁻¹ • ContinuousLinearMap.id ℝ (EuclideanVec d)))) z :=
    (h2.comp z h1).const_smul (ε ^ d)⁻¹
  rw [h3.fderiv]
  ext v
  simp [mul_assoc, mul_comm, mul_left_comm]

private lemma eLpNorm_fderiv_mollifierKernel_one {d : ℕ} {ρ : EuclideanVec d → ℝ}
    (hρ_smooth : ContDiff ℝ 1 ρ) (hρ_supp : Function.support ρ ⊆ Metric.ball 0 1)
    {ε : ℝ} (hε : 0 < ε) :
    eLpNorm (fderiv ℝ (mollifierKernel ρ ε)) 1 volume =
      ENNReal.ofReal (ε⁻¹ * ∫ z, ‖fderiv ℝ ρ z‖) := by
  have hcont_f : Continuous (fderiv ℝ (mollifierKernel ρ ε)) :=
    (contDiff_mollifierKernel hρ_smooth ε).continuous_fderiv one_ne_zero
  have hsupp_f : HasCompactSupport (fderiv ℝ (mollifierKernel ρ ε)) :=
    (hasCompactSupport_mollifierKernel hρ_supp hε).fderiv ℝ
  have hint_f : Integrable (fderiv ℝ (mollifierKernel ρ ε)) volume :=
    hcont_f.integrable_of_hasCompactSupport hsupp_f
  rw [eLpNorm_one_eq_lintegral_eNorm hcont_f.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hint_f]
  congr 1
  have hnorm_eq : (fun z => ‖fderiv ℝ (mollifierKernel ρ ε) z‖) =
      fun z => ((ε ^ d)⁻¹ * ε⁻¹) * ‖fderiv ℝ ρ (ε⁻¹ • z)‖ := by
    ext z
    rw [fderiv_mollifierKernel hρ_smooth z, norm_smul, Real.norm_of_nonneg (by positivity)]
  rw [hnorm_eq, integral_const_mul,
    integral_comp_inv_smul (fun z => ‖fderiv ℝ ρ z‖) hε, smul_eq_mul]
  field_simp [hε.ne']

private lemma eNorm_mul_le (a b : ℝ) :
    ‖ContinuousLinearMap.mul ℝ ℝ a b‖ₑ ≤ 1 * ‖a‖ₑ * ‖b‖ₑ := by
  simp only [ContinuousLinearMap.mul_apply', one_mul]
  rw [eNorm_mul]

private lemma eNorm_precompL_mul_le {d : ℕ} (A : EuclideanVec d →L[ℝ] ℝ) (b : ℝ) :
    ‖(ContinuousLinearMap.mul ℝ ℝ).precompL (EuclideanVec d) A b‖ₑ ≤ 1 * ‖A‖ₑ * ‖b‖ₑ := by
  have hnorm : ‖(ContinuousLinearMap.mul ℝ ℝ).precompL (EuclideanVec d) A b‖ ≤ ‖A‖ * ‖b‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    simp only [ContinuousLinearMap.precompL_apply, ContinuousLinearMap.mul_apply',
      Real.norm_eq_abs, abs_mul]
    calc |A v| * |b| ≤ (‖A‖ * ‖v‖) * |b| :=
          mul_le_mul_of_nonneg_right (A.le_opNorm v) (abs_nonneg b)
      _ = ‖A‖ * |b| * ‖v‖ := by ring
  rw [one_mul, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg A)]
  exact ENNReal.ofReal_le_ofReal hnorm

private lemma eNorm_precompR_mul_le {d : ℕ} (a : ℝ) (B : EuclideanVec d →L[ℝ] ℝ) :
    ‖(ContinuousLinearMap.mul ℝ ℝ).precompR (EuclideanVec d) a B‖ₑ ≤ 1 * ‖a‖ₑ * ‖B‖ₑ := by
  have hnorm : ‖(ContinuousLinearMap.mul ℝ ℝ).precompR (EuclideanVec d) a B‖ ≤ ‖a‖ * ‖B‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    simp only [ContinuousLinearMap.precompR_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', Real.norm_eq_abs, abs_mul]
    calc |a| * |B v| ≤ |a| * (‖B‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left (B.le_opNorm v) (abs_nonneg a)
      _ = |a| * ‖B‖ * ‖v‖ := by ring
  rw [one_mul, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg a)]
  exact ENNReal.ofReal_le_ofReal hnorm

/-- Lemma 2.5(a1): Spatial mollification is an `L^2` contraction:
`‖S_ε w‖_{L^2} ≤ ‖w‖_{L^2}`. (Holds for any smooth nonnegative kernel supported in `B(0, 1)` with
`∫ ρ = 1`, in particular any radial kernel.) -/
theorem spatialMollify_l2_le {d : ℕ} {ρ w : EuclideanVec d → ℝ}
    (hρ_smooth : ContDiff ℝ ∞ ρ) (hρ_nonneg : ∀ z, 0 ≤ ρ z)
    (hρ_supp : Function.support ρ ⊆ Metric.ball 0 1)
    (hρ_int : ∫ z, ρ z = 1)
    (hw : MemLp w 2 volume) {ε : ℝ} (hε : 0 < ε) :
    MemLp (spatialMollify ρ ε w) 2 volume ∧
      (eLpNorm (spatialMollify ρ ε w) 2 volume).toReal ≤ (eLpNorm w 2 volume).toReal := by
  have hρ1 : ContDiff ℝ 1 ρ := hρ_smooth.of_le (by simp)
  have hK_cont : Continuous (mollifierKernel ρ ε) := (contDiff_mollifierKernel hρ1 ε).continuous
  have hK_supp : HasCompactSupport (mollifierKernel ρ ε) :=
    hasCompactSupport_mollifierKernel hρ_supp hε
  have hw_loc : LocallyIntegrable w volume := hw.locallyIntegrable (by norm_num)
  have hS_cont : Continuous (spatialMollify ρ ε w) := by
    rw [spatialMollify_eq_convolution]
    exact hK_supp.continuous_convolution_left (ContinuousLinearMap.mul ℝ ℝ) hK_cont hw_loc
  have hbound : eLpNorm (spatialMollify ρ ε w) 2 volume ≤ eLpNorm w 2 volume := by
    rw [spatialMollify_eq_convolution]
    calc eLpNorm (MeasureTheory.convolution (mollifierKernel ρ ε) w
            (ContinuousLinearMap.mul ℝ ℝ) volume) 2 volume
        ≤ 1 * eLpNorm (mollifierKernel ρ ε) 1 volume * eLpNorm w 2 volume :=
          eLpNorm_convolution_two_le (ContinuousLinearMap.mul ℝ ℝ) 1 eNorm_mul_le
            hK_cont.aestronglyMeasurable hw.aestronglyMeasurable
            (by rw [← spatialMollify_eq_convolution]; exact hS_cont.aestronglyMeasurable)
      _ = eLpNorm w 2 volume := by
          rw [eLpNorm_mollifierKernel_one hρ_smooth.continuous hρ_nonneg hρ_supp hρ_int hε]
          simp
  refine ⟨(memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mpr
    (lt_of_le_of_lt hbound hw.eLpNorm_lt_top), ?_⟩
  exact ENNReal.toReal_mono hw.eLpNorm_ne_top hbound

/-- Lemma 2.5(a2): Spatial mollification gradient `L^2` bound:
`‖∇ S_ε w‖_{L^2} ≤ ‖∇ ρ‖_{L^1} * ε⁻¹ * ‖w‖_{L^2}`. -/
theorem fderiv_spatialMollify_l2_le {d : ℕ} {ρ w : EuclideanVec d → ℝ}
    (hρ_smooth : ContDiff ℝ ∞ ρ)
    (hρ_supp : Function.support ρ ⊆ Metric.ball 0 1)
    (hw : MemLp w 2 volume) {ε : ℝ} (hε : 0 < ε) :
    MemLp (fderiv ℝ (spatialMollify ρ ε w)) 2 volume ∧
      (eLpNorm (fderiv ℝ (spatialMollify ρ ε w)) 2 volume).toReal ≤
        (∫ z, ‖fderiv ℝ ρ z‖) * ε⁻¹ * (eLpNorm w 2 volume).toReal := by
  have hρ1 : ContDiff ℝ 1 ρ := hρ_smooth.of_le (by simp)
  have hK_cd : ContDiff ℝ 1 (mollifierKernel ρ ε) := contDiff_mollifierKernel hρ1 ε
  have hK_supp : HasCompactSupport (mollifierKernel ρ ε) :=
    hasCompactSupport_mollifierKernel hρ_supp hε
  have hw_loc : LocallyIntegrable w volume := hw.locallyIntegrable (by norm_num)
  have hfderiv_eq : fderiv ℝ (spatialMollify ρ ε w) =
      MeasureTheory.convolution (fderiv ℝ (mollifierKernel ρ ε)) w
        ((ContinuousLinearMap.mul ℝ ℝ).precompL (EuclideanVec d)) volume := by
    ext x v
    rw [spatialMollify_eq_convolution]
    have hfd := hK_supp.hasFDerivAt_convolution_left (ContinuousLinearMap.mul ℝ ℝ) hK_cd hw_loc x
    rw [hfd.fderiv]
  have hKf_cont : Continuous (fderiv ℝ (mollifierKernel ρ ε)) := hK_cd.continuous_fderiv one_ne_zero
  have hKf_supp : HasCompactSupport (fderiv ℝ (mollifierKernel ρ ε)) := hK_supp.fderiv ℝ
  have hfd_cont : Continuous (fderiv ℝ (spatialMollify ρ ε w)) := by
    rw [hfderiv_eq]
    exact hKf_supp.continuous_convolution_left _ hKf_cont hw_loc
  have hbound : eLpNorm (fderiv ℝ (spatialMollify ρ ε w)) 2 volume ≤
      ENNReal.ofReal (ε⁻¹ * ∫ z, ‖fderiv ℝ ρ z‖) * eLpNorm w 2 volume := by
    rw [hfderiv_eq]
    calc eLpNorm (MeasureTheory.convolution (fderiv ℝ (mollifierKernel ρ ε)) w
            ((ContinuousLinearMap.mul ℝ ℝ).precompL (EuclideanVec d)) volume) 2 volume
        ≤ 1 * eLpNorm (fderiv ℝ (mollifierKernel ρ ε)) 1 volume * eLpNorm w 2 volume :=
          eLpNorm_convolution_two_le _ 1 eNorm_precompL_mul_le
            hKf_cont.aestronglyMeasurable hw.aestronglyMeasurable
            (by rw [← hfderiv_eq]; exact hfd_cont.aestronglyMeasurable)
      _ = ENNReal.ofReal (ε⁻¹ * ∫ z, ‖fderiv ℝ ρ z‖) * eLpNorm w 2 volume := by
          rw [eLpNorm_fderiv_mollifierKernel_one hρ1 hρ_supp hε]
          simp
  have hne_top : ENNReal.ofReal (ε⁻¹ * ∫ z, ‖fderiv ℝ ρ z‖) * eLpNorm w 2 volume ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hw.eLpNorm_ne_top
  refine ⟨(memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mpr
    (lt_of_le_of_lt hbound hne_top.lt_top), ?_⟩
  have hnn : 0 ≤ ε⁻¹ * ∫ z, ‖fderiv ℝ ρ z‖ :=
    mul_nonneg (inv_nonneg.mpr hε.le) (integral_nonneg fun z => norm_nonneg _)
  calc (eLpNorm (fderiv ℝ (spatialMollify ρ ε w)) 2 volume).toReal
      ≤ (ENNReal.ofReal (ε⁻¹ * ∫ z, ‖fderiv ℝ ρ z‖) * eLpNorm w 2 volume).toReal :=
        ENNReal.toReal_mono hne_top hbound
    _ = (ENNReal.ofReal (ε⁻¹ * ∫ z, ‖fderiv ℝ ρ z‖)).toReal * (eLpNorm w 2 volume).toReal :=
        ENNReal.toReal_mul
    _ = (ε⁻¹ * ∫ z, ‖fderiv ℝ ρ z‖) * (eLpNorm w 2 volume).toReal := by
        rw [ENNReal.toReal_ofReal hnn]
    _ = (∫ z, ‖fderiv ℝ ρ z‖) * ε⁻¹ * (eLpNorm w 2 volume).toReal := by ring

/-- Lemma 2.5(b): For every fixed `w ∈ L^2(ℝ^d)`, `ε * ‖∇ S_ε w‖_{L^2} → 0` as `ε → 0⁺`,
proved via density of `C_c^∞(ℝ^d)` in `L^2(ℝ^d)`. -/
theorem tendsto_mul_fderiv_spatialMollify_l2 {d : ℕ} {ρ w : EuclideanVec d → ℝ}
    (hρ_smooth : ContDiff ℝ ∞ ρ) (hρ_nonneg : ∀ z, 0 ≤ ρ z)
    (hρ_supp : Function.support ρ ⊆ Metric.ball 0 1)
    (hρ_int : ∫ z, ρ z = 1)
    (hw : MemLp w 2 volume) :
    Tendsto (fun ε : ℝ => ε * (eLpNorm (fderiv ℝ (spatialMollify ρ ε w)) 2 volume).toReal)
      (𝓝[>] 0) (𝓝 0) := by
  have hρ1 : ContDiff ℝ 1 ρ := hρ_smooth.of_le (by simp)
  rw [Metric.tendsto_nhds]
  intro η hη
  set M : ℝ := ∫ z, ‖fderiv ℝ ρ z‖
  have hM_nn : 0 ≤ M := integral_nonneg fun z => norm_nonneg _
  set δ : ℝ := η / (2 * (M + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨g, hg_supp, hg_smooth, hg_approx⟩ :=
    hw.exist_eLpNorm_sub_le (by norm_num) (by norm_num) hδ
  have hg1 : ContDiff ℝ 1 g := hg_smooth.of_le (by simp)
  have hg_memLp : MemLp g 2 volume :=
    hg_smooth.continuous.memLp_of_hasCompactSupport hg_supp
  have hsub_memLp : MemLp (w - g) 2 volume := hw.sub hg_memLp
  have hfdg_cont : Continuous (fderiv ℝ g) := hg1.continuous_fderiv one_ne_zero
  have hfdg_memLp : MemLp (fderiv ℝ g) 2 volume :=
    hfdg_cont.memLp_of_hasCompactSupport (hg_supp.fderiv ℝ)
  set Cg : ℝ := (eLpNorm (fderiv ℝ g) 2 volume).toReal
  have hCg_nn : 0 ≤ Cg := ENNReal.toReal_nonneg
  set ε₀ : ℝ := η / (2 * (Cg + 1))
  have hε₀ : 0 < ε₀ := by positivity
  have hmem : Set.Ioo (0 : ℝ) ε₀ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hε₀
  filter_upwards [hmem] with ε ⟨hε0, hε_lt⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hε0.le ENNReal.toReal_nonneg)]
  have hK_cd : ContDiff ℝ 1 (mollifierKernel ρ ε) := contDiff_mollifierKernel hρ1 ε
  have hK_supp : HasCompactSupport (mollifierKernel ρ ε) :=
    hasCompactSupport_mollifierKernel hρ_supp hε0
  have hK_loc : LocallyIntegrable (mollifierKernel ρ ε) volume :=
    hK_cd.continuous.locallyIntegrable
  have hsplit : spatialMollify ρ ε w = spatialMollify ρ ε (w - g) + spatialMollify ρ ε g := by
    ext x
    simp only [spatialMollify, Pi.add_apply, Pi.sub_apply]
    have h1 : Integrable (fun z => mollifierKernel ρ ε z * (w (x - z) - g (x - z))) volume :=
      hK_supp.convolutionExists_left (ContinuousLinearMap.mul ℝ ℝ) hK_cd.continuous
        (hsub_memLp.locallyIntegrable (by norm_num)) x
    have h2 : Integrable (fun z => mollifierKernel ρ ε z * g (x - z)) volume :=
      hK_supp.convolutionExists_left (ContinuousLinearMap.mul ℝ ℝ) hK_cd.continuous
        (hg_memLp.locallyIntegrable (by norm_num)) x
    rw [← integral_add h1 h2]
    congr 1
    ext z
    ring
  have hfd_split : fderiv ℝ (spatialMollify ρ ε w) =
      fderiv ℝ (spatialMollify ρ ε (w - g)) + fderiv ℝ (spatialMollify ρ ε g) := by
    ext x v
    rw [hsplit]
    have hd1 : DifferentiableAt ℝ (spatialMollify ρ ε (w - g)) x := by
      rw [spatialMollify_eq_convolution]
      exact (hK_supp.hasFDerivAt_convolution_left (ContinuousLinearMap.mul ℝ ℝ) hK_cd
        (hsub_memLp.locallyIntegrable (by norm_num)) x).differentiableAt
    have hd2 : DifferentiableAt ℝ (spatialMollify ρ ε g) x := by
      rw [spatialMollify_eq_convolution]
      exact (hK_supp.hasFDerivAt_convolution_left (ContinuousLinearMap.mul ℝ ℝ) hK_cd
        (hg_memLp.locallyIntegrable (by norm_num)) x).differentiableAt
    rw [fderiv_add hd1 hd2]
    rfl
  have hpiece1_mem := (fderiv_spatialMollify_l2_le hρ_smooth hρ_supp hsub_memLp hε0).1
  have hpiece1_le := (fderiv_spatialMollify_l2_le hρ_smooth hρ_supp hsub_memLp hε0).2
  have hpiece2_mem : MemLp (fderiv ℝ (spatialMollify ρ ε g)) 2 volume :=
    (fderiv_spatialMollify_l2_le hρ_smooth hρ_supp hg_memLp hε0).1
  have hpiece2_eq : fderiv ℝ (spatialMollify ρ ε g) =
      MeasureTheory.convolution (mollifierKernel ρ ε) (fderiv ℝ g)
        ((ContinuousLinearMap.mul ℝ ℝ).precompR (EuclideanVec d)) volume := by
    ext x v
    rw [spatialMollify_eq_convolution]
    have hfd := hg_supp.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hK_loc hg1 x
    rw [hfd.fderiv]
  have hpiece2_bound : eLpNorm (fderiv ℝ (spatialMollify ρ ε g)) 2 volume ≤
      eLpNorm (fderiv ℝ g) 2 volume := by
    rw [hpiece2_eq]
    calc eLpNorm (MeasureTheory.convolution (mollifierKernel ρ ε) (fderiv ℝ g)
            ((ContinuousLinearMap.mul ℝ ℝ).precompR (EuclideanVec d)) volume) 2 volume
        ≤ 1 * eLpNorm (mollifierKernel ρ ε) 1 volume * eLpNorm (fderiv ℝ g) 2 volume :=
          eLpNorm_convolution_two_le _ 1 eNorm_precompR_mul_le
            hK_cd.continuous.aestronglyMeasurable
            hfdg_cont.aestronglyMeasurable
            (by rw [← hpiece2_eq]; exact hpiece2_mem.aestronglyMeasurable)
      _ = eLpNorm (fderiv ℝ g) 2 volume := by
          rw [eLpNorm_mollifierKernel_one hρ_smooth.continuous hρ_nonneg hρ_supp hρ_int hε0]
          simp
  have hpiece2_le : (eLpNorm (fderiv ℝ (spatialMollify ρ ε g)) 2 volume).toReal ≤ Cg :=
    ENNReal.toReal_mono hfdg_memLp.eLpNorm_ne_top hpiece2_bound
  have htri : (eLpNorm (fderiv ℝ (spatialMollify ρ ε w)) 2 volume).toReal ≤
      (eLpNorm (fderiv ℝ (spatialMollify ρ ε (w - g))) 2 volume).toReal +
        (eLpNorm (fderiv ℝ (spatialMollify ρ ε g)) 2 volume).toReal := by
    rw [hfd_split]
    have hadd := eLpNorm_add_le (f := fderiv ℝ (spatialMollify ρ ε (w - g)))
      (g := fderiv ℝ (spatialMollify ρ ε g)) (μ := volume) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have hne : eLpNorm (fderiv ℝ (spatialMollify ρ ε (w - g))) 2 volume +
        eLpNorm (fderiv ℝ (spatialMollify ρ ε g)) 2 volume ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨hpiece1_mem.eLpNorm_ne_top, hpiece2_mem.eLpNorm_ne_top⟩
    calc (eLpNorm (fderiv ℝ (spatialMollify ρ ε (w - g)) +
            fderiv ℝ (spatialMollify ρ ε g)) 2 volume).toReal
        ≤ (eLpNorm (fderiv ℝ (spatialMollify ρ ε (w - g))) 2 volume +
            eLpNorm (fderiv ℝ (spatialMollify ρ ε g)) 2 volume).toReal :=
          ENNReal.toReal_mono hne hadd
      _ = (eLpNorm (fderiv ℝ (spatialMollify ρ ε (w - g))) 2 volume).toReal +
            (eLpNorm (fderiv ℝ (spatialMollify ρ ε g)) 2 volume).toReal :=
          ENNReal.toReal_add hpiece1_mem.eLpNorm_ne_top hpiece2_mem.eLpNorm_ne_top
  have hsub_toReal : (eLpNorm (w - g) 2 volume).toReal ≤ δ := by
    calc (eLpNorm (w - g) 2 volume).toReal
        ≤ (ENNReal.ofReal δ).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hg_approx
      _ = δ := ENNReal.toReal_ofReal hδ.le
  have hterm1 : ε * (eLpNorm (fderiv ℝ (spatialMollify ρ ε (w - g))) 2 volume).toReal < η / 2 := by
    calc ε * (eLpNorm (fderiv ℝ (spatialMollify ρ ε (w - g))) 2 volume).toReal
        ≤ ε * (M * ε⁻¹ * (eLpNorm (w - g) 2 volume).toReal) :=
          mul_le_mul_of_nonneg_left hpiece1_le hε0.le
      _ = M * (eLpNorm (w - g) 2 volume).toReal := by field_simp [hε0.ne']
      _ ≤ M * δ := mul_le_mul_of_nonneg_left hsub_toReal hM_nn
      _ < (M + 1) * δ := mul_lt_mul_of_pos_right (by linarith) hδ
      _ = η / 2 := by
          simp only [δ]
          field_simp [show (M + 1 : ℝ) ≠ 0 by positivity]
  have hterm2 : ε * (eLpNorm (fderiv ℝ (spatialMollify ρ ε g)) 2 volume).toReal < η / 2 := by
    calc ε * (eLpNorm (fderiv ℝ (spatialMollify ρ ε g)) 2 volume).toReal
        ≤ ε * Cg := mul_le_mul_of_nonneg_left hpiece2_le hε0.le
      _ ≤ ε * (Cg + 1) := mul_le_mul_of_nonneg_left (by linarith) hε0.le
      _ < ε₀ * (Cg + 1) := mul_lt_mul_of_pos_right hε_lt (by positivity)
      _ = η / 2 := by
          simp only [ε₀]
          field_simp [show (Cg + 1 : ℝ) ≠ 0 by positivity]
  have hmul_tri := mul_le_mul_of_nonneg_left htri hε0.le
  linarith

end PolyhedralBilliards

end
