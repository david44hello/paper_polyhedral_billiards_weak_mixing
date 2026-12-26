-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.HarmonicShift

@[expose] public section

namespace PolyhedralBilliards

open scoped BigOperators InnerProductSpace ENNReal Topology ComplexConjugate Classical
open MeasureTheory Set Metric Filter PolyhedralBilliards.PestovCore

section

variable {d : ℕ} {hd : 2 ≤ d} (M : FlatConeMfd d hd)
variable {ν : Measure (UnitTangent M)} [IsProbabilityMeasure ν]
variable (hne : FlatBounds M)
variable (hν_chart : ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
  (A : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1)),
  MeasurableSet A → A ⊆ c.target ×ˢ Set.univ →
  ν { z | ∃ (hz : (utProj M z).1 ∈ c.source),
        (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } =
    (M.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure d)) A))

private lemma norm_add_sq_of_inner_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {x y : E} (h : ⟪x, y⟫_ℂ = 0) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  have hyx : ⟪y, x⟫_ℂ = 0 := by
    rw [← inner_conj_symm, h, map_zero]
  have h1 : (‖x + y‖ ^ 2 : ℂ) = (‖x‖ ^ 2 : ℂ) + (‖y‖ ^ 2 : ℂ) := by
    rw [← ip_self_eq_norm_sq (x + y), ← ip_self_eq_norm_sq x, ← ip_self_eq_norm_sq y]
    change ⟪x + y, x + y⟫_ℂ = ⟪x, x⟫_ℂ + ⟪y, y⟫_ℂ
    rw [inner_add_left, inner_add_right, inner_add_right, h, hyx]
    ring
  have hre := congrArg Complex.re h1
  simpa [← Complex.ofReal_pow, ← Complex.ofReal_add] using hre

private lemma norm_sq_eq_of_P1_split (n j : ℕ) (V_sq X_sq Xp_sq Xm_sq perp_sq : ℝ)
    (hpyth : V_sq = X_sq + perp_sq)
    (hX : X_sq = Xp_sq + Xm_sq)
    (hP1 : perp_sq = (2 * (j : ℝ) + n - 1) * Xp_sq - (2 * (j : ℝ) + n - 3) * Xm_sq) :
    V_sq = (2 * (j : ℝ) + n) * Xp_sq - (2 * (j : ℝ) + n - 4) * Xm_sq := by
  linarith

private lemma Xm_sq_le_r3_of_le (j : ℕ) (hj : 2 ≤ j) (Xp_sq Xm_sq : ℝ)
    (hXp_nn : 0 ≤ Xp_sq) (hle : Xm_sq ≤ Xp_sq) :
    Xm_sq ≤ (1 + r3 j) * Xp_sq := by
  have hr : 0 ≤ r3 j := r3_nonneg j (by omega)
  nlinarith

include hne hν_chart in
private lemma smooth_proj_V_eq_smGradX (u : Lp ℂ 2 ν) (G : Lp (EuclideanSpace ℂ (Fin d)) 2 ν)
    (hw : HasWeakGrad M u G) (hs : ∀ j, projHarmonic M j u ∈ SmoothScalarSubmodule M ν) (j : ℕ) :
    projHarmonicVec M j G = smGradX M ⟨projHarmonic M j u, hs j⟩ := by
  set uj : SmoothScalarSubmodule M ν := ⟨projHarmonic M j u, hs j⟩
  have hw1 : HasWeakGrad M uj.1 (projHarmonicVec M j G) :=
    hasWeakGrad_projHarmonic M hne hν_chart hw j
  have hw2 : HasWeakGrad M uj.1 (smGradX M uj) := by
    apply hasWeakGrad_smoothScalar
    all_goals first | exact uj | exact hne | exact hν_chart | exact M | assumption
  apply hasWeakGrad_unique
  all_goals try exact hw1
  all_goals try exact hw2
  all_goals try exact hne
  all_goals try exact hν_chart
  all_goals try exact M
  all_goals try exact uj.1
  all_goals try assumption

include hne hν_chart in
private lemma smooth_proj_Xm_zero (u : Lp ℂ 2 ν) (G : Lp (EuclideanSpace ℂ (Fin d)) 2 ν)
    (hw : HasWeakGrad M u G) (hs : ∀ j, projHarmonic M j u ∈ SmoothScalarSubmodule M ν) :
    vecXm M 0 (projHarmonicVec M 0 G) = 0 := by
  simp [vecXm]

include hne hν_chart in
private lemma smooth_proj_X_split (u : Lp ℂ 2 ν) (G : Lp (EuclideanSpace ℂ (Fin d)) 2 ν)
    (hw : HasWeakGrad M u G) (hs : ∀ j, projHarmonic M j u ∈ SmoothScalarSubmodule M ν) (j : ℕ) :
    vecGeodesicX M (projHarmonicVec M j G) =
      vecXp M j (projHarmonicVec M j G) + vecXm M j (projHarmonicVec M j G) := by
  rw [smooth_proj_V_eq_smGradX M hne hν_chart u G hw hs j]
  set uj : SmoothScalarSubmodule M ν := ⟨projHarmonic M j u, hs j⟩
  have huj : uj.1 ∈ harmSubspace M j := projHarmonic_mem M j u
  set hmode := smoothHarmonicMode M hne hν_chart uj huj
  rw [vecGeodesicX_smGradX M hne hν_chart uj]
  have hsp := congrArg Subtype.val hmode.X_split
  rw [Submodule.coe_add] at hsp
  change (smX M hne hν_chart uj).1 = hmode.Xp.1 + hmode.Xm.1 at hsp
  rw [smoothHarmonicMode_Xp_val M hne hν_chart uj huj,
    smoothHarmonicMode_Xm_val M hne hν_chart uj huj] at hsp
  exact hsp

include hne hν_chart in
private lemma smooth_proj_Xp_Xm_inner_zero (u : Lp ℂ 2 ν) (G : Lp (EuclideanSpace ℂ (Fin d)) 2 ν)
    (hw : HasWeakGrad M u G) (hs : ∀ j, projHarmonic M j u ∈ SmoothScalarSubmodule M ν) (j : ℕ) :
    ⟪vecXp M j (projHarmonicVec M j G), vecXm M j (projHarmonicVec M j G)⟫_ℂ = 0 := by
  by_cases hj0 : j = 0
  · subst hj0
    simp [vecXm]
  · simp only [vecXp, vecXm, hj0, ↓reduceIte, ContinuousLinearMap.comp_apply]
    have h := harmSubspace_orthogonal M hne hν_chart (j := j + 1) (k := j - 1) (by omega)
      (projHarmonic_mem M (j + 1) (vecGeodesicX M (projHarmonicVec M j G)))
      (projHarmonic_mem M (j - 1) (vecGeodesicX M (projHarmonicVec M j G)))
    first
    | exact h
    | (rw [← inner_conj_symm]; exact (congrArg (starRingEnd ℂ) h).trans (map_zero _))

include hne hν_chart in
private lemma smooth_proj_P1_pythag (u : Lp ℂ 2 ν) (G : Lp (EuclideanSpace ℂ (Fin d)) 2 ν)
    (hw : HasWeakGrad M u G) (hs : ∀ j, projHarmonic M j u ∈ SmoothScalarSubmodule M ν) (j : ℕ) :
    ∃ perp_sq : ℝ,
      ‖projHarmonicVec M j G‖ ^ 2 = ‖vecGeodesicX M (projHarmonicVec M j G)‖ ^ 2 + perp_sq ∧
      perp_sq = (2 * (j : ℝ) + d - 1) * ‖vecXp M j (projHarmonicVec M j G)‖ ^ 2 -
        (2 * (j : ℝ) + d - 3) * ‖vecXm M j (projHarmonicVec M j G)‖ ^ 2 := by
  rw [smooth_proj_V_eq_smGradX M hne hν_chart u G hw hs j]
  set uj : SmoothScalarSubmodule M ν := ⟨projHarmonic M j u, hs j⟩
  have huj : uj.1 ∈ harmSubspace M j := projHarmonic_mem M j u
  exact ⟨‖vecGradPerp M (smGradX M uj)‖ ^ 2,
    norm_sq_eq_vecGeodesicX_add_vecGradPerp M (smGradX M uj),
    smooth_mode_P1 M hne hν_chart uj huj⟩

include hne hν_chart in
private lemma smooth_proj_P3_bound (u : Lp ℂ 2 ν) (G : Lp (EuclideanSpace ℂ (Fin d)) 2 ν)
    (hw : HasWeakGrad M u G) (hs : ∀ j, projHarmonic M j u ∈ SmoothScalarSubmodule M ν)
    (j : ℕ) (hj : 2 ≤ j) :
    ‖vecXm M j (projHarmonicVec M j G)‖ ^ 2 ≤ (1 + r3 j) * ‖vecXp M j (projHarmonicVec M j G)‖ ^ 2 := by
  by_cases hd2 : d = 2
  · subst hd2
    refine Xm_sq_le_r3_of_le j hj _ _ (sq_nonneg _) ?_
    rw [smooth_proj_V_eq_smGradX M hne hν_chart u G hw hs j]
    set uj : SmoothScalarSubmodule M ν := ⟨projHarmonic M j u, hs j⟩
    have huj : uj.1 ∈ harmSubspace M j := projHarmonic_mem M j u
    exact le_of_eq ((smooth_mode_P2_d2 M hne hν_chart (by omega : 1 ≤ j) uj huj).2 hj).symm
  · by_cases hd3 : d = 3
    · subst hd3
      rw [smooth_proj_V_eq_smGradX M hne hν_chart u G hw hs j]
      set uj : SmoothScalarSubmodule M ν := ⟨projHarmonic M j u, hs j⟩
      have huj : uj.1 ∈ harmSubspace M j := projHarmonic_mem M j u
      have hP2 : ‖vecHodgeDiv0 M hne hν_chart j (smGradX M uj)‖ ^ 2 =
          ((j : ℝ) * (2 * j + 3) / (j + 1)) * ‖vecXp M j (smGradX M uj)‖ ^ 2 -
            (((j : ℝ) + 1) * (2 * j - 1) / (j : ℝ)) * ‖vecXm M j (smGradX M uj)‖ ^ 2 := by
        have h := smooth_mode_P2 M hne hν_chart (le_refl 3) (by omega : 1 ≤ j) uj huj
        rw [h]
        push_cast
        have h1 : (j : ℝ) + 3 - 2 = (j : ℝ) + 1 := by ring
        have h2 : 2 * (j : ℝ) + 3 - 4 = 2 * (j : ℝ) - 1 := by ring
        have h3 : (j : ℝ) + 3 - 3 = (j : ℝ) := by ring
        rw [h1, h2, h3]
      have hdiff := diff_ge_neg_r3_of_P2_d3 j (by omega : 1 ≤ j)
        (‖vecXp M j (smGradX M uj)‖ ^ 2) (‖vecXm M j (smGradX M uj)‖ ^ 2)
        (‖vecHodgeDiv0 M hne hν_chart j (smGradX M uj)‖ ^ 2) (sq_nonneg _) hP2
      rw [add_mul, one_mul]
      linarith
    · refine Xm_sq_le_r3_of_le j hj _ _ (sq_nonneg _) ?_
      rw [smooth_proj_V_eq_smGradX M hne hν_chart u G hw hs j]
      set uj : SmoothScalarSubmodule M ν := ⟨projHarmonic M j u, hs j⟩
      have huj : uj.1 ∈ harmSubspace M j := projHarmonic_mem M j u
      have hd4 : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 4 ≤ d)
      have hj2 : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      set c : ℝ := ((d : ℝ) - 4) * ((d : ℝ) - 2) /
          (((j : ℝ) + 1) * ((j : ℝ) + d - 2) * (2 * j + d - 4))
      have hP3 := smooth_mode_P3 M hne hν_chart (by omega : 3 ≤ d) (by omega : 1 ≤ j) uj huj
      change (1 - c) * ‖vecXp M j (smGradX M uj)‖ ^ 2 - ‖vecXm M j (smGradX M uj)‖ ^ 2 = _ at hP3
      have hrhs_nn : 0 ≤ (((j : ℝ) + d - 3) / (((j : ℝ) + d - 2) * (2 * j + d - 4))) *
          ‖vecHodgeDiv0 M hne hν_chart j (smGradX M uj)‖ ^ 2 :=
        mul_nonneg
          (div_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith)))
          (sq_nonneg _)
      have hc_nn : 0 ≤ c :=
        div_nonneg
          (mul_nonneg (by linarith) (by linarith))
          (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
      have hca_nn : 0 ≤ c * ‖vecXp M j (smGradX M uj)‖ ^ 2 :=
        mul_nonneg hc_nn (sq_nonneg _)
      have hsub : (1 - c) * ‖vecXp M j (smGradX M uj)‖ ^ 2 =
          ‖vecXp M j (smGradX M uj)‖ ^ 2 - c * ‖vecXp M j (smGradX M uj)‖ ^ 2 := by ring
      rw [hsub] at hP3
      linarith

include hne hν_chart in
private lemma smooth_proj_pairwise_adj (u : Lp ℂ 2 ν) (G : Lp (EuclideanSpace ℂ (Fin d)) 2 ν)
    (hw : HasWeakGrad M u G) (hs : ∀ j, projHarmonic M j u ∈ SmoothScalarSubmodule M ν) (j : ℕ) :
    ip (projHarmonic M (j + 1) u) (vecXp M j (projHarmonicVec M j G)) =
      -ip (vecXm M (j + 1) (projHarmonicVec M (j + 1) G)) (projHarmonic M j u) := by
  have hwj : HasWeakGrad M (projHarmonic M j u) (projHarmonicVec M j G) :=
    hasWeakGrad_projHarmonic M hne hν_chart hw j
  let φ1 : SmoothScalarSubmodule M ν := ⟨projHarmonic M (j + 1) u, hs (j + 1)⟩
  have hibp : ⟪projHarmonic M (j + 1) u, vecGeodesicX M (projHarmonicVec M j G)⟫_ℂ =
      -⟪(smX M hne hν_chart φ1).1, projHarmonic M j u⟫_ℂ :=
    weakGrad_ibp_geodesicX M hne hν_chart hwj φ1
  have hLHS : ⟪projHarmonic M (j + 1) u, vecGeodesicX M (projHarmonicVec M j G)⟫_ℂ =
      ⟪projHarmonic M (j + 1) u, vecXp M j (projHarmonicVec M j G)⟫_ℂ := by
    rw [smooth_proj_X_split M hne hν_chart u G hw hs j, inner_add_right]
    have hzero : ⟪projHarmonic M (j + 1) u, vecXm M j (projHarmonicVec M j G)⟫_ℂ = 0 := by
      by_cases hj0 : j = 0
      · subst hj0
        simp [vecXm]
      · simp only [vecXm, hj0, ↓reduceIte, ContinuousLinearMap.comp_apply]
        have h := harmSubspace_orthogonal M hne hν_chart (j := j + 1) (k := j - 1) (by omega)
          (projHarmonic_mem M (j + 1) u)
          (projHarmonic_mem M (j - 1) (vecGeodesicX M (projHarmonicVec M j G)))
        first
        | exact h
        | (rw [← inner_conj_symm]; exact (congrArg (starRingEnd ℂ) h).trans (map_zero _))
    rw [hzero, add_zero]
  have hsmX : (smX M hne hν_chart φ1).1 =
      vecGeodesicX M (projHarmonicVec M (j + 1) G) := by
    rw [← vecGeodesicX_smGradX M hne hν_chart φ1]
    exact congrArg (vecGeodesicX M) (smooth_proj_V_eq_smGradX M hne hν_chart u G hw hs (j + 1)).symm
  have hRHS : ⟪(smX M hne hν_chart φ1).1, projHarmonic M j u⟫_ℂ =
      ⟪vecXm M (j + 1) (projHarmonicVec M (j + 1) G), projHarmonic M j u⟫_ℂ := by
    rw [hsmX, smooth_proj_X_split M hne hν_chart u G hw hs (j + 1), inner_add_left]
    have hzero : ⟪vecXp M (j + 1) (projHarmonicVec M (j + 1) G), projHarmonic M j u⟫_ℂ = 0 := by
      simp only [vecXp, ContinuousLinearMap.comp_apply]
      have h := harmSubspace_orthogonal M hne hν_chart (j := j + 1 + 1) (k := j) (by omega)
        (projHarmonic_mem M (j + 1 + 1) (vecGeodesicX M (projHarmonicVec M (j + 1) G)))
        (projHarmonic_mem M j u)
      first
      | exact h
      | (rw [← inner_conj_symm]; exact (congrArg (starRingEnd ℂ) h).trans (map_zero _))
    rw [hzero, zero_add]
  have h_eq : ⟪projHarmonic M (j + 1) u, vecXp M j (projHarmonicVec M j G)⟫_ℂ =
      -⟪vecXm M (j + 1) (projHarmonicVec M (j + 1) G), projHarmonic M j u⟫_ℂ := by
    rw [← hLHS, ← hRHS]
    exact hibp
  first
  | exact h_eq
  | (have hc := congrArg (starRingEnd ℂ) h_eq
     simp only [map_neg, inner_conj_symm] at hc
     exact hc)

include hne hν_chart in
theorem smooth_projection_data (u : Lp ℂ 2 ν) (G : Lp (EuclideanSpace ℂ (Fin d)) 2 ν)
    (hw : HasWeakGrad M u G) (hs : ∀ j, projHarmonic M j u ∈ SmoothScalarSubmodule M ν) :
    let V := fun j => projHarmonicVec M j G
    let Xp := fun j => vecXp M j (V j)
    let Xm := fun j => vecXm M j (V j)
    let w := fun j => projHarmonic M j u
    Xm 0 = 0 ∧
    (∀ j : ℕ, ‖V j‖ ^ 2 = (2 * (j : ℝ) + d) * ‖Xp j‖ ^ 2 -
      (2 * (j : ℝ) + d - 4) * ‖Xm j‖ ^ 2) ∧
    (∀ j : ℕ, 2 ≤ j → ‖Xm j‖ ^ 2 ≤ (1 + r3 j) * ‖Xp j‖ ^ 2) ∧
    (∀ j : ℕ, ip (w (j+1)) (Xp j) = -ip (Xm (j+1)) (w j)) ∧
    (∀ j : ℕ, vecGeodesicX M (V j) = Xp j + Xm j) := by
  dsimp only
  refine ⟨smooth_proj_Xm_zero M hne hν_chart u G hw hs, ?_, ?_, ?_, ?_⟩
  · intro j
    obtain ⟨perp_sq, hpyth, hP1⟩ := smooth_proj_P1_pythag M hne hν_chart u G hw hs j
    have hsplit := smooth_proj_X_split M hne hν_chart u G hw hs j
    have horth := smooth_proj_Xp_Xm_inner_zero M hne hν_chart u G hw hs j
    have hX : ‖vecGeodesicX M (projHarmonicVec M j G)‖ ^ 2 =
        ‖vecXp M j (projHarmonicVec M j G)‖ ^ 2 + ‖vecXm M j (projHarmonicVec M j G)‖ ^ 2 := by
      rw [hsplit]
      exact norm_add_sq_of_inner_zero horth
    exact norm_sq_eq_of_P1_split d j _ _ _ _ _ hpyth hX hP1
  · intro j hj
    exact smooth_proj_P3_bound M hne hν_chart u G hw hs j hj
  · intro j
    exact smooth_proj_pairwise_adj M hne hν_chart u G hw hs j
  · intro j
    exact smooth_proj_X_split M hne hν_chart u G hw hs j

end
end PolyhedralBilliards
end

