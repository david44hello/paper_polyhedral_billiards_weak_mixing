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


include hne hν_chart in
lemma project_project (j k : ℕ) (u : Lp ℂ 2 ν) :
    projHarmonic M j (projHarmonic M k u) = if j = k then projHarmonic M k u else 0 := by
  split_ifs with h
  · subst j; exact projHarmonic_idempotent M k u
  · apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [projHarmonic_self_adjoint, projHarmonic_idempotent]
    exact projHarmonic_orthogonal M hne hν_chart (Ne.symm h) _ _

include hne hν_chart in
lemma vector_project_partial (G : Lp (EuclideanSpace ℂ (Fin d)) 2 ν) (N j : ℕ) :
    projHarmonicVec M j (∑ k ∈ Finset.range N, projHarmonicVec M k G) =
      if j < N then projHarmonicVec M j G else 0 := by
  suffices h : ∀ a, vecCoordLp M a (projHarmonicVec M j (∑ k ∈ Finset.range N, projHarmonicVec M k G)) =
      vecCoordLp M a (if j < N then projHarmonicVec M j G else 0) by
    apply Lp.ext
    let V := projHarmonicVec M j (∑ k ∈ Finset.range N, projHarmonicVec M k G)
    let Z := if j < N then projHarmonicVec M j G else 0
    have ha : ∀ a : Fin d, ∀ᵐ z ∂ν, (V z).ofLp a = (Z z).ofLp a := by
      intro a
      filter_upwards [vecCoordLp_coeFn M a V, vecCoordLp_coeFn M a Z] with z hv hz
      exact hv.symm.trans ((congrArg (fun v : Lp ℂ 2 ν => v z) (h a)).trans hz)
    filter_upwards [ae_all_iff.mpr ha] with z hz
    ext a; exact hz a
  intro a
  rw [vecCoordLp_projHarmonicVec, map_sum, map_sum]
  simp only [vecCoordLp_projHarmonicVec, project_project M hne hν_chart]
  by_cases hj : j < N
  · simp [hj, vecCoordLp_projHarmonicVec]
  · simp [hj]

include hne hν_chart in
theorem vector_partial_sum_norm_sq (G : Lp (EuclideanSpace ℂ (Fin d)) 2 ν) (N : ℕ) :
    ‖∑ k ∈ Finset.range N, projHarmonicVec M k G‖ ^ 2 =
      ∑ k ∈ Finset.range N, ‖projHarmonicVec M k G‖ ^ 2 := by
  rw [← (projHarmonicVec_parseval M hne hν_chart _).2, tsum_eq_sum (s := Finset.range N)]
  · exact Finset.sum_congr rfl fun k hk => by
      rw [vector_project_partial M hne hν_chart, if_pos (Finset.mem_range.mp hk)]
  · intro k hk
    rw [vector_project_partial M hne hν_chart, if_neg (mt Finset.mem_range.mpr hk)]
    simp

include hne hν_chart in
lemma vector_partial_tendsto (G : Lp (EuclideanSpace ℂ (Fin d)) 2 ν) :
    Tendsto (fun N => ∑ k ∈ Finset.range N, projHarmonicVec M k G) atTop (𝓝 G) := by
  let S := fun N => ∑ k ∈ Finset.range N, projHarmonicVec M k G
  have he (N) : ‖S N - G‖ ^ 2 = ‖G‖ ^ 2 - ∑ k ∈ Finset.range N, ‖projHarmonicVec M k G‖ ^ 2 := by
    have hp := projHarmonicVec_parseval M hne hν_chart G
    have hsplit := hp.1.sum_add_tsum_nat_add N
    rw [hp.2] at hsplit
    rw [← (projHarmonicVec_parseval M hne hν_chart (S N - G)).2,
      ← (projHarmonicVec_parseval M hne hν_chart (S N - G)).1.sum_add_tsum_nat_add N]
    rw [Finset.sum_eq_zero (fun k hk => by
      unfold S
      rw [map_sub, vector_project_partial M hne hν_chart, if_pos (Finset.mem_range.mp hk), sub_self]
      simp), zero_add]
    refine Eq.trans ?_ (eq_sub_of_add_eq' hsplit)
    refine tsum_congr fun k => ?_
    unfold S
    rw [map_sub, vector_project_partial M hne hν_chart, if_neg (by omega), zero_sub, norm_neg]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hp := projHarmonicVec_parseval M hne hν_chart G
  have ht : Tendsto (fun N => ‖S N - G‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [he]
    have h := hp.1.hasSum.tendsto_sum_nat.const_sub (‖G‖ ^ 2)
    rw [hp.2, sub_self] at h
    exact h
  simpa [S, Real.sqrt_sq (norm_nonneg _)] using ht.sqrt

include hne hν_chart in
theorem scalar_partial_sum_norm_le (u : Lp ℂ 2 ν) (N : ℕ) :
    ‖∑ k ∈ Finset.range N, projHarmonic M k u‖ ≤ ‖u‖ := by
  have hn : ‖∑ j ∈ Finset.range N, projHarmonic M j u‖^2 =
      ∑ j ∈ Finset.range N, ‖projHarmonic M j u‖^2 := by
    have hof (v : Lp ℂ 2 ν) : ((‖v‖ ^ 2 : ℝ) : ℂ) = ⟪v, v⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
    rw [← Complex.ofReal_inj, hof, sum_inner, Complex.ofReal_sum]
    simp_rw [inner_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.sum_eq_single j (fun k _ hkj =>
      projHarmonic_orthogonal M hne hν_chart hkj.symm u u) (fun h => absurd hj h), ← hof]
  have hp := projHarmonic_parseval M hne hν_chart u
  have h := hp.1.sum_le_tsum (Finset.range N) (fun _ _ => sq_nonneg _)
  rw [hp.2.1, ← hn] at h
  nlinarith [norm_nonneg u]

include hne hν_chart in
theorem projection_split_X (G : Lp (EuclideanSpace ℂ (Fin d)) 2 ν)
    (hs : ∀ j, vecGeodesicX M (projHarmonicVec M j G) =
      vecXp M j (projHarmonicVec M j G) + vecXm M j (projHarmonicVec M j G)) :
    projHarmonic M 0 (vecGeodesicX M G) = vecXm M 1 (projHarmonicVec M 1 G) ∧
    (∀ j, projHarmonic M (j+1) (vecGeodesicX M G) =
      vecXp M j (projHarmonicVec M j G) + vecXm M (j+2) (projHarmonicVec M (j+2) G)) ∧
    (∀ N j : ℕ, j+1 < N → projHarmonic M j (vecGeodesicX M
      (∑ k ∈ Finset.range N, projHarmonicVec M k G)) =
        projHarmonic M j (vecGeodesicX M G)) := by
  let V := fun j => projHarmonicVec M j G
  let P := fun j => projHarmonic (ν := ν) M j
  let x := fun j => vecXp M j (V j)
  let z := fun j => vecXm M j (V j)
  let S := fun N => ∑ k ∈ Finset.range N, V k
  have hp (j k : ℕ) : P j (x k) = if j = k+1 then x k else 0 :=
    project_project M hne hν_chart _ _ _
  have hm (j k : ℕ) : P j (z k) = if k = j+1 then z k else 0 := by
    by_cases hk : k = 0
    · simp [hk,z,vecXm]
    have he : j = k-1 ↔ k = j+1 := by omega
    simp only [P,z,vecXm,if_neg hk, ContinuousLinearMap.comp_apply, project_project M hne hν_chart, he]
  have he (N j : ℕ) (hj : j+1 < N) :
      P j (vecGeodesicX M (S N)) = (if j = 0 then 0 else x (j-1)) + z (j+1) := by
    have hs' (k) : vecGeodesicX M (V k) = x k + z k := hs k
    simp only [S,map_sum,hs',map_add,hp,hm,Finset.sum_add_distrib]
    congr 1
    · by_cases h : j = 0
      · simp [h]
      rw [if_neg h]
      refine (Finset.sum_eq_single_of_mem (j-1) (Finset.mem_range.mpr (by omega))
        (fun k _ hk => if_neg (by omega : j ≠ k+1))).trans ?_
      rw [if_pos (show j = j-1+1 by omega)]
    · simp [hj]
  have hall (j : ℕ) : P j (vecGeodesicX M G) =
      (if j = 0 then 0 else x (j-1)) + z (j+1) := by
    have h := (((P j).comp (vecGeodesicX M)).continuous.tendsto G).comp
      (vector_partial_tendsto M hne hν_chart G)
    exact tendsto_nhds_unique h (tendsto_const_nhds.congr'
      ((eventually_gt_atTop (j+1)).mono fun N hN => (he N j hN).symm))
  refine ⟨?_, ?_, ?_⟩
  · simpa [P,z,V] using hall 0
  · intro j
    simpa only [P,x,z,V,Nat.succ_ne_zero, ↓reduceIte,Nat.add_sub_cancel] using hall (j+1)
  · intro N j hj
    exact (he N j hj).trans (hall j).symm


end
end PolyhedralBilliards
end

