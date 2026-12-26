-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.OrbitSupport
public import PolyhedralBilliards.ModeSplitting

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


/-- Weak compactness with a sharp asymptotic bound, obtained by testing
against the limit itself. -/
theorem weak_limit_with_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (u : ℕ → E) (b : ℕ → ℝ) (B : ℝ)
    (hub : ∀ n, ‖u n‖ ^ 2 ≤ b n) (hb : Tendsto b atTop (𝓝 B)) :
    ∃ (φ : ℕ → ℕ) (v : E), StrictMono φ ∧ ‖v‖ ^ 2 ≤ B ∧
      ∀ z : E, Tendsto (fun n => ⟪z, u (φ n)⟫_ℂ) atTop (𝓝 ⟪z, v⟫_ℂ) := by
  obtain ⟨M, hM⟩ := hb.bddAbove_range
  have hnn : 0 ≤ M := le_trans (sq_nonneg _) ((hub 0).trans (hM (Set.mem_range_self 0)))
  have hbound n : ‖u n‖ ≤ Real.sqrt M := by
    rw [← Real.sqrt_sq (norm_nonneg (u n))]
    exact Real.sqrt_le_sqrt ((hub n).trans (hM (Set.mem_range_self n)))
  obtain ⟨φ,v,hφ,_,hv⟩ := hilbert_weak_seq_compact u _ (Real.sqrt_nonneg _) hbound
  refine ⟨φ,v,hφ,?_,hv⟩
  have hinner := (Complex.continuous_re.tendsto _).comp (hv v)
  have hreal : (⟪v,v⟫_ℂ).re = ‖v‖ ^ 2 := by
    change (ip v v).re = _
    rw [ip_self_eq_norm_sq, ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hreal] at hinner
  have hle : 2 * ‖v‖ ^ 2 ≤ ‖v‖ ^ 2 + B := by
    apply le_of_tendsto_of_tendsto' (hinner.const_mul 2) ((hb.comp hφ.tendsto_atTop).const_add _)
    intro n
    change 2 * (⟪v, u (φ n)⟫_ℂ).re ≤ ‖v‖^2 + b (φ n)
    have h := (Complex.re_le_norm _).trans (norm_inner_le_norm v (u (φ n)))
    nlinarith [sq_nonneg (‖v‖ - ‖u (φ n)‖), hub (φ n)]
  linarith

include hne hν_chart in
lemma hasWeakGrad_partial {u : Lp ℂ 2 ν} {G : Lp (EuclideanSpace ℂ (Fin d)) 2 ν}
    (h : HasWeakGrad M u G) (N : ℕ) :
    HasWeakGrad M (∑ k ∈ Finset.range N, projHarmonic M k u)
      (∑ k ∈ Finset.range N, projHarmonicVec M k G) := by
  induction N with
  | zero => simpa using hasWeakGrad_zero M hne hν_chart (ν := ν)
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    exact hasWeakGrad_add M hne hν_chart ih (hasWeakGrad_projHarmonic M hne hν_chart h N)

include hne hν_chart in
lemma tendsto_partial {u : ℕ → Lp ℂ 2 ν} {f : Lp ℂ 2 ν}
    (hu : Tendsto u atTop (𝓝 f)) (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) :
    Tendsto (fun n => ∑ k ∈ Finset.range (N n), projHarmonic M k (u n)) atTop (𝓝 f) := by
  have h := (projHarmonic_parseval M hne hν_chart f).2.2.tendsto_sum_nat.comp hN
  have h0 : Tendsto (fun n => ∑ k ∈ Finset.range (N n), projHarmonic M k (u n - f))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    rw [tendsto_iff_norm_sub_tendsto_zero] at hu
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => scalar_partial_sum_norm_le M hne hν_chart _ _) hu
  have ht := h0.add h
  simpa only [map_sub, Finset.sum_sub_distrib, Function.comp_def, sub_add_cancel, zero_add] using ht

include hne hν_chart in
theorem rigidity_by_finite_energy
    (f : Lp ℂ 2 ν) (a : ℂ) (u : ℕ → Lp ℂ 2 ν)
    (G : ℕ → Lp (EuclideanSpace ℂ (Fin d)) 2 ν)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (b : ℕ → ℝ) (hb : Tendsto b atTop (𝓝 (‖a • f‖ ^ 2)))
    (hu : Tendsto u atTop (𝓝 f)) (hw : ∀ n, HasWeakGrad M (u n) (G n))
    (hX : Tendsto (fun n => vecGeodesicX M (G n)) atTop (𝓝 (a • f)))
    (hXp : ∀ n j, j+1 < N n → projHarmonic M j (vecGeodesicX M
      (∑ k ∈ Finset.range (N n), projHarmonicVec M k (G n))) =
        projHarmonic M j (vecGeodesicX M (G n)))
    (hg : ∀ n, ∑ k ∈ Finset.range (N n), ‖projHarmonicVec M k (G n)‖ ^ 2 ≤ b n) :
    ∃ V : Lp (EuclideanSpace ℂ (Fin d)) 2 ν, HasWeakGrad M f V ∧
      vecGeodesicX M V = a • f ∧ vecGradPerp M V = 0 := by
  let U := fun n => ∑ k ∈ Finset.range (N n), projHarmonic M k (u n)
  let Z := fun n => ∑ k ∈ Finset.range (N n), projHarmonicVec M k (G n)
  have hnorm n : ‖Z n‖ ^ 2 ≤ b n := by
    unfold Z; rw [vector_partial_sum_norm_sq M hne hν_chart]; exact hg n
  obtain ⟨φ,V,hφ,hV,hweak⟩ := weak_limit_with_bound Z b _ hnorm hb
  have hUZ : HasWeakGrad M f V := by
    have ht : Tendsto U atTop (𝓝 f) := tendsto_partial M hne hν_chart hu N hN
    refine hasWeakGrad_of_weak_limit M hne hν_chart (U ∘ φ) f (Z ∘ φ) V ?_ hweak
      (fun n => hasWeakGrad_partial M hne hν_chart (hw (φ n)) (N (φ n)))
    intro z
    exact ((innerSL ℂ z).continuous.tendsto f).comp (ht.comp hφ.tendsto_atTop)
  have hmode (j) : projHarmonic M j (vecGeodesicX M V) = projHarmonic M j (a • f) := by
    let T := (projHarmonic M j (ν := ν)).comp (vecGeodesicX M)
    suffices he : ∀ z : Lp ℂ 2 ν, ⟪z, T V⟫_ℂ = ⟪z, projHarmonic M j (a • f)⟫_ℂ by
      apply sub_eq_zero.mp
      apply (inner_self_eq_zero (𝕜 := ℂ)).mp
      rw [inner_sub_right]
      exact sub_eq_zero.mpr (he _)
    intro z
    have h₁ := hweak (T.adjoint z)
    simp only [ContinuousLinearMap.adjoint_inner_left] at h₁
    have h₂ := ((innerSL ℂ z).continuous.tendsto _).comp
      (((projHarmonic M j).continuous.tendsto _).comp (hX.comp hφ.tendsto_atTop))
    refine tendsto_nhds_unique (h₁.congr' ?_) h₂
    filter_upwards [(hN.comp hφ.tendsto_atTop).eventually (eventually_gt_atTop (j+1))] with n hn
    change ⟪z, projHarmonic M j (vecGeodesicX M (Z (φ n)))⟫_ℂ =
      ⟪z, projHarmonic M j (vecGeodesicX M (G (φ n)))⟫_ℂ
    rw [show projHarmonic M j (vecGeodesicX M (Z (φ n))) = _ from hXp _ j hn]
  have hder : vecGeodesicX M V = a • f := by
    have h := (projHarmonic_parseval M hne hν_chart (vecGeodesicX M V)).2.2
    simp_rw [hmode] at h
    exact h.unique (projHarmonic_parseval M hne hν_chart _).2.2
  refine ⟨V,hUZ,hder,norm_eq_zero.mp ?_⟩
  have hh := norm_sq_eq_vecGeodesicX_add_vecGradPerp M V
  rw [hder] at hh
  nlinarith [sq_nonneg ‖vecGradPerp M V‖]

end
end PolyhedralBilliards
end

