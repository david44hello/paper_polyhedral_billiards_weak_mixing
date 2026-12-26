-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.TwoRadius
public import PolyhedralBilliards.ShiftAveraging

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


/-- A field and a weak gradient, without imposing any relation between them. -/
abbrev FieldPair (ν : Measure (UnitTangent M)) :=
  Lp ℂ 2 ν × Lp (EuclideanSpace ℂ (Fin d)) 2 ν

noncomputable def flowError (a : ℂ) : FieldPair M ν →ₗ[ℂ] Lp ℂ 2 ν where
  toFun v := vecGeodesicX M v.2 - a • v.1
  map_add' v w := by simp only [Prod.snd_add, Prod.fst_add, map_add, smul_add]; abel
  map_smul' c v := by
    change vecGeodesicX M (c • v.2) - a • (c • v.1) = c • (vecGeodesicX M v.2 - a • v.1)
    rw [map_smul, smul_sub, smul_comm a]

noncomputable def errorPairing (a : ℂ)
    (L : Lp (EuclideanSpace ℂ (Fin d)) 2 ν →L[ℂ] Lp ℂ 2 ν) :
    FieldPair M ν →ₗ[ℝ] FieldPair M ν →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v => (ip (flowError M a u) (L v.2)).re)
    (by intros; rw [map_add, ip_add_left, Complex.add_re])
    (by
      intro r u v
      have h : r • u = (r:ℂ) • u := (IsScalarTower.algebraMap_smul ℂ r u).symm
      rw [h, map_smul, ip_smul_left]
      simp [Complex.mul_re])
    (by intros; rw [Prod.snd_add, map_add, ip_add_right, Complex.add_re])
    (by
      intro r u v
      have h : (r • v).2 = (r:ℂ) • v.2 := (IsScalarTower.algebraMap_smul ℂ r v.2).symm
      rw [h, map_smul, ip_smul_right]
      simp [Complex.mul_re])

def IsApproximation (f : Lp ℂ 2 ν) (a : ℂ) (δ : ℝ) (v : FieldPair M ν) : Prop :=
  HasWeakGrad M v.1 v.2 ∧
    (∀ j, projHarmonic M j v.1 ∈ SmoothScalarSubmodule M ν) ∧
    ‖v.1 - f‖ ≤ δ ∧ ‖flowError M a v‖ ≤ δ

private theorem half_bound {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (x y : H) (δ : ℝ) (hx : ‖x‖ ≤ δ) (hy : ‖y‖ ≤ δ) :
    ‖(((2:ℝ)⁻¹:ℝ) : ℂ) • (x + y)‖ ≤ δ := by
  rw [norm_smul, Complex.norm_real]
  norm_num
  linarith [norm_add_le x y]

include hne hν_chart in
theorem approximation_mid (f : Lp ℂ 2 ν) (a : ℂ) (δ : ℝ)
    (v w : FieldPair M ν) (hv : IsApproximation M f a δ v) (hw : IsApproximation M f a δ w) :
    IsApproximation M f a δ ((2:ℝ)⁻¹ • (v+w)) := by
  have heq : (2:ℝ)⁻¹ • (v+w) = (((2:ℝ)⁻¹ : ℝ) : ℂ) • (v+w) :=
    (IsScalarTower.algebraMap_smul ℂ (2:ℝ)⁻¹ (v+w)).symm
  rw [heq]
  unfold IsApproximation
  let r : ℂ := (((2:ℝ)⁻¹:ℝ):ℂ)
  change HasWeakGrad M (r • (v.1 + w.1)) (r • (v.2 + w.2)) ∧
    (∀ j, projHarmonic M j (r • (v.1+w.1)) ∈ SmoothScalarSubmodule M ν) ∧
    ‖r • (v.1+w.1) - f‖ ≤ δ ∧ ‖flowError M a (r • (v+w))‖ ≤ δ
  simp only [map_smul, map_add]
  refine ⟨hasWeakGrad_smul M hne hν_chart _ (hasWeakGrad_add M hne hν_chart hv.1 hw.1),
    fun j => Submodule.smul_mem _ _ (Submodule.add_mem _ (hv.2.1 j) (hw.2.1 j)), ?_,
    half_bound _ _ _ hv.2.2.2 hw.2.2.2⟩
  have he : (((2:ℝ)⁻¹:ℝ) : ℂ) • (v.1+w.1) - f =
      (((2:ℝ)⁻¹:ℝ) : ℂ) • ((v.1-f)+(w.1-f)) := by
    push_cast; module
  rw [he]
  exact half_bound _ _ _ hv.2.2.1 hw.2.2.1

include hne hν_chart in
theorem small_error_pairing (f : Lp ℂ 2 ν) (a : ℂ) (δ : ℝ) (hδ : 0 < δ)
    (W : ℕ → ℝ) (C : ℝ) (hW : ∀ k, |W k| ≤ C)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hε0 : Tendsto ε atTop (𝓝 0))
    (v : ℕ → FieldPair M ν) (F : ℕ → Lp ℂ 2 ν)
    (B H R : ℝ) (hB : 0 ≤ B) (hH : 0 ≤ H)
    (hu : ∀ n, ‖(v n).1‖ ≤ H) (hF : ∀ n, ‖F n‖ ≤ B * ε n)
    (hG : ∀ n, ε n * ‖(v n).2‖ ≤ R)
    (hF_supp : ∀ n, ∀ᵐ z ∂ν, utProj M z ∉ mollA M hne (ε n) → F n z = 0)
    (hv : ∀ n, IsApproximation M f a δ (v n))
    (he : ∀ n, flowError M a (v n) = mollifyOp M hne hν_chart (ε n) (hε n) (F n)) :
    ∃ p : FieldPair M ν, IsApproximation M f a δ p ∧
      (ip (flowError M a p) (shiftVecOp M hne hν_chart 0 W C hW p.2)).re ≤ δ := by
  obtain ⟨hdiag, φ, l, _, hl, hcross⟩ :=
    two_radius_cross_limit M hne hν_chart W C hW ε hε hε0 (fun n => (v n).1) F
      (fun n => (v n).2) B H R hB hH hu hF hG hF_supp (fun n => (hv n).1)
  let L := shiftVecOp M hne hν_chart 0 W C hW (ν := ν)
  refine shift_average (IsApproximation M f a δ) (approximation_mid M hne hν_chart f a δ)
    (errorPairing M a L) (fun n => v (φ n)) (fun n => hv _) (Real.sqrt 2*C*B*R)
    ?_ ⟨l,hl,?_⟩ δ hδ
  · intro n
    change (ip (flowError M a (v (φ n))) (L (v (φ n)).2)).re ≤ _
    rw [he]; exact hdiag _
  · intro n
    change Tendsto (fun j => (ip (flowError M a (v (φ n))) (L (v (φ j)).2)).re +
      (ip (flowError M a (v (φ j))) (L (v (φ n)).2)).re) _ _
    simp_rw [he]
    exact hcross n

end
end PolyhedralBilliards
end

