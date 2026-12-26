-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.ExternalInputs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.Topology.Algebra.Group.ClosedSubgroup
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Connected.Basic


/-!
# Additional Library Definitions for Polyhedral Billiards and Flat Cone Manifolds

Re-exports `PolyhedralBilliards.ExternalInputs` and adds library definitions used by the analytic,
measure-theoretic, and cone-manifold modules (`SpecialOrthGroup`, `intervalNormals`,
`FlatChart`, `FlatAtlasOriented`).
-/

@[expose] public section

namespace PolyhedralBilliards

open scoped BigOperators InnerProductSpace ENNReal
open MeasureTheory Set Metric

section OrthGroupExtra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Determinant of an element of `O(E)` (for finite-dimensional `E`). -/
noncomputable def orthDet [FiniteDimensional ℝ E] (g : OrthGroup E) : ℝ :=
  LinearMap.det g.1.val.toLinearMap

/-- Special orthogonal subgroup `SO(E) ≤ O(E)` (elements of determinant `1`). -/
noncomputable def SpecialOrthGroup (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : Subgroup (OrthGroup E) where
  carrier := { g | orthDet g = 1 }
  one_mem' := by simp [orthDet]
  mul_mem' {a b} ha hb := by
    change LinearMap.det a.1.val.toLinearMap = 1 at ha
    change LinearMap.det b.1.val.toLinearMap = 1 at hb
    change LinearMap.det (a.1.val.toLinearMap.comp b.1.val.toLinearMap) = 1
    rw [LinearMap.det_comp, ha, hb, mul_one]
  inv_mem' {a} ha := by
    change LinearMap.det a.1.val.toLinearMap = 1 at ha
    change LinearMap.det a⁻¹.1.val.toLinearMap = 1
    have hmul : a.1.val.toLinearMap.comp a⁻¹.1.val.toLinearMap = LinearMap.id := by
      ext x
      change (a.1 * a.1⁻¹).val x = x
      simp
    have hdet : LinearMap.det (a.1.val.toLinearMap.comp a⁻¹.1.val.toLinearMap) = 1 := by
      rw [hmul, LinearMap.det_id]
    rw [LinearMap.det_comp, ha, one_mul] at hdet
    exact hdet


/-- A subgroup `G ≤ O(E)` acts transitively on the unit sphere `S(E)`. -/
def ActsTransitivelyOnSphere (G : Subgroup (OrthGroup E)) : Prop :=
  ∀ v w : Metric.sphere (0 : E) 1, ∃ g ∈ G, orthApply g v.1 = w.1

end OrthGroupExtra

/-! ## 2. Measure-Preserving Flows, Koopman Groups, Ergodicity, and Weak Mixing -/

namespace MeasurePreservingFlow

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Strong continuity of the Koopman unitary group `t ↦ U_t f`. -/
def StronglyContinuousKoopman (Φ : MeasurePreservingFlow X μ) : Prop :=
  ∀ f : Lp ℂ 2 μ, Continuous (fun t : ℝ => Φ.koopmanOp t f)

end MeasurePreservingFlow


/-- Inward unit facet normals `n_0, n_1, ..., n_N ∈ ℝ^N` of the mass-weighted `[0,1]` hard-point
    gas simplex `Q(m_1, ..., m_N)` (eq. (6.1)). -/
noncomputable def intervalNormals {N : ℕ} (hN : 1 ≤ N) (M : MassTuple N) :
    Fin (N + 1) → EuclideanVec N :=
  fun i =>
    if h0 : i.val = 0 then
      stdBasisVec ⟨0, by omega⟩
    else if hlast : i.val = N then
      -(stdBasisVec ⟨N - 1, by omega⟩)
    else
      let k : Fin N := ⟨i.val - 1, by omega⟩
      let k1 : Fin N := ⟨i.val, by omega⟩
      (Real.sqrt (M.m k + M.m k1))⁻¹ •
        ((-Real.sqrt (M.m k1)) • stdBasisVec k + (Real.sqrt (M.m k)) • stdBasisVec k1)


/-! ## 4. Flat Polyhedral Cone `d`-Manifolds (Definition 1.1) and Bounded Polytopes (§1.2) -/

/-- Exact Euclidean cone metric formula:
    `d_E((ρ, ω), (ρ', ω')) = √(ρ² + ρ'² - 2 ρ ρ' cos(min(d_L(ω, ω'), π)))`. -/
noncomputable def euclideanConeDistFormula (ρ ρ' dL : ℝ) : ℝ :=
  Real.sqrt (ρ ^ 2 + ρ' ^ 2 - 2 * ρ * ρ' * Real.cos (min dL Real.pi))

/-- Exact spherical cone metric formula:
    `d_S((ρ, ω), (ρ', ω')) = arccos(cos ρ cos ρ' + sin ρ sin ρ' cos(min(d_L(ω, ω'), π)))`. -/
noncomputable def sphericalConeDistFormula (ρ ρ' dL : ℝ) : ℝ :=
  Real.arccos (Real.cos ρ * Real.cos ρ' + Real.sin ρ * Real.sin ρ' * Real.cos (min dL Real.pi))

/-- An oriented flat chart on a metric space `M` outside `Σ`: a homeomorphism from an open set
    `U ⊂ M \ Σ` onto an open set in `ℝ^d` that is locally isometric. -/
structure FlatChart (M : Type*) [MetricSpace M] (Sigma : Set M) (d : ℕ) where
  source : Set M
  target : Set (EuclideanVec d)
  isOpen_source : IsOpen source
  isOpen_target : IsOpen target
  disjoint_sigma : Disjoint source Sigma
  toFun : M → EuclideanVec d
  invFun : EuclideanVec d → M
  mapsTo : MapsTo toFun source target
  invMapsTo : MapsTo invFun target source
  left_inv : ∀ x ∈ source, invFun (toFun x) = x
  right_inv : ∀ y ∈ target, toFun (invFun y) = y
  continuousOn_invFun : ContinuousOn invFun target
  localIsom : ∀ x ∈ source, ∃ r > 0, Metric.ball x r ⊆ source ∧
    ∀ a ∈ Metric.ball x r, ∀ b ∈ Metric.ball x r, dist (toFun a) (toFun b) = dist a b

/-- Transition map between two flat charts lies locally in `SO(d) ⋉ ℝ^d`. -/
def FlatAtlasOriented {M : Type*} [MetricSpace M] {Sigma : Set M} {d : ℕ}
    (charts : Set (FlatChart M Sigma d)) : Prop :=
  (∀ x : M, x ∉ Sigma → ∃ c ∈ charts, x ∈ c.source) ∧
  ∀ c₁ ∈ charts, ∀ c₂ ∈ charts, ∀ x ∈ c₁.source ∩ c₂.source,
    ∃ (r : ℝ) (R : OrthGroup (EuclideanVec d)) (t : EuclideanVec d),
      0 < r ∧ R ∈ SpecialOrthGroup (EuclideanVec d) ∧
      Metric.ball x r ⊆ c₁.source ∩ c₂.source ∧
      ∀ z ∈ Metric.ball x r, c₂.toFun z = orthApply R (c₁.toFun z) + t

end PolyhedralBilliards

end
