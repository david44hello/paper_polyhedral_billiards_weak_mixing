-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.ChallengeDefs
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

Re-exports `PolyhedralBilliards.ChallengeDefs` and adds library definitions used by the analytic,
measure-theoretic, and cone-manifold modules (`SpecialOrthGroup`, `sphereProbMeasure`,
`MeasurePreservingFlow`, `intervalNormals`, `SphericalConeManifold`, `FlatConeManifold`).
-/

@[expose] public section

namespace PolyhedralBilliards

open scoped BigOperators InnerProductSpace ENNReal
open MeasureTheory Set Metric

section OrthGroupExtra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Convert `g : OrthGroup E` to a `LinearIsometryEquiv ℝ E E`. -/
def orthToLinearIsometryEquiv (g : OrthGroup E) : E ≃ₗᵢ[ℝ] E where
  toLinearEquiv :=
    { toFun := g.1.val
      invFun := g.1⁻¹.val
      map_add' := g.1.val.map_add
      map_smul' := g.1.val.map_smul
      left_inv := fun x => by change (g.1⁻¹ * g.1).val x = x; simp
      right_inv := fun x => by change (g.1 * g.1⁻¹).val x = x; simp }
  norm_map' := g.2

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

/-- Restriction of `g : OrthGroup E` to the unit sphere `S(E)`. -/
def orthSphereMap (g : OrthGroup E) (v : Metric.sphere (0 : E) 1) : Metric.sphere (0 : E) 1 :=
  ⟨orthApply g v.1,
   mem_sphere_zero_iff_norm.mpr ((g.2 v.1).trans (mem_sphere_zero_iff_norm.mp v.2))⟩

/-- Normalized surface probability measure `σ` on `S^{d-1} ⊂ ℝ^d` (for `d ≥ 1`; zero when `d = 0`). -/
noncomputable def sphereProbMeasure (d : ℕ) : Measure (Metric.sphere (0 : EuclideanVec d) 1) :=
  ((volume : Measure (EuclideanVec d)).toSphere Set.univ)⁻¹ •
    (volume : Measure (EuclideanVec d)).toSphere

/-- `Γ`-invariance predicate on `L^2(S^{d-1}, σ)` (functions invariant under `g ∈ Γ` a.e.). -/
def IsSphereInvariant {d : ℕ} (Γ : Subgroup (OrthGroup (EuclideanVec d)))
    (c : Lp ℂ 2 (sphereProbMeasure d)) : Prop :=
  ∀ g ∈ Γ, ∀ᵐ v ∂(sphereProbMeasure d), c (orthSphereMap g v) = c v

end OrthGroupExtra

/-! ## 2. Measure-Preserving Flows, Koopman Groups, Ergodicity, and Weak Mixing -/

/-- A measure-preserving flow `T : ℝ → X → X` on a probability space `(X, μ)`. -/
structure MeasurePreservingFlow (X : Type*) [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] where
  flow : ℝ → X → X
  measurable_flow : ∀ t : ℝ, Measurable (flow t)
  measurePreserving : ∀ t : ℝ, MeasurePreserving (flow t) μ μ
  flow_zero : ∀ x : X, flow 0 x = x
  flow_add : ∀ s t : ℝ, (fun x => flow (s + t) x) =ᵐ[μ] (fun x => flow s (flow t x))

namespace MeasurePreservingFlow

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- The product flow `(t, (x, y)) ↦ (T_t x, T_t y)` on `(X × X, μ ⊗ μ)`. -/
def prodSelf (Φ : MeasurePreservingFlow X μ) : MeasurePreservingFlow (X × X) (μ.prod μ) where
  flow t p := (Φ.flow t p.1, Φ.flow t p.2)
  measurable_flow t := (Φ.measurable_flow t).prodMap (Φ.measurable_flow t)
  measurePreserving t := (Φ.measurePreserving t).prod (Φ.measurePreserving t)
  flow_zero p := Prod.ext (Φ.flow_zero p.1) (Φ.flow_zero p.2)
  flow_add s t := by
    have h1 := Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ) |>.ae (Φ.flow_add s t)
    have h2 := Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ) |>.ae (Φ.flow_add s t)
    filter_upwards [h1, h2] with p hp1 hp2
    exact Prod.ext hp1 hp2

/-- Ergodicity of a measure-preserving flow `Φ` on `(X, μ)`. -/
def IsErgodic (Φ : MeasurePreservingFlow X μ) : Prop :=
  ∀ A : Set X, MeasurableSet A → (∀ t : ℝ, (Φ.flow t ⁻¹' A : Set X) =ᵐ[μ] A) →
    μ A = 0 ∨ μ Aᶜ = 0

/-- Weak mixing of a measure-preserving flow `Φ`: ergodicity of `Φ × Φ` on `(X × X, μ ⊗ μ)`. -/
def IsWeaklyMixing (Φ : MeasurePreservingFlow X μ) : Prop :=
  Φ.prodSelf.IsErgodic

/-- The Koopman linear isometry `(U_t f)(x) = f(T_t x)` on `L^2(X, μ; ℂ)`. -/
noncomputable def koopmanIsometry (Φ : MeasurePreservingFlow X μ) (t : ℝ) :
    Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ where
  toFun := Lp.compMeasurePreserving (Φ.flow t) (Φ.measurePreserving t)
  map_add' f g := (Lp.compMeasurePreserving (Φ.flow t) (Φ.measurePreserving t)).map_add f g
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (c • f) (Φ.measurePreserving t),
      Lp.coeFn_smul c (Lp.compMeasurePreserving (Φ.flow t) (Φ.measurePreserving t) f),
      (Φ.measurePreserving t).quasiMeasurePreserving.ae (Lp.coeFn_smul c f),
      Lp.coeFn_compMeasurePreserving f (Φ.measurePreserving t)] with x h1 h2 h3 h4
    simp only [RingHom.id_apply, Pi.smul_apply, Function.comp_apply] at h1 h2 h3 h4 ⊢
    rw [h1, h2, h3, h4]
  norm_map' f := Lp.norm_compMeasurePreserving f (Φ.measurePreserving t)

/-- The Koopman bounded linear operator `(U_t f)(x) = f(T_t x)` on `L^2(X, μ; ℂ)`. -/
noncomputable def koopmanOp (Φ : MeasurePreservingFlow X μ) (t : ℝ) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (Φ.koopmanIsometry t).toContinuousLinearMap

/-- Strong continuity of the Koopman unitary group `t ↦ U_t f`. -/
def StronglyContinuousKoopman (Φ : MeasurePreservingFlow X μ) : Prop :=
  ∀ f : Lp ℂ 2 μ, Continuous (fun t : ℝ => Φ.koopmanOp t f)

/-- `L^2` eigenspace `E_λ(U) = { f ∈ L^2(μ) : ∀ t, U_t f = e^{i λ t} f }`. -/
noncomputable def eigenspace (Φ : MeasurePreservingFlow X μ) (lam : ℝ) :
    Submodule ℂ (Lp ℂ 2 μ) where
  carrier := { f | ∀ t : ℝ, Φ.koopmanOp t f = Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)) • f }
  zero_mem' t := by simp
  add_mem' {a b} ha hb t := by rw [map_add, ha t, hb t, smul_add]
  smul_mem' c {a} ha t := by rw [map_smul, ha t, smul_comm]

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

/-- Data of a compact spherical cone `(k+1)`-manifold whose singular points have links of type
    `LinkType` (Definition 1.1(1)). -/
structure SphericalConeStep (LinkType : Type 1) : Type 1 where
  L : Type
  instMetric : MetricSpace L
  instCompact : CompactSpace L
  instConnected : ConnectedSpace L
  instMeas : MeasurableSpace L
  instBorel : BorelSpace L
  SigmaL : Set L
  isClosed_SigmaL : IsClosed SigmaL
  isConnected_reg : IsConnected (SigmaLᶜ : Set L)
  dense_reg : Dense (SigmaLᶜ : Set L)
  volL : Measure L
  coneAt : ∀ q ∈ SigmaL,
    ∃ (ρ : ℝ), 0 < ρ ∧ ρ < Real.pi / 2 ∧ Nonempty LinkType ∧
      ∃ (U : Set L), IsOpen U ∧ q ∈ U

/-- Compact spherical cone `k`-manifold `(L, Σ_L)` defined recursively on `k`
    (Definition 1.1(1); meaningful for `k ≥ 1`). -/
def SphericalConeManifold : ℕ → Type 1
  | 0 => PEmpty
  | 1 => ULift { len : ℝ // 0 < len }
  | k + 2 => SphericalConeStep (SphericalConeManifold (k + 1))

/-- Compact, connected, oriented flat polyhedral cone `d`-manifold `(M, Σ)` (`d ≥ 2`)
    (Definition 1.1(2)). -/
structure FlatConeManifold (d : ℕ) (hd : 2 ≤ d) : Type 1 where
  M : Type
  instMetric : MetricSpace M
  instCompact : CompactSpace M
  instConnected : ConnectedSpace M
  instMeas : MeasurableSpace M
  instBorel : BorelSpace M
  Sigma : Set M
  isClosed_Sigma : IsClosed Sigma
  isConnected_reg : IsConnected (Sigmaᶜ : Set M)
  dense_reg : Dense (Sigmaᶜ : Set M)
  charts : Set (FlatChart M Sigma d)
  oriented_atlas : FlatAtlasOriented charts
  volM : Measure M
  volM_chart : ∀ c ∈ charts, ∀ A : Set M, MeasurableSet A → A ⊆ c.source →
    volM A = volume (c.toFun '' A)
  coneAt : ∀ p ∈ Sigma,
    ∃ (ρ : ℝ), 0 < ρ ∧ Nonempty (SphericalConeManifold (d - 1)) ∧
      ∃ (U : Set M), IsOpen U ∧ p ∈ U

attribute [instance] FlatConeManifold.instMetric FlatConeManifold.instCompact
  FlatConeManifold.instConnected FlatConeManifold.instMeas FlatConeManifold.instBorel


end PolyhedralBilliards

end
