-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Topology.Algebra.Group.ClosedSubgroup
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Connected.Basic

/-!
# Registry Challenge: Weak Mixing Equals Ergodicity for Bounded Polyhedral Billiards in Every Dimension, Classifying 1D Hard-Point Gases

Self-contained challenge statements for four headline results of Version 1 of the paper:
1. `PolyhedralBilliards.theorem_5_3_reflection_density` (Theorem 5.3, unconditional).
2. `PolyhedralBilliards.theorem_1_4_interval_reflection_group_classification` (Theorem 1.4
   reflection-group density and exact classification on `[0, 1]`, `N ≥ 3`, given Coxeter's
   classification of finite irreducible reflection groups in `O(d)` for `d ≥ 3`).
3. `PolyhedralBilliards.corollary_1_5_diatomic_reflection_group_dense` (Corollary 1.5
   reflection-group density for alternating diatomic gases on `[0, 1]`, `N ≥ 3`, given Coxeter's
   classification).
4. `PolyhedralBilliards.theorem_1_6_ring_reflection_group_classification` (Theorem 1.6
   reflection-group density and exact classification on `S^1`, `N ≥ 4`, given Coxeter's
   classification).

All definitions appear verbatim in the same order as in `PolyhedralBilliards/ChallengeDefs.lean`.
-/

@[expose] public section

namespace HardPointRoots

/-- Exact element `a + b * √5` in `ℤ[√5]`. -/
structure Z5 where
  a : Int
  b : Int
  deriving DecidableEq, Repr

namespace Z5

def neg (x : Z5) : Z5 := ⟨-x.a, -x.b⟩
def scale (k : Int) (x : Z5) : Z5 := ⟨k * x.a, k * x.b⟩

instance : Neg Z5 := ⟨neg⟩

end Z5

abbrev Vec3 := Z5 × Z5 × Z5
abbrev Vec4 := Z5 × Z5 × Z5 × Z5

def z0 : Z5 := ⟨0, 0⟩
def z2 : Z5 := ⟨2, 0⟩
def z4 : Z5 := ⟨4, 0⟩
def zPhi2    : Z5 := ⟨1, 1⟩
def zInvPhi2 : Z5 := ⟨-1, 1⟩

def signs2 : List Int := [1, -1]

def h3RootsList : List Vec3 :=
  let t1 : List Vec3 :=
    [ (z4, z0, z0), (-z4, z0, z0),
      (z0, z4, z0), (z0, -z4, z0),
      (z0, z0, z4), (z0, z0, -z4) ]
  let t2 : List Vec3 :=
    signs2.flatMap fun s1 =>
    signs2.flatMap fun s2 =>
    signs2.flatMap fun s3 =>
      let a := Z5.scale s1 z2
      let b := Z5.scale s2 zPhi2
      let c := Z5.scale s3 zInvPhi2
      [ (a, b, c), (b, c, a), (c, a, b) ]
  t1 ++ t2

def h4RootsList : List Vec4 :=
  let t1 : List Vec4 :=
    [ (z4, z0, z0, z0), (-z4, z0, z0, z0),
      (z0, z4, z0, z0), (z0, -z4, z0, z0),
      (z0, z0, z4, z0), (z0, z0, -z4, z0),
      (z0, z0, z0, z4), (z0, z0, z0, -z4) ]
  let t2 : List Vec4 :=
    signs2.flatMap fun s1 =>
    signs2.flatMap fun s2 =>
    signs2.flatMap fun s3 =>
    signs2.flatMap fun s4 =>
      [ (Z5.scale s1 z2, Z5.scale s2 z2, Z5.scale s3 z2, Z5.scale s4 z2) ]
  let t3 : List Vec4 :=
    signs2.flatMap fun s1 =>
    signs2.flatMap fun s2 =>
    signs2.flatMap fun s3 =>
      let a := Z5.scale s1 z2
      let b := Z5.scale s2 zPhi2
      let c := Z5.scale s3 zInvPhi2
      [ (z0, a, b, c), (z0, b, c, a), (z0, c, a, b),
        (a, z0, c, b), (a, b, z0, c), (a, c, b, z0),
        (b, z0, a, c), (b, a, c, z0), (b, c, z0, a),
        (c, z0, b, a), (c, a, z0, b), (c, b, a, z0) ]
  t1 ++ t2 ++ t3

end HardPointRoots


namespace PolyhedralBilliards

open scoped BigOperators InnerProductSpace
open Set Metric

/-- Standard `d`-dimensional Euclidean space `ℝ^d`. -/
abbrev EuclideanVec (d : ℕ) := EuclideanSpace ℝ (Fin d)

section OrthGroupDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The orthogonal group `O(E)` as the subgroup of linear isometries inside `(E →L[ℝ] E)ˣ`. -/
def orthSubgroup (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Subgroup (E →L[ℝ] E)ˣ where
  carrier := { u | ∀ x : E, ‖u.val x‖ = ‖x‖ }
  one_mem' _ := rfl
  mul_mem' {_a _b} ha hb x := (ha (_b.val x)).trans (hb x)
  inv_mem' {a} ha x :=
    (ha (a⁻¹.val x)).symm.trans (congrArg norm (ContinuousLinearMap.ext_iff.mp a.val_inv x))

/-- `O(E)` is closed in `(E →L[ℝ] E)ˣ`. -/
lemma isClosed_orthSubgroup (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    IsClosed (orthSubgroup E : Set (E →L[ℝ] E)ˣ) :=
  have heq : (⋂ x : E, { u : (E →L[ℝ] E)ˣ | ‖u.val x‖ = ‖x‖ }) = (orthSubgroup E : Set (E →L[ℝ] E)ˣ) :=
    Set.ext fun _ => Set.mem_iInter
  Eq.subst (motive := IsClosed) heq
    (isClosed_iInter fun x =>
      isClosed_eq
        (continuous_norm.comp
          ((ContinuousLinearMap.apply ℝ E x).continuous.comp Units.continuous_val))
        continuous_const)

/-- The orthogonal group `O(E)` as a bundled `ClosedSubgroup (E →L[ℝ] E)ˣ`. -/
def OrthGroup (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ClosedSubgroup (E →L[ℝ] E)ˣ :=
  ⟨orthSubgroup E, isClosed_orthSubgroup E⟩

/-- Action of an element of `O(E)` on `E`. -/
def orthApply (g : OrthGroup E) (x : E) : E :=
  g.1.val x


/-- Continuous linear map `w ↦ w - 2 ⟨u, w⟩ u`, giving a hyperplane reflection when `‖u‖ = 1`. -/
noncomputable def reflCLM (u : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - (2 : ℝ) • ((innerSL ℝ u).smulRight u)

@[simp] lemma reflCLM_apply (u w : E) :
    reflCLM u w = w - (2 * ⟪u, w⟫_ℝ) • u := by
  simp [reflCLM, smul_smul]

lemma reflCLM_comp_self {u : E} (hu : ‖u‖ = 1) :
    (reflCLM u).comp (reflCLM u) = ContinuousLinearMap.id ℝ E := by
  ext w
  have huu : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, reflCLM_apply,
    inner_sub_right, inner_smul_right, huu]
  module

lemma reflCLM_norm {u : E} (hu : ‖u‖ = 1) (w : E) : ‖reflCLM u w‖ = ‖w‖ := by
  have hsq : ‖reflCLM u w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, reflCLM_apply]
    have huu : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, huu]
    rw [real_inner_comm w u]
    ring
  nlinarith [norm_nonneg (reflCLM u w), norm_nonneg w]

/-- Hyperplane reflection `r_u` as an element of `O(E)` for a unit vector `u` (`‖u‖ = 1`). -/
noncomputable def reflOrth (u : E) (hu : ‖u‖ = 1) : OrthGroup E :=
  ⟨⟨reflCLM u, reflCLM u, reflCLM_comp_self hu, reflCLM_comp_self hu⟩,
   fun w => reflCLM_norm hu w⟩

/-- Subgroup of `O(E)` generated by hyperplane reflections across a set of unit vectors `S`. -/
noncomputable def reflectionSubgroup (S : Set E) (hS : ∀ u ∈ S, ‖u‖ = 1) :
    Subgroup (OrthGroup E) :=
  Subgroup.closure { g : OrthGroup E | ∃ u, ∃ hu : u ∈ S, g = reflOrth u (hS u hu) }

/-- A subgroup `Γ ≤ O(E)` acts irreducibly on `E` if its only invariant subspaces are `⊥` and `⊤`. -/
def ActsIrreducibly (Γ : Subgroup (OrthGroup E)) : Prop :=
  ∀ W : Submodule ℝ E, (∀ g ∈ Γ, ∀ w ∈ W, orthApply g w ∈ W) → W = ⊥ ∨ W = ⊤


end OrthGroupDefs

/-- Positive mass tuple `(m_1, ..., m_N) ∈ ℝ_{>0}^N`. -/
structure MassTuple (N : ℕ) where
  m : Fin N → ℝ
  pos : ∀ k : Fin N, 0 < m k

/-- Positive-scalar proportionality of two real tuples (positivity of masses is supplied separately by `MassTuple.pos`). -/
def MassProportional {N : ℕ} (m₁ m₂ : Fin N → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ k : Fin N, m₂ k = c * m₁ k

/-- Two mass tuples are proportional up to positive scaling and cyclic permutation on `Fin N`. -/
def MassCyclicProportional {N : ℕ} (m₁ m₂ : Fin N → ℝ) : Prop :=
  ∃ (shift : Fin N) (c : ℝ), 0 < c ∧ ∀ k : Fin N, m₂ k = c * m₁ (k + shift)

/-- Golden ratio `φ = (1 + √5) / 2`. -/
noncomputable def goldenPhi : ℝ := (1 + Real.sqrt 5) / 2

/-- Standard basis vector `e_k` in `EuclideanVec N`. -/
noncomputable def stdBasisVec {N : ℕ} (k : Fin N) : EuclideanVec N :=
  EuclideanSpace.single k (1 : ℝ)

/-- The mass-weighted `[0, 1]` hard-point gas simplex `Q(m_1, ..., m_N) ⊂ ℝ^N`. -/
def intervalSimplex {N : ℕ} (M : MassTuple N) : Set (EuclideanVec N) :=
  { y | (∀ k : Fin N, 0 ≤ y k / Real.sqrt (M.m k)) ∧
        (∀ k : Fin N, y k / Real.sqrt (M.m k) ≤ 1) ∧
        (∀ (k : Fin N) (hk : k.val + 1 < N),
          y k / Real.sqrt (M.m k) ≤ y ⟨k.val + 1, hk⟩ / Real.sqrt (M.m ⟨k.val + 1, hk⟩)) }

/-- The two `F_4` exceptional mass tuples for `N = 4` on `[0, 1]`. -/
def f4IntervalTuples : List (Fin 4 → ℝ) :=
  [ ![6, 2, 1, 3], ![3, 1, 2, 6] ]

/-- The ten `H_4` exceptional mass tuples for `N = 4` on `[0, 1]` (Theorem 1.4(b), five
    `Gal(ℚ(√5)/ℚ)`-conjugate pairs). -/
noncomputable def h4IntervalTuples : List (Fin 4 → ℝ) :=
  let s := Real.sqrt 5
  [ ![1, 1/3, 7/6 - s/2, 7/2 - 3*s/2],
    ![1, 1/3, 7/6 + s/2, 7/2 + 3*s/2],
    ![1, 1 - 2*s/5, 5/2 - 11*s/10, 47/2 - 21*s/2],
    ![1, 1 + 2*s/5, 5/2 + 11*s/10, 47/2 + 21*s/2],
    ![1, 1 - 2*s/5, 5/2 - 11*s/10, 3/2 - s/2],
    ![1, 1 + 2*s/5, 5/2 + 11*s/10, 3/2 + s/2],
    ![1, 1 - 2*s/5, 1/2 - s/10, 3/2 + s/2],
    ![1, 1 + 2*s/5, 1/2 + s/10, 3/2 - s/2],
    ![1, 1 - 2*s/5, 1/2 - s/10, 7/2 - 3*s/2],
    ![1, 1 + 2*s/5, 1/2 + s/10, 7/2 + 3*s/2] ]

/-- Exact list of exceptional mass tuples on `[0, 1]` (Theorem 1.4(a)–(b)). -/
def IsExceptionalIntervalMass (N : ℕ) (m : Fin N → ℝ) : Prop :=
  MassProportional (fun _ => (1 : ℝ)) m ∨
  ∃ h4 : N = 4, ∃ t ∈ f4IntervalTuples ++ h4IntervalTuples,
    MassProportional t (fun i : Fin 4 => m (i.cast h4.symm))

/-- Alternating diatomic mass tuple `(m, M, m, M, ...)` with `m ≠ M` (Corollary 1.5). -/
def IsAlternatingDiatomic {N : ℕ} (m : Fin N → ℝ) : Prop :=
  ∃ a b : ℝ, a ≠ b ∧ ∀ k : Fin N, m k = if k.val % 2 = 0 then a else b

/-- Center-of-mass relative hyperplane `H_0 = { y ∈ ℝ^N : ∑ √(m_k) y_k = 0 }` for the ring `S^1`. -/
noncomputable def RelativeHyperplane {N : ℕ} (M : MassTuple N) :
    Submodule ℝ (EuclideanVec N) :=
  (ℝ ∙ (WithLp.toLp 2 (fun k : Fin N => Real.sqrt (M.m k))))ᗮ

/-- Collision hyperplane normals `n_k ∈ H_0` (`k ∈ Fin N`) for the ring `S^1` (§6.3); unit vectors for `N ≥ 2` (zero when `N = 1`). -/
noncomputable def ringNormalAmbient {N : ℕ} (hN : 1 ≤ N) (M : MassTuple N) (k : Fin N) :
    EuclideanVec N :=
  let k1 : Fin N := ⟨(k.val + 1) % N, Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)⟩
  (Real.sqrt (M.m k + M.m k1))⁻¹ •
    ((-Real.sqrt (M.m k1)) • stdBasisVec k + (Real.sqrt (M.m k)) • stdBasisVec k1)

/-- Exact list of exceptional mass tuples on the ring `S^1` (Theorem 1.6(a)–(c)). -/
def IsExceptionalRingMass (N : ℕ) (m : Fin N → ℝ) : Prop :=
  MassProportional (fun _ => (1 : ℝ)) m ∨
  (∃ h4 : N = 4,
    MassCyclicProportional ![1, goldenPhi ^ 3, goldenPhi ^ 3, goldenPhi ^ 3]
      (fun i : Fin 4 => m (i.cast h4.symm))) ∨
  (∃ h5 : N = 5,
    MassCyclicProportional ![1, goldenPhi ^ 3, goldenPhi ^ 3, goldenPhi ^ 3, goldenPhi ^ 3]
      (fun i : Fin 5 => m (i.cast h5.symm)))


/-- Bounded Euclidean polytope `Q ⊂ ℝ^d` (`d ≥ 2`) with connected nonempty interior (§1.2):
    compact finite union of closed `d`-simplices with `Q = closure (interior Q)` and
    connected nonempty `interior Q`. -/
structure BoundedPolytope (d : ℕ) (hd : 2 ≤ d) where
  simplices : Finset (Affine.Simplex ℝ (EuclideanVec d) d)
  carrier : Set (EuclideanVec d) := ⋃ s ∈ simplices, convexHull ℝ (Set.range s.points)
  carrier_eq : carrier = ⋃ s ∈ simplices, convexHull ℝ (Set.range s.points)
  closure_interior_eq : closure (interior carrier) = carrier
  isConnected_interior : IsConnected (interior carrier)
  nonempty_interior : (interior carrier).Nonempty

/-- A unit vector `n ∈ S^{d-1}` is an ambient facet normal of `Q` if there exists `h ∈ ℝ` and a
    point `x ∈ ∂Q` with a ball `B(x, r)` whose intersection with `∂Q` is `B(x, r) ∩ {y | ⟨n, y⟩ = h}`
    and whose interior side lies on `{⟨n, y⟩ < h}`. -/
def IsAmbientFacetNormal {d : ℕ} {hd : 2 ≤ d} (Q : BoundedPolytope d hd) (n : EuclideanVec d) :
    Prop :=
  ‖n‖ = 1 ∧ ∃ (h : ℝ) (x : EuclideanVec d) (r : ℝ), 0 < r ∧
    x ∈ frontier Q.carrier ∧
    ⟪n, x⟫_ℝ = h ∧
    (∀ y ∈ Metric.ball x r, y ∈ interior Q.carrier ↔ ⟪n, y⟫_ℝ < h)

/-- Linear facet-reflection group `Γ(Q) ≤ O(ℝ^d)` generated by hyperplane reflections across all
    ambient `(d - 1)`-facets of `Q` (§1.2). -/
noncomputable def facetReflectionGroup {d : ℕ} {hd : 2 ≤ d} (Q : BoundedPolytope d hd) :
    Subgroup (OrthGroup (EuclideanVec d)) :=
  reflectionSubgroup { n : EuclideanVec d | IsAmbientFacetNormal Q n } (fun _ hn => hn.1)


/-- Real embedding of `Z5 = ℤ[√5]` into `ℝ`: `⟨a, b⟩ ↦ a + b * √5`. -/
noncomputable def z5ToReal (z : HardPointRoots.Z5) : ℝ :=
  (z.a : ℝ) + (z.b : ℝ) * Real.sqrt 5

/-- Real unit vector in `ℝ^3` from a scaled root in `4 Φ(H_3) ⊂ ℤ[√5]^3`. -/
noncomputable def h3VecToReal (v : HardPointRoots.Vec3) : EuclideanVec 3 :=
  WithLp.toLp 2 ![z5ToReal v.1 / 4, z5ToReal v.2.1 / 4, z5ToReal v.2.2 / 4]

/-- Real unit vector in `ℝ^4` from a scaled root in `4 Φ(H_4) ⊂ ℤ[√5]^4`. -/
noncomputable def h4VecToReal (v : HardPointRoots.Vec4) : EuclideanVec 4 :=
  WithLp.toLp 2
    ![z5ToReal v.1 / 4, z5ToReal v.2.1 / 4, z5ToReal v.2.2.1 / 4, z5ToReal v.2.2.2 / 4]

/-- Standard unit root system `Φ(H_3) ⊂ S^2` (30 vertices of the icosidodecahedron). -/
def H3UnitRoots : Set (EuclideanVec 3) :=
  { w | ∃ v ∈ HardPointRoots.h3RootsList, w = h3VecToReal v }

/-- Standard unit root system `Φ(H_4) ⊂ S^3` (120 vertices of the 600-cell). -/
def H4UnitRoots : Set (EuclideanVec 4) :=
  { w | ∃ v ∈ HardPointRoots.h4RootsList, w = h4VecToReal v }

/-- There exists a finite set `Φ ⊂ ℝ^d \ {0}` with integer Cartan pairings
    `2 ⟨α, β⟩ / ⟨α, α⟩ ∈ ℤ` and squared-length ratios in `{1, 2, 1/2}` whose lines cover every
    unit reflection normal of `W`. -/
def PreservesRankGe3CrystallographicRoots {d : ℕ} (W : Subgroup (OrthGroup (EuclideanVec d))) :
    Prop :=
  ∃ (Φ : Set (EuclideanVec d)),
    Φ.Finite ∧
    (∀ α ∈ Φ, α ≠ 0) ∧
    (∀ α ∈ Φ, ∀ β ∈ Φ,
      (∃ n : ℤ, 2 * ⟪α, β⟫_ℝ = (n : ℝ) * ⟪α, α⟫_ℝ) ∧
      (⟪α, α⟫_ℝ = ⟪β, β⟫_ℝ ∨ ⟪α, α⟫_ℝ = 2 * ⟪β, β⟫_ℝ ∨ 2 * ⟪α, α⟫_ℝ = ⟪β, β⟫_ℝ)) ∧
    (∀ u : EuclideanVec d, ∀ hu : ‖u‖ = 1, reflOrth u hu ∈ W →
      ∃ α ∈ Φ, ∃ c : ℝ, c ≠ 0 ∧ α = c • u)

/-- A reflection subgroup `W ≤ O(ℝ^d)` has its reflection normals conjugate into `H3UnitRoots`
    (`d = 3`) or `H4UnitRoots` (`d = 4`). -/
def ConjugateIntoH3 (W : Subgroup (OrthGroup (EuclideanVec 3))) : Prop :=
  ∃ g : OrthGroup (EuclideanVec 3),
    ∀ u : EuclideanVec 3, ∀ hu : ‖u‖ = 1, reflOrth u hu ∈ W →
      orthApply g u ∈ H3UnitRoots

def ConjugateIntoH4 (W : Subgroup (OrthGroup (EuclideanVec 4))) : Prop :=
  ∃ g : OrthGroup (EuclideanVec 4),
    ∀ u : EuclideanVec 4, ∀ hu : ‖u‖ = 1, reflOrth u hu ∈ W →
      orthApply g u ∈ H4UnitRoots

/-- **Consequence of Coxeter's Classification of Finite Irreducible Reflection Groups in `O(d)`, `d ≥ 3`**
    (Coxeter 1934, Ann. of Math. 35, 588–621; Coxeter 1935, J. London Math. Soc. s1-10, 21–25;
    Bourbaki 2002, Ch. VI §1.3 & §4.2; Humphreys 1990, §2.7–2.10):
    For every finite irreducible reflection subgroup `W ≤ O(ℝ^d)` (`d ≥ 3`), either:
    (i) there exists a finite set `Φ ⊂ ℝ^d \ {0}` with integer Cartan pairings
        `2⟨α, β⟩ / ⟨α, α⟩ ∈ ℤ` and squared-length ratios in `{1, 2, 1/2}` whose lines cover every
        unit reflection normal of `W`; or
    (ii) `d = 3` (resp. `d = 4`) and an orthogonal map sends every unit reflection normal of `W`
         into the 30-element `H3UnitRoots` (resp. 120-element `H4UnitRoots`) set. -/
def CoxeterClassificationHypothesis : Prop :=
  ∀ (d : ℕ) (_hd : 3 ≤ d) (S : Set (EuclideanVec d)) (hS : ∀ u ∈ S, ‖u‖ = 1),
    let W := reflectionSubgroup S hS
    Set.Finite (W : Set (OrthGroup (EuclideanVec d))) →
    ActsIrreducibly W →
    PreservesRankGe3CrystallographicRoots W ∨
    (∃ h3 : d = 3, ConjugateIntoH3 (h3 ▸ W)) ∨
    (∃ h4 : d = 4, ConjugateIntoH4 (h4 ▸ W))


/-- Collision hyperplane normals of the `N`-particle ring hard-point gas inside the
    center-of-mass relative hyperplane `H_0 = { y ∈ ℝ^N : ∑ √(m_k) y_k = 0 }`
    (unit vectors for `N ≥ 2`). -/
def ringNormalSet {N : ℕ} (hN : 1 ≤ N) (M : MassTuple N) : Set (RelativeHyperplane M) :=
  { v | ∃ k : Fin N, v.1 = ringNormalAmbient hN M k }


/-! ## Compared Headline Statements -/

/-- **Theorem 5.3 (`thm:reflection-density`, Section 5.2):**
    Unconditional (no external hypotheses): for every finite-dimensional real inner product space
    `E` with `dim E ≥ 2` and every subset `S ⊆ S(E)` of unit vectors, the hyperplane reflection
    subgroup `Γ = ⟨r_u : u ∈ S⟩ ≤ O(E)` is dense in `O(E)` if and only if `Γ` is infinite and
    acts irreducibly on `E`. -/
theorem theorem_5_3_reflection_density
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (S : Set E) (hS : ∀ u ∈ S, ‖u‖ = 1) :
    Dense (reflectionSubgroup S hS : Set (OrthGroup E)) ↔
      Set.Infinite (reflectionSubgroup S hS : Set (OrthGroup E)) ∧
      ActsIrreducibly (reflectionSubgroup S hS) := by
  sorry

/-- **Theorem 1.4 (Reflection-group density and exact classification on `[0, 1]`, `N ≥ 3`):**
    Assuming `CoxeterClassificationHypothesis` (Coxeter 1934/1935; Bourbaki Ch. 4–6; Humphreys
    1990), for every `N ≥ 3` and every positive mass tuple `M : MassTuple N`:
    (1) `intervalSimplex M ⊂ ℝ^N` is realized by a `BoundedPolytope N`;
    (2) for every `BoundedPolytope N` with carrier `intervalSimplex M`, its ambient
        facet-reflection group `facetReflectionGroup Q ≤ O(ℝ^N)` acts irreducibly on `ℝ^N`,
        is dense in `O(ℝ^N)` if and only if `M.m` is not an exceptional interval mass tuple
        (`IsExceptionalIntervalMass N M.m`), and is infinite if and only if `M.m` is not
        exceptional. -/
theorem theorem_1_4_interval_reflection_group_classification
    (hCox : CoxeterClassificationHypothesis)
    {N : ℕ} (hN : 3 ≤ N) (M : MassTuple N) :
    (∃ Q : BoundedPolytope N (Nat.le_of_succ_le hN), Q.carrier = intervalSimplex M) ∧
    ∀ (Q : BoundedPolytope N (Nat.le_of_succ_le hN)),
      Q.carrier = intervalSimplex M →
      ActsIrreducibly (facetReflectionGroup Q) ∧
      (Dense (facetReflectionGroup Q : Set (OrthGroup (EuclideanVec N))) ↔
        ¬ IsExceptionalIntervalMass N M.m) ∧
      (Set.Infinite (facetReflectionGroup Q : Set (OrthGroup (EuclideanVec N))) ↔
        ¬ IsExceptionalIntervalMass N M.m) := by
  sorry

/-- **Corollary 1.5 (Alternating diatomic hard-point gas reflection-group density, `N ≥ 3`):**
    Assuming `CoxeterClassificationHypothesis`, for every `N ≥ 3` and every alternating diatomic
    positive mass tuple `M : MassTuple N` (`IsAlternatingDiatomic M.m`):
    (1) `intervalSimplex M` is realized by a `BoundedPolytope N`;
    (2) for every `BoundedPolytope N` with carrier `intervalSimplex M`, its ambient
        facet-reflection group `facetReflectionGroup Q` is dense in `O(ℝ^N)`, infinite, and
        irreducible on `ℝ^N`. -/
theorem corollary_1_5_diatomic_reflection_group_dense
    (hCox : CoxeterClassificationHypothesis)
    {N : ℕ} (hN : 3 ≤ N) (M : MassTuple N) (hdiat : IsAlternatingDiatomic M.m) :
    (∃ Q : BoundedPolytope N (Nat.le_of_succ_le hN), Q.carrier = intervalSimplex M) ∧
    ∀ (Q : BoundedPolytope N (Nat.le_of_succ_le hN)),
      Q.carrier = intervalSimplex M →
      Dense (facetReflectionGroup Q : Set (OrthGroup (EuclideanVec N))) ∧
      Set.Infinite (facetReflectionGroup Q : Set (OrthGroup (EuclideanVec N))) ∧
      ActsIrreducibly (facetReflectionGroup Q) := by
  sorry

/-- **Theorem 1.6 (Reflection-group density and exact classification on the ring `S^1`, `N ≥ 4`):**
    Assuming `CoxeterClassificationHypothesis`, for every `N ≥ 4` and every positive mass tuple
    `M : MassTuple N`:
    (1) every ring collision normal `ringNormalAmbient` lies in `RelativeHyperplane M` and has
        unit Euclidean norm;
    (2) the ring reflection group `W = reflectionSubgroup (ringNormalSet _ M) hS ≤ O(RelativeHyperplane M)`
        acts irreducibly on `RelativeHyperplane M`, is dense in `O(RelativeHyperplane M)` if and
        only if `M.m` is not an exceptional ring mass tuple (`IsExceptionalRingMass N M.m`),
        and is infinite if and only if `M.m` is not exceptional. -/
theorem theorem_1_6_ring_reflection_group_classification
    (hCox : CoxeterClassificationHypothesis)
    {N : ℕ} (hN : 4 ≤ N) (M : MassTuple N) :
    let hN1 : 1 ≤ N :=
      Nat.le_trans (Nat.le_succ 1) (Nat.le_trans (Nat.le_succ 2) (Nat.le_trans (Nat.le_succ 3) hN))
    (∀ k : Fin N, ringNormalAmbient hN1 M k ∈ RelativeHyperplane M ∧
      ‖ringNormalAmbient hN1 M k‖ = 1) ∧
    ∀ (hS : ∀ u ∈ ringNormalSet hN1 M, ‖u‖ = 1),
      let W := reflectionSubgroup (ringNormalSet hN1 M) hS
      ActsIrreducibly W ∧
      (Dense (W : Set (OrthGroup (RelativeHyperplane M))) ↔ ¬ IsExceptionalRingMass N M.m) ∧
      (Set.Infinite (W : Set (OrthGroup (RelativeHyperplane M))) ↔ ¬ IsExceptionalRingMass N M.m) := by
  sorry

end PolyhedralBilliards

end
