-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.ChallengeDefs

/-!
# Mass tuples, root systems and the alternatives for reflection normals
-/

@[expose] public section

namespace HardPointClassification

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

end HardPointClassification

namespace PolyhedralBilliards

open scoped BigOperators InnerProductSpace
open Set Metric

/-- Positive mass tuple `(m_1, ..., m_N) ∈ ℝ_{>0}^N`. -/
structure MassTuple (N : ℕ) where
  m : Fin N → ℝ
  pos : ∀ k : Fin N, 0 < m k

/-- Two positive mass tuples are proportional up to a positive scalar `c > 0`. -/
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

/-- Real embedding of `Z5 = ℤ[√5]` into `ℝ`: `⟨a, b⟩ ↦ a + b * √5`. -/
noncomputable def z5ToReal (z : HardPointClassification.Z5) : ℝ :=
  (z.a : ℝ) + (z.b : ℝ) * Real.sqrt 5

/-- Real unit vector in `ℝ^3` from a scaled root in `4 Φ(H_3) ⊂ ℤ[√5]^3`. -/
noncomputable def h3VecToReal (v : HardPointClassification.Vec3) : EuclideanVec 3 :=
  WithLp.toLp 2 ![z5ToReal v.1 / 4, z5ToReal v.2.1 / 4, z5ToReal v.2.2 / 4]

/-- Real unit vector in `ℝ^4` from a scaled root in `4 Φ(H_4) ⊂ ℤ[√5]^4`. -/
noncomputable def h4VecToReal (v : HardPointClassification.Vec4) : EuclideanVec 4 :=
  WithLp.toLp 2
    ![z5ToReal v.1 / 4, z5ToReal v.2.1 / 4, z5ToReal v.2.2.1 / 4, z5ToReal v.2.2.2 / 4]

/-- Standard unit root system `Φ(H_3) ⊂ S^2` (30 vertices of the icosidodecahedron). -/
def H3UnitRoots : Set (EuclideanVec 3) :=
  { w | ∃ v ∈ HardPointClassification.h3RootsList, w = h3VecToReal v }

/-- Standard unit root system `Φ(H_4) ⊂ S^3` (120 vertices of the 600-cell). -/
def H4UnitRoots : Set (EuclideanVec 4) :=
  { w | ∃ v ∈ HardPointClassification.h4RootsList, w = h4VecToReal v }

/-- A finite reduced irreducible crystallographic root system in `ℝ^d` (`d ≥ 3`) has integer
    Cartan pairings `2 ⟨α, β⟩ / ⟨α, α⟩ ∈ ℤ` and squared root-length ratio in `{1, 2}`
    (since `G_2` occurs only in rank `d = 2`). -/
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
    Bourbaki 2002, Ch. VI §1 no. 3 and §4 nos. 1–2, Humphreys 1990, §§2.7, 2.9–2.10 and 2.13):
    For every finite irreducible reflection subgroup `W ≤ O(ℝ^d)` (`d ≥ 3`), either:
    (i) there exists a finite set `Φ ⊂ ℝ^d \ {0}` with integer Cartan pairings
        `2⟨α, β⟩ / ⟨α, α⟩ ∈ ℤ` and squared-length ratios in `{1, 2, 1/2}` whose lines cover every
        unit reflection normal of `W`; or
    (ii) `d = 3` (resp. `d = 4`) and an orthogonal map sends every unit reflection normal of `W`
         into the 30-element `H3UnitRoots` (resp. 120-element `H4UnitRoots`) set. -/
def ReflectionNormalAlternatives : Prop :=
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

end PolyhedralBilliards

end
