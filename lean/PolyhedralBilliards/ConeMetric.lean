-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.Defs
public import PolyhedralBilliards.ConeGeometry
public import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# Definition 1.1 (Full Metric Cone Manifolds) and Section 2.1 (Lemmas 2.1 & 2.2)

Defines compact spherical cone `k`-manifolds (`SphericalConeMfd k`) and compact, connected,
oriented flat polyhedral cone `d`-manifolds (`FlatConeMfd d hd`) faithfully following
Definition 1.1 of the paper — including exact cone metric isometries `U_p ≅ C_{ρ_p}(L_p)` and
`U_q ≅ S_{ρ_q}(L_q)`, cone product volume measures, and regular length-space structure — and proves:
1. **Lemma 2.1(a)–(b)** (`lemma_2_1_euclidean`, `lemma_2_1_spherical`): exact distance to the
   singular locus inside a half-cone chart (`r(ρ, ω) = ρ sin θ(ω)` and spherical analogue).
2. **Lemma 2.2(a)–(b)** (`lemma_2_2_flat` and `flatBounds`):
   - `volM M° < ∞` and `volM {x ∈ M° | r(x) ≤ t} ≤ C₁ t²` for all `t > 0`;
   - `∃ c₀ ∈ (0, 1/2]` such that `B_M(x, c₀ r(x)) ⊆ M°` is globally isometric to `B_{ℝ^d}(0, c₀ r(x))`
     for every `x ∈ M°`.
-/

@[expose] public section

namespace PolyhedralBilliards

open scoped BigOperators InnerProductSpace ENNReal
open MeasureTheory Set Metric

section ConeMetricDefs

/-- Round spherical arc-length distance `arccos ⟪u, v⟫` on `S^k ⊂ ℝ^{k+1}`. -/
noncomputable def sphericalArcDist {k : ℕ}
    (u v : Metric.sphere (0 : EuclideanVec (k + 1)) 1) : ℝ :=
  Real.arccos ⟪u.1, v.1⟫_ℝ

lemma sphericalArcDist_self {k : ℕ} (u : Metric.sphere (0 : EuclideanVec (k + 1)) 1) :
    sphericalArcDist u u = 0 := by
  unfold sphericalArcDist
  have h1 : ⟪u.1, u.1⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp u.2]; norm_num
  rw [h1, Real.arccos_one]

/-- Points of an open metric cone of radius `ρ₀ > 0` over `L`:
    `none` is the apex `0`, and `some (⟨ρ, hρ⟩, ω)` is `(ρ, ω)` with `0 < ρ < ρ₀`. -/
abbrev ConePt (L : Type*) (ρ₀ : ℝ) := Option (Set.Ioo (0 : ℝ) ρ₀ × L)

/-- Exact Euclidean cone distance on `ConePt L ρ₀` (Definition 1.1(2)). -/
noncomputable def euclideanConeDist {L : Type*} [MetricSpace L] {ρ₀ : ℝ} :
    ConePt L ρ₀ → ConePt L ρ₀ → ℝ
  | none, none => 0
  | none, some (ρ, _) => ρ.1
  | some (ρ, _), none => ρ.1
  | some (ρ₁, ω₁), some (ρ₂, ω₂) => euclideanConeDistFormula ρ₁.1 ρ₂.1 (dist ω₁ ω₂)

/-- Exact spherical cone distance on `ConePt L ρ₀` (Definition 1.1(1)). -/
noncomputable def sphericalConeDist {L : Type*} [MetricSpace L] {ρ₀ : ℝ} :
    ConePt L ρ₀ → ConePt L ρ₀ → ℝ
  | none, none => 0
  | none, some (ρ, _) => ρ.1
  | some (ρ, _), none => ρ.1
  | some (ρ₁, ω₁), some (ρ₂, ω₂) => sphericalConeDistFormula ρ₁.1 ρ₂.1 (dist ω₁ ω₂)

/-- Regular length-space property: `M` is the metric completion of `(M \ Σ, d_{M \ Σ})`,
    so any two regular points `x, y ∈ M \ Σ` can be joined by a continuous curve inside `M \ Σ`
    whose total variation (`eVariationOn`) is arbitrarily close to `dist x y`. -/
def IsRegularLengthSpace (M : Type*) [MetricSpace M] (Sigma : Set M) : Prop :=
  ∀ (x y : {p : M // p ∉ Sigma}) (ε : ℝ), 0 < ε →
    ∃ γ : Path x y,
      eVariationOn (fun t : ℝ => (γ.extend t).1) (Icc 0 1) < ENNReal.ofReal (dist x.1 y.1 + ε)

/-- Measure on `Ioo 0 ρ₀` with density `r^(d - 1) dr` (Euclidean cone radial weight). -/
noncomputable def euclideanConeRadialMeasure (d : ℕ) (ρ₀ : ℝ) : Measure (Set.Ioo (0 : ℝ) ρ₀) :=
  Measure.comap Subtype.val
    ((volume.restrict (Ioo 0 ρ₀)).withDensity (fun r => ENNReal.ofReal (r ^ (d - 1))))

/-- Measure on `Ioo 0 ρ₀` with density `(sin r)^(k - 1) dr` (spherical cone radial weight). -/
noncomputable def sphericalConeRadialMeasure (k : ℕ) (ρ₀ : ℝ) : Measure (Set.Ioo (0 : ℝ) ρ₀) :=
  Measure.comap Subtype.val
    ((volume.restrict (Ioo 0 ρ₀)).withDensity (fun r => ENNReal.ofReal ((Real.sin r) ^ (k - 1))))

/-- A global spherical ball `B_L(y, R)` (`R > 0`) isometric in the ambient metric `dist` to the
    standard spherical ball `B_{S^k}(u₀, R)` in `S^k ⊂ ℝ^{k+1}`. -/
def HasGlobalSphericalBall {L : Type*} [MetricSpace L] (k : ℕ) (SigmaL : Set L)
    (y : L) (R : ℝ) (hR : 0 < R) : Prop :=
  Metric.ball y R ⊆ SigmaLᶜ ∧
  ∃ (u₀ : Metric.sphere (0 : EuclideanVec (k + 1)) 1)
    (φ : Metric.ball y R ≃ { u : Metric.sphere (0 : EuclideanVec (k + 1)) 1 // sphericalArcDist u u₀ < R }),
    φ ⟨y, Metric.mem_ball_self hR⟩ = ⟨u₀, by rw [sphericalArcDist_self]; exact hR⟩ ∧
    ∀ a b : Metric.ball y R, dist a.1 b.1 = sphericalArcDist (φ a).1 (φ b).1

/-- A global Euclidean ball `B_M(x, R)` (`R > 0`) isometric in the ambient metric `dist` to
    `B_{ℝ^d}(0, R)`. -/
def HasGlobalEuclideanBall {M : Type*} [MetricSpace M] (d : ℕ) (Sigma : Set M)
    (x : M) (R : ℝ) (hR : 0 < R) : Prop :=
  Metric.ball x R ⊆ Sigmaᶜ ∧
  ∃ (φ : Metric.ball x R ≃ Metric.ball (0 : EuclideanVec d) R),
    φ ⟨x, Metric.mem_ball_self hR⟩ = ⟨0, Metric.mem_ball_self hR⟩ ∧
    ∀ a b : Metric.ball x R, dist a.1 b.1 = dist (φ a).1 (φ b).1

/-- Underlying metric + singular-locus + measure package of a cone space. -/
structure ConeSpaceCore : Type 1 where
  Carrier : Type
  instMetric : MetricSpace Carrier
  instCompact : CompactSpace Carrier
  instConnected : ConnectedSpace Carrier
  instMeas : MeasurableSpace Carrier
  instBorel : BorelSpace Carrier
  Sigma : Set Carrier
  isClosed_Sigma : IsClosed Sigma
  isConnected_reg : IsConnected (Sigmaᶜ : Set Carrier)
  dense_reg : Dense (Sigmaᶜ : Set Carrier)
  isLengthSpace : IsRegularLengthSpace Carrier Sigma
  vol : Measure Carrier
  vol_sigma_zero : vol Sigma = 0

attribute [instance] ConeSpaceCore.instMetric ConeSpaceCore.instCompact
  ConeSpaceCore.instConnected ConeSpaceCore.instMeas ConeSpaceCore.instBorel

/-- A spherical cone chart of radius `ρ ∈ (0, π/2)` around `q ∈ Σ_L` over a link `link : ConeSpaceCore`
    in a `k`-dimensional spherical cone manifold (Definition 1.1(1)). -/
structure SphericalConeChart (core : ConeSpaceCore) (k : ℕ) (q : core.Carrier)
    (link : ConeSpaceCore) where
  ρ : ℝ
  hρ_pos : 0 < ρ
  hρ_lt : ρ < Real.pi / 2
  toCone : Metric.ball q ρ ≃ ConePt link.Carrier ρ
  map_apex : toCone ⟨q, Metric.mem_ball_self hρ_pos⟩ = none
  isom : ∀ a b : Metric.ball q ρ, dist a.1 b.1 = sphericalConeDist (toCone a) (toCone b)
  sigma_iff : ∀ a : Metric.ball q ρ,
    a.1 ∈ core.Sigma ↔
      (toCone a = none ∨ ∃ p : Set.Ioo (0 : ℝ) ρ × link.Carrier, toCone a = some p ∧ p.2 ∈ link.Sigma)
  vol_cone : ∀ A : Set (Set.Ioo (0 : ℝ) ρ × link.Carrier), MeasurableSet A →
    core.vol (Subtype.val '' (toCone.symm '' (Option.some '' A))) =
      ((sphericalConeRadialMeasure k ρ).prod link.vol) A

/-- A Euclidean cone chart of radius `ρ > 0` around `p ∈ Σ` over a link `link : ConeSpaceCore`
    in a `d`-dimensional flat cone manifold (Definition 1.1(2)). -/
structure EuclideanConeChart (core : ConeSpaceCore) (d : ℕ) (p : core.Carrier)
    (link : ConeSpaceCore) where
  ρ : ℝ
  hρ_pos : 0 < ρ
  toCone : Metric.ball p ρ ≃ ConePt link.Carrier ρ
  map_apex : toCone ⟨p, Metric.mem_ball_self hρ_pos⟩ = none
  isom : ∀ a b : Metric.ball p ρ, dist a.1 b.1 = euclideanConeDist (toCone a) (toCone b)
  sigma_iff : ∀ a : Metric.ball p ρ,
    a.1 ∈ core.Sigma ↔
      (toCone a = none ∨ ∃ q : Set.Ioo (0 : ℝ) ρ × link.Carrier, toCone a = some q ∧ q.2 ∈ link.Sigma)
  vol_cone : ∀ A : Set (Set.Ioo (0 : ℝ) ρ × link.Carrier), MeasurableSet A →
    core.vol (Subtype.val '' (toCone.symm '' (Option.some '' A))) =
      ((euclideanConeRadialMeasure d ρ).prod link.vol) A

/-- Predicate asserting that `core : ConeSpaceCore` is a compact spherical cone `k`-manifold
    (Definition 1.1(1)), defined recursively on `k ≥ 1`. -/
def IsSphericalConeMfd : (k : ℕ) → ConeSpaceCore → Prop
  | 0, _ => False
  | 1, core =>
      core.Sigma = ∅ ∧
      core.vol Set.univ < ⊤ ∧
      ∃ (α : ℝ) (hα : 0 < α),
        ∀ y : core.Carrier,
          HasGlobalSphericalBall 1 core.Sigma y (min (Real.pi / 4) (α / 4))
            (lt_min (by positivity) (by positivity))
  | k + 2, core =>
      (∀ y : core.Carrier, y ∉ core.Sigma →
        ∃ (r : ℝ) (hr : 0 < r), r ≤ Real.pi / 4 ∧
          core.vol (Metric.ball y r) < ⊤ ∧
          HasGlobalSphericalBall (k + 2) core.Sigma y r hr) ∧
      (∀ q ∈ core.Sigma,
        ∃ (link : ConeSpaceCore), IsSphericalConeMfd (k + 1) link ∧
          Nonempty (SphericalConeChart core (k + 2) q link))

/-- Compact, connected, oriented flat polyhedral cone `d`-manifold `(M, Σ)` (`d ≥ 2`)
    (Definition 1.1(2)). -/
structure FlatConeMfd (d : ℕ) (hd : 2 ≤ d) : Type 1 where
  core : ConeSpaceCore
  charts : Set (FlatChart core.Carrier core.Sigma d)
  oriented_atlas : FlatAtlasOriented charts
  vol_chart : ∀ c ∈ charts, ∀ A : Set core.Carrier, MeasurableSet A → A ⊆ c.source →
    core.vol A = volume (c.toFun '' A)
  coneAt : ∀ p ∈ core.Sigma,
    ∃ (link : ConeSpaceCore), IsSphericalConeMfd (d - 1) link ∧
      Nonempty (EuclideanConeChart core d p link)

/-- Truncated singular angle `θ(ω) = min(infDist ω Σ_L, π/2)` (with `π/2` when `Σ_L = ∅`). -/
noncomputable def linkSingularAngle (link : ConeSpaceCore) (ω : link.Carrier) : ℝ :=
  by classical exact if link.Sigma.Nonempty then min (Metric.infDist ω link.Sigma) (Real.pi / 2) else Real.pi / 2

private lemma linkSingularAngle_nonneg (link : ConeSpaceCore) (ω : link.Carrier) :
    0 ≤ linkSingularAngle link ω := by
  unfold linkSingularAngle
  split_ifs
  · exact le_min Metric.infDist_nonneg (by positivity)
  · positivity

private lemma linkSingularAngle_le_pi_div_two (link : ConeSpaceCore) (ω : link.Carrier) :
    linkSingularAngle link ω ≤ Real.pi / 2 := by
  unfold linkSingularAngle
  split_ifs
  · exact min_le_right _ _
  · exact le_rfl

private lemma continuous_linkSingularAngle (link : ConeSpaceCore) :
    Continuous (linkSingularAngle link) := by
  unfold linkSingularAngle
  split_ifs
  · exact (Metric.continuous_infDist_pt link.Sigma).min continuous_const
  · exact continuous_const

/-- **Lemma 2.1(a):** Exact distance to `Σ` inside the half-cone `C_{ρ/2}(L_p)` of a Euclidean
    cone chart: `infDist x Σ = r₀ * sin(θ(ω))`. -/
theorem lemma_2_1_euclidean {core link : ConeSpaceCore} {d : ℕ} {p : core.Carrier}
    (hp : p ∈ core.Sigma)
    (ch : EuclideanConeChart core d p link)
    (r₀ : Set.Ioo (0 : ℝ) ch.ρ) (hr₀ : r₀.1 < ch.ρ / 2) (ω : link.Carrier) :
    let x : core.Carrier := (ch.toCone.symm (some (r₀, ω))).1
    Metric.infDist x core.Sigma = r₀.1 * Real.sin (linkSingularAngle link ω) := by
  intro x
  set x_sub : Metric.ball p ch.ρ := ch.toCone.symm (some (r₀, ω))
  set θ : ℝ := linkSingularAngle link ω
  have hθ0 : 0 ≤ θ := linkSingularAngle_nonneg link ω
  have hθ_le : θ ≤ Real.pi / 2 := linkSingularAngle_le_pi_div_two link ω
  have hdist_xp : dist x p = r₀.1 := by
    have h := ch.isom x_sub ⟨p, Metric.mem_ball_self ch.hρ_pos⟩
    simpa [x, x_sub, ch.map_apex, euclideanConeDist] using h
  have hsin_le : Real.sin θ ≤ 1 := Real.sin_le_one θ
  have htarget_le_r0 : r₀.1 * Real.sin θ ≤ r₀.1 :=
    mul_le_of_le_one_right r₀.2.1.le hsin_le
  apply le_antisymm
  · -- Upper bound: `infDist x Σ ≤ r₀ * sin θ`
    by_cases hne : link.Sigma.Nonempty
    · have hθ_eq : θ = min (Metric.infDist ω link.Sigma) (Real.pi / 2) := by
        simp [θ, linkSingularAngle, hne]
      obtain ⟨ω', hω'_mem, hω'_eq⟩ :=
        link.isClosed_Sigma.isCompact.exists_infDist_eq_dist hne ω
      have hmin := (euclidean_cone_dist_min r₀.1 (dist ω ω') r₀.2.1.le dist_nonneg).2
      obtain ⟨r', hr'_mem, hr'_eq⟩ := hmin
      have hr'_eq' : euclideanConeDistFormula r₀.1 r' (dist ω ω') = r₀.1 * Real.sin θ := by
        simpa [hθ_eq, hω'_eq] using hr'_eq
      rcases eq_or_lt_of_le hr'_mem.1 with hr'0 | hr'_pos
      · subst hr'0
        have hval : euclideanConeDistFormula r₀.1 0 (dist ω ω') = r₀.1 := by
          simp [euclideanConeDistFormula, Real.sqrt_sq r₀.2.1.le]
        rw [← hr'_eq', hval, ← hdist_xp]
        exact Metric.infDist_le_dist_of_mem hp
      · have hr'_lt : r' < ch.ρ := lt_of_le_of_lt hr'_mem.2 r₀.2.2
        let r'_sub : Set.Ioo (0 : ℝ) ch.ρ := ⟨r', hr'_pos, hr'_lt⟩
        let z_sub : Metric.ball p ch.ρ := ch.toCone.symm (some (r'_sub, ω'))
        have hz_mem : z_sub.1 ∈ core.Sigma := by
          rw [ch.sigma_iff z_sub]
          right
          exact ⟨(r'_sub, ω'), ch.toCone.apply_symm_apply _, hω'_mem⟩
        have hdist_xz : dist x z_sub.1 = r₀.1 * Real.sin θ := by
          have h := ch.isom x_sub z_sub
          simp only [x_sub, z_sub, r'_sub, ch.toCone.apply_symm_apply, euclideanConeDist] at h
          exact h.trans hr'_eq'
        rw [← hdist_xz]
        exact Metric.infDist_le_dist_of_mem hz_mem
    · have hθ_eq : θ = Real.pi / 2 := by simp [θ, linkSingularAngle, hne]
      rw [hθ_eq, Real.sin_pi_div_two, mul_one, ← hdist_xp]
      exact Metric.infDist_le_dist_of_mem hp
  · -- Lower bound: `r₀ * sin θ ≤ infDist x Σ`
    rw [Metric.le_infDist ⟨p, hp⟩]
    intro z hz
    by_cases hball : z ∈ Metric.ball p ch.ρ
    · let z_sub : Metric.ball p ch.ρ := ⟨z, hball⟩
      have hsig := (ch.sigma_iff z_sub).mp hz
      rcases hsig with hnone | ⟨⟨r', ω'⟩, hsome, hω'_mem⟩
      · have hdist_xz : dist x z = r₀.1 := by
          have h := ch.isom x_sub z_sub
          simpa [x, x_sub, z_sub, hnone, euclideanConeDist] using h
        rw [hdist_xz]
        exact htarget_le_r0
      · have hdist_xz : dist x z = euclideanConeDistFormula r₀.1 r'.1 (dist ω ω') := by
          have h := ch.isom x_sub z_sub
          simpa [x, x_sub, z_sub, hsome, euclideanConeDist] using h
        rw [hdist_xz]
        have hmin := (euclidean_cone_dist_min r₀.1 (dist ω ω') r₀.2.1.le dist_nonneg).1
          r'.1 r'.2.1.le
        have hne : link.Sigma.Nonempty := ⟨ω', hω'_mem⟩
        have hθ_le_d : θ ≤ min (dist ω ω') (Real.pi / 2) := by
          simp only [θ, linkSingularAngle, hne, ↓reduceIte]
          exact min_le_min_right _ (Metric.infDist_le_dist_of_mem hω'_mem)
        have hsin_mono : Real.sin θ ≤ Real.sin (min (dist ω ω') (Real.pi / 2)) :=
          Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (min_le_right _ _) hθ_le_d
        exact (mul_le_mul_of_nonneg_left hsin_mono r₀.2.1.le).trans hmin
    · have hge : ch.ρ ≤ dist z p := by
        simpa [Metric.mem_ball, not_lt] using hball
      have htri : dist z p ≤ dist z x + dist x p := dist_triangle z x p
      rw [dist_comm z x] at htri
      linarith

/-- **Lemma 2.1(b):** Exact distance to `Σ_L` inside the half-cone `S_{ρ/2}(L_q)` of a spherical
    cone chart: `infDist y Σ_L = arcsin(sin r₀ * sin(θ_q(ω)))`. -/
theorem lemma_2_1_spherical {core link : ConeSpaceCore} {k : ℕ} {q : core.Carrier}
    (hq : q ∈ core.Sigma)
    (ch : SphericalConeChart core k q link)
    (r₀ : Set.Ioo (0 : ℝ) ch.ρ) (hr₀ : r₀.1 < ch.ρ / 2) (ω : link.Carrier) :
    let y : core.Carrier := (ch.toCone.symm (some (r₀, ω))).1
    Metric.infDist y core.Sigma =
      Real.arcsin (Real.sin r₀.1 * Real.sin (linkSingularAngle link ω)) := by
  intro y
  set y_sub : Metric.ball q ch.ρ := ch.toCone.symm (some (r₀, ω))
  set θ : ℝ := linkSingularAngle link ω
  have hθ0 : 0 ≤ θ := linkSingularAngle_nonneg link ω
  have hθ_le : θ ≤ Real.pi / 2 := linkSingularAngle_le_pi_div_two link ω
  have hr₀_lt_pi2 : r₀.1 < Real.pi / 2 := r₀.2.2.trans ch.hρ_lt
  have hsin_r0_nn : 0 ≤ Real.sin r₀.1 :=
    Real.sin_nonneg_of_nonneg_of_le_pi r₀.2.1.le (hr₀_lt_pi2.le.trans (half_le_self Real.pi_pos.le))
  have hdist_yq : dist y q = r₀.1 := by
    have h := ch.isom y_sub ⟨q, Metric.mem_ball_self ch.hρ_pos⟩
    simpa [y, y_sub, ch.map_apex, sphericalConeDist] using h
  have htarget_le_r0 : Real.arcsin (Real.sin r₀.1 * Real.sin θ) ≤ r₀.1 := by
    calc Real.arcsin (Real.sin r₀.1 * Real.sin θ)
        ≤ Real.arcsin (Real.sin r₀.1) :=
          Real.arcsin_le_arcsin (mul_le_of_le_one_right hsin_r0_nn (Real.sin_le_one θ))
      _ = r₀.1 := Real.arcsin_sin (by linarith [Real.pi_pos, r₀.2.1]) hr₀_lt_pi2.le
  apply le_antisymm
  · -- Upper bound
    by_cases hne : link.Sigma.Nonempty
    · have hθ_eq : θ = min (Metric.infDist ω link.Sigma) (Real.pi / 2) := by
        simp [θ, linkSingularAngle, hne]
      obtain ⟨ω', hω'_mem, hω'_eq⟩ :=
        link.isClosed_Sigma.isCompact.exists_infDist_eq_dist hne ω
      have hmin := (spherical_cone_dist_min r₀.1 (dist ω ω') r₀.2.1.le hr₀_lt_pi2 dist_nonneg).2
      obtain ⟨r', hr'_mem, hr'_eq⟩ := hmin
      have hr'_eq' : sphericalConeDistFormula r₀.1 r' (dist ω ω') =
          Real.arcsin (Real.sin r₀.1 * Real.sin θ) := by
        simpa [hθ_eq, hω'_eq] using hr'_eq
      rcases eq_or_lt_of_le hr'_mem.1 with hr'0 | hr'_pos
      · subst hr'0
        have hval : sphericalConeDistFormula r₀.1 0 (dist ω ω') = r₀.1 := by
          simp [sphericalConeDistFormula,
            Real.arccos_cos r₀.2.1.le (hr₀_lt_pi2.le.trans (half_le_self Real.pi_pos.le))]
        rw [← hr'_eq', hval, ← hdist_yq]
        exact Metric.infDist_le_dist_of_mem hq
      · have hr'_lt : r' < ch.ρ := lt_of_le_of_lt hr'_mem.2 r₀.2.2
        let r'_sub : Set.Ioo (0 : ℝ) ch.ρ := ⟨r', hr'_pos, hr'_lt⟩
        let z_sub : Metric.ball q ch.ρ := ch.toCone.symm (some (r'_sub, ω'))
        have hz_mem : z_sub.1 ∈ core.Sigma := by
          rw [ch.sigma_iff z_sub]
          right
          exact ⟨(r'_sub, ω'), ch.toCone.apply_symm_apply _, hω'_mem⟩
        have hdist_yz : dist y z_sub.1 = Real.arcsin (Real.sin r₀.1 * Real.sin θ) := by
          have h := ch.isom y_sub z_sub
          simp only [y_sub, z_sub, r'_sub, ch.toCone.apply_symm_apply, sphericalConeDist] at h
          exact h.trans hr'_eq'
        rw [← hdist_yz]
        exact Metric.infDist_le_dist_of_mem hz_mem
    · have hθ_eq : θ = Real.pi / 2 := by simp [θ, linkSingularAngle, hne]
      rw [hθ_eq, Real.sin_pi_div_two, mul_one,
        Real.arcsin_sin (by linarith [Real.pi_pos, r₀.2.1]) hr₀_lt_pi2.le, ← hdist_yq]
      exact Metric.infDist_le_dist_of_mem hq
  · -- Lower bound
    rw [Metric.le_infDist ⟨q, hq⟩]
    intro z hz
    by_cases hball : z ∈ Metric.ball q ch.ρ
    · let z_sub : Metric.ball q ch.ρ := ⟨z, hball⟩
      have hsig := (ch.sigma_iff z_sub).mp hz
      rcases hsig with hnone | ⟨⟨r', ω'⟩, hsome, hω'_mem⟩
      · have hdist_yz : dist y z = r₀.1 := by
          have h := ch.isom y_sub z_sub
          simpa [y, y_sub, z_sub, hnone, sphericalConeDist] using h
        rw [hdist_yz]
        exact htarget_le_r0
      · have hdist_yz : dist y z = sphericalConeDistFormula r₀.1 r'.1 (dist ω ω') := by
          have h := ch.isom y_sub z_sub
          simpa [y, y_sub, z_sub, hsome, sphericalConeDist] using h
        rw [hdist_yz]
        have hmin := (spherical_cone_dist_min r₀.1 (dist ω ω') r₀.2.1.le hr₀_lt_pi2 dist_nonneg).1
          r'.1 r'.2.1.le (r'.2.2.trans ch.hρ_lt)
        have hne : link.Sigma.Nonempty := ⟨ω', hω'_mem⟩
        have hθ_le_d : θ ≤ min (dist ω ω') (Real.pi / 2) := by
          simp only [θ, linkSingularAngle, hne, ↓reduceIte]
          exact min_le_min_right _ (Metric.infDist_le_dist_of_mem hω'_mem)
        have hsin_mono : Real.sin θ ≤ Real.sin (min (dist ω ω') (Real.pi / 2)) :=
          Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (min_le_right _ _) hθ_le_d
        exact (Real.arcsin_le_arcsin (mul_le_mul_of_nonneg_left hsin_mono hsin_r0_nn)).trans hmin
    · have hge : ch.ρ ≤ dist z q := by
        simpa [Metric.mem_ball, not_lt] using hball
      have htri : dist z q ≤ dist z y + dist y q := dist_triangle z y q
      rw [dist_comm z y] at htri
      linarith

/-- `linkSingularAngle core y > 0` whenever `y ∉ core.Sigma` (since `core.Sigma` is closed). -/
lemma linkSingularAngle_pos (core : ConeSpaceCore) {y : core.Carrier} (hy : y ∉ core.Sigma) :
    0 < linkSingularAngle core y := by
  unfold linkSingularAngle
  split_ifs with hne
  · apply lt_min _ (by positivity)
    have hpos : 0 < Metric.infDist y core.Sigma := by
      rcases lt_or_eq_of_le (Metric.infDist_nonneg (x := y) (s := core.Sigma)) with h | h
      · exact h
      · exfalso
        have hmem : y ∈ closure core.Sigma :=
          (Metric.mem_closure_iff_infDist_zero hne).mpr h.symm
        rw [core.isClosed_Sigma.closure_eq] at hmem
        exact hy hmem
    exact hpos
  · positivity

/-! ### Private Geometry, Topology, and Measure Helpers for Lemma 2.2 -/

private lemma arccos_antitone_aux {a b : ℝ} (h : a ≤ b) : Real.arccos b ≤ Real.arccos a := by
  rw [Real.arccos_eq_pi_div_two_sub_arcsin, Real.arccos_eq_pi_div_two_sub_arcsin]
  linarith [Real.arcsin_le_arcsin h]

private lemma sphericalArcDist_comm {k : ℕ}
    (u v : Metric.sphere (0 : EuclideanVec (k + 1)) 1) :
    sphericalArcDist u v = sphericalArcDist v u := by
  simp only [sphericalArcDist, real_inner_comm]

private lemma sphericalArcDist_nonneg {k : ℕ}
    (u v : Metric.sphere (0 : EuclideanVec (k + 1)) 1) :
    0 ≤ sphericalArcDist u v :=
  Real.arccos_nonneg _

private lemma sphericalArcDist_le_pi {k : ℕ}
    (u v : Metric.sphere (0 : EuclideanVec (k + 1)) 1) :
    sphericalArcDist u v ≤ Real.pi :=
  Real.arccos_le_pi _

private lemma abs_inner_le_one_of_sphere {k : ℕ}
    (u v : Metric.sphere (0 : EuclideanVec (k + 1)) 1) :
    |⟪u.1, v.1⟫_ℝ| ≤ 1 := by
  have h := abs_real_inner_le_norm u.1 v.1
  rw [mem_sphere_zero_iff_norm.mp u.2, mem_sphere_zero_iff_norm.mp v.2, mul_one] at h
  exact h

private lemma cos_sphericalArcDist {k : ℕ}
    (u v : Metric.sphere (0 : EuclideanVec (k + 1)) 1) :
    Real.cos (sphericalArcDist u v) = ⟪u.1, v.1⟫_ℝ := by
  have h := abs_le.mp (abs_inner_le_one_of_sphere u v)
  exact Real.cos_arccos h.1 h.2

private lemma sphericalArcDist_triangle {k : ℕ}
    (u v w : Metric.sphere (0 : EuclideanVec (k + 1)) 1) :
    sphericalArcDist u w ≤ sphericalArcDist u v + sphericalArcDist v w := by
  set α := sphericalArcDist u v
  set β := sphericalArcDist v w
  have hα0 : 0 ≤ α := Real.arccos_nonneg _
  have hβ0 : 0 ≤ β := Real.arccos_nonneg _
  by_cases hsum : α + β ≤ Real.pi
  · have hu1 : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    have hv1 : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
    have hw1 : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
    set u' : EuclideanVec (k + 1) := u.1 - ⟪u.1, v.1⟫_ℝ • v.1
    set w' : EuclideanVec (k + 1) := w.1 - ⟪v.1, w.1⟫_ℝ • v.1
    have hu'_sq : ‖u'‖ ^ 2 = 1 - ⟪u.1, v.1⟫_ℝ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [u', inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, hu1, hv1, RCLike.conj_to_real, real_inner_comm v.1 u.1]
      ring
    have hw'_sq : ‖w'‖ ^ 2 = 1 - ⟪v.1, w.1⟫_ℝ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [w', inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, hw1, hv1, RCLike.conj_to_real, real_inner_comm w.1 v.1]
      ring
    have huw' : ⟪u', w'⟫_ℝ = ⟪u.1, w.1⟫_ℝ - ⟪u.1, v.1⟫_ℝ * ⟪v.1, w.1⟫_ℝ := by
      simp only [u', w', inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, hv1, RCLike.conj_to_real, real_inner_comm v.1 u.1,
        real_inner_comm w.1 v.1]
      ring
    have hsin_α : Real.sin α = ‖u'‖ := by
      rw [show α = Real.arccos ⟪u.1, v.1⟫_ℝ from rfl, Real.sin_arccos, ← hu'_sq,
        Real.sqrt_sq (norm_nonneg _)]
    have hsin_β : Real.sin β = ‖w'‖ := by
      rw [show β = Real.arccos ⟪v.1, w.1⟫_ℝ from rfl, Real.sin_arccos, ← hw'_sq,
        Real.sqrt_sq (norm_nonneg _)]
    have hcs : -(‖u'‖ * ‖w'‖) ≤ ⟪u', w'⟫_ℝ := (abs_le.mp (abs_real_inner_le_norm u' w')).1
    have hcos_le : Real.cos (α + β) ≤ ⟪u.1, w.1⟫_ℝ := by
      rw [Real.cos_add, cos_sphericalArcDist u v, cos_sphericalArcDist v w, hsin_α, hsin_β]
      linarith
    have h := arccos_antitone_aux hcos_le
    rw [Real.arccos_cos (add_nonneg hα0 hβ0) hsum] at h
    exact h
  · push Not at hsum
    exact (sphericalArcDist_le_pi u w).trans hsum.le

private lemma hasGlobalSphericalBall_of_ball_subset {L : Type*} [MetricSpace L]
    {k : ℕ} {SigmaL : Set L} {y z : L} {R R' : ℝ} (hR : 0 < R) (hR' : 0 < R')
    (hball : HasGlobalSphericalBall k SigmaL y R hR)
    (hdist : dist z y + R' ≤ R) :
    HasGlobalSphericalBall k SigmaL z R' hR' := by
  rcases hball with ⟨hsub, u₀, φ, hφy, hφisom⟩
  have hball_sub : Metric.ball z R' ⊆ Metric.ball y R := fun a ha => by
    have h := dist_triangle a z y
    rw [Metric.mem_ball] at ha ⊢
    linarith
  have hz_mem : z ∈ Metric.ball y R := hball_sub (Metric.mem_ball_self hR')
  refine ⟨hball_sub.trans hsub, (φ ⟨z, hz_mem⟩).1, ?_⟩
  set u₁ := (φ ⟨z, hz_mem⟩).1
  have hdist_u1_u0 : sphericalArcDist u₁ u₀ = dist z y := by
    have h := hφisom ⟨z, hz_mem⟩ ⟨y, Metric.mem_ball_self hR⟩
    rw [hφy] at h
    exact h.symm
  refine ⟨{
    toFun := fun a => ⟨(φ ⟨a.1, hball_sub a.2⟩).1, by
      have h := hφisom ⟨a.1, hball_sub a.2⟩ ⟨z, hz_mem⟩
      rw [← h]
      exact a.2⟩
    invFun := fun u =>
      have hu0 : sphericalArcDist u.1 u₀ < R := by
        calc sphericalArcDist u.1 u₀
            ≤ sphericalArcDist u.1 u₁ + sphericalArcDist u₁ u₀ := sphericalArcDist_triangle _ _ _
          _ < R' + dist z y := by rw [hdist_u1_u0]; linarith [u.2]
          _ ≤ R := by linarith
      ⟨(φ.symm ⟨u.1, hu0⟩).1, by
        have h := hφisom (φ.symm ⟨u.1, hu0⟩) ⟨z, hz_mem⟩
        rw [φ.apply_symm_apply] at h
        rw [Metric.mem_ball, h]
        exact u.2⟩
    left_inv := fun a => by
      apply Subtype.ext
      have h : (⟨(φ ⟨a.1, hball_sub a.2⟩).1, _⟩ :
          { u : Metric.sphere (0 : EuclideanVec (k + 1)) 1 // sphericalArcDist u u₀ < R }) =
          φ ⟨a.1, hball_sub a.2⟩ := rfl
      simp only [h, φ.symm_apply_apply]
    right_inv := fun u => by
      apply Subtype.ext
      simp only [Subtype.coe_eta, φ.apply_symm_apply]
  }, rfl, fun a b => hφisom ⟨a.1, hball_sub a.2⟩ ⟨b.1, hball_sub b.2⟩⟩

private lemma hasGlobalEuclideanBall_of_ball_subset {M : Type*} [MetricSpace M]
    {d : ℕ} {Sigma : Set M} {x z : M} {R R' : ℝ} (hR : 0 < R) (hR' : 0 < R')
    (hball : HasGlobalEuclideanBall d Sigma x R hR)
    (hdist : dist z x + R' ≤ R) :
    HasGlobalEuclideanBall d Sigma z R' hR' := by
  rcases hball with ⟨hsub, φ, hφx, hφisom⟩
  have hball_sub : Metric.ball z R' ⊆ Metric.ball x R := fun a ha => by
    have h := dist_triangle a z x
    rw [Metric.mem_ball] at ha ⊢
    linarith
  have hz_mem : z ∈ Metric.ball x R := hball_sub (Metric.mem_ball_self hR')
  set v₁ : EuclideanVec d := (φ ⟨z, hz_mem⟩).1
  have hv₁_norm : dist v₁ 0 = dist z x := by
    have h := hφisom ⟨z, hz_mem⟩ ⟨x, Metric.mem_ball_self hR⟩
    rw [hφx] at h
    exact h.symm
  refine ⟨hball_sub.trans hsub, {
    toFun := fun a => ⟨(φ ⟨a.1, hball_sub a.2⟩).1 - v₁, by
      rw [Metric.mem_ball, dist_zero_right, ← dist_eq_norm]
      have h := hφisom ⟨a.1, hball_sub a.2⟩ ⟨z, hz_mem⟩
      rw [← h]
      exact a.2⟩
    invFun := fun w =>
      have hw0 : w.1 + v₁ ∈ Metric.ball (0 : EuclideanVec d) R := by
        rw [Metric.mem_ball]
        have h1 : dist (w.1 + v₁) 0 ≤ dist (w.1 + v₁) v₁ + dist v₁ 0 := dist_triangle _ _ _
        have h2 : dist (w.1 + v₁) v₁ = dist w.1 0 := by simp [dist_eq_norm]
        have hw : dist w.1 0 < R' := Metric.mem_ball.mp w.2
        linarith
      ⟨(φ.symm ⟨w.1 + v₁, hw0⟩).1, by
        have h := hφisom (φ.symm ⟨w.1 + v₁, hw0⟩) ⟨z, hz_mem⟩
        rw [φ.apply_symm_apply] at h
        rw [Metric.mem_ball, h]
        have hw : dist w.1 0 < R' := Metric.mem_ball.mp w.2
        simpa [v₁, dist_eq_norm] using hw⟩
    left_inv := fun a => by
      apply Subtype.ext
      dsimp only
      have h : (⟨(φ ⟨a.1, hball_sub a.2⟩).1 - v₁ + v₁, by
          rw [sub_add_cancel]; exact (φ ⟨a.1, hball_sub a.2⟩).2⟩ :
          Metric.ball (0 : EuclideanVec d) R) = φ ⟨a.1, hball_sub a.2⟩ := by
        apply Subtype.ext; simp
      have hsub : ∀ hw0, (⟨(φ ⟨a.1, hball_sub a.2⟩).1 - v₁ + v₁, hw0⟩ :
          Metric.ball (0 : EuclideanVec d) R) = φ ⟨a.1, hball_sub a.2⟩ := fun _ => by
        apply Subtype.ext; simp
      rw [hsub, φ.symm_apply_apply]
    right_inv := fun w => by
      apply Subtype.ext
      simp only [Subtype.coe_eta, φ.apply_symm_apply, add_sub_cancel_right]
  }, by apply Subtype.ext; simp [v₁], fun a b => by
    have h := hφisom ⟨a.1, hball_sub a.2⟩ ⟨b.1, hball_sub b.2⟩
    simpa [dist_eq_norm, sub_sub_sub_cancel_right] using h⟩

private lemma hasGlobalEuclideanBall_of_flatChart {M : Type*} [MetricSpace M]
    {Sigma : Set M} {d : ℕ} (c : FlatChart M Sigma d) {x : M} (hx : x ∈ c.source) :
    ∃ (r : ℝ) (hr : 0 < r), Metric.ball x r ⊆ c.source ∧
      c.toFun '' Metric.ball x r ⊆ Metric.ball (c.toFun x) r ∧
      HasGlobalEuclideanBall d Sigma x r hr := by
  obtain ⟨r₁, hr₁, hsub₁, hisom₁⟩ := c.localIsom x hx
  have htx : c.toFun x ∈ c.target := c.mapsTo hx
  obtain ⟨r₂, hr₂, hsub₂⟩ := Metric.isOpen_iff.mp c.isOpen_target (c.toFun x) htx
  obtain ⟨r₃, hr₃, hcont₃⟩ :=
    Metric.continuousOn_iff.mp c.continuousOn_invFun (c.toFun x) htx r₁ hr₁
  set r : ℝ := min r₁ (min r₂ r₃)
  have hr : 0 < r := lt_min hr₁ (lt_min hr₂ hr₃)
  have hball_r_r1 : Metric.ball x r ⊆ Metric.ball x r₁ :=
    Metric.ball_subset_ball (min_le_left _ _)
  have hball_r_src : Metric.ball x r ⊆ c.source := hball_r_r1.trans hsub₁
  have hball_img : c.toFun '' Metric.ball x r ⊆ Metric.ball (c.toFun x) r := by
    rintro _ ⟨a, ha, rfl⟩
    rw [Metric.mem_ball, hisom₁ a (hball_r_r1 ha) x (Metric.mem_ball_self hr₁)]
    exact Metric.mem_ball.mp ha
  have hinv_mem : ∀ w : Metric.ball (0 : EuclideanVec d) r,
      c.invFun (w.1 + c.toFun x) ∈ Metric.ball x r := fun w => by
    have hw_dist : dist (w.1 + c.toFun x) (c.toFun x) < r := by
      have hw : dist w.1 0 < r := Metric.mem_ball.mp w.2
      simpa [dist_eq_norm] using hw
    have hw_tgt : w.1 + c.toFun x ∈ c.target :=
      hsub₂ (lt_of_lt_of_le hw_dist ((min_le_right _ _).trans (min_le_left _ _)))
    have hinv_r1 : c.invFun (w.1 + c.toFun x) ∈ Metric.ball x r₁ := by
      have h := hcont₃ (w.1 + c.toFun x) hw_tgt
        (lt_of_lt_of_le hw_dist ((min_le_right _ _).trans (min_le_right _ _)))
      rwa [c.left_inv x hx] at h
    have heq := hisom₁ (c.invFun (w.1 + c.toFun x)) hinv_r1 x (Metric.mem_ball_self hr₁)
    rw [c.right_inv _ hw_tgt] at heq
    rw [Metric.mem_ball, ← heq]
    exact hw_dist
  refine ⟨r, hr, hball_r_src, hball_img, hball_r_src.trans c.disjoint_sigma.subset_compl_right, {
    toFun := fun a => ⟨c.toFun a.1 - c.toFun x, by
      rw [Metric.mem_ball, dist_zero_right, ← dist_eq_norm,
        hisom₁ a.1 (hball_r_r1 a.2) x (Metric.mem_ball_self hr₁)]
      exact a.2⟩
    invFun := fun w => ⟨c.invFun (w.1 + c.toFun x), hinv_mem w⟩
    left_inv := fun a => by
      apply Subtype.ext
      simp only [sub_add_cancel]
      exact c.left_inv a.1 (hball_r_src a.2)
    right_inv := fun w => by
      apply Subtype.ext
      have hw_dist : dist (w.1 + c.toFun x) (c.toFun x) < r := by
        have hw : dist w.1 0 < r := Metric.mem_ball.mp w.2
        simpa [dist_eq_norm] using hw
      have hw_tgt : w.1 + c.toFun x ∈ c.target :=
        hsub₂ (lt_of_lt_of_le hw_dist ((min_le_right _ _).trans (min_le_left _ _)))
      simp only [c.right_inv _ hw_tgt, add_sub_cancel_right]
  }, by apply Subtype.ext; simp, fun a b => by
    have h := hisom₁ a.1 (hball_r_r1 a.2) b.1 (hball_r_r1 b.2)
    simpa [dist_eq_norm, sub_sub_sub_cancel_right] using h.symm⟩

private lemma exists_pos_le_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 < f i) : ∃ δ : ℝ, 0 < δ ∧ ∀ i ∈ s, δ ≤ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a t ha ih =>
    obtain ⟨δ, hδ, hle⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    refine ⟨min (f a) δ, lt_min (hf a (Finset.mem_insert_self a t)) hδ, fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hit
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hle i hit)

private lemma exists_pos_infDist_on_compact {X : Type*} [MetricSpace X]
    {K Sigma : Set X} (hK : IsCompact K) (hS_closed : IsClosed Sigma)
    (hS_ne : Sigma.Nonempty) (hdisj : ∀ x ∈ K, x ∉ Sigma) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ x ∈ K, t₀ ≤ Metric.infDist x Sigma := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, one_pos, by simp⟩
  · obtain ⟨x₀, hx₀, hmin⟩ :=
      hK.exists_isMinOn hKne (Metric.continuous_infDist_pt Sigma).continuousOn
    have hpos : 0 < Metric.infDist x₀ Sigma := by
      rcases lt_or_eq_of_le (Metric.infDist_nonneg (x := x₀) (s := Sigma)) with h | h
      · exact h
      · exfalso
        have hmem := (Metric.mem_closure_iff_infDist_zero hS_ne).mpr h.symm
        rw [hS_closed.closure_eq] at hmem
        exact hdisj x₀ hx₀ hmem
    exact ⟨Metric.infDist x₀ Sigma, hpos, fun x hx => hmin hx⟩

private lemma exists_pos_ge_infDist_on_compact {X : Type*} [MetricSpace X] [CompactSpace X]
    (Sigma : Set X) :
    ∃ D : ℝ, 0 < D ∧ ∀ x : X, Metric.infDist x Sigma ≤ D := by
  by_cases hne : Nonempty X
  · obtain ⟨x₀, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      (Metric.continuous_infDist_pt Sigma).continuousOn
    refine ⟨Metric.infDist x₀ Sigma + 1, by linarith [Metric.infDist_nonneg (x := x₀) (s := Sigma)],
      fun x => ?_⟩
    have h : Metric.infDist x Sigma ≤ Metric.infDist x₀ Sigma := hmax (Set.mem_univ x)
    linarith
  · exact ⟨1, one_pos, fun x => (hne ⟨x⟩).elim⟩

/-! ### Spherical and Euclidean Cone Sector Isometries -/

private noncomputable def sphereConeLiftVec {k : ℕ} (r : ℝ)
    (u : Metric.sphere (0 : EuclideanVec (k + 2)) 1) : EuclideanVec (k + 3) :=
  WithLp.toLp 2 (Fin.cons (Real.cos r) (fun j : Fin (k + 2) => Real.sin r * u.1 j))

private lemma inner_sphereConeLiftVec {k : ℕ} (r₁ r₂ : ℝ)
    (u₁ u₂ : Metric.sphere (0 : EuclideanVec (k + 2)) 1) :
    ⟪sphereConeLiftVec r₁ u₁, sphereConeLiftVec r₂ u₂⟫_ℝ =
      Real.cos r₁ * Real.cos r₂ + Real.sin r₁ * Real.sin r₂ * ⟪u₁.1, u₂.1⟫_ℝ := by
  simp only [sphereConeLiftVec, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  have hsum : ∑ j : Fin (k + 2), (Real.sin r₂ * u₂.1 j) * (Real.sin r₁ * u₁.1 j) =
      Real.sin r₁ * Real.sin r₂ * ∑ j : Fin (k + 2), u₂.1 j * u₁.1 j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsum]
  ring

private noncomputable def sphereConeLift {k : ℕ} (r : ℝ)
    (u : Metric.sphere (0 : EuclideanVec (k + 2)) 1) :
    Metric.sphere (0 : EuclideanVec (k + 3)) 1 :=
  ⟨sphereConeLiftVec r u, by
    rw [mem_sphere_zero_iff_norm]
    have h1 : ⟪u.1, u.1⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp u.2]; norm_num
    have hsq : ‖sphereConeLiftVec r u‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, inner_sphereConeLiftVec, h1, mul_one]
      have hsc := Real.sin_sq_add_cos_sq r
      nlinarith
    nlinarith [norm_nonneg (sphereConeLiftVec r u)]⟩

private lemma sphericalArcDist_sphereConeLift {k : ℕ} (r₁ r₂ : ℝ)
    (u₁ u₂ : Metric.sphere (0 : EuclideanVec (k + 2)) 1) :
    sphericalArcDist (sphereConeLift r₁ u₁) (sphereConeLift r₂ u₂) =
      sphericalConeDistFormula r₁ r₂ (sphericalArcDist u₁ u₂) := by
  simp only [sphericalArcDist, sphereConeLift, inner_sphereConeLiftVec, sphericalConeDistFormula]
  rw [min_eq_left (Real.arccos_le_pi _)]
  have h := abs_le.mp (abs_inner_le_one_of_sphere u₁ u₂)
  rw [Real.cos_arccos h.1 h.2]

private noncomputable def sphereNorthPole (k : ℕ) :
    Metric.sphere (0 : EuclideanVec (k + 3)) 1 :=
  sphereConeLift 0 ⟨WithLp.toLp 2 (fun i : Fin (k + 2) => if i = 0 then (1 : ℝ) else 0), by
    rw [mem_sphere_zero_iff_norm]
    set v : EuclideanVec (k + 2) :=
      WithLp.toLp 2 (fun i : Fin (k + 2) => if i = 0 then (1 : ℝ) else 0)
    have hsq : ‖v‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      simp [v]
    nlinarith [norm_nonneg v]⟩

private lemma inner_sphereNorthPole {k : ℕ}
    (v : Metric.sphere (0 : EuclideanVec (k + 3)) 1) :
    ⟪v.1, (sphereNorthPole k).1⟫_ℝ = v.1 0 := by
  simp [sphereNorthPole, sphereConeLift, sphereConeLiftVec, PiLp.inner_apply, Fin.sum_univ_succ]

private lemma sphericalArcDist_sphereNorthPole {k : ℕ}
    (v : Metric.sphere (0 : EuclideanVec (k + 3)) 1) :
    sphericalArcDist v (sphereNorthPole k) = Real.arccos (v.1 0) := by
  rw [sphericalArcDist, inner_sphereNorthPole]

private lemma sphericalArcDist_sphereConeLift_northPole {k : ℕ} {r : ℝ}
    (hr0 : 0 ≤ r) (hrpi : r ≤ Real.pi)
    (u : Metric.sphere (0 : EuclideanVec (k + 2)) 1) :
    sphericalArcDist (sphereConeLift r u) (sphereNorthPole k) = r := by
  rw [sphericalArcDist_sphereNorthPole]
  change Real.arccos (Real.cos r) = r
  exact Real.arccos_cos hr0 hrpi

private noncomputable def sphereConeTail {k : ℕ} (v : EuclideanVec (k + 3)) :
    EuclideanVec (k + 2) :=
  WithLp.toLp 2 (fun j : Fin (k + 2) => v j.succ)

private lemma sphereConeLift_reconstruct {k : ℕ}
    (v : Metric.sphere (0 : EuclideanVec (k + 3)) 1)
    (hr0 : 0 < Real.arccos (v.1 0)) (hrpi : Real.arccos (v.1 0) < Real.pi) :
    let r' := Real.arccos (v.1 0)
    ∃ u' : Metric.sphere (0 : EuclideanVec (k + 2)) 1,
      sphereConeLift r' u' = v := by
  intro r'
  have hv0_abs : |v.1 0| ≤ 1 := by
    have h := abs_inner_le_one_of_sphere v (sphereNorthPole k)
    rwa [inner_sphereNorthPole] at h
  have hv0_Icc := abs_le.mp hv0_abs
  have hcos : Real.cos r' = v.1 0 := Real.cos_arccos hv0_Icc.1 hv0_Icc.2
  have hsin_pos : 0 < Real.sin r' := Real.sin_pos_of_pos_of_lt_pi hr0 hrpi
  have htail_sq : ‖sphereConeTail v.1‖ ^ 2 = (Real.sin r') ^ 2 := by
    have hv1 : ⟪v.1, v.1⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp v.2]; norm_num
    have hsplit : ⟪v.1, v.1⟫_ℝ = (v.1 0) ^ 2 + ⟪sphereConeTail v.1, sphereConeTail v.1⟫_ℝ := by
      simp only [sphereConeTail, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      rw [Fin.sum_univ_succ]
      ring
    rw [← real_inner_self_eq_norm_sq]
    have hsc := Real.sin_sq_add_cos_sq r'
    nlinarith
  have htail_norm : ‖sphereConeTail v.1‖ = Real.sin r' := by
    nlinarith [norm_nonneg (sphereConeTail v.1)]
  let u' : Metric.sphere (0 : EuclideanVec (k + 2)) 1 :=
    ⟨(Real.sin r')⁻¹ • sphereConeTail v.1, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsin_pos.le),
        htail_norm, inv_mul_cancel₀ hsin_pos.ne']⟩
  refine ⟨u', ?_⟩
  apply Subtype.ext
  ext i
  refine Fin.cases ?_ ?_ i
  · change Real.cos r' = v.1 0
    exact hcos
  · intro j
    change Real.sin r' * ((Real.sin r')⁻¹ * v.1 j.succ) = v.1 j.succ
    rw [← mul_assoc, mul_inv_cancel₀ hsin_pos.ne', one_mul]

/-- Spherical cone sector isometry: inside `Metric.ball q (ch.ρ / 4)` of a spherical cone chart
    in dimension `k + 2`, any regular point `y` admits a global spherical ball of radius
    `R = arcsin(sin r₀ * sin(c_link * linkSingularAngle link ω))`. -/
private lemma hasGlobalSphericalBall_of_sphericalConeChart {core link : ConeSpaceCore}
    {k : ℕ} {q : core.Carrier} (hq : q ∈ core.Sigma)
    (ch : SphericalConeChart core (k + 2) q link)
    {c_link : ℝ} (hc_pos : 0 < c_link) (hc_le : c_link ≤ 1 / 2)
    (hlink_ball : ∀ (ω : link.Carrier) (hω : ω ∉ link.Sigma),
      HasGlobalSphericalBall (k + 1) link.Sigma ω (c_link * linkSingularAngle link ω)
        (mul_pos hc_pos (linkSingularAngle_pos link hω)))
    {y : core.Carrier} (hy_ball : y ∈ Metric.ball q (ch.ρ / 4)) (hy_reg : y ∉ core.Sigma) :
    HasGlobalSphericalBall (k + 2) core.Sigma y
      ((2 / Real.pi) * c_link * linkSingularAngle core y)
      (mul_pos (mul_pos (by positivity) hc_pos) (linkSingularAngle_pos core hy_reg)) := by
  have hy_chart : y ∈ Metric.ball q ch.ρ :=
    Metric.ball_subset_ball (by linarith [ch.hρ_pos]) hy_ball
  let y_sub : Metric.ball q ch.ρ := ⟨y, hy_chart⟩
  have hne_none : ch.toCone y_sub ≠ none := by
    intro hnone
    exact hy_reg ((ch.sigma_iff y_sub).mpr (Or.inl hnone))
  obtain ⟨⟨r₀, ω⟩, hy_eq⟩ := Option.ne_none_iff_exists'.mp hne_none
  have hy_symm : ch.toCone.symm (some (r₀, ω)) = y_sub := by
    rw [← hy_eq, ch.toCone.symm_apply_apply]
  have hr₀_lt_quarter : r₀.1 < ch.ρ / 4 := by
    have h := ch.isom y_sub ⟨q, Metric.mem_ball_self ch.hρ_pos⟩
    rw [hy_eq, ch.map_apex] at h
    have hd : dist y q < ch.ρ / 4 := Metric.mem_ball.mp hy_ball
    simp only [y_sub, sphericalConeDist] at h
    linarith
  have hr₀_lt_half : r₀.1 < ch.ρ / 2 := by linarith [ch.hρ_pos]
  have hr₀_lt_pi2 : r₀.1 < Real.pi / 2 := r₀.2.2.trans ch.hρ_lt
  have hsin_r0_pos : 0 < Real.sin r₀.1 :=
    Real.sin_pos_of_pos_of_lt_pi r₀.2.1 (lt_trans hr₀_lt_pi2 (by linarith [Real.pi_pos]))
  have hω_reg : ω ∉ link.Sigma := by
    intro hωs
    exact hy_reg ((ch.sigma_iff y_sub).mpr (Or.inr ⟨(r₀, ω), hy_eq, hωs⟩))
  set θ : ℝ := linkSingularAngle link ω
  have hθ_pos : 0 < θ := linkSingularAngle_pos link hω_reg
  have hθ_le : θ ≤ Real.pi / 2 := linkSingularAngle_le_pi_div_two link ω
  set δ : ℝ := c_link * θ
  have hδ_pos : 0 < δ := mul_pos hc_pos hθ_pos
  have hδ_le_pi4 : δ ≤ Real.pi / 4 := by nlinarith
  have hδ_lt_pi2 : δ < Real.pi / 2 := by linarith [Real.pi_pos]
  have hsin_δ_pos : 0 < Real.sin δ :=
    Real.sin_pos_of_pos_of_lt_pi hδ_pos (lt_trans hδ_lt_pi2 (by linarith [Real.pi_pos]))
  set R : ℝ := Real.arcsin (Real.sin r₀.1 * Real.sin δ)
  have hprod_pos : 0 < Real.sin r₀.1 * Real.sin δ := mul_pos hsin_r0_pos hsin_δ_pos
  have hprod_le_sin : Real.sin r₀.1 * Real.sin δ ≤ Real.sin r₀.1 :=
    mul_le_of_le_one_right hsin_r0_pos.le (Real.sin_le_one δ)
  have hR_pos : 0 < R := by
    by_contra h
    push Not at h
    have h1 := Real.sin_le_sin_of_le_of_le_pi_div_two (Real.neg_pi_div_two_le_arcsin _)
      (by linarith [Real.pi_pos]) h
    rw [Real.sin_arcsin (by linarith) (hprod_le_sin.trans (Real.sin_le_one _)), Real.sin_zero] at h1
    linarith
  have hR_le_r0 : R ≤ r₀.1 := by
    calc R ≤ Real.arcsin (Real.sin r₀.1) := Real.arcsin_le_arcsin hprod_le_sin
      _ = r₀.1 := Real.arcsin_sin (by linarith [Real.pi_pos, r₀.2.1]) hr₀_lt_pi2.le
  have hR_lt_quarter : R < ch.ρ / 4 := lt_of_le_of_lt hR_le_r0 hr₀_lt_quarter
  -- Relate `(2/π) * c_link * linkSingularAngle core y ≤ R`
  have hinfDist_eq : Metric.infDist y core.Sigma =
      Real.arcsin (Real.sin r₀.1 * Real.sin θ) := by
    have h := lemma_2_1_spherical hq ch r₀ hr₀_lt_half ω
    simpa [hy_symm, y_sub, θ] using h
  have hangle_le : linkSingularAngle core y ≤ Metric.infDist y core.Sigma := by
    have hne : core.Sigma.Nonempty := ⟨q, hq⟩
    simp only [linkSingularAngle, hne, ↓reduceIte]
    exact min_le_left _ _
  have hR_ge : (2 / Real.pi) * c_link * linkSingularAngle core y ≤ R := by
    calc (2 / Real.pi) * c_link * linkSingularAngle core y
        ≤ (2 / Real.pi) * c_link * Metric.infDist y core.Sigma :=
          mul_le_mul_of_nonneg_left hangle_le (by positivity)
      _ = (2 / Real.pi) * c_link * Real.arcsin (Real.sin r₀.1 * Real.sin θ) := by rw [hinfDist_eq]
      _ ≤ R := spherical_ball_radius_lower hc_pos.le (by linarith) r₀.2.1.le hr₀_lt_pi2.le
          hθ_pos.le hθ_le
  -- Now construct `HasGlobalSphericalBall (k + 2) core.Sigma y R hR_pos`, then shrink!
  suffices hbig : HasGlobalSphericalBall (k + 2) core.Sigma y R hR_pos by
    exact hasGlobalSphericalBall_of_ball_subset hR_pos
      (mul_pos (mul_pos (by positivity) hc_pos) (linkSingularAngle_pos core hy_reg))
      hbig (by simpa using hR_ge)
  rcases hlink_ball ω hω_reg with ⟨hlink_sub, u₀, φ, hφω, hφisom⟩
  set v₀ : Metric.sphere (0 : EuclideanVec (k + 3)) 1 := sphereConeLift r₀.1 u₀
  -- Helper: any `z ∈ ball y R` lies in `ball q ch.ρ`, has `toCone z = some (r', ω')` with `ω' ∈ ball ω δ`
  have hfwd : ∀ z ∈ Metric.ball y R,
      ∃ (hz : z ∈ Metric.ball q ch.ρ) (r' : Set.Ioo (0 : ℝ) ch.ρ) (ω' : Metric.ball ω δ),
        ch.toCone ⟨z, hz⟩ = some (r', ω'.1) := fun z hzR => by
    have hz_ball : z ∈ Metric.ball q ch.ρ := by
      have h1 := dist_triangle z y q
      have h2 : dist z y < R := Metric.mem_ball.mp hzR
      have h3 : dist y q < ch.ρ / 4 := Metric.mem_ball.mp hy_ball
      rw [Metric.mem_ball]
      linarith
    have hne' : ch.toCone ⟨z, hz_ball⟩ ≠ none := by
      intro hnone
      have h := ch.isom y_sub ⟨z, hz_ball⟩
      rw [hy_eq, hnone] at h
      have hd : dist y z = r₀.1 := by simpa [y_sub, sphericalConeDist] using h
      have hlt : dist y z < R := by rw [dist_comm]; exact Metric.mem_ball.mp hzR
      linarith
    obtain ⟨⟨r', ω'⟩, hz_eq⟩ := Option.ne_none_iff_exists'.mp hne'
    have hω'_ball : ω' ∈ Metric.ball ω δ := by
      rw [Metric.mem_ball, dist_comm]
      have hd : dist y z = sphericalConeDistFormula r₀.1 r'.1 (dist ω ω') := by
        have h := ch.isom y_sub ⟨z, hz_ball⟩
        rw [hy_eq, hz_eq] at h
        simpa [y_sub, sphericalConeDist] using h
      have hlt : sphericalConeDistFormula r₀.1 r'.1 (dist ω ω') < R := by
        rw [← hd, dist_comm]; exact Metric.mem_ball.mp hzR
      have hmin := (spherical_cone_dist_min r₀.1 (dist ω ω') r₀.2.1.le hr₀_lt_pi2 dist_nonneg).1
        r'.1 r'.2.1.le (r'.2.2.trans ch.hρ_lt)
      have harc : Real.arcsin (Real.sin r₀.1 * Real.sin (min (dist ω ω') (Real.pi / 2))) <
          Real.arcsin (Real.sin r₀.1 * Real.sin δ) := lt_of_le_of_lt hmin hlt
      have hmul : Real.sin r₀.1 * Real.sin (min (dist ω ω') (Real.pi / 2)) <
          Real.sin r₀.1 * Real.sin δ := by
        by_contra h; push Not at h
        linarith [Real.arcsin_le_arcsin h]
      have hsin_lt : Real.sin (min (dist ω ω') (Real.pi / 2)) < Real.sin δ :=
        lt_of_mul_lt_mul_left hmul hsin_r0_pos.le
      have hmin_lt : min (dist ω ω') (Real.pi / 2) < δ := by
        by_contra h; push Not at h
        have h1 := Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [Real.pi_pos, hδ_pos]) (min_le_right _ _) h
        linarith
      have hneq : min (dist ω ω') (Real.pi / 2) = dist ω ω' := by
        by_cases hle : dist ω ω' ≤ Real.pi / 2
        · exact min_eq_left hle
        · push Not at hle
          rw [min_eq_right hle.le] at hmin_lt
          linarith
      rwa [← hneq]
    exact ⟨hz_ball, r', ⟨ω', hω'_ball⟩, hz_eq⟩
  have hball_sub_reg : Metric.ball y R ⊆ core.Sigmaᶜ := fun z hzR hzS => by
    obtain ⟨hz_ball, r', ω', hz_eq⟩ := hfwd z hzR
    have hsig := (ch.sigma_iff ⟨z, hz_ball⟩).mp hzS
    rcases hsig with hnone | ⟨p, hp_eq, hp_sig⟩
    · rw [hz_eq] at hnone; cases hnone
    · rw [hz_eq] at hp_eq
      have hpe : p = (r', ω'.1) := Option.some.inj hp_eq.symm
      rw [hpe] at hp_sig
      exact hlink_sub ω'.2 hp_sig
  -- Helper: given `v ∈ S^{k+2}` with `sphericalArcDist v v₀ < R`, reconstruct `(r', u')`
  have hinv_data : ∀ v : { u : Metric.sphere (0 : EuclideanVec (k + 3)) 1 // sphericalArcDist u v₀ < R },
      let r' := Real.arccos (v.1.1 0)
      0 < r' ∧ r' < ch.ρ ∧
      ∃ (u' : Metric.sphere (0 : EuclideanVec (k + 2)) 1) (hu' : sphericalArcDist u' u₀ < δ),
        sphereConeLift r' u' = v.1 := fun v => by
    set r' := Real.arccos (v.1.1 0)
    have hnp_v : sphericalArcDist v.1 (sphereNorthPole k) = r' :=
      sphericalArcDist_sphereNorthPole v.1
    have hnp_v0 : sphericalArcDist v₀ (sphereNorthPole k) = r₀.1 :=
      sphericalArcDist_sphereConeLift_northPole r₀.2.1.le (hr₀_lt_pi2.le.trans (half_le_self Real.pi_pos.le)) u₀
    have hr'_pos : 0 < r' := by
      have htri := sphericalArcDist_triangle v₀ v.1 (sphereNorthPole k)
      rw [hnp_v, hnp_v0, sphericalArcDist_comm v₀ v.1] at htri
      linarith [v.2, hR_le_r0]
    have hr'_lt_ρ : r' < ch.ρ := by
      have htri := sphericalArcDist_triangle v.1 v₀ (sphereNorthPole k)
      rw [hnp_v, hnp_v0] at htri
      linarith [v.2, hr₀_lt_quarter, hR_lt_quarter]
    have hr'_lt_pi2 : r' < Real.pi / 2 := hr'_lt_ρ.trans ch.hρ_lt
    obtain ⟨u', hu'_eq⟩ := sphereConeLift_reconstruct v.1 hr'_pos
      (lt_trans hr'_lt_pi2 (by linarith [Real.pi_pos]))
    have hu'_lt : sphericalArcDist u' u₀ < δ := by
      have hd : sphericalConeDistFormula r₀.1 r' (sphericalArcDist u' u₀) < R := by
        have h := sphericalArcDist_sphereConeLift r₀.1 r' u₀ u'
        rw [hu'_eq, sphericalArcDist_comm u₀ u', sphericalArcDist_comm v₀ v.1] at h
        rw [← h]
        exact v.2
      have hmin := (spherical_cone_dist_min r₀.1 (sphericalArcDist u' u₀) r₀.2.1.le hr₀_lt_pi2
        (sphericalArcDist_nonneg u' u₀)).1 r' hr'_pos.le hr'_lt_pi2
      have harc : Real.arcsin (Real.sin r₀.1 * Real.sin (min (sphericalArcDist u' u₀) (Real.pi / 2))) <
          Real.arcsin (Real.sin r₀.1 * Real.sin δ) := lt_of_le_of_lt hmin hd
      have hmul : Real.sin r₀.1 * Real.sin (min (sphericalArcDist u' u₀) (Real.pi / 2)) <
          Real.sin r₀.1 * Real.sin δ := by
        by_contra h; push Not at h
        linarith [Real.arcsin_le_arcsin h]
      have hsin_lt : Real.sin (min (sphericalArcDist u' u₀) (Real.pi / 2)) < Real.sin δ :=
        lt_of_mul_lt_mul_left hmul hsin_r0_pos.le
      have hmin_lt : min (sphericalArcDist u' u₀) (Real.pi / 2) < δ := by
        by_contra h; push Not at h
        have h1 := Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [Real.pi_pos, hδ_pos]) (min_le_right _ _) h
        linarith
      by_cases hle : sphericalArcDist u' u₀ ≤ Real.pi / 2
      · rwa [min_eq_left hle] at hmin_lt
      · push Not at hle
        rw [min_eq_right hle.le] at hmin_lt
        linarith
    exact ⟨hr'_pos, hr'_lt_ρ, u', hu'_lt, hu'_eq⟩
  -- Build the bijection `ψ : Metric.ball y R ≃ { v // sphericalArcDist v v₀ < R }`
  let toFun : Metric.ball y R → { v : Metric.sphere (0 : EuclideanVec (k + 3)) 1 // sphericalArcDist v v₀ < R } :=
    fun a =>
      let h := hfwd a.1 a.2
      let r' := h.choose_spec.choose
      let ω' := h.choose_spec.choose_spec.choose
      ⟨sphereConeLift r'.1 (φ ω').1, by
        have hz_eq := h.choose_spec.choose_spec.choose_spec
        rw [sphericalArcDist_sphereConeLift]
        have hdist_ω : sphericalArcDist (φ ω').1 u₀ = dist ω'.1 ω := by
          have h1 := hφisom ω' ⟨ω, Metric.mem_ball_self hδ_pos⟩
          rw [hφω] at h1
          exact h1.symm
        rw [hdist_ω]
        have h1 := ch.isom ⟨a.1, h.choose⟩ y_sub
        rw [hz_eq, hy_eq] at h1
        have h2 : dist a.1 y = sphericalConeDistFormula r'.1 r₀.1 (dist ω'.1 ω) := by
          simpa [y_sub, sphericalConeDist, r', ω'] using h1
        rw [← h2]
        exact a.2⟩
  let invFun : { v : Metric.sphere (0 : EuclideanVec (k + 3)) 1 // sphericalArcDist v v₀ < R } → Metric.ball y R :=
    fun v =>
      let hd := hinv_data v
      let r' : Set.Ioo (0 : ℝ) ch.ρ := ⟨Real.arccos (v.1.1 0), hd.1, hd.2.1⟩
      let u' := hd.2.2.choose
      let hu' := hd.2.2.choose_spec.choose
      let ω' := (φ.symm ⟨u', hu'⟩).1
      let z_sub := ch.toCone.symm (some (r', ω'))
      ⟨z_sub.1, by
        rw [Metric.mem_ball]
        have h1 := ch.isom z_sub y_sub
        rw [ch.toCone.apply_symm_apply, hy_eq] at h1
        have h2 : dist z_sub.1 y = sphericalConeDistFormula r'.1 r₀.1 (dist ω' ω) := by
          simpa [y_sub, sphericalConeDist] using h1
        have hdist_ω : dist ω' ω = sphericalArcDist u' u₀ := by
          have h3 := hφisom (φ.symm ⟨u', hu'⟩) ⟨ω, Metric.mem_ball_self hδ_pos⟩
          rw [φ.apply_symm_apply, hφω] at h3
          exact h3
        rw [h2, hdist_ω, ← sphericalArcDist_sphereConeLift, hd.2.2.choose_spec.choose_spec]
        exact v.2⟩
  have htoFun_eq : ∀ (a : Metric.ball y R) (ha : a.1 ∈ Metric.ball q ch.ρ)
      (r' : Set.Ioo (0 : ℝ) ch.ρ) (ω' : Metric.ball ω δ),
      ch.toCone ⟨a.1, ha⟩ = some (r', ω'.1) →
      (toFun a).1 = sphereConeLift r'.1 (φ ω').1 := by
    intro a ha r' ω' heq
    dsimp only [toFun]
    have hspec := (hfwd a.1 a.2).choose_spec.choose_spec.choose_spec
    have heq' : ch.toCone ⟨a.1, (hfwd a.1 a.2).choose⟩ = some (r', ω'.1) := heq
    have hpair : ((hfwd a.1 a.2).choose_spec.choose,
        (hfwd a.1 a.2).choose_spec.choose_spec.choose.1) = (r', ω'.1) :=
      Option.some.inj (hspec.symm.trans heq')
    have hr_eq : (hfwd a.1 a.2).choose_spec.choose = r' := congrArg Prod.fst hpair
    have hω_eq : (hfwd a.1 a.2).choose_spec.choose_spec.choose = ω' :=
      Subtype.ext (congrArg Prod.snd hpair)
    exact congrArg₂ sphereConeLift (congrArg Subtype.val hr_eq)
      (congrArg (fun x => (φ x).1) hω_eq)
  have hisom : ∀ a b : Metric.ball y R, dist a.1 b.1 = sphericalArcDist (toFun a).1 (toFun b).1 := by
    intro a b
    obtain ⟨ha, ra, ωa, hqa⟩ := hfwd a.1 a.2
    obtain ⟨hb, rb, ωb, hqb⟩ := hfwd b.1 b.2
    rw [htoFun_eq a ha ra ωa hqa, htoFun_eq b hb rb ωb hqb, sphericalArcDist_sphereConeLift]
    have h1 := ch.isom ⟨a.1, ha⟩ ⟨b.1, hb⟩
    rw [hqa, hqb] at h1
    have h2 := hφisom ωa ωb
    simpa [sphericalConeDist, h2] using h1
  refine ⟨hball_sub_reg, v₀, {
    toFun := toFun
    invFun := invFun
    left_inv := fun a => by
      apply Subtype.ext
      have hd := hisom (invFun (toFun a)) a
      have hright : (toFun (invFun (toFun a))).1 = (toFun a).1 := by
        set v := toFun a
        let h := hinv_data v
        let r' : Set.Ioo (0 : ℝ) ch.ρ := ⟨Real.arccos (v.1.1 0), h.1, h.2.1⟩
        let u' := h.2.2.choose
        let hu' := h.2.2.choose_spec.choose
        let ω' := φ.symm ⟨u', hu'⟩
        have hcone : ch.toCone ⟨(invFun v).1, (ch.toCone.symm (some (r', ω'.1))).2⟩ =
            some (r', ω'.1) := ch.toCone.apply_symm_apply _
        rw [htoFun_eq (invFun v) (ch.toCone.symm (some (r', ω'.1))).2 r' ω' hcone]
        simp only [ω', φ.apply_symm_apply]
        exact h.2.2.choose_spec.choose_spec
      rw [hright, sphericalArcDist_self] at hd
      exact dist_eq_zero.mp hd
    right_inv := fun v => by
      apply Subtype.ext
      let h := hinv_data v
      let r' : Set.Ioo (0 : ℝ) ch.ρ := ⟨Real.arccos (v.1.1 0), h.1, h.2.1⟩
      let u' := h.2.2.choose
      let hu' := h.2.2.choose_spec.choose
      let ω' := φ.symm ⟨u', hu'⟩
      have hcone : ch.toCone ⟨(invFun v).1, (ch.toCone.symm (some (r', ω'.1))).2⟩ =
          some (r', ω'.1) := ch.toCone.apply_symm_apply _
      rw [htoFun_eq (invFun v) (ch.toCone.symm (some (r', ω'.1))).2 r' ω' hcone]
      simp only [ω', φ.apply_symm_apply]
      exact h.2.2.choose_spec.choose_spec
  }, by
    apply Subtype.ext
    change (toFun ⟨y, Metric.mem_ball_self hR_pos⟩).1 = v₀
    rw [htoFun_eq ⟨y, Metric.mem_ball_self hR_pos⟩ hy_chart r₀ ⟨ω, Metric.mem_ball_self hδ_pos⟩ hy_eq,
      hφω], hisom⟩

/-- Euclidean cone sector isometry: inside `Metric.ball p (ch.ρ / 4)` of a Euclidean cone chart
    in dimension `k + 2`, any regular point `x` admits a global Euclidean ball of radius
    `c_link * infDist x core.Sigma`. -/
private lemma hasGlobalEuclideanBall_of_euclideanConeChart {core link : ConeSpaceCore}
    {k : ℕ} {p : core.Carrier} (hp : p ∈ core.Sigma)
    (ch : EuclideanConeChart core (k + 2) p link)
    {c_link : ℝ} (hc_pos : 0 < c_link) (hc_le : c_link ≤ 1 / 2)
    (hlink_ball : ∀ (ω : link.Carrier) (hω : ω ∉ link.Sigma),
      HasGlobalSphericalBall (k + 1) link.Sigma ω (c_link * linkSingularAngle link ω)
        (mul_pos hc_pos (linkSingularAngle_pos link hω)))
    {x : core.Carrier} (hx_ball : x ∈ Metric.ball p (ch.ρ / 4)) (hx_reg : x ∉ core.Sigma)
    (hinf_pos : 0 < Metric.infDist x core.Sigma) :
    HasGlobalEuclideanBall (k + 2) core.Sigma x
      (c_link * Metric.infDist x core.Sigma) (mul_pos hc_pos hinf_pos) := by
  have hx_chart : x ∈ Metric.ball p ch.ρ :=
    Metric.ball_subset_ball (by linarith [ch.hρ_pos]) hx_ball
  let x_sub : Metric.ball p ch.ρ := ⟨x, hx_chart⟩
  have hne_none : ch.toCone x_sub ≠ none := by
    intro hnone
    exact hx_reg ((ch.sigma_iff x_sub).mpr (Or.inl hnone))
  obtain ⟨⟨r₀, ω⟩, hx_eq⟩ := Option.ne_none_iff_exists'.mp hne_none
  have hx_symm : ch.toCone.symm (some (r₀, ω)) = x_sub := by
    rw [← hx_eq, ch.toCone.symm_apply_apply]
  have hr₀_lt_quarter : r₀.1 < ch.ρ / 4 := by
    have h := ch.isom x_sub ⟨p, Metric.mem_ball_self ch.hρ_pos⟩
    rw [hx_eq, ch.map_apex] at h
    have hd : dist x p < ch.ρ / 4 := Metric.mem_ball.mp hx_ball
    simp only [x_sub, euclideanConeDist] at h
    linarith
  have hr₀_lt_half : r₀.1 < ch.ρ / 2 := by linarith [ch.hρ_pos]
  have hω_reg : ω ∉ link.Sigma := by
    intro hωs
    exact hx_reg ((ch.sigma_iff x_sub).mpr (Or.inr ⟨(r₀, ω), hx_eq, hωs⟩))
  set θ : ℝ := linkSingularAngle link ω
  have hθ_pos : 0 < θ := linkSingularAngle_pos link hω_reg
  have hθ_le : θ ≤ Real.pi / 2 := linkSingularAngle_le_pi_div_two link ω
  set δ : ℝ := c_link * θ
  have hδ_pos : 0 < δ := mul_pos hc_pos hθ_pos
  have hδ_lt_pi2 : δ < Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hsin_δ_pos : 0 < Real.sin δ :=
    Real.sin_pos_of_pos_of_lt_pi hδ_pos (lt_trans hδ_lt_pi2 (by linarith [Real.pi_pos]))
  set R : ℝ := r₀.1 * Real.sin δ
  have hR_pos : 0 < R := mul_pos r₀.2.1 hsin_δ_pos
  have hR_le_r0 : R ≤ r₀.1 := mul_le_of_le_one_right r₀.2.1.le (Real.sin_le_one δ)
  have hR_lt_quarter : R < ch.ρ / 4 := lt_of_le_of_lt hR_le_r0 hr₀_lt_quarter
  have hinfDist_eq : Metric.infDist x core.Sigma = r₀.1 * Real.sin θ := by
    have h := lemma_2_1_euclidean hp ch r₀ hr₀_lt_half ω
    simpa [hx_symm, x_sub, θ] using h
  have hR_ge : c_link * Metric.infDist x core.Sigma ≤ R := by
    rw [hinfDist_eq]
    calc c_link * (r₀.1 * Real.sin θ) = r₀.1 * (c_link * Real.sin θ) := by ring
      _ ≤ r₀.1 * Real.sin (c_link * θ) :=
          mul_le_mul_of_nonneg_left (sin_concavity_scale hc_pos.le (by linarith) hθ_pos.le hθ_le)
            r₀.2.1.le
  suffices hbig : HasGlobalEuclideanBall (k + 2) core.Sigma x R hR_pos by
    exact hasGlobalEuclideanBall_of_ball_subset hR_pos (mul_pos hc_pos hinf_pos) hbig
      (by simpa using hR_ge)
  rcases hlink_ball ω hω_reg with ⟨hlink_sub, u₀, φ, hφω, hφisom⟩
  have hdist_smul : ∀ (r₁ r₂ : ℝ) (u₁ u₂ : Metric.sphere (0 : EuclideanVec (k + 2)) 1),
      dist (r₁ • u₁.1) (r₂ • u₂.1) =
        euclideanConeDistFormula r₁ r₂ (sphericalArcDist u₁ u₂) := fun r₁ r₂ u₁ u₂ => by
    rw [dist_eq_norm, euclideanConeDistFormula, min_eq_left (sphericalArcDist_le_pi u₁ u₂),
      cos_sphericalArcDist]
    have hsq : ‖r₁ • u₁.1 - r₂ • u₂.1‖ ^ 2 =
        r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * ⟪u₁.1, u₂.1⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq]
      have hu1 : ‖u₁.1‖ = 1 := mem_sphere_zero_iff_norm.mp u₁.2
      have hu2 : ‖u₂.1‖ = 1 := mem_sphere_zero_iff_norm.mp u₂.2
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, hu1, hu2, RCLike.conj_to_real, real_inner_comm u₂.1 u₁.1]
      ring
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hfwd : ∀ z ∈ Metric.ball x R,
      ∃ (hz : z ∈ Metric.ball p ch.ρ) (r' : Set.Ioo (0 : ℝ) ch.ρ) (ω' : Metric.ball ω δ),
        ch.toCone ⟨z, hz⟩ = some (r', ω'.1) := fun z hzR => by
    have hz_ball : z ∈ Metric.ball p ch.ρ := by
      have h1 := dist_triangle z x p
      have h2 : dist z x < R := Metric.mem_ball.mp hzR
      have h3 : dist x p < ch.ρ / 4 := Metric.mem_ball.mp hx_ball
      rw [Metric.mem_ball]
      linarith
    have hne' : ch.toCone ⟨z, hz_ball⟩ ≠ none := by
      intro hnone
      have h := ch.isom x_sub ⟨z, hz_ball⟩
      rw [hx_eq, hnone] at h
      have hd : dist x z = r₀.1 := by simpa [x_sub, euclideanConeDist] using h
      have hlt : dist x z < R := by rw [dist_comm]; exact Metric.mem_ball.mp hzR
      linarith
    obtain ⟨⟨r', ω'⟩, hz_eq⟩ := Option.ne_none_iff_exists'.mp hne'
    have hω'_ball : ω' ∈ Metric.ball ω δ := by
      rw [Metric.mem_ball, dist_comm]
      have hd : dist x z = euclideanConeDistFormula r₀.1 r'.1 (dist ω ω') := by
        have h := ch.isom x_sub ⟨z, hz_ball⟩
        rw [hx_eq, hz_eq] at h
        simpa [x_sub, euclideanConeDist] using h
      have hlt : euclideanConeDistFormula r₀.1 r'.1 (dist ω ω') < R := by
        rw [← hd, dist_comm]; exact Metric.mem_ball.mp hzR
      have hmin := (euclidean_cone_dist_min r₀.1 (dist ω ω') r₀.2.1.le dist_nonneg).1
        r'.1 r'.2.1.le
      have hsin_lt : Real.sin (min (dist ω ω') (Real.pi / 2)) < Real.sin δ :=
        lt_of_mul_lt_mul_left (lt_of_le_of_lt hmin hlt) r₀.2.1.le
      have hmin_lt : min (dist ω ω') (Real.pi / 2) < δ := by
        by_contra h; push Not at h
        have h1 := Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [Real.pi_pos, hδ_pos]) (min_le_right _ _) h
        linarith
      by_cases hle : dist ω ω' ≤ Real.pi / 2
      · rwa [min_eq_left hle] at hmin_lt
      · push Not at hle
        rw [min_eq_right hle.le] at hmin_lt
        linarith
    exact ⟨hz_ball, r', ⟨ω', hω'_ball⟩, hz_eq⟩
  have hball_sub_reg : Metric.ball x R ⊆ core.Sigmaᶜ := fun z hzR hzS => by
    obtain ⟨hz_ball, r', ω', hz_eq⟩ := hfwd z hzR
    have hsig := (ch.sigma_iff ⟨z, hz_ball⟩).mp hzS
    rcases hsig with hnone | ⟨q', hq'_eq, hq'_sig⟩
    · rw [hz_eq] at hnone; cases hnone
    · rw [hz_eq] at hq'_eq
      have hqe : q' = (r', ω'.1) := Option.some.inj hq'_eq.symm
      rw [hqe] at hq'_sig
      exact hlink_sub ω'.2 hq'_sig
  have hinv_data : ∀ v : Metric.ball (0 : EuclideanVec (k + 2)) R,
      let w := v.1 + r₀.1 • u₀.1
      0 < ‖w‖ ∧ ‖w‖ < ch.ρ ∧
      ∃ (u' : Metric.sphere (0 : EuclideanVec (k + 2)) 1) (hu' : sphericalArcDist u' u₀ < δ),
        ‖w‖ • u'.1 = w := fun v => by
    set w : EuclideanVec (k + 2) := v.1 + r₀.1 • u₀.1
    have hv_norm : ‖v.1‖ < R := by simpa [dist_zero_right] using Metric.mem_ball.mp v.2
    have hr0_norm : ‖r₀.1 • u₀.1‖ = r₀.1 := by
      rw [norm_smul, Real.norm_of_nonneg r₀.2.1.le, mem_sphere_zero_iff_norm.mp u₀.2, mul_one]
    have hw_pos : 0 < ‖w‖ := by
      have h1 : ‖r₀.1 • u₀.1‖ ≤ ‖w‖ + ‖v.1‖ := by
        have h := norm_sub_le w v.1
        simpa [w] using h
      linarith
    have hw_lt : ‖w‖ < ch.ρ := by
      have h1 : ‖w‖ ≤ ‖v.1‖ + ‖r₀.1 • u₀.1‖ := norm_add_le _ _
      linarith [hr₀_lt_quarter, hR_lt_quarter]
    let u' : Metric.sphere (0 : EuclideanVec (k + 2)) 1 :=
      ⟨‖w‖⁻¹ • w, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le),
          inv_mul_cancel₀ hw_pos.ne']⟩
    have hu'_eq : ‖w‖ • u'.1 = w := by
      simp only [u', smul_smul, mul_inv_cancel₀ hw_pos.ne', one_smul]
    have hu'_lt : sphericalArcDist u' u₀ < δ := by
      have hd : euclideanConeDistFormula r₀.1 ‖w‖ (sphericalArcDist u' u₀) < R := by
        rw [sphericalArcDist_comm u' u₀, ← hdist_smul r₀.1 ‖w‖ u₀ u', hu'_eq, dist_eq_norm]
        have hsub : r₀.1 • u₀.1 - w = -v.1 := by simp [w]
        rw [hsub, norm_neg]
        exact hv_norm
      have hmin := (euclidean_cone_dist_min r₀.1 (sphericalArcDist u' u₀) r₀.2.1.le
        (sphericalArcDist_nonneg u' u₀)).1 ‖w‖ hw_pos.le
      have hsin_lt : Real.sin (min (sphericalArcDist u' u₀) (Real.pi / 2)) < Real.sin δ :=
        lt_of_mul_lt_mul_left (lt_of_le_of_lt hmin hd) r₀.2.1.le
      have hmin_lt : min (sphericalArcDist u' u₀) (Real.pi / 2) < δ := by
        by_contra h; push Not at h
        have h1 := Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [Real.pi_pos, hδ_pos]) (min_le_right _ _) h
        linarith
      by_cases hle : sphericalArcDist u' u₀ ≤ Real.pi / 2
      · rwa [min_eq_left hle] at hmin_lt
      · push Not at hle
        rw [min_eq_right hle.le] at hmin_lt
        linarith
    exact ⟨hw_pos, hw_lt, u', hu'_lt, hu'_eq⟩
  let toFun : Metric.ball x R → Metric.ball (0 : EuclideanVec (k + 2)) R := fun a =>
    let h := hfwd a.1 a.2
    let r' := h.choose_spec.choose
    let ω' := h.choose_spec.choose_spec.choose
    ⟨r'.1 • (φ ω').1.1 - r₀.1 • u₀.1, by
      have hz_eq := h.choose_spec.choose_spec.choose_spec
      rw [Metric.mem_ball, dist_zero_right, ← dist_eq_norm, hdist_smul]
      have hdist_ω : sphericalArcDist (φ ω').1 u₀ = dist ω'.1 ω := by
        have h1 := hφisom ω' ⟨ω, Metric.mem_ball_self hδ_pos⟩
        rw [hφω] at h1
        exact h1.symm
      rw [hdist_ω]
      have h1 := ch.isom ⟨a.1, h.choose⟩ x_sub
      rw [hz_eq, hx_eq] at h1
      have h2 : dist a.1 x = euclideanConeDistFormula r'.1 r₀.1 (dist ω'.1 ω) := by
        simpa [x_sub, euclideanConeDist, r', ω'] using h1
      rw [← h2]
      exact a.2⟩
  let invFun : Metric.ball (0 : EuclideanVec (k + 2)) R → Metric.ball x R := fun v =>
    let hd := hinv_data v
    let w := v.1 + r₀.1 • u₀.1
    let r' : Set.Ioo (0 : ℝ) ch.ρ := ⟨‖w‖, hd.1, hd.2.1⟩
    let u' := hd.2.2.choose
    let hu' := hd.2.2.choose_spec.choose
    let ω' := (φ.symm ⟨u', hu'⟩).1
    let z_sub := ch.toCone.symm (some (r', ω'))
    ⟨z_sub.1, by
      rw [Metric.mem_ball]
      have h1 := ch.isom z_sub x_sub
      rw [ch.toCone.apply_symm_apply, hx_eq] at h1
      have h2 : dist z_sub.1 x = euclideanConeDistFormula r'.1 r₀.1 (dist ω' ω) := by
        simpa [x_sub, euclideanConeDist] using h1
      have hdist_ω : dist ω' ω = sphericalArcDist u' u₀ := by
        have h3 := hφisom (φ.symm ⟨u', hu'⟩) ⟨ω, Metric.mem_ball_self hδ_pos⟩
        rw [φ.apply_symm_apply, hφω] at h3
        exact h3
      rw [h2, hdist_ω, ← hdist_smul, hd.2.2.choose_spec.choose_spec]
      have hv : dist v.1 0 < R := Metric.mem_ball.mp v.2
      simpa [w, dist_eq_norm] using hv⟩
  have htoFun_eq : ∀ (a : Metric.ball x R) (ha : a.1 ∈ Metric.ball p ch.ρ)
      (r' : Set.Ioo (0 : ℝ) ch.ρ) (ω' : Metric.ball ω δ),
      ch.toCone ⟨a.1, ha⟩ = some (r', ω'.1) →
      (toFun a).1 = r'.1 • (φ ω').1.1 - r₀.1 • u₀.1 := by
    intro a ha r' ω' heq
    dsimp only [toFun]
    have hspec := (hfwd a.1 a.2).choose_spec.choose_spec.choose_spec
    have heq' : ch.toCone ⟨a.1, (hfwd a.1 a.2).choose⟩ = some (r', ω'.1) := heq
    have hpair : ((hfwd a.1 a.2).choose_spec.choose,
        (hfwd a.1 a.2).choose_spec.choose_spec.choose.1) = (r', ω'.1) :=
      Option.some.inj (hspec.symm.trans heq')
    have hr_eq : (hfwd a.1 a.2).choose_spec.choose = r' := congrArg Prod.fst hpair
    have hω_eq : (hfwd a.1 a.2).choose_spec.choose_spec.choose = ω' :=
      Subtype.ext (congrArg Prod.snd hpair)
    exact congrArg₂ (fun (r : ℝ) (u : EuclideanVec (k + 2)) => r • u - r₀.1 • u₀.1)
      (congrArg Subtype.val hr_eq) (congrArg (fun x => (φ x).1.1) hω_eq)
  have hisom : ∀ a b : Metric.ball x R, dist a.1 b.1 = dist (toFun a).1 (toFun b).1 := by
    intro a b
    obtain ⟨ha, ra, ωa, hqa⟩ := hfwd a.1 a.2
    obtain ⟨hb, rb, ωb, hqb⟩ := hfwd b.1 b.2
    rw [htoFun_eq a ha ra ωa hqa, htoFun_eq b hb rb ωb hqb]
    have hsub : dist (ra.1 • (φ ωa).1.1 - r₀.1 • u₀.1) (rb.1 • (φ ωb).1.1 - r₀.1 • u₀.1) =
        dist (ra.1 • (φ ωa).1.1) (rb.1 • (φ ωb).1.1) := by
      simp [dist_eq_norm, sub_sub_sub_cancel_right]
    rw [hsub, hdist_smul]
    have h1 := ch.isom ⟨a.1, ha⟩ ⟨b.1, hb⟩
    rw [hqa, hqb] at h1
    have h2 := hφisom ωa ωb
    simpa [euclideanConeDist, h2] using h1
  refine ⟨hball_sub_reg, {
    toFun := toFun
    invFun := invFun
    left_inv := fun a => by
      apply Subtype.ext
      have hd := hisom (invFun (toFun a)) a
      have hright : (toFun (invFun (toFun a))).1 = (toFun a).1 := by
        set v := toFun a
        let h := hinv_data v
        let w := v.1 + r₀.1 • u₀.1
        let r' : Set.Ioo (0 : ℝ) ch.ρ := ⟨‖w‖, h.1, h.2.1⟩
        let u' := h.2.2.choose
        let hu' := h.2.2.choose_spec.choose
        let ω' := φ.symm ⟨u', hu'⟩
        have hcone : ch.toCone ⟨(invFun v).1, (ch.toCone.symm (some (r', ω'.1))).2⟩ =
            some (r', ω'.1) := ch.toCone.apply_symm_apply _
        rw [htoFun_eq (invFun v) (ch.toCone.symm (some (r', ω'.1))).2 r' ω' hcone]
        have hwu : ‖w‖ • u'.1 = w := h.2.2.choose_spec.choose_spec
        simp only [ω', φ.apply_symm_apply]
        change ‖w‖ • u'.1 - r₀.1 • u₀.1 = v.1
        rw [hwu]
        simp [w]
      rw [hright, dist_self] at hd
      exact dist_eq_zero.mp hd
    right_inv := fun v => by
      apply Subtype.ext
      let h := hinv_data v
      let w := v.1 + r₀.1 • u₀.1
      let r' : Set.Ioo (0 : ℝ) ch.ρ := ⟨‖w‖, h.1, h.2.1⟩
      let u' := h.2.2.choose
      let hu' := h.2.2.choose_spec.choose
      let ω' := φ.symm ⟨u', hu'⟩
      have hcone : ch.toCone ⟨(invFun v).1, (ch.toCone.symm (some (r', ω'.1))).2⟩ =
          some (r', ω'.1) := ch.toCone.apply_symm_apply _
      rw [htoFun_eq (invFun v) (ch.toCone.symm (some (r', ω'.1))).2 r' ω' hcone]
      have hwu : ‖w‖ • u'.1 = w := h.2.2.choose_spec.choose_spec
      simp only [ω', φ.apply_symm_apply]
      change ‖w‖ • u'.1 - r₀.1 • u₀.1 = v.1
      rw [hwu]
      simp [w]
  }, by
    apply Subtype.ext
    change (toFun ⟨x, Metric.mem_ball_self hR_pos⟩).1 = 0
    rw [htoFun_eq ⟨x, Metric.mem_ball_self hR_pos⟩ hx_chart r₀ ⟨ω, Metric.mem_ball_self hδ_pos⟩ hx_eq,
      hφω, sub_self], hisom⟩

/-! ### Measure-Theoretic Helpers for Cone Charts -/

private lemma map_comap_subtype_Ioo (ρ : ℝ) (g : ℝ → ℝ≥0∞) :
    Measure.map (Subtype.val : Set.Ioo (0 : ℝ) ρ → ℝ)
      (Measure.comap (Subtype.val : Set.Ioo (0 : ℝ) ρ → ℝ)
        ((volume.restrict (Ioo (0 : ℝ) ρ)).withDensity g)) =
      (volume.restrict (Ioo (0 : ℝ) ρ)).withDensity g := by
  ext s hs
  rw [Measure.map_apply measurable_subtypeVal hs]
  rw [Measure.comap_apply Subtype.val Subtype.val_injective
    (fun t ht => (MeasurableEmbedding.subtypeVal measurableSet_Ioo).measurableSet_image.mpr ht)
    _ (measurable_subtypeVal hs)]
  rw [Subtype.image_preimage_coe, Set.inter_comm]
  rw [withDensity_apply _ (hs.inter measurableSet_Ioo), withDensity_apply _ hs]
  rw [Measure.restrict_restrict (hs.inter measurableSet_Ioo),
    Measure.restrict_restrict hs, Set.inter_assoc, Set.inter_self]

private lemma comap_subtype_Ioo_isFiniteMeasure (ρ : ℝ) (g : ℝ → ℝ≥0∞)
    (hg : ∫⁻ x in Ioo (0 : ℝ) ρ, g x ∂volume < ⊤) :
    IsFiniteMeasure (Measure.comap (Subtype.val : Set.Ioo (0 : ℝ) ρ → ℝ)
      ((volume.restrict (Ioo (0 : ℝ) ρ)).withDensity g)) := by
  constructor
  have h1 := congrArg (fun m : Measure ℝ => m Set.univ) (map_comap_subtype_Ioo ρ g)
  rw [Measure.map_apply measurable_subtypeVal MeasurableSet.univ, Set.preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
  rw [h1]
  exact hg

private lemma sphericalConeRadialMeasure_isFiniteMeasure (k : ℕ) (ρ : ℝ) :
    IsFiniteMeasure (sphericalConeRadialMeasure k ρ) := by
  apply comap_subtype_Ioo_isFiniteMeasure
  calc ∫⁻ x in Ioo (0 : ℝ) ρ, ENNReal.ofReal ((Real.sin x) ^ (k - 1)) ∂volume
      ≤ ∫⁻ _x in Ioo (0 : ℝ) ρ, (1 : ℝ≥0∞) ∂volume := by
        apply lintegral_mono
        intro x
        rw [← ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        by_cases h : 0 ≤ Real.sin x
        · exact pow_le_one₀ h (Real.sin_le_one x)
        · push Not at h
          have h1 : |Real.sin x| ≤ 1 := Real.abs_sin_le_one x
          calc (Real.sin x) ^ (k - 1) ≤ |(Real.sin x) ^ (k - 1)| := le_abs_self _
            _ = |Real.sin x| ^ (k - 1) := abs_pow _ _
            _ ≤ 1 := pow_le_one₀ (abs_nonneg _) h1
    _ = volume (Ioo (0 : ℝ) ρ) := by simp
    _ < ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top

private lemma euclideanConeRadialMeasure_isFiniteMeasure (d : ℕ) {ρ : ℝ} (_hρ : 0 < ρ) :
    IsFiniteMeasure (euclideanConeRadialMeasure d ρ) := by
  apply comap_subtype_Ioo_isFiniteMeasure
  calc ∫⁻ x in Ioo (0 : ℝ) ρ, ENNReal.ofReal (x ^ (d - 1)) ∂volume
      ≤ ∫⁻ _x in Ioo (0 : ℝ) ρ, ENNReal.ofReal (ρ ^ (d - 1)) ∂volume := by
        apply setLIntegral_mono' measurableSet_Ioo
        intro x hx
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hx.1.le hx.2.le _)
    _ = ENNReal.ofReal (ρ ^ (d - 1)) * volume (Ioo (0 : ℝ) ρ) := by rw [setLIntegral_const]
    _ < ⊤ := by
        rw [Real.volume_Ioo]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

private lemma lintegral_comap_subtype_Ioo_le (ρ : ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g)
    {F : Set.Ioo (0 : ℝ) ρ → ℝ≥0∞} {G : ℝ → ℝ≥0∞} (hG : Measurable G)
    (hFG : ∀ r : Set.Ioo (0 : ℝ) ρ, F r ≤ G r.1) :
    ∫⁻ r, F r ∂(Measure.comap (Subtype.val : Set.Ioo (0 : ℝ) ρ → ℝ)
      ((volume.restrict (Ioo (0 : ℝ) ρ)).withDensity g)) ≤
    ∫⁻ x in Ioo (0 : ℝ) ρ, g x * G x ∂volume := by
  set μ := Measure.comap (Subtype.val : Set.Ioo (0 : ℝ) ρ → ℝ)
    ((volume.restrict (Ioo (0 : ℝ) ρ)).withDensity g)
  calc ∫⁻ r, F r ∂μ
      ≤ ∫⁻ r, G r.1 ∂μ := lintegral_mono hFG
    _ = ∫⁻ x, G x ∂(Measure.map Subtype.val μ) := (lintegral_map hG measurable_subtypeVal).symm
    _ = ∫⁻ x, G x ∂((volume.restrict (Ioo (0 : ℝ) ρ)).withDensity g) := by
        rw [map_comap_subtype_Ioo]
    _ = ∫⁻ x in Ioo (0 : ℝ) ρ, g x * G x ∂volume :=
        lintegral_withDensity_eq_lintegral_mul _ hg hG

private lemma sphericalConeChart_ball_vol_lt_top {core link : ConeSpaceCore}
    {k : ℕ} {q : core.Carrier} (_hq : q ∈ core.Sigma)
    (ch : SphericalConeChart core k q link)
    (hlink_fin : link.vol Set.univ < ⊤) :
    core.vol (Metric.ball q (ch.ρ / 4)) < ⊤ := by
  have : IsFiniteMeasure link.vol := ⟨hlink_fin⟩
  have : IsFiniteMeasure (sphericalConeRadialMeasure k ch.ρ) :=
    sphericalConeRadialMeasure_isFiniteMeasure k ch.ρ
  let A : Set (Set.Ioo (0 : ℝ) ch.ρ × link.Carrier) := { p | p.1.1 < ch.ρ / 4 }
  have hA_meas : MeasurableSet A :=
    (measurable_subtypeVal.comp measurable_fst) isOpen_Iio.measurableSet
  have hsub : Metric.ball q (ch.ρ / 4) ⊆
      core.Sigma ∪ Subtype.val '' (ch.toCone.symm '' (Option.some '' A)) := by
    intro y hy
    by_cases hys : y ∈ core.Sigma
    · exact Or.inl hys
    · right
      have hy_chart : y ∈ Metric.ball q ch.ρ :=
        Metric.ball_subset_ball (by linarith [ch.hρ_pos]) hy
      have hne : ch.toCone ⟨y, hy_chart⟩ ≠ none := fun hnone =>
        hys ((ch.sigma_iff ⟨y, hy_chart⟩).mpr (Or.inl hnone))
      obtain ⟨⟨r, ω⟩, hy_eq⟩ := Option.ne_none_iff_exists'.mp hne
      have hr : r.1 < ch.ρ / 4 := by
        have h := ch.isom ⟨y, hy_chart⟩ ⟨q, Metric.mem_ball_self ch.hρ_pos⟩
        rw [hy_eq, ch.map_apex] at h
        have hd : dist y q < ch.ρ / 4 := Metric.mem_ball.mp hy
        simp only [sphericalConeDist] at h
        linarith
      refine ⟨⟨y, hy_chart⟩, ⟨some (r, ω), ⟨(r, ω), hr, rfl⟩, ?_⟩, rfl⟩
      rw [← hy_eq, ch.toCone.symm_apply_apply]
  calc core.vol (Metric.ball q (ch.ρ / 4))
      ≤ core.vol (core.Sigma ∪ Subtype.val '' (ch.toCone.symm '' (Option.some '' A))) :=
        measure_mono hsub
    _ ≤ core.vol core.Sigma + core.vol (Subtype.val '' (ch.toCone.symm '' (Option.some '' A))) :=
        measure_union_le _ _
    _ = ((sphericalConeRadialMeasure k ch.ρ).prod link.vol) A := by
        rw [core.vol_sigma_zero, zero_add, ch.vol_cone A hA_meas]
    _ ≤ ((sphericalConeRadialMeasure k ch.ρ).prod link.vol) Set.univ := measure_mono (Set.subset_univ _)
    _ < ⊤ := measure_lt_top _ _

private lemma euclideanConeChart_ball_vol_lt_top {core link : ConeSpaceCore}
    {d : ℕ} {p : core.Carrier} (_hp : p ∈ core.Sigma)
    (ch : EuclideanConeChart core d p link)
    (hlink_fin : link.vol Set.univ < ⊤) :
    core.vol (Metric.ball p (ch.ρ / 4)) < ⊤ := by
  have : IsFiniteMeasure link.vol := ⟨hlink_fin⟩
  have : IsFiniteMeasure (euclideanConeRadialMeasure d ch.ρ) :=
    euclideanConeRadialMeasure_isFiniteMeasure d ch.hρ_pos
  let A : Set (Set.Ioo (0 : ℝ) ch.ρ × link.Carrier) := { q | q.1.1 < ch.ρ / 4 }
  have hA_meas : MeasurableSet A :=
    (measurable_subtypeVal.comp measurable_fst) isOpen_Iio.measurableSet
  have hsub : Metric.ball p (ch.ρ / 4) ⊆
      core.Sigma ∪ Subtype.val '' (ch.toCone.symm '' (Option.some '' A)) := by
    intro x hx
    by_cases hxs : x ∈ core.Sigma
    · exact Or.inl hxs
    · right
      have hx_chart : x ∈ Metric.ball p ch.ρ :=
        Metric.ball_subset_ball (by linarith [ch.hρ_pos]) hx
      have hne : ch.toCone ⟨x, hx_chart⟩ ≠ none := fun hnone =>
        hxs ((ch.sigma_iff ⟨x, hx_chart⟩).mpr (Or.inl hnone))
      obtain ⟨⟨r, ω⟩, hx_eq⟩ := Option.ne_none_iff_exists'.mp hne
      have hr : r.1 < ch.ρ / 4 := by
        have h := ch.isom ⟨x, hx_chart⟩ ⟨p, Metric.mem_ball_self ch.hρ_pos⟩
        rw [hx_eq, ch.map_apex] at h
        have hd : dist x p < ch.ρ / 4 := Metric.mem_ball.mp hx
        simp only [euclideanConeDist] at h
        linarith
      refine ⟨⟨x, hx_chart⟩, ⟨some (r, ω), ⟨(r, ω), hr, rfl⟩, ?_⟩, rfl⟩
      rw [← hx_eq, ch.toCone.symm_apply_apply]
  calc core.vol (Metric.ball p (ch.ρ / 4))
      ≤ core.vol (core.Sigma ∪ Subtype.val '' (ch.toCone.symm '' (Option.some '' A))) :=
        measure_mono hsub
    _ ≤ core.vol core.Sigma + core.vol (Subtype.val '' (ch.toCone.symm '' (Option.some '' A))) :=
        measure_union_le _ _
    _ = ((euclideanConeRadialMeasure d ch.ρ).prod link.vol) A := by
        rw [core.vol_sigma_zero, zero_add, ch.vol_cone A hA_meas]
    _ ≤ ((euclideanConeRadialMeasure d ch.ρ).prod link.vol) Set.univ := measure_mono (Set.subset_univ _)
    _ < ⊤ := measure_lt_top _ _

private lemma sphericalConeChart_tube_vol_bound {core link : ConeSpaceCore}
    {k : ℕ} {q : core.Carrier} (hq : q ∈ core.Sigma)
    (ch : SphericalConeChart core (k + 2) q link)
    (hlink_mfd : IsSphericalConeMfd (k + 1) link)
    (hlink_fin : link.vol Set.univ < ⊤)
    (hlink_tube : link.Sigma.Nonempty →
      ∃ C_link : ℝ, 0 < C_link ∧ ∀ t : ℝ, 0 < t →
        link.vol { ω : link.Carrier | ω ∉ link.Sigma ∧ Metric.infDist ω link.Sigma ≤ t } ≤
          ENNReal.ofReal (C_link * t ^ 2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t →
      core.vol (Metric.ball q (ch.ρ / 4) ∩
        { y : core.Carrier | y ∉ core.Sigma ∧ Metric.infDist y core.Sigma ≤ t }) ≤
        ENNReal.ofReal (C * t ^ 2) := by
  classical
  have : IsFiniteMeasure link.vol := ⟨hlink_fin⟩
  have : IsFiniteMeasure (sphericalConeRadialMeasure (k + 2) ch.ρ) :=
    sphericalConeRadialMeasure_isFiniteMeasure (k + 2) ch.ρ
  set R : ℝ := ch.ρ / 4 with hR_def
  have hR_pos : 0 < R := by positivity [ch.hρ_pos]
  have hR_le_pi4 : R ≤ Real.pi / 4 := by linarith [ch.hρ_lt, hR_def]
  set V : ℝ := (link.vol Set.univ).toReal
  have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
  have hV_eq : link.vol Set.univ = ENNReal.ofReal V := (ENNReal.ofReal_toReal hlink_fin.ne).symm
  -- Choose a constant `C_link ≥ 0` valid if `link.Sigma.Nonempty` (and `0` otherwise)
  have hC_link_ex : ∃ C_link : ℝ, 0 ≤ C_link ∧
      (link.Sigma.Nonempty → ∀ s : ℝ, 0 < s →
        link.vol { ω : link.Carrier | ω ∉ link.Sigma ∧ Metric.infDist ω link.Sigma ≤ s } ≤
          ENNReal.ofReal (C_link * s ^ 2)) := by
    by_cases hne : link.Sigma.Nonempty
    · obtain ⟨C_link, hC_pos, hC_bd⟩ := hlink_tube hne
      exact ⟨C_link, hC_pos.le, fun _ => hC_bd⟩
    · exact ⟨0, le_rfl, fun h => (hne h).elim⟩
  obtain ⟨C_link, hC_link_nn, hC_link_bd⟩ := hC_link_ex
  set C : ℝ := V + C_link * ((Real.pi ^ 2 / 4) * R) + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun t ht => ?_⟩
  let B : Set (Set.Ioo (0 : ℝ) ch.ρ × link.Carrier) :=
    { p | p.1.1 < R ∧ p.2 ∉ link.Sigma ∧
          Real.arcsin (Real.sin p.1.1 * Real.sin (linkSingularAngle link p.2)) ≤ t }
  have hB_meas : MeasurableSet B := by
    have h1 : MeasurableSet { p : Set.Ioo (0 : ℝ) ch.ρ × link.Carrier | p.1.1 < R } :=
      (measurable_subtypeVal.comp measurable_fst) isOpen_Iio.measurableSet
    have h2 : MeasurableSet { p : Set.Ioo (0 : ℝ) ch.ρ × link.Carrier | p.2 ∉ link.Sigma } :=
      measurable_snd link.isClosed_Sigma.isOpen_compl.measurableSet
    have hcont : Continuous (fun p : Set.Ioo (0 : ℝ) ch.ρ × link.Carrier =>
        Real.arcsin (Real.sin p.1.1 * Real.sin (linkSingularAngle link p.2))) :=
      Real.continuous_arcsin.comp
        ((Real.continuous_sin.comp (continuous_subtypeVal.comp continuous_fst)).mul
          (Real.continuous_sin.comp ((continuous_linkSingularAngle link).comp continuous_snd)))
    have h3 : MeasurableSet { p : Set.Ioo (0 : ℝ) ch.ρ × link.Carrier |
        Real.arcsin (Real.sin p.1.1 * Real.sin (linkSingularAngle link p.2)) ≤ t } :=
      measurableSet_le hcont.measurable measurable_const
    exact h1.inter (h2.inter h3)
  have hsub : Metric.ball q R ∩
      { y : core.Carrier | y ∉ core.Sigma ∧ Metric.infDist y core.Sigma ≤ t } ⊆
      Subtype.val '' (ch.toCone.symm '' (Option.some '' B)) := by
    intro y ⟨hy_ball, hy_reg, hy_dist⟩
    have hy_chart : y ∈ Metric.ball q ch.ρ :=
      Metric.ball_subset_ball (by linarith [ch.hρ_pos, hR_def]) hy_ball
    have hne : ch.toCone ⟨y, hy_chart⟩ ≠ none := fun hnone =>
      hy_reg ((ch.sigma_iff ⟨y, hy_chart⟩).mpr (Or.inl hnone))
    obtain ⟨⟨r, ω⟩, hy_eq⟩ := Option.ne_none_iff_exists'.mp hne
    have hy_symm : ch.toCone.symm (some (r, ω)) = ⟨y, hy_chart⟩ := by
      rw [← hy_eq, ch.toCone.symm_apply_apply]
    have hr : r.1 < R := by
      have h := ch.isom ⟨y, hy_chart⟩ ⟨q, Metric.mem_ball_self ch.hρ_pos⟩
      rw [hy_eq, ch.map_apex] at h
      have hd : dist y q < R := Metric.mem_ball.mp hy_ball
      simp only [sphericalConeDist] at h
      linarith
    have hω_reg : ω ∉ link.Sigma := fun hωs =>
      hy_reg ((ch.sigma_iff ⟨y, hy_chart⟩).mpr (Or.inr ⟨(r, ω), hy_eq, hωs⟩))
    have hlem := lemma_2_1_spherical hq ch r (by linarith [ch.hρ_pos, hR_def]) ω
    have hy_arc : Real.arcsin (Real.sin r.1 * Real.sin (linkSingularAngle link ω)) ≤ t := by
      rw [hy_symm] at hlem
      linarith
    exact ⟨⟨y, hy_chart⟩, ⟨some (r, ω), ⟨(r, ω), ⟨hr, hω_reg, hy_arc⟩, rfl⟩, hy_symm⟩, rfl⟩
  -- Bound the fiber `link.vol (Prod.mk r ⁻¹' B)` by a measurable function `G r.1`
  let G₁ : ℝ → ℝ≥0∞ := (Set.Ioc 0 (min t R)).indicator (fun _ => link.vol Set.univ)
  let G₂ : ℝ → ℝ≥0∞ :=
    if link.Sigma.Nonempty then
      (Set.Ioo t R).indicator (fun x => ENNReal.ofReal (C_link * (Real.pi * t / (2 * Real.sin x)) ^ 2))
    else 0
  have hG₁_meas : Measurable G₁ := measurable_const.indicator measurableSet_Ioc
  have hG₂_meas : Measurable G₂ := by
    dsimp only [G₂]
    split_ifs
    · refine Measurable.indicator ?_ measurableSet_Ioo
      refine ENNReal.measurable_ofReal.comp ?_
      exact measurable_const.mul ((measurable_const.div (measurable_const.mul Real.measurable_sin)).pow_const 2)
    · exact measurable_const
  have hfiber : ∀ r : Set.Ioo (0 : ℝ) ch.ρ,
      link.vol (Prod.mk r ⁻¹' B) ≤ G₁ r.1 + G₂ r.1 := fun r => by
    by_cases hrR : r.1 < R
    · by_cases hrt : r.1 ≤ t
      · have hmem : r.1 ∈ Set.Ioc 0 (min t R) := ⟨r.2.1, le_min hrt hrR.le⟩
        calc link.vol (Prod.mk r ⁻¹' B) ≤ link.vol Set.univ := measure_mono (Set.subset_univ _)
          _ = G₁ r.1 := by simp [G₁, hmem]
          _ ≤ G₁ r.1 + G₂ r.1 := le_self_add
      · push Not at hrt
        have hr_lt_pi2 : r.1 < Real.pi / 2 := r.2.2.trans ch.hρ_lt
        have hsin_r_pos : 0 < Real.sin r.1 :=
          Real.sin_pos_of_pos_of_lt_pi r.2.1 (lt_trans hr_lt_pi2 (by linarith [Real.pi_pos]))
        by_cases hne : link.Sigma.Nonempty
        · have hsub_f : Prod.mk r ⁻¹' B ⊆
              { ω : link.Carrier | ω ∉ link.Sigma ∧
                Metric.infDist ω link.Sigma ≤ Real.pi * t / (2 * Real.sin r.1) } := by
            intro ω ⟨_, hω_reg, harc⟩
            refine ⟨hω_reg, ?_⟩
            set θ := linkSingularAngle link ω
            have hθ0 : 0 ≤ θ := linkSingularAngle_nonneg link ω
            have hθ_le : θ ≤ Real.pi / 2 := linkSingularAngle_le_pi_div_two link ω
            have hsin_θ_nn : 0 ≤ Real.sin θ :=
              Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (hθ_le.trans (half_le_self Real.pi_pos.le))
            have hθ_lt : θ < Real.pi / 2 := by
              by_contra h; push Not at h
              have hθeq : θ = Real.pi / 2 := le_antisymm hθ_le h
              rw [hθeq, Real.sin_pi_div_two, mul_one,
                Real.arcsin_sin (by linarith [Real.pi_pos, r.2.1]) hr_lt_pi2.le] at harc
              linarith
            have hθ_eq_inf : θ = Metric.infDist ω link.Sigma := by
              simp only [θ, linkSingularAngle, hne, ↓reduceIte] at hθ_lt ⊢
              exact min_eq_left (by
                by_contra h; push Not at h
                rw [min_eq_right h.le] at hθ_lt
                exact lt_irrefl _ hθ_lt)
            have hsin_prod_le_t : Real.sin r.1 * Real.sin θ ≤ t := by
              have h1 := Real.sin_le_sin_of_le_of_le_pi_div_two
                (Real.neg_pi_div_two_le_arcsin _) (by linarith [hr_lt_pi2]) harc
              have hprod_le_one : Real.sin r.1 * Real.sin θ ≤ 1 :=
                (mul_le_of_le_one_right hsin_r_pos.le (Real.sin_le_one _)).trans (Real.sin_le_one _)
              rw [Real.sin_arcsin (by nlinarith [hsin_r_pos, hsin_θ_nn]) hprod_le_one] at h1
              exact h1.trans (Real.sin_le ht.le)
            have h2pi : (2 / Real.pi) * θ ≤ Real.sin θ := Real.mul_le_sin hθ0 hθ_le
            have hmul : Real.sin r.1 * ((2 / Real.pi) * θ) ≤ t :=
              (mul_le_mul_of_nonneg_left h2pi hsin_r_pos.le).trans hsin_prod_le_t
            rw [← hθ_eq_inf, le_div_iff₀ (by positivity)]
            have hpi : 0 < Real.pi := Real.pi_pos
            have : θ * (2 * Real.sin r.1) = Real.pi * (Real.sin r.1 * ((2 / Real.pi) * θ)) := by
              field_simp [hpi.ne']
            nlinarith
          have hs_pos : 0 < Real.pi * t / (2 * Real.sin r.1) := by positivity
          have hmem : r.1 ∈ Set.Ioo t R := ⟨hrt, hrR⟩
          calc link.vol (Prod.mk r ⁻¹' B)
              ≤ link.vol { ω | ω ∉ link.Sigma ∧
                  Metric.infDist ω link.Sigma ≤ Real.pi * t / (2 * Real.sin r.1) } :=
                measure_mono hsub_f
            _ ≤ ENNReal.ofReal (C_link * (Real.pi * t / (2 * Real.sin r.1)) ^ 2) :=
                hC_link_bd hne _ hs_pos
            _ = G₂ r.1 := by simp [G₂, hne, hmem]
            _ ≤ G₁ r.1 + G₂ r.1 := le_add_self
        · -- `link.Sigma = ∅`, so `Prod.mk r ⁻¹' B = ∅`
          have hempty : Prod.mk r ⁻¹' B = ∅ := by
            ext ω
            simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false, B, Set.mem_ofPred_eq]
            rintro ⟨_, _, harc⟩
            have hθeq : linkSingularAngle link ω = Real.pi / 2 := by
              simp [linkSingularAngle, hne]
            rw [hθeq, Real.sin_pi_div_two, mul_one,
              Real.arcsin_sin (by linarith [Real.pi_pos, r.2.1]) hr_lt_pi2.le] at harc
            linarith
          rw [hempty, measure_empty]
          exact zero_le
    · have hempty : Prod.mk r ⁻¹' B = ∅ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false, B, Set.mem_ofPred_eq]
        rintro ⟨hr, _, _⟩
        exact hrR hr
      rw [hempty, measure_empty]
      exact zero_le
  let g : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal ((Real.sin x) ^ (k + 1))
  have hg_meas : Measurable g :=
    ENNReal.measurable_ofReal.comp (Real.measurable_sin.pow_const (k + 1))
  -- Term 1 bound: `∫⁻ x in Ioo 0 ch.ρ, g x * G₁ x ≤ ofReal (V * t^2)`
  have hI1 : ∫⁻ x in Ioo (0 : ℝ) ch.ρ, g x * G₁ x ∂volume ≤ ENNReal.ofReal (V * t ^ 2) := by
    have hle : ∀ x ∈ Ioo (0 : ℝ) ch.ρ,
        g x * G₁ x ≤ (Set.Ioc 0 (min t R)).indicator (fun _ => ENNReal.ofReal t * ENNReal.ofReal V) x := by
      intro x _
      by_cases hx : x ∈ Set.Ioc 0 (min t R)
      · simp only [G₁, Set.indicator_of_mem hx, g, hV_eq]
        apply mul_le_mul_of_nonneg_right _ zero_le
        apply ENNReal.ofReal_le_ofReal
        have hx0 : 0 ≤ x := hx.1.le
        have hxt : x ≤ t := hx.2.trans (min_le_left _ _)
        have hx_lt_pi : x < Real.pi := by linarith [hx.2.trans (min_le_right _ _), hR_le_pi4, Real.pi_pos]
        have hsin_nn : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx0 hx_lt_pi.le
        calc (Real.sin x) ^ (k + 1) = (Real.sin x) ^ k * Real.sin x := pow_succ _ k
          _ ≤ 1 * x := mul_le_mul (pow_le_one₀ hsin_nn (Real.sin_le_one x)) (Real.sin_le hx0) hsin_nn zero_le_one
          _ ≤ t := by linarith
      · simp [G₁, Set.indicator_of_notMem hx]
    calc ∫⁻ x in Ioo (0 : ℝ) ch.ρ, g x * G₁ x ∂volume
        ≤ ∫⁻ x in Ioo (0 : ℝ) ch.ρ,
            (Set.Ioc 0 (min t R)).indicator (fun _ => ENNReal.ofReal t * ENNReal.ofReal V) x ∂volume :=
          setLIntegral_mono' measurableSet_Ioo hle
      _ ≤ ∫⁻ x, (Set.Ioc 0 (min t R)).indicator (fun _ => ENNReal.ofReal t * ENNReal.ofReal V) x ∂volume :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal t * ENNReal.ofReal V * volume (Set.Ioc 0 (min t R)) := by
          rw [lintegral_indicator measurableSet_Ioc, setLIntegral_const]
      _ ≤ ENNReal.ofReal t * ENNReal.ofReal V * ENNReal.ofReal t := by
          rw [Real.volume_Ioc, sub_zero]
          gcongr
          exact min_le_left _ _
      _ = ENNReal.ofReal (V * t ^ 2) := by
          rw [← ENNReal.ofReal_mul ht.le, ← ENNReal.ofReal_mul (mul_nonneg ht.le hV_nn)]
          congr 1; ring
  -- Term 2 bound: `∫⁻ x in Ioo 0 ch.ρ, g x * G₂ x ≤ ofReal (C_link * ((π²/4) * R) * t²)`
  have hI2 : ∫⁻ x in Ioo (0 : ℝ) ch.ρ, g x * G₂ x ∂volume ≤
      ENNReal.ofReal (C_link * ((Real.pi ^ 2 / 4) * R) * t ^ 2) := by
    by_cases hne : link.Sigma.Nonempty
    · have hk3 : 3 ≤ k + 2 := by
        cases k with
        | zero =>
          exfalso
          have h1 : link.Sigma = ∅ := hlink_mfd.1
          rw [h1] at hne
          exact hne.ne_empty rfl
        | succ _ => omega
      by_cases htR : t < R
      · let f : ℝ → ℝ := fun x =>
          C_link * ((Real.pi * t / (2 * Real.sin x)) ^ 2 * (Real.sin x) ^ ((k + 2) - 1))
        have hf_cont : ContinuousOn f (Set.Icc t R) := by
          refine continuousOn_const.mul (ContinuousOn.mul ?_ (Real.continuous_sin.continuousOn.pow _))
          refine ContinuousOn.pow (ContinuousOn.div continuousOn_const
            (continuousOn_const.mul Real.continuous_sin.continuousOn) fun x hx => ?_) 2
          have hx_pos : 0 < x := lt_of_lt_of_le ht hx.1
          have hx_lt_pi : x < Real.pi := lt_of_le_of_lt (hx.2.trans hR_le_pi4) (by linarith [Real.pi_pos])
          exact mul_ne_zero two_ne_zero (Real.sin_pos_of_pos_of_lt_pi hx_pos hx_lt_pi).ne'
        have hf_nn : ∀ x ∈ Set.Ioc t R, 0 ≤ f x := fun x hx => by
          have hx_pos : 0 < x := lt_trans ht hx.1
          have hx_lt_pi : x < Real.pi := lt_of_le_of_lt (hx.2.trans hR_le_pi4) (by linarith [Real.pi_pos])
          have hsin_pos : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx_pos hx_lt_pi
          dsimp only [f]
          positivity
        have hle_ind : ∀ x ∈ Ioo (0 : ℝ) ch.ρ,
            g x * G₂ x ≤ (Set.Ioc t R).indicator (fun x => ENNReal.ofReal (f x)) x := fun x hx => by
          by_cases hxt : x ∈ Set.Ioo t R
          · have hmem : x ∈ Set.Ioc t R := ⟨hxt.1, hxt.2.le⟩
            simp only [G₂, hne, ↓reduceIte, Set.indicator_of_mem hxt, Set.indicator_of_mem hmem, g]
            have hsin_nn : 0 ≤ Real.sin x :=
              Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le (by linarith [hx.2, ch.hρ_lt, Real.pi_pos])
            rw [← ENNReal.ofReal_mul (pow_nonneg hsin_nn _)]
            apply ENNReal.ofReal_le_ofReal
            dsimp only [f]
            have : (k + 2) - 1 = k + 1 := by omega
            rw [this]
            exact le_of_eq (by ring)
          · simp only [G₂, hne, ↓reduceIte, Set.indicator_of_notMem hxt, mul_zero]
            exact zero_le
        have hint : IntegrableOn f (Set.Ioc t R) volume :=
          hf_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
        calc ∫⁻ x in Ioo (0 : ℝ) ch.ρ, g x * G₂ x ∂volume
            ≤ ∫⁻ x in Ioo (0 : ℝ) ch.ρ, (Set.Ioc t R).indicator (fun x => ENNReal.ofReal (f x)) x ∂volume :=
              setLIntegral_mono' measurableSet_Ioo hle_ind
          _ ≤ ∫⁻ x, (Set.Ioc t R).indicator (fun x => ENNReal.ofReal (f x)) x ∂volume :=
              setLIntegral_le_lintegral _ _
          _ = ∫⁻ x in Set.Ioc t R, ENNReal.ofReal (f x) ∂volume :=
              lintegral_indicator measurableSet_Ioc _
          _ = ENNReal.ofReal (∫ x in Set.Ioc t R, f x ∂volume) :=
              (ofReal_integral_eq_lintegral_ofReal hint
                ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall hf_nn))).symm
          _ = ENNReal.ofReal (∫ x in t..R, f x) := by
              rw [intervalIntegral.integral_of_le htR.le]
          _ = ENNReal.ofReal (C_link *
                ∫ x in t..R, (Real.pi * t / (2 * Real.sin x)) ^ 2 * (Real.sin x) ^ ((k + 2) - 1)) := by
              dsimp only [f]
              rw [intervalIntegral.integral_const_mul]
          _ ≤ ENNReal.ofReal (C_link * ((Real.pi ^ 2 / 4) * R * t ^ 2)) := by
              apply ENNReal.ofReal_le_ofReal
              exact mul_le_mul_of_nonneg_left
                (spherical_tube_integral_bound hk3 ht htR.le hR_le_pi4) hC_link_nn
          _ = ENNReal.ofReal (C_link * ((Real.pi ^ 2 / 4) * R) * t ^ 2) := by ring_nf
      · push Not at htR
        have hempty : Set.Ioo t R = ∅ := Set.Ioo_eq_empty (not_lt.mpr htR)
        simp [G₂, hne, hempty]
    · simp [G₂, hne]
  calc core.vol (Metric.ball q R ∩
          { y : core.Carrier | y ∉ core.Sigma ∧ Metric.infDist y core.Sigma ≤ t })
      ≤ core.vol (Subtype.val '' (ch.toCone.symm '' (Option.some '' B))) := measure_mono hsub
    _ = ((sphericalConeRadialMeasure (k + 2) ch.ρ).prod link.vol) B := ch.vol_cone B hB_meas
    _ = ∫⁻ r, link.vol (Prod.mk r ⁻¹' B) ∂(sphericalConeRadialMeasure (k + 2) ch.ρ) :=
        Measure.prod_apply hB_meas
    _ ≤ ∫⁻ x in Ioo (0 : ℝ) ch.ρ, g x * (G₁ x + G₂ x) ∂volume := by
        simpa [sphericalConeRadialMeasure, g] using
          lintegral_comap_subtype_Ioo_le ch.ρ hg_meas (hG₁_meas.add hG₂_meas) hfiber
    _ = (∫⁻ x in Ioo (0 : ℝ) ch.ρ, g x * G₁ x ∂volume) +
        (∫⁻ x in Ioo (0 : ℝ) ch.ρ, g x * G₂ x ∂volume) := by
        simp_rw [mul_add]
        exact lintegral_add_left (hg_meas.mul hG₁_meas) _
    _ ≤ ENNReal.ofReal (V * t ^ 2) + ENNReal.ofReal (C_link * ((Real.pi ^ 2 / 4) * R) * t ^ 2) :=
        add_le_add hI1 hI2
    _ = ENNReal.ofReal ((V + C_link * ((Real.pi ^ 2 / 4) * R)) * t ^ 2) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
    _ ≤ ENNReal.ofReal (C * t ^ 2) := by
        apply ENNReal.ofReal_le_ofReal
        dsimp only [C]
        nlinarith [sq_nonneg t]

private lemma euclideanConeChart_tube_vol_bound {core link : ConeSpaceCore}
    {d : ℕ} (hd : 2 ≤ d) {p : core.Carrier} (hp : p ∈ core.Sigma)
    (ch : EuclideanConeChart core d p link)
    (hlink_mfd : IsSphericalConeMfd (d - 1) link)
    (hlink_fin : link.vol Set.univ < ⊤)
    (hlink_tube : link.Sigma.Nonempty →
      ∃ C_link : ℝ, 0 < C_link ∧ ∀ t : ℝ, 0 < t →
        link.vol { ω : link.Carrier | ω ∉ link.Sigma ∧ Metric.infDist ω link.Sigma ≤ t } ≤
          ENNReal.ofReal (C_link * t ^ 2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t →
      core.vol (Metric.ball p (ch.ρ / 4) ∩
        { x : core.Carrier | x ∉ core.Sigma ∧ Metric.infDist x core.Sigma ≤ t }) ≤
        ENNReal.ofReal (C * t ^ 2) := by
  classical
  have : IsFiniteMeasure link.vol := ⟨hlink_fin⟩
  have : IsFiniteMeasure (euclideanConeRadialMeasure d ch.ρ) :=
    euclideanConeRadialMeasure_isFiniteMeasure d ch.hρ_pos
  set R : ℝ := ch.ρ / 4 with hR_def
  have hR_pos : 0 < R := by positivity [ch.hρ_pos]
  set V : ℝ := (link.vol Set.univ).toReal
  have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
  have hV_eq : link.vol Set.univ = ENNReal.ofReal V := (ENNReal.ofReal_toReal hlink_fin.ne).symm
  have hC_link_ex : ∃ C_link : ℝ, 0 ≤ C_link ∧
      (link.Sigma.Nonempty → ∀ s : ℝ, 0 < s →
        link.vol { ω : link.Carrier | ω ∉ link.Sigma ∧ Metric.infDist ω link.Sigma ≤ s } ≤
          ENNReal.ofReal (C_link * s ^ 2)) := by
    by_cases hne : link.Sigma.Nonempty
    · obtain ⟨C_link, hC_pos, hC_bd⟩ := hlink_tube hne
      exact ⟨C_link, hC_pos.le, fun _ => hC_bd⟩
    · exact ⟨0, le_rfl, fun h => (hne h).elim⟩
  obtain ⟨C_link, hC_link_nn, hC_link_bd⟩ := hC_link_ex
  set C₂ : ℝ := if 3 ≤ d then C_link * (Real.pi ^ 2 / (4 * ((d : ℝ) - 2))) * R ^ (d - 2) else 0
  have hC₂_nn : 0 ≤ C₂ := by
    dsimp only [C₂]
    split_ifs with h3
    · have : (0 : ℝ) < (d : ℝ) - 2 := by
        have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast h3
        linarith
      positivity
    · exact le_rfl
  set C : ℝ := V * R ^ (d - 2) + C₂ + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun t ht => ?_⟩
  let B : Set (Set.Ioo (0 : ℝ) ch.ρ × link.Carrier) :=
    { q | q.1.1 < R ∧ q.2 ∉ link.Sigma ∧ q.1.1 * Real.sin (linkSingularAngle link q.2) ≤ t }
  have hB_meas : MeasurableSet B := by
    have h1 : MeasurableSet { q : Set.Ioo (0 : ℝ) ch.ρ × link.Carrier | q.1.1 < R } :=
      (measurable_subtypeVal.comp measurable_fst) isOpen_Iio.measurableSet
    have h2 : MeasurableSet { q : Set.Ioo (0 : ℝ) ch.ρ × link.Carrier | q.2 ∉ link.Sigma } :=
      measurable_snd link.isClosed_Sigma.isOpen_compl.measurableSet
    have hcont : Continuous (fun q : Set.Ioo (0 : ℝ) ch.ρ × link.Carrier =>
        q.1.1 * Real.sin (linkSingularAngle link q.2)) :=
      (continuous_subtypeVal.comp continuous_fst).mul
        (Real.continuous_sin.comp ((continuous_linkSingularAngle link).comp continuous_snd))
    have h3 : MeasurableSet { q : Set.Ioo (0 : ℝ) ch.ρ × link.Carrier |
        q.1.1 * Real.sin (linkSingularAngle link q.2) ≤ t } :=
      measurableSet_le hcont.measurable measurable_const
    exact h1.inter (h2.inter h3)
  have hsub : Metric.ball p R ∩
      { x : core.Carrier | x ∉ core.Sigma ∧ Metric.infDist x core.Sigma ≤ t } ⊆
      Subtype.val '' (ch.toCone.symm '' (Option.some '' B)) := by
    intro x ⟨hx_ball, hx_reg, hx_dist⟩
    have hx_chart : x ∈ Metric.ball p ch.ρ :=
      Metric.ball_subset_ball (by linarith [ch.hρ_pos, hR_def]) hx_ball
    have hne : ch.toCone ⟨x, hx_chart⟩ ≠ none := fun hnone =>
      hx_reg ((ch.sigma_iff ⟨x, hx_chart⟩).mpr (Or.inl hnone))
    obtain ⟨⟨r, ω⟩, hx_eq⟩ := Option.ne_none_iff_exists'.mp hne
    have hx_symm : ch.toCone.symm (some (r, ω)) = ⟨x, hx_chart⟩ := by
      rw [← hx_eq, ch.toCone.symm_apply_apply]
    have hr : r.1 < R := by
      have h := ch.isom ⟨x, hx_chart⟩ ⟨p, Metric.mem_ball_self ch.hρ_pos⟩
      rw [hx_eq, ch.map_apex] at h
      have hd : dist x p < R := Metric.mem_ball.mp hx_ball
      simp only [euclideanConeDist] at h
      linarith
    have hω_reg : ω ∉ link.Sigma := fun hωs =>
      hx_reg ((ch.sigma_iff ⟨x, hx_chart⟩).mpr (Or.inr ⟨(r, ω), hx_eq, hωs⟩))
    have hlem := lemma_2_1_euclidean hp ch r (by linarith [ch.hρ_pos, hR_def]) ω
    have hx_sin : r.1 * Real.sin (linkSingularAngle link ω) ≤ t := by
      rw [hx_symm] at hlem
      linarith
    exact ⟨⟨x, hx_chart⟩, ⟨some (r, ω), ⟨(r, ω), ⟨hr, hω_reg, hx_sin⟩, rfl⟩, hx_symm⟩, rfl⟩
  let G₁ : ℝ → ℝ≥0∞ := (Set.Ioc 0 (min t R)).indicator (fun _ => link.vol Set.univ)
  let G₂ : ℝ → ℝ≥0∞ :=
    if link.Sigma.Nonempty then
      (Set.Ioo t R).indicator (fun x => ENNReal.ofReal (C_link * (Real.pi * t / (2 * x)) ^ 2))
    else 0
  have hG₁_meas : Measurable G₁ := measurable_const.indicator measurableSet_Ioc
  have hG₂_meas : Measurable G₂ := by
    dsimp only [G₂]
    split_ifs
    · refine Measurable.indicator ?_ measurableSet_Ioo
      refine ENNReal.measurable_ofReal.comp ?_
      exact measurable_const.mul ((measurable_const.div (measurable_const.mul measurable_id)).pow_const 2)
    · exact measurable_const
  have hfiber : ∀ r : Set.Ioo (0 : ℝ) ch.ρ,
      link.vol (Prod.mk r ⁻¹' B) ≤ G₁ r.1 + G₂ r.1 := fun r => by
    by_cases hrR : r.1 < R
    · by_cases hrt : r.1 ≤ t
      · have hmem : r.1 ∈ Set.Ioc 0 (min t R) := ⟨r.2.1, le_min hrt hrR.le⟩
        calc link.vol (Prod.mk r ⁻¹' B) ≤ link.vol Set.univ := measure_mono (Set.subset_univ _)
          _ = G₁ r.1 := by simp [G₁, hmem]
          _ ≤ G₁ r.1 + G₂ r.1 := le_self_add
      · push Not at hrt
        by_cases hne : link.Sigma.Nonempty
        · have hsub_f : Prod.mk r ⁻¹' B ⊆
              { ω : link.Carrier | ω ∉ link.Sigma ∧
                Metric.infDist ω link.Sigma ≤ Real.pi * t / (2 * r.1) } := by
            intro ω ⟨_, hω_reg, hsin_le⟩
            refine ⟨hω_reg, ?_⟩
            set θ := linkSingularAngle link ω
            have hθ0 : 0 ≤ θ := linkSingularAngle_nonneg link ω
            have hθ_le : θ ≤ Real.pi / 2 := linkSingularAngle_le_pi_div_two link ω
            have hθ_lt : θ < Real.pi / 2 := by
              by_contra h; push Not at h
              have hθeq : θ = Real.pi / 2 := le_antisymm hθ_le h
              rw [hθeq, Real.sin_pi_div_two, mul_one] at hsin_le
              linarith
            have hθ_eq_inf : θ = Metric.infDist ω link.Sigma := by
              simp only [θ, linkSingularAngle, hne, ↓reduceIte] at hθ_lt ⊢
              exact min_eq_left (by
                by_contra h; push Not at h
                rw [min_eq_right h.le] at hθ_lt
                exact lt_irrefl _ hθ_lt)
            have h2pi : (2 / Real.pi) * θ ≤ Real.sin θ := Real.mul_le_sin hθ0 hθ_le
            have hmul : r.1 * ((2 / Real.pi) * θ) ≤ t :=
              (mul_le_mul_of_nonneg_left h2pi r.2.1.le).trans hsin_le
            rw [← hθ_eq_inf, le_div_iff₀ (by positivity [r.2.1])]
            have hpi : 0 < Real.pi := Real.pi_pos
            have : θ * (2 * r.1) = Real.pi * (r.1 * ((2 / Real.pi) * θ)) := by
              field_simp [hpi.ne']
            nlinarith
          have hs_pos : 0 < Real.pi * t / (2 * r.1) := by positivity [r.2.1]
          have hmem : r.1 ∈ Set.Ioo t R := ⟨hrt, hrR⟩
          calc link.vol (Prod.mk r ⁻¹' B)
              ≤ link.vol { ω | ω ∉ link.Sigma ∧
                  Metric.infDist ω link.Sigma ≤ Real.pi * t / (2 * r.1) } :=
                measure_mono hsub_f
            _ ≤ ENNReal.ofReal (C_link * (Real.pi * t / (2 * r.1)) ^ 2) :=
                hC_link_bd hne _ hs_pos
            _ = G₂ r.1 := by simp [G₂, hne, hmem]
            _ ≤ G₁ r.1 + G₂ r.1 := le_add_self
        · have hempty : Prod.mk r ⁻¹' B = ∅ := by
            ext ω
            simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false, B, Set.mem_ofPred_eq]
            rintro ⟨_, _, hsin_le⟩
            have hθeq : linkSingularAngle link ω = Real.pi / 2 := by
              simp [linkSingularAngle, hne]
            rw [hθeq, Real.sin_pi_div_two, mul_one] at hsin_le
            linarith
          rw [hempty, measure_empty]
          exact zero_le
    · have hempty : Prod.mk r ⁻¹' B = ∅ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false, B, Set.mem_ofPred_eq]
        rintro ⟨hr, _, _⟩
        exact hrR hr
      rw [hempty, measure_empty]
      exact zero_le
  let g : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (x ^ (d - 1))
  have hg_meas : Measurable g :=
    ENNReal.measurable_ofReal.comp (measurable_id.pow_const (d - 1))
  have hI1 : ∫⁻ x in Ioo (0 : ℝ) ch.ρ, g x * G₁ x ∂volume ≤
      ENNReal.ofReal (V * R ^ (d - 2) * t ^ 2) := by
    have hle : ∀ x ∈ Ioo (0 : ℝ) ch.ρ,
        g x * G₁ x ≤ (Set.Ioc 0 (min t R)).indicator
          (fun _ => ENNReal.ofReal (t * R ^ (d - 2)) * ENNReal.ofReal V) x := fun x _ => by
      by_cases hx : x ∈ Set.Ioc 0 (min t R)
      · simp only [G₁, Set.indicator_of_mem hx, g, hV_eq]
        apply mul_le_mul_of_nonneg_right _ zero_le
        apply ENNReal.ofReal_le_ofReal
        have hd_eq : d - 1 = (d - 2) + 1 := by omega
        rw [hd_eq, pow_succ]
        have hx0 : 0 ≤ x := hx.1.le
        have hxt : x ≤ t := hx.2.trans (min_le_left _ _)
        have hxR : x ≤ R := hx.2.trans (min_le_right _ _)
        calc x ^ (d - 2) * x ≤ R ^ (d - 2) * t :=
              mul_le_mul (pow_le_pow_left₀ hx0 hxR _) hxt hx0 (pow_nonneg hR_pos.le _)
          _ = t * R ^ (d - 2) := mul_comm _ _
      · simp [G₁, Set.indicator_of_notMem hx]
    calc ∫⁻ x in Ioo (0 : ℝ) ch.ρ, g x * G₁ x ∂volume
        ≤ ∫⁻ x in Ioo (0 : ℝ) ch.ρ, (Set.Ioc 0 (min t R)).indicator
            (fun _ => ENNReal.ofReal (t * R ^ (d - 2)) * ENNReal.ofReal V) x ∂volume :=
          setLIntegral_mono' measurableSet_Ioo hle
      _ ≤ ∫⁻ x, (Set.Ioc 0 (min t R)).indicator
            (fun _ => ENNReal.ofReal (t * R ^ (d - 2)) * ENNReal.ofReal V) x ∂volume :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (t * R ^ (d - 2)) * ENNReal.ofReal V * volume (Set.Ioc 0 (min t R)) := by
          rw [lintegral_indicator measurableSet_Ioc, setLIntegral_const]
      _ ≤ ENNReal.ofReal (t * R ^ (d - 2)) * ENNReal.ofReal V * ENNReal.ofReal t := by
          rw [Real.volume_Ioc, sub_zero]
          gcongr
          exact min_le_left _ _
      _ = ENNReal.ofReal (V * R ^ (d - 2) * t ^ 2) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  have hI2 : ∫⁻ x in Ioo (0 : ℝ) ch.ρ, g x * G₂ x ∂volume ≤ ENNReal.ofReal (C₂ * t ^ 2) := by
    by_cases hne : link.Sigma.Nonempty
    · have hd3 : 3 ≤ d := by
        by_contra h
        have hd2 : d = 2 := by omega
        subst hd2
        have h1 : link.Sigma = ∅ := hlink_mfd.1
        rw [h1] at hne
        exact hne.ne_empty rfl
      by_cases htR : t < R
      · let f : ℝ → ℝ := fun x =>
          C_link * ((Real.pi * t / (2 * x)) ^ 2 * x ^ (d - 1))
        have hf_cont : ContinuousOn f (Set.Icc t R) := by
          refine continuousOn_const.mul (ContinuousOn.mul ?_ (continuousOn_id.pow _))
          refine ContinuousOn.pow (ContinuousOn.div continuousOn_const
            (continuousOn_const.mul continuousOn_id) fun x hx => ?_) 2
          exact mul_ne_zero two_ne_zero (lt_of_lt_of_le ht hx.1).ne'
        have hf_nn : ∀ x ∈ Set.Ioc t R, 0 ≤ f x := fun x hx => by
          have hx_pos : 0 < x := lt_trans ht hx.1
          dsimp only [f]
          positivity
        have hle_ind : ∀ x ∈ Ioo (0 : ℝ) ch.ρ,
            g x * G₂ x ≤ (Set.Ioc t R).indicator (fun x => ENNReal.ofReal (f x)) x := fun x hx => by
          by_cases hxt : x ∈ Set.Ioo t R
          · have hmem : x ∈ Set.Ioc t R := ⟨hxt.1, hxt.2.le⟩
            simp only [G₂, hne, ↓reduceIte, Set.indicator_of_mem hxt, Set.indicator_of_mem hmem, g]
            rw [← ENNReal.ofReal_mul (pow_nonneg hx.1.le _)]
            apply ENNReal.ofReal_le_ofReal
            dsimp only [f]
            exact le_of_eq (by ring)
          · simp only [G₂, hne, ↓reduceIte, Set.indicator_of_notMem hxt, mul_zero]
            exact zero_le
        have hint : IntegrableOn f (Set.Ioc t R) volume :=
          hf_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
        calc ∫⁻ x in Ioo (0 : ℝ) ch.ρ, g x * G₂ x ∂volume
            ≤ ∫⁻ x in Ioo (0 : ℝ) ch.ρ, (Set.Ioc t R).indicator (fun x => ENNReal.ofReal (f x)) x ∂volume :=
              setLIntegral_mono' measurableSet_Ioo hle_ind
          _ ≤ ∫⁻ x, (Set.Ioc t R).indicator (fun x => ENNReal.ofReal (f x)) x ∂volume :=
              setLIntegral_le_lintegral _ _
          _ = ∫⁻ x in Set.Ioc t R, ENNReal.ofReal (f x) ∂volume :=
              lintegral_indicator measurableSet_Ioc _
          _ = ENNReal.ofReal (∫ x in Set.Ioc t R, f x ∂volume) :=
              (ofReal_integral_eq_lintegral_ofReal hint
                ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall hf_nn))).symm
          _ = ENNReal.ofReal (∫ x in t..R, f x) := by
              rw [intervalIntegral.integral_of_le htR.le]
          _ = ENNReal.ofReal (C_link * ∫ x in t..R, (Real.pi * t / (2 * x)) ^ 2 * x ^ (d - 1)) := by
              dsimp only [f]
              rw [intervalIntegral.integral_const_mul]
          _ ≤ ENNReal.ofReal (C_link * ((Real.pi ^ 2 / (4 * ((d : ℝ) - 2))) * R ^ (d - 2) * t ^ 2)) := by
              apply ENNReal.ofReal_le_ofReal
              exact mul_le_mul_of_nonneg_left
                (euclidean_tube_integral_bound hd3 ht htR.le) hC_link_nn
          _ = ENNReal.ofReal (C₂ * t ^ 2) := by
              simp only [C₂, hd3, ↓reduceIte]
              ring_nf
      · push Not at htR
        have hempty : Set.Ioo t R = ∅ := Set.Ioo_eq_empty (not_lt.mpr htR)
        simp [G₂, hne, hempty]
    · simp [G₂, hne]
  calc core.vol (Metric.ball p R ∩
          { x : core.Carrier | x ∉ core.Sigma ∧ Metric.infDist x core.Sigma ≤ t })
      ≤ core.vol (Subtype.val '' (ch.toCone.symm '' (Option.some '' B))) := measure_mono hsub
    _ = ((euclideanConeRadialMeasure d ch.ρ).prod link.vol) B := ch.vol_cone B hB_meas
    _ = ∫⁻ r, link.vol (Prod.mk r ⁻¹' B) ∂(euclideanConeRadialMeasure d ch.ρ) :=
        Measure.prod_apply hB_meas
    _ ≤ ∫⁻ x in Ioo (0 : ℝ) ch.ρ, g x * (G₁ x + G₂ x) ∂volume := by
        simpa [euclideanConeRadialMeasure, g] using
          lintegral_comap_subtype_Ioo_le ch.ρ hg_meas (hG₁_meas.add hG₂_meas) hfiber
    _ = (∫⁻ x in Ioo (0 : ℝ) ch.ρ, g x * G₁ x ∂volume) +
        (∫⁻ x in Ioo (0 : ℝ) ch.ρ, g x * G₂ x ∂volume) := by
        simp_rw [mul_add]
        exact lintegral_add_left (hg_meas.mul hG₁_meas) _
    _ ≤ ENNReal.ofReal (V * R ^ (d - 2) * t ^ 2) + ENNReal.ofReal (C₂ * t ^ 2) :=
        add_le_add hI1 hI2
    _ = ENNReal.ofReal ((V * R ^ (d - 2) + C₂) * t ^ 2) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
    _ ≤ ENNReal.ofReal (C * t ^ 2) := by
        apply ENNReal.ofReal_le_ofReal
        dsimp only [C]
        nlinarith [sq_nonneg t]

/-- **Lemma 2.2 (spherical induction `(S1_k)` and `(S2_k)`):**
    For every `k ≥ 1` and every compact spherical cone `k`-manifold `core`:
    (S1) `vol(L) < ∞` and `∃ C_L > 0, ∀ t > 0, vol {y ∈ L° | infDist y Σ_L ≤ t} ≤ C_L t²`;
    (S2) `∃ c_L ∈ (0, 1/2], ∀ y ∈ L°, HasGlobalSphericalBall k Σ_L y (c_L * linkSingularAngle core y)`. -/
theorem lemma_2_2_spherical (k : ℕ) (hk : 1 ≤ k) (core : ConeSpaceCore)
    (hcore : IsSphericalConeMfd k core) :
    core.vol Set.univ < ⊤ ∧
    (core.Sigma.Nonempty →
      ∃ C_L : ℝ, 0 < C_L ∧ ∀ t : ℝ, 0 < t →
        core.vol { y : core.Carrier | y ∉ core.Sigma ∧ Metric.infDist y core.Sigma ≤ t } ≤
          ENNReal.ofReal (C_L * t ^ 2)) ∧
    (∃ (c_L : ℝ) (hcL : 0 < c_L), c_L ≤ 1 / 2 ∧
      ∀ (y : core.Carrier) (hy : y ∉ core.Sigma),
        HasGlobalSphericalBall k core.Sigma y (c_L * linkSingularAngle core y)
          (mul_pos hcL (linkSingularAngle_pos core hy))) := by
  induction k generalizing core with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      -- Base case `k = 1`
      rcases hcore with ⟨hSig, hvol, α, hα, hball⟩
      refine ⟨hvol, fun hne => by rw [hSig] at hne; exact (hne.ne_empty rfl).elim, ?_⟩
      set c_L : ℝ := min (1 / 2) (α / (2 * Real.pi))
      have hcL : 0 < c_L := lt_min (by positivity) (by positivity)
      refine ⟨c_L, hcL, min_le_left _ _, fun y hy => ?_⟩
      have hang : linkSingularAngle core y = Real.pi / 2 := by
        simp [linkSingularAngle, hSig]
      have hle : c_L * linkSingularAngle core y ≤ min (Real.pi / 4) (α / 4) := by
        rw [hang]
        apply le_min
        · calc c_L * (Real.pi / 2) ≤ (1 / 2) * (Real.pi / 2) :=
                mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
            _ = Real.pi / 4 := by ring
        · calc c_L * (Real.pi / 2) ≤ (α / (2 * Real.pi)) * (Real.pi / 2) :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
            _ = α / 4 := by field_simp [Real.pi_pos.ne']; ring
      exact hasGlobalSphericalBall_of_ball_subset
        (lt_min (by positivity) (by positivity))
        (mul_pos hcL (linkSingularAngle_pos core hy))
        (hball y) (by simpa using hle)
    | succ k' =>
      -- Inductive step: `k = k' + 2`, link dimension `k' + 1`
      rcases hcore with ⟨hreg, hcone⟩
      -- Choose a cone chart + IH data for every `q : core.Sigma`
      let linkOf (q : core.Sigma) : ConeSpaceCore := (hcone q.1 q.2).choose
      have hlink_mfd (q : core.Sigma) : IsSphericalConeMfd (k' + 1) (linkOf q) :=
        (hcone q.1 q.2).choose_spec.1
      let chOf (q : core.Sigma) : SphericalConeChart core (k' + 2) q.1 (linkOf q) :=
        Classical.choice (hcone q.1 q.2).choose_spec.2
      have hlink_ih (q : core.Sigma) := ih (by omega) (linkOf q) (hlink_mfd q)
      -- Finite subcover of compact `core.Sigma` by `Metric.ball q (ρ_q / 4)`
      have hcover_sig : core.Sigma ⊆ ⋃ q : core.Sigma, Metric.ball q.1 ((chOf q).ρ / 4) := by
        intro q hq
        exact Set.mem_iUnion.mpr ⟨⟨q, hq⟩, Metric.mem_ball_self (by positivity [(chOf ⟨q, hq⟩).hρ_pos])⟩
      obtain ⟨S_fin, hS_cover⟩ := core.isClosed_Sigma.isCompact.elim_finite_subcover
        (fun q : core.Sigma => Metric.ball q.1 ((chOf q).ρ / 4))
        (fun _ => Metric.isOpen_ball) hcover_sig
      let W : Set core.Carrier := ⋃ q ∈ S_fin, Metric.ball q.1 ((chOf q).ρ / 4)
      have hW_open : IsOpen W := isOpen_biUnion fun _ _ => Metric.isOpen_ball
      let K : Set core.Carrier := Wᶜ
      have hK_compact : IsCompact K := hW_open.isClosed_compl.isCompact
      have hK_reg : ∀ y ∈ K, y ∉ core.Sigma := fun y hy hyS => hy (hS_cover hyS)
      -- Choose regular ball data for every `y : K`
      let rOf (y : K) : ℝ := (hreg y.1 (hK_reg y.1 y.2)).choose
      have hrOf_pos (y : K) : 0 < rOf y := (hreg y.1 (hK_reg y.1 y.2)).choose_spec.choose
      have hrOf_vol (y : K) : core.vol (Metric.ball y.1 (rOf y)) < ⊤ :=
        (hreg y.1 (hK_reg y.1 y.2)).choose_spec.choose_spec.2.1
      have hrOf_ball (y : K) : HasGlobalSphericalBall (k' + 2) core.Sigma y.1 (rOf y) (hrOf_pos y) :=
        (hreg y.1 (hK_reg y.1 y.2)).choose_spec.choose_spec.2.2
      -- Finite subcover of compact `K` by `Metric.ball y (r_y / 2)`
      have hcover_K : K ⊆ ⋃ y : K, Metric.ball y.1 (rOf y / 2) := fun y hy =>
        Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (by positivity [hrOf_pos ⟨y, hy⟩])⟩
      obtain ⟨K_fin, hK_cover⟩ := hK_compact.elim_finite_subcover
        (fun y : K => Metric.ball y.1 (rOf y / 2))
        (fun _ => Metric.isOpen_ball) hcover_K
      -- Part 1: `core.vol Set.univ < ⊤`
      have hW_vol_lt : core.vol W < ⊤ := by
        calc core.vol W ≤ ∑ q ∈ S_fin, core.vol (Metric.ball q.1 ((chOf q).ρ / 4)) :=
              measure_biUnion_finset_le _ _
          _ < ⊤ := ENNReal.sum_lt_top.mpr fun q _ =>
              sphericalConeChart_ball_vol_lt_top q.2 (chOf q) (hlink_ih q).1
      have hK_vol_lt : core.vol K < ⊤ := by
        calc core.vol K ≤ core.vol (⋃ y ∈ K_fin, Metric.ball y.1 (rOf y / 2)) :=
              measure_mono hK_cover
          _ ≤ ∑ y ∈ K_fin, core.vol (Metric.ball y.1 (rOf y / 2)) :=
              measure_biUnion_finset_le _ _
          _ < ⊤ := ENNReal.sum_lt_top.mpr fun y _ =>
              lt_of_le_of_lt (measure_mono (Metric.ball_subset_ball (by linarith [hrOf_pos y])))
                (hrOf_vol y)
      have hvol_univ : core.vol Set.univ < ⊤ := by
        have huniv : (Set.univ : Set core.Carrier) = W ∪ K := (Set.union_compl_self W).symm
        rw [huniv]
        exact lt_of_le_of_lt (measure_union_le W K) (ENNReal.add_lt_top.mpr ⟨hW_vol_lt, hK_vol_lt⟩)
      -- Part 2: Quadratic tube volume bound when `core.Sigma.Nonempty`
      have htube : core.Sigma.Nonempty →
          ∃ C_L : ℝ, 0 < C_L ∧ ∀ t : ℝ, 0 < t →
            core.vol { y : core.Carrier | y ∉ core.Sigma ∧ Metric.infDist y core.Sigma ≤ t } ≤
              ENNReal.ofReal (C_L * t ^ 2) := fun hne => by
        obtain ⟨t₀, ht₀_pos, ht₀_le⟩ :=
          exists_pos_infDist_on_compact hK_compact core.isClosed_Sigma hne hK_reg
        have hchart_tube (q : core.Sigma) :=
          sphericalConeChart_tube_vol_bound q.2 (chOf q) (hlink_mfd q)
            (hlink_ih q).1 (hlink_ih q).2.1
        let Cq (q : core.Sigma) : ℝ := (hchart_tube q).choose
        have hCq_pos (q : core.Sigma) : 0 < Cq q := (hchart_tube q).choose_spec.1
        have hCq_bd (q : core.Sigma) := (hchart_tube q).choose_spec.2
        set C_sum : ℝ := ∑ q ∈ S_fin, Cq q
        have hC_sum_nn : 0 ≤ C_sum := Finset.sum_nonneg fun q _ => (hCq_pos q).le
        set V_tot : ℝ := (core.vol Set.univ).toReal
        have hV_tot_nn : 0 ≤ V_tot := ENNReal.toReal_nonneg
        set C_L : ℝ := max C_sum (V_tot / t₀ ^ 2) + 1
        have hCL_pos : 0 < C_L := by positivity
        refine ⟨C_L, hCL_pos, fun t ht => ?_⟩
        by_cases htt₀ : t < t₀
        · have hsub_W : { y : core.Carrier | y ∉ core.Sigma ∧ Metric.infDist y core.Sigma ≤ t } ⊆
              ⋃ q ∈ S_fin, (Metric.ball q.1 ((chOf q).ρ / 4) ∩
                { y : core.Carrier | y ∉ core.Sigma ∧ Metric.infDist y core.Sigma ≤ t }) := by
            intro y hy
            have hyW : y ∈ W := by
              by_contra hyK
              have hge := ht₀_le y hyK
              linarith [hy.2]
            rcases Set.mem_iUnion₂.mp hyW with ⟨q, hq, hyq⟩
            exact Set.mem_iUnion₂.mpr ⟨q, hq, hyq, hy⟩
          calc core.vol { y | y ∉ core.Sigma ∧ Metric.infDist y core.Sigma ≤ t }
              ≤ core.vol (⋃ q ∈ S_fin, (Metric.ball q.1 ((chOf q).ρ / 4) ∩
                  { y | y ∉ core.Sigma ∧ Metric.infDist y core.Sigma ≤ t })) := measure_mono hsub_W
            _ ≤ ∑ q ∈ S_fin, core.vol (Metric.ball q.1 ((chOf q).ρ / 4) ∩
                  { y | y ∉ core.Sigma ∧ Metric.infDist y core.Sigma ≤ t }) :=
                measure_biUnion_finset_le _ _
            _ ≤ ∑ q ∈ S_fin, ENNReal.ofReal (Cq q * t ^ 2) :=
                Finset.sum_le_sum fun q _ => hCq_bd q t ht
            _ = ENNReal.ofReal (∑ q ∈ S_fin, Cq q * t ^ 2) :=
                (ENNReal.ofReal_sum_of_nonneg fun q _ => mul_nonneg (hCq_pos q).le (sq_nonneg t)).symm
            _ = ENNReal.ofReal (C_sum * t ^ 2) := by rw [← Finset.sum_mul]
            _ ≤ ENNReal.ofReal (C_L * t ^ 2) := by
                apply ENNReal.ofReal_le_ofReal
                apply mul_le_mul_of_nonneg_right _ (sq_nonneg t)
                exact (le_max_left _ _).trans (by linarith)
        · push Not at htt₀
          calc core.vol { y | y ∉ core.Sigma ∧ Metric.infDist y core.Sigma ≤ t }
              ≤ core.vol Set.univ := measure_mono (Set.subset_univ _)
            _ = ENNReal.ofReal V_tot := (ENNReal.ofReal_toReal hvol_univ.ne).symm
            _ ≤ ENNReal.ofReal (C_L * t ^ 2) := by
                apply ENNReal.ofReal_le_ofReal
                have h1 : V_tot = (V_tot / t₀ ^ 2) * t₀ ^ 2 := by
                  field_simp [ht₀_pos.ne']
                have h2 : (V_tot / t₀ ^ 2) * t₀ ^ 2 ≤ (V_tot / t₀ ^ 2) * t ^ 2 :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht₀_pos.le htt₀ 2) (by positivity)
                have h3 : V_tot / t₀ ^ 2 ≤ C_L := (le_max_right _ _).trans (by linarith)
                nlinarith [sq_nonneg t]
      -- Part 3: Global spherical ball `(S2)`
      obtain ⟨δ_K, hδ_K_pos, hδ_K_le⟩ :=
        exists_pos_le_finset K_fin (fun y => rOf y / 2) fun y _ => by positivity [hrOf_pos y]
      let c_link_of (q : core.Sigma) : ℝ := (hlink_ih q).2.2.choose
      have hc_link_pos (q : core.Sigma) : 0 < c_link_of q := (hlink_ih q).2.2.choose_spec.choose
      have hc_link_le (q : core.Sigma) : c_link_of q ≤ 1 / 2 :=
        (hlink_ih q).2.2.choose_spec.choose_spec.1
      have hc_link_ball (q : core.Sigma) :=
        (hlink_ih q).2.2.choose_spec.choose_spec.2
      obtain ⟨c_W, hc_W_pos, hc_W_le⟩ :=
        exists_pos_le_finset S_fin (fun q => (2 / Real.pi) * c_link_of q)
          fun q _ => mul_pos (by positivity) (hc_link_pos q)
      set c_L : ℝ := min (1 / 2) (min c_W (2 * δ_K / Real.pi))
      have hcL_pos : 0 < c_L := lt_min (by positivity) (lt_min hc_W_pos (by positivity))
      refine ⟨hvol_univ, htube, c_L, hcL_pos, min_le_left _ _, fun y hy => ?_⟩
      by_cases hyW : y ∈ W
      · rcases Set.mem_iUnion₂.mp hyW with ⟨q, hq, hyq⟩
        have hbig := hasGlobalSphericalBall_of_sphericalConeChart q.2 (chOf q)
          (hc_link_pos q) (hc_link_le q) (hc_link_ball q) hyq hy
        have hle : c_L * linkSingularAngle core y ≤
            (2 / Real.pi) * c_link_of q * linkSingularAngle core y := by
          apply mul_le_mul_of_nonneg_right _ (linkSingularAngle_nonneg core y)
          exact ((min_le_right _ _).trans (min_le_left _ _)).trans (hc_W_le q hq)
        exact hasGlobalSphericalBall_of_ball_subset
          (mul_pos (mul_pos (by positivity) (hc_link_pos q)) (linkSingularAngle_pos core hy))
          (mul_pos hcL_pos (linkSingularAngle_pos core hy))
          hbig (by simpa using hle)
      · have hyK : y ∈ K := hyW
        rcases Set.mem_iUnion₂.mp (hK_cover hyK) with ⟨y₀, hy₀, hy_ball⟩
        have hrad_le : c_L * linkSingularAngle core y ≤ δ_K := by
          calc c_L * linkSingularAngle core y
              ≤ (2 * δ_K / Real.pi) * (Real.pi / 2) :=
                mul_le_mul ((min_le_right _ _).trans (min_le_right _ _))
                  (linkSingularAngle_le_pi_div_two core y)
                  (linkSingularAngle_nonneg core y) (by positivity)
            _ = δ_K := by field_simp [Real.pi_pos.ne']
        have hdist_le : dist y y₀.1 + c_L * linkSingularAngle core y ≤ rOf y₀ := by
          have hd : dist y y₀.1 < rOf y₀ / 2 := Metric.mem_ball.mp hy_ball
          have hdk : δ_K ≤ rOf y₀ / 2 := hδ_K_le y₀ hy₀
          linarith
        exact hasGlobalSphericalBall_of_ball_subset (hrOf_pos y₀)
          (mul_pos hcL_pos (linkSingularAngle_pos core hy))
          (hrOf_ball y₀) hdist_le

/-- **Lemma 2.2(a) & (b) for a flat cone `d`-manifold `(M, Σ)` (`d ≥ 2`, `Σ ≠ ∅`):**
    (a) `volM(M) < ∞` and `∃ C₁ > 0, ∀ t > 0, volM {x ∈ M° | infDist x Σ ≤ t} ≤ C₁ t²`;
    (b) `∃ c₀ ∈ (0, 1/2], ∀ x ∈ M°, HasGlobalEuclideanBall d Σ x (c₀ * infDist x Σ)`. -/
theorem lemma_2_2_flat {d : ℕ} {hd : 2 ≤ d} (M : FlatConeMfd d hd)
    (hne : M.core.Sigma.Nonempty) :
    M.core.vol Set.univ < ⊤ ∧
    (∃ C₁ : ℝ, 0 < C₁ ∧ ∀ t : ℝ, 0 < t →
      M.core.vol { x : M.core.Carrier | x ∉ M.core.Sigma ∧ Metric.infDist x M.core.Sigma ≤ t } ≤
        ENNReal.ofReal (C₁ * t ^ 2)) ∧
    (∃ (c₀ : ℝ) (hc₀ : 0 < c₀), c₀ ≤ 1 / 2 ∧
      ∀ (x : M.core.Carrier) (hx : x ∉ M.core.Sigma),
        HasGlobalEuclideanBall d M.core.Sigma x (c₀ * Metric.infDist x M.core.Sigma)
          (mul_pos hc₀ (by
            rcases lt_or_eq_of_le (Metric.infDist_nonneg (x := x) (s := M.core.Sigma)) with h | h
            · exact h
            · exfalso
              have hmem := (Metric.mem_closure_iff_infDist_zero hne).mpr h.symm
              rw [M.core.isClosed_Sigma.closure_eq] at hmem
              exact hx hmem))) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  -- Choose cone charts + `lemma_2_2_spherical (k + 1)` for every `p : M.core.Sigma`
  let linkOf (p : M.core.Sigma) : ConeSpaceCore := (M.coneAt p.1 p.2).choose
  have hlink_mfd (p : M.core.Sigma) : IsSphericalConeMfd (k + 1) (linkOf p) :=
    (M.coneAt p.1 p.2).choose_spec.1
  let chOf (p : M.core.Sigma) : EuclideanConeChart M.core (k + 2) p.1 (linkOf p) :=
    Classical.choice (M.coneAt p.1 p.2).choose_spec.2
  have hlink_lem (p : M.core.Sigma) := lemma_2_2_spherical (k + 1) (by omega) (linkOf p) (hlink_mfd p)
  -- Finite subcover of compact `M.core.Sigma` by `Metric.ball p (ρ_p / 4)`
  have hcover_sig : M.core.Sigma ⊆ ⋃ p : M.core.Sigma, Metric.ball p.1 ((chOf p).ρ / 4) := fun p hp =>
    Set.mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self (by positivity [(chOf ⟨p, hp⟩).hρ_pos])⟩
  obtain ⟨S_fin, hS_cover⟩ := M.core.isClosed_Sigma.isCompact.elim_finite_subcover
    (fun p : M.core.Sigma => Metric.ball p.1 ((chOf p).ρ / 4))
    (fun _ => Metric.isOpen_ball) hcover_sig
  let W : Set M.core.Carrier := ⋃ p ∈ S_fin, Metric.ball p.1 ((chOf p).ρ / 4)
  have hW_open : IsOpen W := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  let K : Set M.core.Carrier := Wᶜ
  have hK_compact : IsCompact K := hW_open.isClosed_compl.isCompact
  have hK_reg : ∀ x ∈ K, x ∉ M.core.Sigma := fun x hx hxS => hx (hS_cover hxS)
  -- For each `x : K`, get a flat chart, finite-volume ball, and global Euclidean ball
  have hreg_ball (x : K) : ∃ (r : ℝ) (hr : 0 < r),
      M.core.vol (Metric.ball x.1 r) < ⊤ ∧
      HasGlobalEuclideanBall (k + 2) M.core.Sigma x.1 r hr := by
    obtain ⟨c, hc, hx_src⟩ := M.oriented_atlas.1 x.1 (hK_reg x.1 x.2)
    obtain ⟨r, hr, hsub, himg, hball⟩ := hasGlobalEuclideanBall_of_flatChart c hx_src
    have hvol_lt : M.core.vol (Metric.ball x.1 r) < ⊤ := by
      rw [M.vol_chart c hc (Metric.ball x.1 r) Metric.isOpen_ball.measurableSet hsub]
      exact lt_of_le_of_lt (measure_mono himg) measure_ball_lt_top
    exact ⟨r, hr, hvol_lt, hball⟩
  let rOf (x : K) : ℝ := (hreg_ball x).choose
  have hrOf_pos (x : K) : 0 < rOf x := (hreg_ball x).choose_spec.choose
  have hrOf_vol (x : K) : M.core.vol (Metric.ball x.1 (rOf x)) < ⊤ :=
    (hreg_ball x).choose_spec.choose_spec.1
  have hrOf_ball (x : K) : HasGlobalEuclideanBall (k + 2) M.core.Sigma x.1 (rOf x) (hrOf_pos x) :=
    (hreg_ball x).choose_spec.choose_spec.2
  have hcover_K : K ⊆ ⋃ x : K, Metric.ball x.1 (rOf x / 2) := fun x hx =>
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (by positivity [hrOf_pos ⟨x, hx⟩])⟩
  obtain ⟨K_fin, hK_cover⟩ := hK_compact.elim_finite_subcover
    (fun x : K => Metric.ball x.1 (rOf x / 2))
    (fun _ => Metric.isOpen_ball) hcover_K
  -- Part 1: `M.core.vol Set.univ < ⊤`
  have hW_vol_lt : M.core.vol W < ⊤ := by
    calc M.core.vol W ≤ ∑ p ∈ S_fin, M.core.vol (Metric.ball p.1 ((chOf p).ρ / 4)) :=
          measure_biUnion_finset_le _ _
      _ < ⊤ := ENNReal.sum_lt_top.mpr fun p _ =>
          euclideanConeChart_ball_vol_lt_top p.2 (chOf p) (hlink_lem p).1
  have hK_vol_lt : M.core.vol K < ⊤ := by
    calc M.core.vol K ≤ M.core.vol (⋃ x ∈ K_fin, Metric.ball x.1 (rOf x / 2)) :=
          measure_mono hK_cover
      _ ≤ ∑ x ∈ K_fin, M.core.vol (Metric.ball x.1 (rOf x / 2)) :=
          measure_biUnion_finset_le _ _
      _ < ⊤ := ENNReal.sum_lt_top.mpr fun x _ =>
          lt_of_le_of_lt (measure_mono (Metric.ball_subset_ball (by linarith [hrOf_pos x])))
            (hrOf_vol x)
  have hvol_univ : M.core.vol Set.univ < ⊤ := by
    have huniv : (Set.univ : Set M.core.Carrier) = W ∪ K := (Set.union_compl_self W).symm
    rw [huniv]
    exact lt_of_le_of_lt (measure_union_le W K) (ENNReal.add_lt_top.mpr ⟨hW_vol_lt, hK_vol_lt⟩)
  -- Part 2: Quadratic tube volume bound
  obtain ⟨t₀, ht₀_pos, ht₀_le⟩ :=
    exists_pos_infDist_on_compact hK_compact M.core.isClosed_Sigma hne hK_reg
  have hchart_tube (p : M.core.Sigma) :=
    euclideanConeChart_tube_vol_bound (d := k + 2) (by omega) p.2 (chOf p)
      (hlink_mfd p) (hlink_lem p).1 (hlink_lem p).2.1
  let Cp (p : M.core.Sigma) : ℝ := (hchart_tube p).choose
  have hCp_pos (p : M.core.Sigma) : 0 < Cp p := (hchart_tube p).choose_spec.1
  have hCp_bd (p : M.core.Sigma) := (hchart_tube p).choose_spec.2
  set C_sum : ℝ := ∑ p ∈ S_fin, Cp p
  have hC_sum_nn : 0 ≤ C_sum := Finset.sum_nonneg fun p _ => (hCp_pos p).le
  set V_tot : ℝ := (M.core.vol Set.univ).toReal
  have hV_tot_nn : 0 ≤ V_tot := ENNReal.toReal_nonneg
  set C₁ : ℝ := max C_sum (V_tot / t₀ ^ 2) + 1
  have hC₁_pos : 0 < C₁ := by positivity
  have htube : ∀ t : ℝ, 0 < t →
      M.core.vol { x : M.core.Carrier | x ∉ M.core.Sigma ∧ Metric.infDist x M.core.Sigma ≤ t } ≤
        ENNReal.ofReal (C₁ * t ^ 2) := fun t ht => by
    by_cases htt₀ : t < t₀
    · have hsub_W : { x : M.core.Carrier | x ∉ M.core.Sigma ∧ Metric.infDist x M.core.Sigma ≤ t } ⊆
          ⋃ p ∈ S_fin, (Metric.ball p.1 ((chOf p).ρ / 4) ∩
            { x : M.core.Carrier | x ∉ M.core.Sigma ∧ Metric.infDist x M.core.Sigma ≤ t }) := by
        intro x hx
        have hxW : x ∈ W := by
          by_contra hxK
          have hge := ht₀_le x hxK
          linarith [hx.2]
        rcases Set.mem_iUnion₂.mp hxW with ⟨p, hp, hxp⟩
        exact Set.mem_iUnion₂.mpr ⟨p, hp, hxp, hx⟩
      calc M.core.vol { x | x ∉ M.core.Sigma ∧ Metric.infDist x M.core.Sigma ≤ t }
          ≤ M.core.vol (⋃ p ∈ S_fin, (Metric.ball p.1 ((chOf p).ρ / 4) ∩
              { x | x ∉ M.core.Sigma ∧ Metric.infDist x M.core.Sigma ≤ t })) := measure_mono hsub_W
        _ ≤ ∑ p ∈ S_fin, M.core.vol (Metric.ball p.1 ((chOf p).ρ / 4) ∩
              { x | x ∉ M.core.Sigma ∧ Metric.infDist x M.core.Sigma ≤ t }) :=
            measure_biUnion_finset_le _ _
        _ ≤ ∑ p ∈ S_fin, ENNReal.ofReal (Cp p * t ^ 2) :=
            Finset.sum_le_sum fun p _ => hCp_bd p t ht
        _ = ENNReal.ofReal (∑ p ∈ S_fin, Cp p * t ^ 2) :=
            (ENNReal.ofReal_sum_of_nonneg fun p _ => mul_nonneg (hCp_pos p).le (sq_nonneg t)).symm
        _ = ENNReal.ofReal (C_sum * t ^ 2) := by rw [← Finset.sum_mul]
        _ ≤ ENNReal.ofReal (C₁ * t ^ 2) := by
            apply ENNReal.ofReal_le_ofReal
            apply mul_le_mul_of_nonneg_right _ (sq_nonneg t)
            exact (le_max_left _ _).trans (by linarith)
    · push Not at htt₀
      calc M.core.vol { x | x ∉ M.core.Sigma ∧ Metric.infDist x M.core.Sigma ≤ t }
          ≤ M.core.vol Set.univ := measure_mono (Set.subset_univ _)
        _ = ENNReal.ofReal V_tot := (ENNReal.ofReal_toReal hvol_univ.ne).symm
        _ ≤ ENNReal.ofReal (C₁ * t ^ 2) := by
            apply ENNReal.ofReal_le_ofReal
            have h1 : V_tot = (V_tot / t₀ ^ 2) * t₀ ^ 2 := by
              field_simp [ht₀_pos.ne']
            have h2 : (V_tot / t₀ ^ 2) * t₀ ^ 2 ≤ (V_tot / t₀ ^ 2) * t ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht₀_pos.le htt₀ 2) (by positivity)
            have h3 : V_tot / t₀ ^ 2 ≤ C₁ := (le_max_right _ _).trans (by linarith)
            nlinarith [sq_nonneg t]
  -- Part 3: Global Euclidean ball `HasGlobalEuclideanBall (k + 2)`
  obtain ⟨δ_K, hδ_K_pos, hδ_K_le⟩ :=
    exists_pos_le_finset K_fin (fun x => rOf x / 2) fun x _ => by positivity [hrOf_pos x]
  obtain ⟨D, hD_pos, hD_ge⟩ := exists_pos_ge_infDist_on_compact M.core.Sigma
  let c_link_of (p : M.core.Sigma) : ℝ := (hlink_lem p).2.2.choose
  have hc_link_pos (p : M.core.Sigma) : 0 < c_link_of p := (hlink_lem p).2.2.choose_spec.choose
  have hc_link_le (p : M.core.Sigma) : c_link_of p ≤ 1 / 2 :=
    (hlink_lem p).2.2.choose_spec.choose_spec.1
  have hc_link_ball (p : M.core.Sigma) :=
    (hlink_lem p).2.2.choose_spec.choose_spec.2
  obtain ⟨c_W, hc_W_pos, hc_W_le⟩ :=
    exists_pos_le_finset S_fin c_link_of fun p _ => hc_link_pos p
  set c₀ : ℝ := min (1 / 2) (min c_W (δ_K / D))
  have hc₀_pos : 0 < c₀ := lt_min (by positivity) (lt_min hc_W_pos (by positivity))
  refine ⟨hvol_univ, ⟨C₁, hC₁_pos, htube⟩, c₀, hc₀_pos, min_le_left _ _, fun x hx => ?_⟩
  have hinf_pos : 0 < Metric.infDist x M.core.Sigma := by
    rcases lt_or_eq_of_le (Metric.infDist_nonneg (x := x) (s := M.core.Sigma)) with h | h
    · exact h
    · exfalso
      have hmem := (Metric.mem_closure_iff_infDist_zero hne).mpr h.symm
      rw [M.core.isClosed_Sigma.closure_eq] at hmem
      exact hx hmem
  by_cases hxW : x ∈ W
  · rcases Set.mem_iUnion₂.mp hxW with ⟨p, hp, hxp⟩
    have hbig := hasGlobalEuclideanBall_of_euclideanConeChart p.2 (chOf p)
      (hc_link_pos p) (hc_link_le p) (hc_link_ball p) hxp hx hinf_pos
    have hle : c₀ * Metric.infDist x M.core.Sigma ≤ c_link_of p * Metric.infDist x M.core.Sigma := by
      apply mul_le_mul_of_nonneg_right _ hinf_pos.le
      exact ((min_le_right _ _).trans (min_le_left _ _)).trans (hc_W_le p hp)
    exact hasGlobalEuclideanBall_of_ball_subset
      (mul_pos (hc_link_pos p) hinf_pos) (mul_pos hc₀_pos hinf_pos) hbig (by simpa using hle)
  · have hxK : x ∈ K := hxW
    rcases Set.mem_iUnion₂.mp (hK_cover hxK) with ⟨x₀, hx₀, hx_ball⟩
    have hrad_le : c₀ * Metric.infDist x M.core.Sigma ≤ δ_K := by
      calc c₀ * Metric.infDist x M.core.Sigma
          ≤ (δ_K / D) * D := mul_le_mul ((min_le_right _ _).trans (min_le_right _ _))
              (hD_ge x) hinf_pos.le (by positivity)
        _ = δ_K := div_mul_cancel₀ _ hD_pos.ne'
    have hdist_le : dist x x₀.1 + c₀ * Metric.infDist x M.core.Sigma ≤ rOf x₀ := by
      have hd : dist x x₀.1 < rOf x₀ / 2 := Metric.mem_ball.mp hx_ball
      have hdk : δ_K ≤ rOf x₀ / 2 := hδ_K_le x₀ hx₀
      linarith
    exact hasGlobalEuclideanBall_of_ball_subset (hrOf_pos x₀) (mul_pos hc₀_pos hinf_pos)
      (hrOf_ball x₀) hdist_le

/-! ### A common radius for smooth and singular compact spaces

When there are no singular points a finite atlas gives a uniform radius.
Setting the scale to one in that case keeps the estimates below literal
and leaves the regular part, flow and fundamental group unchanged. -/
section Radius
variable {X : Type*} [MetricSpace X]

noncomputable def regularScale (x : X) (s : Set X) : ℝ := by
  classical
  exact if s.Nonempty then Metric.infDist x s else 1

theorem regularScale_nonneg {x : X} {s : Set X} : 0 ≤ regularScale x s := by
  unfold regularScale; split_ifs
  · exact Metric.infDist_nonneg
  · exact zero_le_one

theorem regularScale_zero_of_mem {x : X} {s : Set X} (h : x ∈ s) :
    regularScale x s = 0 := by
  rw [regularScale, if_pos (show s.Nonempty from ⟨x,h⟩), Metric.infDist_zero_of_mem h]

theorem mem_closure_of_regularScale_zero {x : X} {s : Set X} (h : regularScale x s = 0) :
    x ∈ closure s := by
  unfold regularScale at h
  split_ifs at h with hs
  · exact (Metric.mem_closure_iff_infDist_zero hs).mpr h
  · exact absurd h one_ne_zero

theorem regularScale_pos {x : X} {s : Set X} (hs : IsClosed s) (hx : x ∉ s) :
    0 < regularScale x s := by
  exact lt_of_le_of_ne regularScale_nonneg fun h =>
    hx (hs.closure_eq ▸ mem_closure_of_regularScale_zero h.symm)

theorem regularScale_le_regularScale_add_dist {x y : X} {s : Set X} :
    regularScale x s ≤ regularScale y s + dist x y := by
  unfold regularScale; split_ifs
  · exact Metric.infDist_le_infDist_add_dist
  · exact le_add_of_nonneg_right dist_nonneg

theorem lipschitz_regularScale_pt (s : Set X) : LipschitzWith 1 (fun x => regularScale x s) := by
  by_cases hs : s.Nonempty
  · simpa only [regularScale, if_pos hs] using Metric.lipschitz_infDist_pt s
  · simp only [regularScale, if_neg hs]
    intro x y
    simp

theorem continuous_regularScale_pt (s : Set X) : Continuous (fun x => regularScale x s) :=
  (lipschitz_regularScale_pt s).continuous

end Radius

/-- The geometric data needed for the analytic proof, including the smooth case. -/
def FlatBounds {d : ℕ} {hd : 2 ≤ d} (M : FlatConeMfd d hd) : Prop :=
  M.core.vol Set.univ < ⊤ ∧
  (∃ C₁ : ℝ, 0 < C₁ ∧ ∀ t : ℝ, 0 < t →
    M.core.vol { x : M.core.Carrier | x ∉ M.core.Sigma ∧ regularScale x M.core.Sigma ≤ t } ≤
      ENNReal.ofReal (C₁ * t ^ 2)) ∧
  (∃ (c₀ : ℝ) (hc₀ : 0 < c₀), c₀ ≤ 1 / 2 ∧
    ∀ (x : M.core.Carrier) (hx : x ∉ M.core.Sigma),
      HasGlobalEuclideanBall d M.core.Sigma x (c₀ * regularScale x M.core.Sigma)
        (mul_pos hc₀ (regularScale_pos M.core.isClosed_Sigma hx)))

theorem flatBounds {d : ℕ} {hd : 2 ≤ d} (M : FlatConeMfd d hd) : FlatBounds M := by
  by_cases h : M.core.Sigma.Nonempty
  · simpa only [FlatBounds, regularScale, if_pos h] using lemma_2_2_flat M h
  have hreg (x : M.core.Carrier) : x ∉ M.core.Sigma := fun hx => h ⟨x,hx⟩
  have hball (x : M.core.Carrier) : ∃ (r : ℝ) (hr : 0 < r),
      M.core.vol (Metric.ball x r) < ⊤ ∧ HasGlobalEuclideanBall d M.core.Sigma x r hr := by
    obtain ⟨c,hc,hx⟩ := M.oriented_atlas.1 x (hreg x)
    obtain ⟨r,hr,hsub,himg,hb⟩ := hasGlobalEuclideanBall_of_flatChart c hx
    refine ⟨r,hr,?_,hb⟩
    rw [M.vol_chart c hc _ Metric.isOpen_ball.measurableSet hsub]
    exact lt_of_le_of_lt (measure_mono himg) measure_ball_lt_top
  choose r hr hv hb using hball
  have hc : (Set.univ : Set M.core.Carrier) ⊆ ⋃ x, Metric.ball x (r x / 2) :=
    fun x _ => Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (half_pos (hr x))⟩
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover _ (fun _ => Metric.isOpen_ball) hc
  have hvol : M.core.vol Set.univ < ⊤ := by
    refine lt_of_le_of_lt (measure_mono hS) ?_
    refine lt_of_le_of_lt (measure_biUnion_finset_le _ _) (ENNReal.sum_lt_top.mpr ?_)
    intro x _
    exact lt_of_le_of_lt (measure_mono (Metric.ball_subset_ball (half_le_self (hr x).le))) (hv x)
  obtain ⟨δ,hδ,hs⟩ := exists_pos_le_finset S (fun x => r x / 2) (fun x _ => half_pos (hr x))
  let V := (M.core.vol Set.univ).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  let c := min (1/2:ℝ) δ
  have hcpos : 0 < c := lt_min (by norm_num) hδ
  refine ⟨hvol,⟨V+1,by positivity,?_⟩, c,hcpos,min_le_left _ _,?_⟩
  · intro t ht
    by_cases ht1 : 1 ≤ t
    · refine le_trans (measure_mono (Set.subset_univ _)) ?_
      calc M.core.vol Set.univ = ENNReal.ofReal V := (ENNReal.ofReal_toReal hvol.ne).symm
        _ ≤ _ := ENNReal.ofReal_le_ofReal (by
          nlinarith [mul_nonneg hV (show 0 ≤ t^2-1 by nlinarith)])
    · have hz : {x : M.core.Carrier | x ∉ M.core.Sigma ∧ regularScale x M.core.Sigma ≤ t} = ∅ := by
        ext x; simp [regularScale, h, ht1]
      rw [hz, measure_empty]; exact bot_le
  · intro x hx
    obtain ⟨z,hz,hxz⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ x))
    apply hasGlobalEuclideanBall_of_ball_subset (hr z) _ (hb z)
    rw [regularScale, if_neg h, mul_one]
    have hl := hs z hz
    have hc' : c ≤ δ := min_le_right _ _
    linarith [Metric.mem_ball.mp hxz]


end ConeMetricDefs

end PolyhedralBilliards

end
