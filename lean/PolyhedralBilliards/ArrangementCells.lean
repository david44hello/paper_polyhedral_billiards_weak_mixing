-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.Defs
public import PolyhedralBilliards.ConeMetric
public import PolyhedralBilliards.BilliardFlow
public import PolyhedralBilliards.HeronDouble
public import PolyhedralBilliards.PathMetricCompletion

/-!
# Finite Hyperplane / Great-Sphere Arrangements, Conical Scaling, and Regular Boundary Geometry

Avoids heavy simplicial-complex topology completely by working directly with finite hyperplane and
great-hypersphere arrangement sign cells:
1. `ProperSphericalDomain k`: nonempty connected regular-open proper subset of `ArcSphere k`
   compatible with a finite great-hypersphere arrangement.
2. Simplex hyperplane extraction: every `Q : BoundedPolytope d hd` yields a finite deduplicated
   hyperplane arrangement whose open sign cells lie either inside `interior Q.carrier` or disjoint
   from `Q.carrier`.
3. Path-connectedness of complements of codimension-`≥ 2` intersections in `ℝ^d` (`d ≥ 2`) and
   `S^k` (`k ≥ 2`), yielding regular boundary points on a unique hyperplane.
4. Exact local conical decomposition at every frontier point (both Euclidean and spherical),
   splitting `B(x, 2 ρ_x) ∩ U` into finitely many disjoint `ProperSphericalDomain` cones.
5. Open-hemisphere uniqueness, open-suspension equivalence, ambient facet-normal coincidence, and
   nonemptiness of the singular locus `Σ` for every bounded Euclidean polytope (`d ≥ 2`).
-/

@[expose] public section

namespace PolyhedralBilliards

open scoped BigOperators InnerProductSpace ENNReal Topology Classical Pointwise
open Set Metric Filter MeasureTheory

/-! ## Section 1: Proper Spherical Polyhedral Domains & Open Hemispheres -/

/-- A proper spherical polyhedral domain in `S^k` (`k ≥ 1`): nonempty, connected, open,
    `U ≠ univ`, regular-open (`interior (closure U) = U`), and compatible with a finite
    great-hypersphere arrangement `{ hyp i ^⊥ ∩ S^k }`. -/
structure ProperSphericalDomain (k : ℕ) where
  U : Set (ArcSphere k)
  isOpen_U : IsOpen U
  nonempty_U : U.Nonempty
  isConnected_U : IsConnected U
  ne_univ : U ≠ Set.univ
  regular_open : interior (closure U) = U
  m : ℕ
  hyp : Fin m → EuclideanVec (k + 1)
  hyp_unit : ∀ i, ‖hyp i‖ = 1
  cell_compat : ∀ (σ : Fin m → Bool),
    let C : Set (ArcSphere k) := { u | ∀ i, if σ i then ⟪hyp i, u.toSphere.1⟫_ℝ < 0 else 0 < ⟪hyp i, u.toSphere.1⟫_ℝ }
    C ⊆ U ∨ Disjoint C U

/-- Convert `D : ProperSphericalDomain k` into an `OpenDomain (sphereAmbient k)`. -/
def ProperSphericalDomain.toOpenDomain {k : ℕ} (D : ProperSphericalDomain k) :
    OpenDomain (sphereAmbient k) where
  U := D.U
  isOpen_U := D.isOpen_U
  isConnected_U := D.isConnected_U
  segSymm := sphereAmbient_segSymm k
  segSubseg := sphereAmbient_segSubseg k

/-- `U ⊆ S^k` is an open hemisphere `{ u ∈ S^k | ⟪n, u⟫ < 0 }` with outward unit normal `n`. -/
def IsOpenHemisphere {k : ℕ} (U : Set (ArcSphere k)) : Prop :=
  ∃ n : EuclideanVec (k + 1), ‖n‖ = 1 ∧ U = { u : ArcSphere k | ⟪n, u.toSphere.1⟫_ℝ < 0 }

/-- Uniqueness of the outward unit normal of an open hemisphere in `S^k` (`k ≥ 1`). -/
lemma isOpenHemisphere_unique_normal {k : ℕ} (hk : 1 ≤ k) {n₁ n₂ : EuclideanVec (k + 1)}
    (hn₁ : ‖n₁‖ = 1) (hn₂ : ‖n₂‖ = 1)
    (heq : { u : ArcSphere k | ⟪n₁, u.toSphere.1⟫_ℝ < 0 } =
           { u : ArcSphere k | ⟪n₂, u.toSphere.1⟫_ℝ < 0 }) :
    n₁ = n₂ := by
  have hiff : ∀ v : EuclideanVec (k + 1), ⟪n₁, v⟫_ℝ < 0 ↔ ⟪n₂, v⟫_ℝ < 0 := by
    intro v
    by_cases hv : v = 0
    · simp [hv]
    · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let u : ArcSphere k := ⟨⟨‖v‖⁻¹ • v, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnv.le),
          inv_mul_cancel₀ hnv.ne']⟩⟩
      have hu : u ∈ { u : ArcSphere k | ⟪n₁, u.toSphere.1⟫_ℝ < 0 } ↔
          u ∈ { u : ArcSphere k | ⟪n₂, u.toSphere.1⟫_ℝ < 0 } := by rw [heq]
      simp only [Set.mem_ofPred_eq, u, inner_smul_right] at hu
      have hpos : 0 < ‖v‖⁻¹ := inv_pos.mpr hnv
      constructor
      · intro h
        have h1 : ‖v‖⁻¹ * ⟪n₁, v⟫_ℝ < 0 := mul_neg_of_pos_of_neg hpos h
        have h2 := hu.mp h1
        nlinarith
      · intro h
        have h1 : ‖v‖⁻¹ * ⟪n₂, v⟫_ℝ < 0 := mul_neg_of_pos_of_neg hpos h
        have h2 := hu.mpr h1
        nlinarith
  have hn11 : ⟪n₁, n₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hn₁]; norm_num
  have hn22 : ⟪n₂, n₂⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hn₂]; norm_num
  let w : EuclideanVec (k + 1) := n₂ - ⟪n₁, n₂⟫_ℝ • n₁
  have hw1 : ⟪n₁, w⟫_ℝ = 0 := by simp [w, inner_sub_right, inner_smul_right, hn₁]
  have hw2_ge : ¬ ⟪n₂, w⟫_ℝ < 0 := by rw [← hiff w, hw1]; exact lt_irrefl 0
  have hw2_le : ¬ ⟪n₂, -w⟫_ℝ < 0 := by rw [← hiff (-w), inner_neg_right, hw1, neg_zero]; exact lt_irrefl 0
  rw [inner_neg_right] at hw2_le
  have hw2 : ⟪n₂, w⟫_ℝ = 0 := by linarith
  have hsq : ⟪n₁, n₂⟫_ℝ ^ 2 = 1 := by
    have hcalc : ⟪n₂, w⟫_ℝ = 1 - ⟪n₁, n₂⟫_ℝ ^ 2 := by
      simp only [w, inner_sub_right, inner_smul_right, hn22, real_inner_comm n₂ n₁]; ring
    linarith
  have hpos : 0 < ⟪n₁, n₂⟫_ℝ := by
    have hneg : ⟪n₁, -n₁⟫_ℝ < 0 := by rw [inner_neg_right, hn11]; norm_num
    have hneg2 := (hiff (-n₁)).mp hneg
    rw [inner_neg_right, real_inner_comm] at hneg2; linarith
  have hinner : ⟪n₁, n₂⟫_ℝ = 1 := by nlinarith
  have hnorm : ‖n₁ - n₂‖ ^ 2 = 0 := by rw [norm_sub_sq_real, hn₁, hn₂, hinner]; ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))

/-- Every open hemisphere in `S^k` (`k ≥ 1`) is open, connected, regular-open, nonempty, and ≠ univ. -/
lemma isOpen_openHemisphere {k : ℕ} (n : EuclideanVec (k + 1)) :
    IsOpen { u : ArcSphere k | ⟪n, u.toSphere.1⟫_ℝ < 0 } :=
  isOpen_lt ((innerSL ℝ n).continuous.comp
    (continuous_subtypeVal.comp (ArcSphere.toSphereHomeo k).continuous)) continuous_const

/-- Every metric ball of radius `r ∈ (0, π/4]` in `ArcSphere k` is path-connected (hence connected). -/
lemma isConnected_ball_arcSphere {k : ℕ} (x : ArcSphere k) {r : ℝ} (hr : 0 < r) (hr_le : r ≤ Real.pi / 4) :
    IsConnected (Metric.ball x r) := by
  have hpc : IsPathConnected (Metric.ball x r) := by
    refine ⟨x, Metric.mem_ball_self hr, fun y hy => ?_⟩
    have hxy_lt : dist x y < Real.pi := by
      rw [dist_comm]; exact lt_trans (Metric.mem_ball.mp hy) (by linarith [Real.pi_pos])
    refine ⟨{ toFun := ArcSphere.sphSeg x y
              continuous_toFun := ArcSphere.sphSeg_continuous hxy_lt
              source' := ArcSphere.sphSeg_zero hxy_lt
              target' := ArcSphere.sphSeg_one hxy_lt }, fun t => ?_⟩
    exact ArcSphere.ball_convex_of_le_pi_div_four x hr hr_le (Metric.mem_ball_self hr) hy t
  exact hpc.isConnected

/-- Every connected component of an open subset of `ArcSphere k` is open. -/
lemma isOpen_connectedComponentIn_arcSphere {k : ℕ} {W : Set (ArcSphere k)}
    (hW_open : IsOpen W) (x : ArcSphere k) : IsOpen (connectedComponentIn W x) := by
  rw [Metric.isOpen_iff]
  intro y hy
  have hyW : y ∈ W := connectedComponentIn_subset W x hy
  obtain ⟨r₀, hr₀, hsub⟩ := Metric.isOpen_iff.mp hW_open y hyW
  set r := min r₀ (Real.pi / 4)
  have hr : 0 < r := lt_min hr₀ (by positivity)
  refine ⟨r, hr, ?_⟩
  have hball_sub : Metric.ball y r ⊆ W := (Metric.ball_subset_ball (min_le_left _ _)).trans hsub
  have hball_conn : IsConnected (Metric.ball y r) := isConnected_ball_arcSphere y hr (min_le_right _ _)
  rw [connectedComponentIn_eq hy]
  exact hball_conn.isPreconnected.subset_connectedComponentIn (Metric.mem_ball_self hr) hball_sub

/-- Every connected component of a regular-open subset `W = int(cl(W))` of `ArcSphere k`
    is itself regular-open (`V = int(cl(V))`). -/
lemma regular_open_connectedComponent {k : ℕ}
    {W : Set (ArcSphere k)} (hW_open : IsOpen W) (hW_reg : interior (closure W) = W)
    {x : ArcSphere k} (hx : x ∈ W) :
    interior (closure (connectedComponentIn W x)) = connectedComponentIn W x := by
  have hV_open : IsOpen (connectedComponentIn W x) := isOpen_connectedComponentIn_arcSphere hW_open x
  apply Set.Subset.antisymm _ (interior_maximal subset_closure hV_open)
  intro y hy
  have hyW : y ∈ W := by
    rw [← hW_reg]
    exact interior_mono (closure_mono (connectedComponentIn_subset W x)) hy
  let U := connectedComponentIn W y
  have hU_open : IsOpen U := isOpen_connectedComponentIn_arcSphere hW_open y
  have hyU : y ∈ U := mem_connectedComponentIn hyW
  have hy_cl : y ∈ closure (connectedComponentIn W x) := interior_subset hy
  obtain ⟨z, hzU, hzV⟩ := mem_closure_iff.mp hy_cl U hU_open hyU
  have heq : connectedComponentIn W x = connectedComponentIn W y :=
    (connectedComponentIn_eq hzV).trans (connectedComponentIn_eq hzU).symm
  rw [heq]; exact hyU

/-! ## Section 2: Simplex Bounding Hyperplanes & BoundedPolytope Hyperplane Arrangement -/

section SimplexArrangement

/-- Every `d`-simplex `s` (`d ≥ 1`) in `ℝ^d` is the exact intersection of `d + 1` closed half-spaces
    `{ x | ⟪n i, x⟫ ≤ h i }` with unit outward normals `n i`. -/
lemma simplex_eq_inter_halfspaces {d : ℕ} (hd : 1 ≤ d)
    (s : Affine.Simplex ℝ (EuclideanVec d) d) :
    ∃ (n : Fin (d + 1) → EuclideanVec d) (h : Fin (d + 1) → ℝ),
      (∀ i, ‖n i‖ = 1) ∧
      (∀ x : EuclideanVec d, x ∈ convexHull ℝ (Set.range s.points) ↔
        ∀ i : Fin (d + 1), ⟪n i, x⟫_ℝ ≤ h i) := by
  -- For each `i : Fin (d + 1)`, pick `j₀ ≠ i` and a unit normal `n_i ⊥ span {s_j - s_{j₀} | j ≠ i}`
  -- oriented so `⟪n_i, s_i⟫ < ⟪n_i, s_{j₀}⟫`.
  have hface : ∀ i : Fin (d + 1), ∃ (n : EuclideanVec d) (h : ℝ),
      ‖n‖ = 1 ∧ (∀ j : Fin (d + 1), j ≠ i → ⟪n, s.points j⟫_ℝ = h) ∧ ⟪n, s.points i⟫_ℝ < h := by
    intro i
    let j₀ : Fin (d + 1) := if i = 0 then ⟨1, by omega⟩ else 0
    have hj₀ : j₀ ≠ i := by
      dsimp only [j₀]; split_ifs with hi
      · subst hi; intro h; exact absurd (congrArg Fin.val h) (by simp)
      · exact Ne.symm hi
    let W : Submodule ℝ (EuclideanVec d) :=
      Submodule.span ℝ ((fun j : { k : Fin (d + 1) // k ≠ i } => s.points j.1 - s.points j₀) '' Set.univ)
    have hli_all : LinearIndependent ℝ (fun k : { j : Fin (d + 1) // j ≠ j₀ } => s.points k.1 - s.points j₀) := by
      have h := (affineIndependent_iff_linearIndependent_vsub ℝ s.points j₀).mp s.independent
      simpa [vsub_eq_sub] using h
    have hi_not_W : s.points i - s.points j₀ ∉ W := by
      intro hmem
      have hsub : ((fun j : { k : Fin (d + 1) // k ≠ i } => s.points j.1 - s.points j₀) '' Set.univ) ⊆
          Submodule.span ℝ (Set.range fun k : { j : Fin (d + 1) // j ≠ j₀ ∧ j ≠ i } =>
            s.points k.1 - s.points j₀) := by
        rintro _ ⟨⟨k, hki⟩, _, rfl⟩
        by_cases hkj : k = j₀
        · subst hkj; simp [Submodule.zero_mem]
        · exact Submodule.subset_span ⟨⟨k, hkj, hki⟩, rfl⟩
      have hmem' : s.points i - s.points j₀ ∈
          Submodule.span ℝ (Set.range fun k : { j : Fin (d + 1) // j ≠ j₀ ∧ j ≠ i } =>
            s.points k.1 - s.points j₀) :=
        (Submodule.span_le.mpr hsub) hmem
      -- Contradicts linear independence of `{ s_k - s_{j₀} | k ≠ j₀ }`.
      have hsub_range : (Set.range fun k : { j : Fin (d + 1) // j ≠ j₀ ∧ j ≠ i } =>
            s.points k.1 - s.points j₀) =
          (fun k : { j : Fin (d + 1) // j ≠ j₀ } => s.points k.1 - s.points j₀) ''
            (Set.univ \ {⟨i, hj₀.symm⟩}) := by
        ext v
        simp only [Set.mem_range, Set.mem_image, Set.mem_diff, Set.mem_univ, true_and,
          Set.mem_singleton_iff, Subtype.exists]
        constructor
        · rintro ⟨k, ⟨hkj, hki⟩, rfl⟩
          exact ⟨k, hkj, fun h => hki (congrArg Subtype.val h), rfl⟩
        · rintro ⟨k, hkj, hne, rfl⟩
          exact ⟨k, ⟨hkj, fun h => hne (Subtype.ext h)⟩, rfl⟩
      rw [hsub_range] at hmem'
      exact (linearIndependent_iff_notMem_span.mp hli_all ⟨i, hj₀.symm⟩) hmem'
    have hW_ne_top : W ≠ ⊤ := fun htop => hi_not_W (htop ▸ Submodule.mem_top)
    have hWp_ne_bot : Wᗮ ≠ ⊥ := by
      intro hbot
      have hsup := Submodule.sup_orthogonal_of_hasOrthogonalProjection (K := W)
      rw [hbot, sup_bot_eq] at hsup
      exact hW_ne_top hsup
    -- Even better: `v := (s.points i - s.points j₀) - W.starProjection (s.points i - s.points j₀) ∈ Wᗮ` is nonzero!
    let v : EuclideanVec d := (s.points i - s.points j₀) - W.starProjection (s.points i - s.points j₀)
    have hv_orth : v ∈ Wᗮ := W.sub_starProjection_mem_orthogonal _
    have hv_ne : v ≠ 0 := fun h0 => by
      have heq : s.points i - s.points j₀ = W.starProjection (s.points i - s.points j₀) :=
        sub_eq_zero.mp h0
      exact hi_not_W (heq ▸ W.starProjection_apply_mem _)
    have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    let n : EuclideanVec d := -(‖v‖⁻¹ • v)
    have hn_norm : ‖n‖ = 1 := by
      simp [n, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_norm_pos.le),
        inv_mul_cancel₀ hv_norm_pos.ne']
    have hn_orth : n ∈ Wᗮ := Wᗮ.neg_mem (Wᗮ.smul_mem _ hv_orth)
    refine ⟨n, ⟪n, s.points j₀⟫_ℝ, hn_norm, ?_, ?_⟩
    · intro j hji
      have hmemW : s.points j - s.points j₀ ∈ W :=
        Submodule.subset_span ⟨⟨j, hji⟩, Set.mem_univ _, rfl⟩
      have h0 : ⟪n, s.points j - s.points j₀⟫_ℝ = 0 := by
        rw [real_inner_comm]; exact (Submodule.mem_orthogonal W n).mp hn_orth _ hmemW
      rw [inner_sub_right] at h0; linarith
    · have hinner_v : ⟪v, s.points i - s.points j₀⟫_ℝ = ‖v‖ ^ 2 := by
        have hproj : ⟪v, W.starProjection (s.points i - s.points j₀)⟫_ℝ = 0 := by
          rw [real_inner_comm]
          exact (Submodule.mem_orthogonal W v).mp hv_orth _ (W.starProjection_apply_mem _)
        have hsplit : s.points i - s.points j₀ = v + W.starProjection (s.points i - s.points j₀) := by
          simp only [v]; abel
        rw [hsplit, inner_add_right, hproj, add_zero, real_inner_self_eq_norm_sq]
      have hneg : ⟪n, s.points i - s.points j₀⟫_ℝ < 0 := by
        simp only [n, inner_neg_left, inner_smul_left, RCLike.conj_to_real, hinner_v]
        have : 0 < ‖v‖⁻¹ * ‖v‖ ^ 2 := by positivity
        linarith
      rw [inner_sub_right] at hneg; linarith
  choose n h hn_unit hface_eq hface_lt using hface
  refine ⟨n, h, hn_unit, fun x => ?_⟩
  constructor
  · intro hx i
    have hsub : Set.range s.points ⊆ { y : EuclideanVec d | ⟪n i, y⟫_ℝ ≤ h i } := by
      rintro _ ⟨j, rfl⟩
      by_cases hji : j = i
      · subst hji; exact (hface_lt j).le
      · exact (hface_eq i j hji).le
    have hconv : Convex ℝ { y : EuclideanVec d | ⟪n i, y⟫_ℝ ≤ h i } := convex_halfSpace_le
      { map_add := inner_add_right _, map_smul := fun c y => by simp [inner_smul_right] } (h i)
    exact convexHull_min hsub hconv hx
  · intro hall
    -- Express `x` in affine coordinates of the affine basis `s.points` of `ℝ^d`!
    have hspan_top : affineSpan ℝ (Set.range s.points) = ⊤ := by
      have hli := (affineIndependent_iff_linearIndependent_vsub ℝ s.points 0).mp s.independent
      have hcard : Fintype.card { j : Fin (d + 1) // j ≠ (0 : Fin (d + 1)) } =
          Module.finrank ℝ (EuclideanVec d) := by
        let e_nz : { j : Fin (d + 1) // j ≠ (0 : Fin (d + 1)) } ≃ Fin d :=
          { toFun := fun j => ⟨j.1.val - 1, by
              have h0 : j.1.val ≠ 0 := fun h => j.2 (Fin.ext h)
              have hlt := j.1.isLt; omega⟩
            invFun := fun i => ⟨i.succ, Fin.succ_ne_zero i⟩
            left_inv := fun j => Subtype.ext (Fin.ext (by
              have h0 : j.1.val ≠ 0 := fun h => j.2 (Fin.ext h); simp; omega))
            right_inv := fun i => Fin.ext (by simp) }
        rw [Fintype.card_congr e_nz, Fintype.card_fin, finrank_euclideanSpace_fin]
      haveI : Nonempty { j : Fin (d + 1) // j ≠ (0 : Fin (d + 1)) } :=
        ⟨⟨⟨1, by omega⟩, fun h => by simpa using congrArg Fin.val h⟩⟩
      have hvspan : Submodule.span ℝ (Set.range fun j : { j : Fin (d + 1) // j ≠ (0 : Fin (d + 1)) } =>
          s.points j.1 -ᵥ s.points 0) = ⊤ := hli.span_eq_top_of_card_eq_finrank hcard
      rw [eq_top_iff]
      intro y _
      have hy_mem : y -ᵥ s.points 0 ∈ (affineSpan ℝ (Set.range s.points)).direction := by
        rw [direction_affineSpan]
        have hsub : Set.range (fun j : { j : Fin (d + 1) // j ≠ (0 : Fin (d + 1)) } =>
            s.points j.1 -ᵥ s.points 0) ⊆ vectorSpan ℝ (Set.range s.points) := by
          rintro _ ⟨j, rfl⟩
          exact vsub_mem_vectorSpan ℝ ⟨j.1, rfl⟩ ⟨0, rfl⟩
        have hle : Submodule.span ℝ (Set.range fun j : { j : Fin (d + 1) // j ≠ (0 : Fin (d + 1)) } =>
            s.points j.1 -ᵥ s.points 0) ≤ vectorSpan ℝ (Set.range s.points) :=
          Submodule.span_le.mpr hsub
        rw [hvspan] at hle
        exact hle Submodule.mem_top
      have hp0 : s.points 0 ∈ affineSpan ℝ (Set.range s.points) :=
        subset_affineSpan ℝ _ ⟨0, rfl⟩
      simpa [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hy_mem hp0
    let b : AffineBasis (Fin (d + 1)) ℝ (EuclideanVec d) := ⟨s.points, s.independent, hspan_top⟩
    have hsum1 : ∑ j : Fin (d + 1), b.coord j x = 1 := b.sum_coord_apply_eq_one x
    have hx_eq : x = ∑ j : Fin (d + 1), (b.coord j x) • s.points j := by
      have hc := b.affineCombination_coord_eq_self x
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum1] at hc
      exact hc.symm
    have hcoord_nn : ∀ i : Fin (d + 1), 0 ≤ b.coord i x := by
      intro i
      have hle := hall i
      have hcalc : ⟪n i, x⟫_ℝ = h i - (b.coord i x) * (h i - ⟪n i, s.points i⟫_ℝ) := by
        conv_lhs => rw [hx_eq]
        rw [inner_sum]
        simp_rw [inner_smul_right]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hrest : ∑ j ∈ Finset.univ.erase i, b.coord j x * ⟪n i, s.points j⟫_ℝ =
            (∑ j ∈ Finset.univ.erase i, b.coord j x) * h i := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [hface_eq i j (Finset.mem_erase.mp hj).1]
        have hsum_rest : ∑ j ∈ Finset.univ.erase i, b.coord j x = 1 - b.coord i x := by
          have := Finset.add_sum_erase Finset.univ (fun j => b.coord j x) (Finset.mem_univ i)
          linarith
        rw [hrest, hsum_rest]; ring
      have hpos : 0 < h i - ⟪n i, s.points i⟫_ℝ := sub_pos.mpr (hface_lt i)
      nlinarith
    rw [convexHull_range_eq_exists_affineCombination]
    refine ⟨Finset.univ, fun j => b.coord j x, fun j _ => hcoord_nn j, hsum1, ?_⟩
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum1]
    exact hx_eq.symm

/-- **Finite deduplicated hyperplane arrangement for any `Q : BoundedPolytope d hd`:**
    produces `m` distinct affine hyperplanes `{⟪n k, x⟫ = h k}` (`‖n k‖ = 1`) such that every
    open sign cell lies either inside `interior Q.carrier` or disjoint from `Q.carrier`! -/
theorem boundedPolytope_hyperplane_arrangement {d : ℕ} {hd : 2 ≤ d} (Q : BoundedPolytope d hd) :
    ∃ (m : ℕ) (n : Fin m → EuclideanVec d) (h : Fin m → ℝ),
      (∀ k, ‖n k‖ = 1) ∧
      (∀ i j : Fin m, i ≠ j →
        { x : EuclideanVec d | ⟪n i, x⟫_ℝ = h i } ≠ { x : EuclideanVec d | ⟪n j, x⟫_ℝ = h j }) ∧
      (∀ σ : Fin m → Bool,
        let C : Set (EuclideanVec d) :=
          { x | ∀ k, if σ k then ⟪n k, x⟫_ℝ < h k else h k < ⟪n k, x⟫_ℝ }
        C ⊆ interior Q.carrier ∨ Disjoint C Q.carrier) := by
  -- Step 1: Collect raw hyperplanes from every `s ∈ Q.simplices`.
  have hraw_each : ∀ s : { s // s ∈ Q.simplices },
      ∃ (ns : Fin (d + 1) → EuclideanVec d) (hs : Fin (d + 1) → ℝ),
        (∀ i, ‖ns i‖ = 1) ∧
        (∀ x : EuclideanVec d, x ∈ convexHull ℝ (Set.range s.1.points) ↔
          ∀ i : Fin (d + 1), ⟪ns i, x⟫_ℝ ≤ hs i) :=
    fun s => simplex_eq_inter_halfspaces (by omega) s.1
  choose ns hs hns_unit hns_iff using hraw_each
  let ι := { s // s ∈ Q.simplices } × Fin (d + 1)
  let e_ι : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let n₀ : Fin (Fintype.card ι) → EuclideanVec d := fun k => ns (e_ι k).1 (e_ι k).2
  let h₀ : Fin (Fintype.card ι) → ℝ := fun k => hs (e_ι k).1 (e_ι k).2
  have hn₀_unit : ∀ k, ‖n₀ k‖ = 1 := fun k => hns_unit (e_ι k).1 (e_ι k).2
  have hcompat₀ : ∀ σ : Fin (Fintype.card ι) → Bool,
      let C : Set (EuclideanVec d) :=
        { x | ∀ k, if σ k then ⟪n₀ k, x⟫_ℝ < h₀ k else h₀ k < ⟪n₀ k, x⟫_ℝ }
      C ⊆ interior Q.carrier ∨ Disjoint C Q.carrier := by
    intro σ C
    have hC_open : IsOpen C := by
      rw [show C = ⋂ k : Fin (Fintype.card ι),
          { x : EuclideanVec d | if σ k then ⟪n₀ k, x⟫_ℝ < h₀ k else h₀ k < ⟪n₀ k, x⟫_ℝ } by
        ext x; simp [C]]
      refine isOpen_iInter_of_finite fun k => ?_
      cases σ k
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact isOpen_lt continuous_const ((innerSL ℝ (n₀ k)).continuous)
      · simp only [↓reduceIte]
        exact isOpen_lt ((innerSL ℝ (n₀ k)).continuous) continuous_const
    by_cases hex : ∃ s : { s // s ∈ Q.simplices }, ∀ i : Fin (d + 1), σ (e_ι.symm (s, i)) = true
    · left
      rcases hex with ⟨s, hs_true⟩
      refine interior_maximal (fun x hx => ?_) hC_open
      rw [Q.carrier_eq]
      refine Set.mem_iUnion₂.mpr ⟨s.1, s.2, (hns_iff s x).mpr fun i => ?_⟩
      have hk := hx (e_ι.symm (s, i))
      rw [hs_true i] at hk
      simp only [↓reduceIte, n₀, h₀, Equiv.apply_symm_apply] at hk
      exact hk.le
    · right
      push Not at hex
      rw [Set.disjoint_left]
      intro x hxC hxQ
      rw [Q.carrier_eq] at hxQ
      rcases Set.mem_iUnion₂.mp hxQ with ⟨s, hsQ, hxs⟩
      obtain ⟨i, hi_ne⟩ := hex ⟨s, hsQ⟩
      have hi_false : σ (e_ι.symm (⟨s, hsQ⟩, i)) = false := by
        cases hval : σ (e_ι.symm (⟨s, hsQ⟩, i))
        · rfl
        · exact absurd hval hi_ne
      have hgt := hxC (e_ι.symm (⟨s, hsQ⟩, i))
      rw [hi_false] at hgt
      simp only [Bool.false_eq_true, ↓reduceIte, n₀, h₀, Equiv.apply_symm_apply] at hgt
      have hle := (hns_iff ⟨s, hsQ⟩ x).mp hxs i
      linarith
  -- Step 2: Deduplicate hyperplanes by taking the image finset of `{ x | ⟪n₀ k, x⟫ = h₀ k }`.
  let Hset : Fin (Fintype.card ι) → Set (EuclideanVec d) := fun k => { x | ⟪n₀ k, x⟫_ℝ = h₀ k }
  let S_H : Finset (Set (EuclideanVec d)) := Finset.univ.image Hset
  let e_H : Fin S_H.card ≃ { H // H ∈ S_H } := (Fintype.equivFinOfCardEq (Fintype.card_coe S_H)).symm
  have hex_rep : ∀ j : Fin S_H.card, ∃ k : Fin (Fintype.card ι), Hset k = (e_H j).1 := by
    intro j
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (e_H j).2
    exact ⟨k, hk⟩
  choose rep hrep using hex_rep
  refine ⟨S_H.card, fun j => n₀ (rep j), fun j => h₀ (rep j), fun j => hn₀_unit (rep j), ?_, ?_⟩
  · intro i j hij heq
    apply hij
    apply e_H.injective
    apply Subtype.ext
    rw [← hrep i, ← hrep j]; exact heq
  · -- Each sign cell of the deduplicated arrangement is a single sign cell of the raw arrangement
    -- (because equal hyperplanes have `n₀ k = ± n₀ (rep j)` and `h₀ k = ± h₀ (rep j)`!).
    intro σ C
    -- Key fact: if two unit-normal hyperplanes are equal, their `(n, h)` agree up to a single sign `±1`!
    have hsame_hyp : ∀ (k₁ k₂ : Fin (Fintype.card ι)), Hset k₁ = Hset k₂ →
        (n₀ k₁ = n₀ k₂ ∧ h₀ k₁ = h₀ k₂) ∨ (n₀ k₁ = -n₀ k₂ ∧ h₀ k₁ = -h₀ k₂) := by
      intro k₁ k₂ heqH
      have hmem1 : (h₀ k₁) • n₀ k₁ ∈ Hset k₁ := by
        change ⟪n₀ k₁, h₀ k₁ • n₀ k₁⟫_ℝ = h₀ k₁
        rw [inner_smul_right, real_inner_self_eq_norm_sq, hn₀_unit k₁]; ring
      have hmem2 : (h₀ k₁) • n₀ k₁ ∈ Hset k₂ := heqH ▸ hmem1
      have hdir : ∀ w : EuclideanVec d, ⟪n₀ k₁, w⟫_ℝ = 0 → ⟪n₀ k₂, w⟫_ℝ = 0 := by
        intro w hw
        have h1 : h₀ k₁ • n₀ k₁ + w ∈ Hset k₁ := by
          change ⟪n₀ k₁, h₀ k₁ • n₀ k₁ + w⟫_ℝ = h₀ k₁
          rw [inner_add_right, hw, add_zero]; exact hmem1
        have h2 : h₀ k₁ • n₀ k₁ + w ∈ Hset k₂ := heqH ▸ h1
        change ⟪n₀ k₂, h₀ k₁ • n₀ k₁ + w⟫_ℝ = h₀ k₂ at h2
        rw [inner_add_right] at h2
        change ⟪n₀ k₂, h₀ k₁ • n₀ k₁⟫_ℝ = h₀ k₂ at hmem2
        linarith
      set c := ⟪n₀ k₁, n₀ k₂⟫_ℝ
      let w := n₀ k₂ - c • n₀ k₁
      have hn11 : ⟪n₀ k₁, n₀ k₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hn₀_unit k₁]; norm_num
      have hw1 : ⟪n₀ k₁, w⟫_ℝ = 0 := by simp [w, inner_sub_right, inner_smul_right, hn₀_unit k₁, c]
      have hw2 : ⟪n₀ k₂, w⟫_ℝ = 0 := hdir w hw1
      have hww : ⟪w, w⟫_ℝ = 0 := by
        calc ⟪w, w⟫_ℝ = ⟪n₀ k₂ - c • n₀ k₁, w⟫_ℝ := rfl
          _ = ⟪n₀ k₂, w⟫_ℝ - c * ⟪n₀ k₁, w⟫_ℝ := by rw [inner_sub_left, inner_smul_left]; simp
          _ = 0 := by rw [hw1, hw2]; ring
      have hn2_eq : n₀ k₂ = c • n₀ k₁ := sub_eq_zero.mp (inner_self_eq_zero.mp hww)
      have hc_abs : |c| = 1 := by
        have := congrArg norm hn2_eq
        rw [hn₀_unit k₂, norm_smul, Real.norm_eq_abs, hn₀_unit k₁, mul_one] at this
        exact this.symm
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hc_abs with hc1 | hcm1
      · left
        have hn_eq : n₀ k₁ = n₀ k₂ := by rw [hn2_eq, hc1, one_smul]
        refine ⟨hn_eq, ?_⟩
        change ⟪n₀ k₂, h₀ k₁ • n₀ k₁⟫_ℝ = h₀ k₂ at hmem2
        rw [← hn_eq, inner_smul_right, hn11, mul_one] at hmem2
        exact hmem2
      · right
        have hn_eq : n₀ k₁ = -n₀ k₂ := by rw [hn2_eq, hcm1, neg_one_smul, neg_neg]
        refine ⟨hn_eq, ?_⟩
        change ⟪n₀ k₂, h₀ k₁ • n₀ k₁⟫_ℝ = h₀ k₂ at hmem2
        rw [hn2_eq, hcm1, neg_one_smul, inner_neg_left, inner_smul_right, hn11, mul_one] at hmem2
        linarith
    -- Lift `σ` to `σ₀ : Fin (Fintype.card ι) → Bool`.
    let idxOf : Fin (Fintype.card ι) → Fin S_H.card := fun k =>
      e_H.symm ⟨Hset k, Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩⟩
    have hidx_eq : ∀ k, Hset k = Hset (rep (idxOf k)) := fun k => by
      rw [hrep (idxOf k)]; simp [idxOf]
    let σ₀ : Fin (Fintype.card ι) → Bool := fun k =>
      if n₀ k = n₀ (rep (idxOf k)) then σ (idxOf k) else !(σ (idxOf k))
    have hC_sub : C ⊆ { x | ∀ k, if σ₀ k then ⟪n₀ k, x⟫_ℝ < h₀ k else h₀ k < ⟪n₀ k, x⟫_ℝ } := by
      intro x hx k
      have hk := hx (idxOf k)
      rcases hsame_hyp k (rep (idxOf k)) (hidx_eq k) with ⟨hn, hh⟩ | ⟨hn, hh⟩
      · simp only [σ₀, hn, ↓reduceIte, hh]; exact hk
      · have hne : n₀ k ≠ n₀ (rep (idxOf k)) := fun h => by
          have h2 : n₀ (rep (idxOf k)) + n₀ (rep (idxOf k)) = 0 := by
            conv_lhs => rhs; rw [← h, hn]
            abel
          have h0 : n₀ (rep (idxOf k)) = 0 :=
            smul_right_injective (EuclideanVec d) (two_ne_zero (α := ℝ))
              (show (2 : ℝ) • n₀ (rep (idxOf k)) = (2 : ℝ) • 0 by rw [two_smul, h2, smul_zero])
          have := hn₀_unit (rep (idxOf k)); rw [h0, norm_zero] at this; norm_num at this
        simp only [σ₀, hne, ↓reduceIte]
        rw [hn, hh, inner_neg_left]
        cases hb : σ (idxOf k)
        · rw [hb] at hk; simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hk ⊢; linarith
        · rw [hb] at hk; simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true] at hk ⊢; linarith
    rcases hcompat₀ σ₀ with hsub | hdisj
    · exact Or.inl (hC_sub.trans hsub)
    · exact Or.inr (hdisj.mono_left hC_sub)

end SimplexArrangement

/-! ## Section 3: Complement of Codimension-`≥ 2` Intersections is Path-Connected -/

section Codim2Connected

/-- A finite union of proper affine hyperplanes in `ℝ^d` (`d ≥ 1`) cannot cover `ℝ^d`
    (in fact has empty interior, so its complement is dense). -/
lemma exists_notMem_finite_hyperplanes {d : ℕ} (hd : 1 ≤ d) {ι : Type*} [Fintype ι]
    (a : ι → EuclideanVec d) (ha : ∀ i, a i ≠ 0) (c : ι → ℝ) :
    ∃ x : EuclideanVec d, ∀ i : ι, ⟪a i, x⟫_ℝ ≠ c i := by
  have hnull : (volume : Measure (EuclideanVec d)) (⋃ i : ι, { x | ⟪a i, x⟫_ℝ = c i }) = 0 := by
    refine measure_iUnion_null fun i => ?_
    have hne_top : (ℝ ∙ a i)ᗮ ≠ (⊤ : Submodule ℝ (EuclideanVec d)) := by
      intro htop
      have hmem : a i ∈ (ℝ ∙ a i)ᗮ := htop ▸ Submodule.mem_top
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hmem
      exact ha i (inner_self_eq_zero.mp hmem)
    let x₀ : EuclideanVec d := (c i / ‖a i‖ ^ 2) • a i
    have hx₀ : ⟪a i, x₀⟫_ℝ = c i := by
      simp only [x₀, inner_smul_right, real_inner_self_eq_norm_sq]
      exact div_mul_cancel₀ _ (sq_pos_of_pos (norm_pos_iff.mpr (ha i))).ne'
    have heq : { x : EuclideanVec d | ⟪a i, x⟫_ℝ = c i } =
        (fun x => x - x₀) ⁻¹' ((ℝ ∙ a i)ᗮ : Set (EuclideanVec d)) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe,
        Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, hx₀, sub_eq_zero]
    rw [heq, show (fun x => x - x₀) = fun x => (-x₀) + x by funext x; abel,
      MeasureTheory.measure_preimage_add]
    exact Measure.addHaar_submodule volume _ hne_top
  have hne : (⋃ i : ι, { x : EuclideanVec d | ⟪a i, x⟫_ℝ = c i })ᶜ.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hemp
    rw [hemp] at hnull
    have hinf : (volume : Measure (EuclideanVec d)) Set.univ ≠ 0 := by
      intro h0
      have hball : (volume : Measure (EuclideanVec d)) (Metric.ball 0 1) = 0 :=
        measure_mono_null (Set.subset_univ _) h0
      exact (Metric.isOpen_ball.measure_ne_zero volume (Metric.nonempty_ball.mpr one_pos)) hball
    exact hinf hnull
  obtain ⟨x, hx⟩ := hne
  exact ⟨x, fun i h => hx (Set.mem_iUnion.mpr ⟨i, h⟩)⟩

/-- **Euclidean codimension-`≥ 2` complement is connected (`d ≥ 2`):**
    If `L_1, ..., L_M` are pairwise intersections `H_i ∩ H_j` of distinct affine hyperplanes in `ℝ^d`,
    then `(⋃ L_r)ᶜ` is path-connected (hence connected). -/
theorem isConnected_compl_codim2_euclid {d m : ℕ} (hd : 2 ≤ d)
    (n : Fin m → EuclideanVec d) (h : Fin m → ℝ) (hn : ∀ i, ‖n i‖ = 1)
    (hdist : ∀ i j : Fin m, i ≠ j →
      { x : EuclideanVec d | ⟪n i, x⟫_ℝ = h i } ≠ { x : EuclideanVec d | ⟪n j, x⟫_ℝ = h j }) :
    let Z : Set (EuclideanVec d) :=
      ⋃ (i : Fin m) (j : Fin m) (_ : i ≠ j), { x | ⟪n i, x⟫_ℝ = h i ∧ ⟪n j, x⟫_ℝ = h j }
    IsConnected Zᶜ := by
  intro Z
  -- For any `p ∉ Z` and any pair `i ≠ j`, the cone `{ q | ∃ t ∈ [0, 1], (1 - t) p + t q ∈ H_i ∩ H_j }`
  -- lies in a SINGLE affine hyperplane `{ q | ⟪a, q⟫ = c }` (`a ≠ 0`)!
  have hcone_hyp : ∀ (p : EuclideanVec d), p ∉ Z → ∀ (i j : Fin m), i ≠ j →
      ∃ (a : EuclideanVec d) (c : ℝ), a ≠ 0 ∧
        ∀ q : EuclideanVec d, (∃ t : ℝ, ⟪n i, (1 - t) • p + t • q⟫_ℝ = h i ∧
          ⟪n j, (1 - t) • p + t • q⟫_ℝ = h j) → ⟪a, q⟫_ℝ = c := by
    intro p hp i j hij
    set α := ⟪n i, p⟫_ℝ - h i
    set β := ⟪n j, p⟫_ℝ - h j
    have hab : α ≠ 0 ∨ β ≠ 0 := by
      by_contra h0; push Not at h0
      exact hp (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hij,
        sub_eq_zero.mp h0.1, sub_eq_zero.mp h0.2⟩⟩⟩)
    -- `a := β • n i - α • n j`, `c := β * h i - α * h j`!
    -- Wait: what if `n i` and `n j` are parallel (`n i = ± n j`)? Then `H_i ∩ H_j = ∅`!
    by_cases hpar : β • n i - α • n j = 0
    · -- Then `n i` and `n j` are linearly dependent, so `n j = ± n i`; since `H_i ≠ H_j`, `H_i ∩ H_j = ∅`!
      refine ⟨n i, 0, fun h0 => by have := hn i; rw [h0, norm_zero] at this; norm_num at this,
        fun q ⟨t, hti, htj⟩ => ?_⟩
      exfalso
      have hsub : β • n i = α • n j := sub_eq_zero.mp hpar
      -- Check `H_i ∩ H_j = ∅` when `n i` and `n j` are collinear and `H_i ≠ H_j`.
      have hcoll : n i = n j ∨ n i = -n j := by
        rcases hab with hα | hβ
        · have hnj : n j = (β / α) • n i := by
            rw [div_eq_inv_mul, mul_smul, hsub, smul_smul, inv_mul_cancel₀ hα, one_smul]
          have hnorm := congrArg norm hnj
          rw [hn j, norm_smul, Real.norm_eq_abs, hn i, mul_one] at hnorm
          rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hnorm.symm with h1 | hm1
          · left; rw [hnj, h1, one_smul]
          · right; rw [hnj, hm1, neg_one_smul, neg_neg]
        · have hni : n i = (α / β) • n j := by
            rw [div_eq_inv_mul, mul_smul, ← hsub, smul_smul, inv_mul_cancel₀ hβ, one_smul]
          have hnorm := congrArg norm hni
          rw [hn i, norm_smul, Real.norm_eq_abs, hn j, mul_one] at hnorm
          rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hnorm.symm with h1 | hm1
          · left; rw [hni, h1, one_smul]
          · right; rw [hni, hm1, neg_one_smul]
      rcases hcoll with heq | hneg
      · apply hdist i j hij
        ext y; simp only [Set.mem_ofPred_eq, heq]
        have hh : h i = h j := by rw [← hti, ← htj, heq]
        rw [hh]
      · apply hdist i j hij
        ext y; simp only [Set.mem_ofPred_eq, hneg, inner_neg_left]
        have hh : h i = -h j := by rw [← hti, ← htj, hneg, inner_neg_left]
        rw [hh]; constructor <;> (intro h; linarith)
    · refine ⟨β • n i - α • n j, β * h i - α * h j, hpar, fun q ⟨t, hti, htj⟩ => ?_⟩
      simp only [inner_add_right, inner_smul_right] at hti htj
      have ht_ne : t ≠ 0 := by
        intro ht0; subst ht0
        simp only [sub_zero, one_mul, zero_mul, add_zero] at hti htj
        rcases hab with hα | hβ <;> [exact hα (sub_eq_zero.mpr hti); exact hβ (sub_eq_zero.mpr htj)]
      have h1 : t * (⟪n i, q⟫_ℝ - h i) = -(1 - t) * α := by dsimp only [α]; linarith
      have h2 : t * (⟪n j, q⟫_ℝ - h j) = -(1 - t) * β := by dsimp only [β]; linarith
      have hmul : t * (β * (⟪n i, q⟫_ℝ - h i) - α * (⟪n j, q⟫_ℝ - h j)) = 0 := by
        calc t * (β * (⟪n i, q⟫_ℝ - h i) - α * (⟪n j, q⟫_ℝ - h j))
            = β * (t * (⟪n i, q⟫_ℝ - h i)) - α * (t * (⟪n j, q⟫_ℝ - h j)) := by ring
          _ = β * (-(1 - t) * α) - α * (-(1 - t) * β) := by rw [h1, h2]
          _ = 0 := by ring
      have hzero : β * (⟪n i, q⟫_ℝ - h i) - α * (⟪n j, q⟫_ℝ - h j) = 0 :=
        (mul_eq_zero.mp hmul).resolve_left ht_ne
      simp only [inner_sub_left, inner_smul_left, RCLike.conj_to_real]
      linarith
  -- Pick a point outside `Z` (in fact outside all hyperplanes!).
  obtain ⟨x₀, hx₀⟩ := exists_notMem_finite_hyperplanes (by omega) n
    (fun i h0 => by have := hn i; rw [h0, norm_zero] at this; norm_num at this) h
  have hx₀Z : x₀ ∉ Z := by
    intro hmem
    simp only [Z, Set.mem_iUnion] at hmem
    rcases hmem with ⟨i, _, _, hi, _⟩
    exact hx₀ i hi
  -- Show every `p, q ∈ Zᶜ` are joined by a 2-segment path in `Zᶜ`!
  have hpc : IsPathConnected Zᶜ := by
    refine ⟨x₀, hx₀Z, fun q hq => ?_⟩
    let P := { ij : Fin m × Fin m // ij.1 ≠ ij.2 }
    choose ap cp hap_ne hap_spec using fun ij : P => hcone_hyp x₀ hx₀Z ij.1.1 ij.1.2 ij.2
    choose aq cq haq_ne haq_spec using fun ij : P => hcone_hyp q hq ij.1.1 ij.1.2 ij.2
    let aAll : P ⊕ P → EuclideanVec d := Sum.elim ap aq
    let cAll : P ⊕ P → ℝ := Sum.elim cp cq
    obtain ⟨c, hc⟩ := exists_notMem_finite_hyperplanes (by omega) aAll
      (fun u => Sum.casesOn u hap_ne haq_ne) cAll
    have hseg_p : ∀ t : Set.Icc (0 : ℝ) 1, (1 - (t : ℝ)) • x₀ + (t : ℝ) • c ∈ Zᶜ := by
      intro t hmem
      simp only [Z, Set.mem_iUnion] at hmem
      rcases hmem with ⟨i, j, hij, hi, hj⟩
      exact hc (Sum.inl ⟨(i, j), hij⟩) (hap_spec ⟨(i, j), hij⟩ c ⟨t.1, hi, hj⟩)
    have hseg_q : ∀ t : Set.Icc (0 : ℝ) 1, (1 - (t : ℝ)) • q + (t : ℝ) • c ∈ Zᶜ := by
      intro t hmem
      simp only [Z, Set.mem_iUnion] at hmem
      rcases hmem with ⟨i, j, hij, hi, hj⟩
      exact hc (Sum.inr ⟨(i, j), hij⟩) (haq_spec ⟨(i, j), hij⟩ c ⟨t.1, hi, hj⟩)
    have hjoin1 : JoinedIn Zᶜ x₀ c :=
      ⟨{ toFun := fun t => (1 - (t : ℝ)) • x₀ + (t : ℝ) • c
         continuous_toFun := ((continuous_const.sub continuous_subtypeVal).smul continuous_const).add
           (continuous_subtypeVal.smul continuous_const)
         source' := by simp
         target' := by simp }, hseg_p⟩
    have hjoin2 : JoinedIn Zᶜ c q :=
      ⟨{ toFun := fun t => (1 - (t : ℝ)) • c + (t : ℝ) • q
         continuous_toFun := ((continuous_const.sub continuous_subtypeVal).smul continuous_const).add
           (continuous_subtypeVal.smul continuous_const)
         source' := by simp
         target' := by simp }, fun t => by
        change (1 - (t : ℝ)) • c + (t : ℝ) • q ∈ Zᶜ
        have := hseg_q ⟨1 - (t : ℝ), sub_nonneg.mpr t.2.2, by linarith [t.2.1]⟩
        simpa only [sub_sub_cancel, add_comm] using this⟩
    exact hjoin1.trans hjoin2
  exact hpc.isConnected

/-- **Spherical codimension-`≥ 2` complement is connected (`k ≥ 2`):**
    If `L_{i,j} = hyp_i^⊥ ∩ hyp_j^⊥ ∩ S^k` for pairwise non-collinear unit vectors in `ℝ^{k+1}`
    (`k ≥ 2`), then `(⋃ L_{i,j})ᶜ` is connected in `ArcSphere k`! -/
theorem isConnected_compl_codim2_sphere {k m : ℕ} (hk : 2 ≤ k)
    (a : Fin m → EuclideanVec (k + 1)) (ha : ∀ i, ‖a i‖ = 1)
    (hdist : ∀ i j : Fin m, i ≠ j → a i ≠ a j ∧ a i ≠ -a j) :
    let Z : Set (ArcSphere k) :=
      ⋃ (i : Fin m) (j : Fin m) (_ : i ≠ j),
        { u | ⟪a i, u.toSphere.1⟫_ℝ = 0 ∧ ⟪a j, u.toSphere.1⟫_ℝ = 0 }
    IsConnected Zᶜ := by
  intro Z
  -- Lift to `ℝ^{k+1} \ {0}`: radial projection `x ↦ x / ‖x‖` maps the Euclidean codim-`≥ 2`
  -- complement `{ x ≠ 0 | ∀ i ≠ j, ¬ (⟪a i, x⟫ = 0 ∧ ⟪a j, x⟫ = 0) }` continuously SURJECTIVELY onto `Zᶜ`!
  -- Actually `k + 1 ≥ 3`, so even removing `{0}` (codim `≥ 3`!) from the Euclidean codim-`≥ 2` complement
  -- leaves a connected set! Even simpler: we prove directly on `ℝ^{k+1}` that
  -- `W := { x : EuclideanVec (k + 1) | x ≠ 0 ∧ ∀ i j, i ≠ j → ¬ (⟪a i, x⟫ = 0 ∧ ⟪a j, x⟫ = 0) }`
  -- is connected by the EXACT 2-segment argument avoiding `{0}` as well!
  let W : Set (EuclideanVec (k + 1)) :=
    { x | x ≠ 0 ∧ ∀ i j : Fin m, i ≠ j → ¬ (⟪a i, x⟫_ℝ = 0 ∧ ⟪a j, x⟫_ℝ = 0) }
  have hW_pc : IsPathConnected W := by
    -- Any `p ∈ W` has `p ≠ 0`, and for each `i ≠ j`, `(β • a i - α • a j) ≠ 0` (since `a i ≠ ± a j`!).
    have havoid_zero : ∀ p : EuclideanVec (k + 1), p ≠ 0 →
        ∃ b : EuclideanVec (k + 1), b ≠ 0 ∧ ⟪b, p⟫_ℝ = 0 := by
      intro p hp
      have hne_top : (ℝ ∙ p)ᗮ ≠ (⊥ : Submodule ℝ (EuclideanVec (k + 1))) := by
        intro hbot
        have hfin : Module.finrank ℝ (ℝ ∙ p) + Module.finrank ℝ (ℝ ∙ p)ᗮ = Module.finrank ℝ (EuclideanVec (k + 1)) :=
          Submodule.finrank_add_finrank_orthogonal (ℝ ∙ p)
        rw [hbot, finrank_bot, add_zero, finrank_euclideanSpace_fin] at hfin
        have hle1 : Module.finrank ℝ (ℝ ∙ p) ≤ 1 := (finrank_span_singleton hp).le
        omega
      obtain ⟨b, hb, hbne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_top
      exact ⟨b, hbne, by rw [real_inner_comm]; exact (Submodule.mem_orthogonal_singleton_iff_inner_right).mp hb⟩
    have hcone_hyp : ∀ (p : EuclideanVec (k + 1)), p ∈ W → ∀ (i j : Fin m), i ≠ j →
        ∃ b : EuclideanVec (k + 1), b ≠ 0 ∧
          ∀ q : EuclideanVec (k + 1),
            (∃ t : ℝ, ⟪a i, (1 - t) • p + t • q⟫_ℝ = 0 ∧ ⟪a j, (1 - t) • p + t • q⟫_ℝ = 0) →
            ⟪b, q⟫_ℝ = 0 := by
      intro p hp i j hij
      set α := ⟪a i, p⟫_ℝ
      set β := ⟪a j, p⟫_ℝ
      have hab : α ≠ 0 ∨ β ≠ 0 := by
        by_contra h0; push Not at h0; exact hp.2 i j hij ⟨h0.1, h0.2⟩
      have hne0 : β • a i - α • a j ≠ 0 := by
        intro h0
        have hsub : β • a i = α • a j := sub_eq_zero.mp h0
        rcases hab with hα | hβ
        · have haj : a j = (β / α) • a i := by
            rw [div_eq_inv_mul, mul_smul, hsub, smul_smul, inv_mul_cancel₀ hα, one_smul]
          have hnorm := congrArg norm haj
          rw [ha j, norm_smul, Real.norm_eq_abs, ha i, mul_one] at hnorm
          rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hnorm.symm with h1 | hm1
          · exact (hdist i j hij).1 (by rw [haj, h1, one_smul])
          · exact (hdist i j hij).2 (by rw [haj, hm1, neg_one_smul, neg_neg])
        · have hai : a i = (α / β) • a j := by
            rw [div_eq_inv_mul, mul_smul, ← hsub, smul_smul, inv_mul_cancel₀ hβ, one_smul]
          have hnorm := congrArg norm hai
          rw [ha i, norm_smul, Real.norm_eq_abs, ha j, mul_one] at hnorm
          rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hnorm.symm with h1 | hm1
          · exact (hdist i j hij).1 (by rw [hai, h1, one_smul])
          · exact (hdist i j hij).2 (by rw [hai, hm1, neg_one_smul])
      refine ⟨β • a i - α • a j, hne0, fun q ⟨t, hti, htj⟩ => ?_⟩
      simp only [inner_add_right, inner_smul_right] at hti htj
      have ht_ne : t ≠ 0 := by
        intro ht0; subst ht0
        simp only [sub_zero, one_mul, zero_mul, add_zero] at hti htj
        exact hp.2 i j hij ⟨hti, htj⟩
      have hmul : t * (β * ⟪a i, q⟫_ℝ - α * ⟪a j, q⟫_ℝ) = 0 := by
        have h1 : t * ⟪a i, q⟫_ℝ = -(1 - t) * α := by dsimp only [α]; linarith
        have h2 : t * ⟪a j, q⟫_ℝ = -(1 - t) * β := by dsimp only [β]; linarith
        calc t * (β * ⟪a i, q⟫_ℝ - α * ⟪a j, q⟫_ℝ)
            = β * (t * ⟪a i, q⟫_ℝ) - α * (t * ⟪a j, q⟫_ℝ) := by ring
          _ = β * (-(1 - t) * α) - α * (-(1 - t) * β) := by rw [h1, h2]
          _ = 0 := by ring
      have hzero : β * ⟪a i, q⟫_ℝ - α * ⟪a j, q⟫_ℝ = 0 := (mul_eq_zero.mp hmul).resolve_left ht_ne
      simp only [inner_sub_left, inner_smul_left, RCLike.conj_to_real]; linarith
    obtain ⟨x₀, hx₀⟩ := exists_notMem_finite_hyperplanes (by omega)
      (Fin.cons (stdBasisVec ⟨0, by omega⟩) a)
      (Fin.cases (by simp [stdBasisVec]) fun i h0 => by
        simp only [Fin.cons_succ] at h0; have := ha i; rw [h0, norm_zero] at this; norm_num at this)
      (fun _ => 0)
    have hx₀W : x₀ ∈ W := ⟨fun h0 => hx₀ 0 (by simp [h0]),
      fun i j _ ⟨hi, _⟩ => hx₀ i.succ (by simpa using hi)⟩
    refine ⟨x₀, hx₀W, fun q hq => ?_⟩
    let P := { ij : Fin m × Fin m // ij.1 ≠ ij.2 }
    choose bp hbp_ne hbp_spec using fun ij : P => hcone_hyp x₀ hx₀W ij.1.1 ij.1.2 ij.2
    choose bq hbq_ne hbq_spec using fun ij : P => hcone_hyp q hq ij.1.1 ij.1.2 ij.2
    obtain ⟨bp0, hbp0_ne, hbp0_orth⟩ := havoid_zero x₀ hx₀W.1
    obtain ⟨bq0, hbq0_ne, hbq0_orth⟩ := havoid_zero q hq.1
    let bAll : (P ⊕ P) ⊕ Bool → EuclideanVec (k + 1) :=
      Sum.elim (Sum.elim bp bq) (fun b => if b then bq0 else bp0)
    obtain ⟨c, hc⟩ := exists_notMem_finite_hyperplanes (by omega) bAll
      (fun u => by rcases u with (u | u) | b; exact hbp_ne u; exact hbq_ne u; cases b <;> assumption)
      (fun _ => 0)
    have hseg_p : ∀ t : Set.Icc (0 : ℝ) 1, (1 - (t : ℝ)) • x₀ + (t : ℝ) • c ∈ W := by
      intro t
      refine ⟨fun h0 => ?_, fun i j hij ⟨hi, hj⟩ =>
        hc (Sum.inl (Sum.inl ⟨(i, j), hij⟩)) (hbp_spec ⟨(i, j), hij⟩ c ⟨t.1, hi, hj⟩)⟩
      have hinner := congrArg (fun v => ⟪bp0, v⟫_ℝ) h0
      simp only [inner_add_right, inner_smul_right, hbp0_orth, mul_zero, zero_add, inner_zero_right] at hinner
      rcases mul_eq_zero.mp hinner with ht0 | hc0
      · rw [ht0] at h0; simp only [sub_zero, one_smul, zero_smul, add_zero] at h0; exact hx₀W.1 h0
      · exact hc (Sum.inr false) hc0
    have hseg_q : ∀ t : Set.Icc (0 : ℝ) 1, (1 - (t : ℝ)) • q + (t : ℝ) • c ∈ W := by
      intro t
      refine ⟨fun h0 => ?_, fun i j hij ⟨hi, hj⟩ =>
        hc (Sum.inl (Sum.inr ⟨(i, j), hij⟩)) (hbq_spec ⟨(i, j), hij⟩ c ⟨t.1, hi, hj⟩)⟩
      have hinner := congrArg (fun v => ⟪bq0, v⟫_ℝ) h0
      simp only [inner_add_right, inner_smul_right, hbq0_orth, mul_zero, zero_add, inner_zero_right] at hinner
      rcases mul_eq_zero.mp hinner with ht0 | hc0
      · rw [ht0] at h0; simp only [sub_zero, one_smul, zero_smul, add_zero] at h0; exact hq.1 h0
      · exact hc (Sum.inr true) hc0
    have hjoin1 : JoinedIn W x₀ c :=
      ⟨{ toFun := fun t => (1 - (t : ℝ)) • x₀ + (t : ℝ) • c
         continuous_toFun := ((continuous_const.sub continuous_subtypeVal).smul continuous_const).add
           (continuous_subtypeVal.smul continuous_const)
         source' := by simp
         target' := by simp }, hseg_p⟩
    have hjoin2 : JoinedIn W c q :=
      ⟨{ toFun := fun t => (1 - (t : ℝ)) • c + (t : ℝ) • q
         continuous_toFun := ((continuous_const.sub continuous_subtypeVal).smul continuous_const).add
           (continuous_subtypeVal.smul continuous_const)
         source' := by simp
         target' := by simp }, fun t => by
        change (1 - (t : ℝ)) • c + (t : ℝ) • q ∈ W
        have := hseg_q ⟨1 - (t : ℝ), sub_nonneg.mpr t.2.2, by linarith [t.2.1]⟩
        simpa only [sub_sub_cancel, add_comm] using this⟩
    exact hjoin1.trans hjoin2
  -- Project `W` radially onto `Zᶜ ⊂ ArcSphere k`!
  let normPt : ∀ (x : EuclideanVec (k + 1)), x ≠ 0 → ArcSphere k := fun x hx =>
    ⟨⟨‖x‖⁻¹ • x, by
      have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
        inv_mul_cancel₀ hpos.ne']⟩⟩
  have hnormPt_mem : ∀ x (hx : x ∈ W), normPt x hx.1 ∈ Zᶜ := by
    intro x hx hmem
    simp only [Z, Set.mem_iUnion, Set.mem_ofPred_eq] at hmem
    rcases hmem with ⟨i, j, hij, hi, hj⟩
    simp only [normPt, inner_smul_right] at hi hj
    have hpos : 0 < ‖x‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hx.1)
    exact hx.2 i j hij ⟨(mul_eq_zero.mp hi).resolve_left hpos.ne',
      (mul_eq_zero.mp hj).resolve_left hpos.ne'⟩
  obtain ⟨x₀, hx₀W, hW_join⟩ := hW_pc
  have hZc_pc : IsPathConnected Zᶜ := by
    refine ⟨normPt x₀ hx₀W.1, hnormPt_mem x₀ hx₀W, fun u hu => ?_⟩
    have hu_ne : u.toSphere.1 ≠ 0 := fun h0 => by
      have := u.norm_vec; rw [h0, norm_zero] at this; norm_num at this
    have huW : u.toSphere.1 ∈ W := ⟨hu_ne, fun i j hij ⟨hi, hj⟩ => hu (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hij, hi, hj⟩⟩⟩)⟩
    obtain ⟨γ, hγW⟩ := hW_join huW
    have hγ_cont : Continuous (fun t => normPt (γ t) (hγW t).1) := by
      rw [← (ArcSphere.toSphereHomeo k).comp_continuous_iff]
      refine Continuous.subtype_mk ?_ _
      exact ((continuous_norm.comp γ.continuous).inv₀ fun t => norm_ne_zero_iff.mpr (hγW t).1).smul γ.continuous
    refine ⟨{ toFun := fun t => normPt (γ t) (hγW t).1
              continuous_toFun := hγ_cont
              source' := ArcSphere.ext (Subtype.ext (by simp [normPt, γ.source]))
              target' := ArcSphere.ext (Subtype.ext (by simp [normPt, γ.target, u.norm_vec])) },
      fun t => hnormPt_mem (γ t) (hγW t)⟩
  exact hZc_pc.isConnected

end Codim2Connected

/-! ## Section 4: Local Conical Decomposition & Deduplication on `S^k` and `ℝ^d` -/

section LocalConicalDecomposition

/-- Any nonempty open set in `ArcSphere k` contains a point outside a finite union of great spheres
    `{ u | ⟪a i, u⟫ = 0 }` (`‖a i‖ = 1`). -/
lemma exists_mem_open_avoid_great_spheres {k m : ℕ}
    {V : Set (ArcSphere k)} (hV_open : IsOpen V) (hV_ne : V.Nonempty)
    (a : Fin m → EuclideanVec (k + 1)) (ha : ∀ i, ‖a i‖ = 1) :
    ∃ u ∈ V, ∀ i : Fin m, ⟪a i, u.toSphere.1⟫_ℝ ≠ 0 := by
  -- Use `sphSurfMeasure k`! On `S^k`, every nonempty open set has positive `sphSurfMeasure`,
  -- while each great sphere has `sphSurfMeasure = 0`!
  let V' : Set (Metric.sphere (0 : EuclideanVec (k + 1)) 1) := (ArcSphere.toSphereHomeo k) '' V
  have hV'_open : IsOpen V' := (ArcSphere.toSphereHomeo k).isOpenMap V hV_open
  have hV'_ne : V'.Nonempty := hV_ne.image _
  have hpos : 0 < sphSurfMeasure k V' := by
    unfold sphSurfMeasure
    rw [Measure.toSphere_apply' _ hV'_open.measurableSet, finrank_euclideanSpace_fin]
    have hcone_open : IsOpen (Ioo (0 : ℝ) 1 • (Subtype.val '' V')) := by
      let e0 := homeomorphUnitSphereProd (EuclideanVec (k + 1))
      have him : Ioo (0 : ℝ) 1 • (Subtype.val '' V') =
          (Subtype.val ∘ e0.symm) '' (V' ×ˢ Set.Iio (⟨1, Set.mem_Ioi.2 one_pos⟩ : Set.Ioi (0 : ℝ))) := by
        ext x
        simp only [Set.mem_smul, Set.mem_image, Set.mem_prod, Set.mem_Ioo, Set.mem_Iio,
          Function.comp_apply, Prod.exists, e0]
        constructor
        · rintro ⟨r, ⟨hr0, hr1⟩, y, ⟨u, hu, rfl⟩, rfl⟩
          exact ⟨u, ⟨r, hr0⟩, ⟨hu, hr1⟩, rfl⟩
        · rintro ⟨u, r, ⟨hu, hr1⟩, rfl⟩
          exact ⟨r.1, ⟨r.2, hr1⟩, u.1, ⟨u, hu, rfl⟩, rfl⟩
      rw [him]
      have hsub_open : IsOpen { x : EuclideanVec (k + 1) | x ≠ 0 } := isOpen_ne
      exact (hsub_open.isOpenEmbedding_subtypeVal.comp e0.symm.isOpenEmbedding).isOpenMap _
        (hV'_open.prod isOpen_Iio)
    have hcone_ne : (Ioo (0 : ℝ) 1 • (Subtype.val '' V')).Nonempty := by
      obtain ⟨u, hu⟩ := hV'_ne
      exact ⟨(1 / 2 : ℝ) • u.1, 1 / 2, ⟨by norm_num, by norm_num⟩, u.1, ⟨u, hu, rfl⟩, rfl⟩
    exact ENNReal.mul_pos (by simp) (hcone_open.measure_ne_zero volume hcone_ne)
  let Z' : Set (Metric.sphere (0 : EuclideanVec (k + 1)) 1) :=
    ⋃ i : Fin m, { u | ⟪a i, u.1⟫_ℝ = 0 }
  have hZ'_null : sphSurfMeasure k Z' = 0 :=
    measure_iUnion_null fun i => sphSurfMeasure_hyperplane_zero (fun h0 => by
      have := ha i; rw [h0, norm_zero] at this; norm_num at this)
  have hdiff_ne : (V' \ Z').Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.diff_eq_empty] at hemp
    exact hpos.ne' (measure_mono_null hemp hZ'_null)
  obtain ⟨u, huV', huZ'⟩ := hdiff_ne
  obtain ⟨u₀, hu₀V, rfl⟩ := huV'
  exact ⟨u₀, hu₀V, fun i hi => huZ' (Set.mem_iUnion.mpr ⟨i, hi⟩)⟩

/-- `ArcSphere k` is connected for all `k ≥ 1` (image of `ℝ^{k+1} \ {0}` under radial normalization). -/
lemma isConnected_univ_arcSphere {k : ℕ} (hk : 1 ≤ k) :
    IsConnected (Set.univ : Set (ArcSphere k)) := by
  -- Use `isConnected_compl_codim2_sphere`? No, that needed `2 ≤ k`! For `1 ≤ k`, `ℝ^{k+1} \ {0}` is
  -- connected directly via a 2-segment path avoiding `0` (pick `w ⊥ p, q`? For `k = 1`, `ℝ^2 \ {0}`
  -- is connected via `p → c → q` picking `c` off `ℝ p ∪ ℝ q`!).
  let W : Set (EuclideanVec (k + 1)) := { x | x ≠ 0 }
  have havoid : ∀ p : EuclideanVec (k + 1), p ≠ 0 → ∃ b : EuclideanVec (k + 1), b ≠ 0 ∧ ⟪b, p⟫_ℝ = 0 := by
    intro p hp
    have hne_bot : (ℝ ∙ p)ᗮ ≠ (⊥ : Submodule ℝ (EuclideanVec (k + 1))) := by
      intro hbot
      have hfin := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ p)
      rw [hbot, finrank_bot, add_zero, finrank_euclideanSpace_fin] at hfin
      have hle1 : Module.finrank ℝ (ℝ ∙ p) ≤ 1 := (finrank_span_singleton hp).le
      omega
    obtain ⟨b, hb, hbne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    exact ⟨b, hbne, by rw [real_inner_comm]; exact (Submodule.mem_orthogonal_singleton_iff_inner_right).mp hb⟩
  have hW_pc : IsPathConnected W := by
    let x₀ : EuclideanVec (k + 1) := stdBasisVec ⟨0, by omega⟩
    have hx₀ : x₀ ∈ W := by simp [W, x₀, stdBasisVec]
    refine ⟨x₀, hx₀, fun q hq => ?_⟩
    obtain ⟨bp, hbp_ne, hbp0⟩ := havoid x₀ hx₀
    obtain ⟨bq, hbq_ne, hbq0⟩ := havoid q hq
    obtain ⟨c, hc⟩ := exists_notMem_finite_hyperplanes (by omega)
      (fun b : Bool => if b then bq else bp) (fun b => by cases b <;> assumption) (fun _ => 0)
    have hseg_p : ∀ t : Set.Icc (0 : ℝ) 1, (1 - (t : ℝ)) • x₀ + (t : ℝ) • c ∈ W := fun t h0 => by
      have hi := congrArg (fun v => ⟪bp, v⟫_ℝ) h0
      simp only [inner_add_right, inner_smul_right, hbp0, mul_zero, zero_add, inner_zero_right] at hi
      rcases mul_eq_zero.mp hi with ht0 | hc0
      · rw [ht0] at h0; simp only [sub_zero, one_smul, zero_smul, add_zero] at h0; exact hx₀ h0
      · exact hc false hc0
    have hseg_q : ∀ t : Set.Icc (0 : ℝ) 1, (1 - (t : ℝ)) • q + (t : ℝ) • c ∈ W := fun t h0 => by
      have hi := congrArg (fun v => ⟪bq, v⟫_ℝ) h0
      simp only [inner_add_right, inner_smul_right, hbq0, mul_zero, zero_add, inner_zero_right] at hi
      rcases mul_eq_zero.mp hi with ht0 | hc0
      · rw [ht0] at h0; simp only [sub_zero, one_smul, zero_smul, add_zero] at h0; exact hq h0
      · exact hc true hc0
    have hjoin1 : JoinedIn W x₀ c :=
      ⟨{ toFun := fun t => (1 - (t : ℝ)) • x₀ + (t : ℝ) • c
         continuous_toFun := ((continuous_const.sub continuous_subtypeVal).smul continuous_const).add
           (continuous_subtypeVal.smul continuous_const)
         source' := by simp
         target' := by simp }, hseg_p⟩
    have hjoin2 : JoinedIn W c q :=
      ⟨{ toFun := fun t => (1 - (t : ℝ)) • c + (t : ℝ) • q
         continuous_toFun := ((continuous_const.sub continuous_subtypeVal).smul continuous_const).add
           (continuous_subtypeVal.smul continuous_const)
         source' := by simp
         target' := by simp }, fun t => by
        change (1 - (t : ℝ)) • c + (t : ℝ) • q ∈ W
        have := hseg_q ⟨1 - (t : ℝ), sub_nonneg.mpr t.2.2, by linarith [t.2.1]⟩
        simpa only [sub_sub_cancel, add_comm] using this⟩
    exact hjoin1.trans hjoin2
  let normPt : ∀ (x : EuclideanVec (k + 1)), x ≠ 0 → ArcSphere k := fun x hx =>
    ⟨⟨‖x‖⁻¹ • x, by
      have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
        inv_mul_cancel₀ hpos.ne']⟩⟩
  obtain ⟨x₀, hx₀W, hW_join⟩ := hW_pc
  have huniv_pc : IsPathConnected (Set.univ : Set (ArcSphere k)) := by
    refine ⟨normPt x₀ hx₀W, Set.mem_univ _, fun u _ => ?_⟩
    have hu0 : u.toSphere.1 ≠ 0 := fun h0 => by have := u.norm_vec; rw [h0, norm_zero] at this; norm_num at this
    obtain ⟨γ, hγW⟩ := hW_join hu0
    have hγ_cont : Continuous (fun t => normPt (γ t) (hγW t)) := by
      rw [← (ArcSphere.toSphereHomeo k).comp_continuous_iff]
      refine Continuous.subtype_mk ?_ _
      exact ((continuous_norm.comp γ.continuous).inv₀ fun t => norm_ne_zero_iff.mpr (hγW t)).smul γ.continuous
    exact ⟨{ toFun := fun t => normPt (γ t) (hγW t)
             continuous_toFun := hγ_cont
             source' := ArcSphere.ext (Subtype.ext (by simp [normPt, γ.source]))
             target' := ArcSphere.ext (Subtype.ext (by simp [normPt, γ.target, u.norm_vec])) },
      fun _ => Set.mem_univ _⟩
  exact huniv_pc.isConnected

/-- Every open sign cell `C_σ = { u ∈ S^k | ∀ i, sign(⟪a i, u⟫) = σ i }` (`k ≥ 1`) is preconnected! -/
lemma isPreconnected_sphere_sign_cell {k m : ℕ} (hk : 1 ≤ k)
    (a : Fin m → EuclideanVec (k + 1)) (σ : Fin m → Bool) :
    IsPreconnected { u : ArcSphere k |
      ∀ i, if σ i then ⟪a i, u.toSphere.1⟫_ℝ < 0 else 0 < ⟪a i, u.toSphere.1⟫_ℝ } := by
  let K : Set (EuclideanVec (k + 1)) :=
    { x | ∀ i, if σ i then ⟪a i, x⟫_ℝ < 0 else 0 < ⟪a i, x⟫_ℝ }
  have hK_conv : Convex ℝ K := by
    intro x hx y hy s t hs ht hst i
    have hxi := hx i
    have hyi := hy i
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    cases hb : σ i
    · rw [hb] at hxi hyi; simp only [Bool.false_eq_true, ↓reduceIte] at hxi hyi ⊢
      rcases eq_or_lt_of_le hs with rfl | hs_pos
      · have : t = 1 := by linarith
        subst this; simpa using hyi
      · nlinarith
    · rw [hb] at hxi hyi; simp only [↓reduceIte] at hxi hyi ⊢
      rcases eq_or_lt_of_le hs with rfl | hs_pos
      · have : t = 1 := by linarith
        subst this; simpa using hyi
      · nlinarith
  by_cases hne : ({ u : ArcSphere k |
      ∀ i, if σ i then ⟪a i, u.toSphere.1⟫_ℝ < 0 else 0 < ⟪a i, u.toSphere.1⟫_ℝ }).Nonempty
  · by_cases hm : 0 < m
    · have hK_ne0 : ∀ x ∈ K, x ≠ 0 := fun x hx h0 => by
        have h := hx ⟨0, hm⟩; rw [h0, inner_zero_right] at h
        cases σ ⟨0, hm⟩ <;> simp at h
      obtain ⟨u₀, hu₀⟩ := hne
      have hpc : IsPathConnected { u : ArcSphere k |
          ∀ i, if σ i then ⟪a i, u.toSphere.1⟫_ℝ < 0 else 0 < ⟪a i, u.toSphere.1⟫_ℝ } := by
        refine ⟨u₀, hu₀, fun u hu => ?_⟩
        have hsegK : ∀ t : Set.Icc (0 : ℝ) 1, (1 - (t : ℝ)) • u₀.toSphere.1 + (t : ℝ) • u.toSphere.1 ∈ K :=
          fun t => hK_conv hu₀ hu (sub_nonneg.mpr t.2.2) t.2.1 (by ring)
        let normPt : ∀ (x : EuclideanVec (k + 1)), x ≠ 0 → ArcSphere k := fun x hx =>
          ⟨⟨‖x‖⁻¹ • x, by
            have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
            rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
              inv_mul_cancel₀ hpos.ne']⟩⟩
        have hlin_cont : Continuous (fun t : Set.Icc (0 : ℝ) 1 => (1 - (t : ℝ)) • u₀.toSphere.1 + (t : ℝ) • u.toSphere.1) :=
          ((continuous_const.sub continuous_subtypeVal).smul continuous_const).add
            (continuous_subtypeVal.smul continuous_const)
        have hγ_cont : Continuous (fun t : Set.Icc (0 : ℝ) 1 => normPt _ (hK_ne0 _ (hsegK t))) := by
          rw [← (ArcSphere.toSphereHomeo k).comp_continuous_iff]
          refine Continuous.subtype_mk ?_ _
          exact ((continuous_norm.comp hlin_cont).inv₀ fun t => norm_ne_zero_iff.mpr (hK_ne0 _ (hsegK t))).smul hlin_cont
        refine ⟨{ toFun := fun t => normPt _ (hK_ne0 _ (hsegK t))
                  continuous_toFun := hγ_cont
                  source' := ArcSphere.ext (Subtype.ext (by simp [normPt, u₀.norm_vec]))
                  target' := ArcSphere.ext (Subtype.ext (by simp [normPt, u.norm_vec])) }, fun t i => ?_⟩
        change if σ i then ⟪a i, (normPt _ (hK_ne0 _ (hsegK t))).toSphere.1⟫_ℝ < 0
          else 0 < ⟪a i, (normPt _ (hK_ne0 _ (hsegK t))).toSphere.1⟫_ℝ
        have hxi := hsegK t i
        have hpos : 0 < ‖(1 - (t : ℝ)) • u₀.toSphere.1 + (t : ℝ) • u.toSphere.1‖⁻¹ :=
          inv_pos.mpr (norm_pos_iff.mpr (hK_ne0 _ (hsegK t)))
        simp only [normPt, inner_smul_right]
        cases hb : σ i
        · rw [hb] at hxi; simp only [Bool.false_eq_true, ↓reduceIte] at hxi ⊢; positivity
        · rw [hb] at hxi; simp only [↓reduceIte] at hxi ⊢; exact mul_neg_of_pos_of_neg hpos hxi
      exact hpc.isConnected.isPreconnected
    · have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm
      subst hm0
      have huniv : { u : ArcSphere k |
          ∀ i : Fin 0, if σ i then ⟪a i, u.toSphere.1⟫_ℝ < 0 else 0 < ⟪a i, u.toSphere.1⟫_ℝ } = Set.univ := by
        ext u; simp
      rw [huniv]
      exact (isConnected_univ_arcSphere hk).isPreconnected
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact isPreconnected_empty

/-- Any open arrangement-compatible subset `W ⊆ ArcSphere k` (`k ≥ 1`) has finitely many
    connected components! -/
lemma finite_connectedComponents_of_arrangement {k m : ℕ} (hk : 1 ≤ k)
    {W : Set (ArcSphere k)} (hW_open : IsOpen W)
    (a : Fin m → EuclideanVec (k + 1)) (ha : ∀ i, ‖a i‖ = 1)
    (hcompat : ∀ σ : Fin m → Bool,
      let C : Set (ArcSphere k) := { u | ∀ i, if σ i then ⟪a i, u.toSphere.1⟫_ℝ < 0 else 0 < ⟪a i, u.toSphere.1⟫_ℝ }
      C ⊆ W ∨ Disjoint C W) :
    { C : Set (ArcSphere k) | ∃ u ∈ W, C = connectedComponentIn W u }.Finite := by
  -- Map each component `C = connectedComponentIn W u` to a sign vector `σ : Fin m → Bool` whose
  -- cell `cell σ` intersects `C` (hence `cell σ ⊆ C`!); this map is INJECTIVE into `Fin m → Bool` (finite)!
  let cell : (Fin m → Bool) → Set (ArcSphere k) := fun σ =>
    { u | ∀ i, if σ i then ⟪a i, u.toSphere.1⟫_ℝ < 0 else 0 < ⟪a i, u.toSphere.1⟫_ℝ }
  have hex_sig : ∀ C ∈ { C : Set (ArcSphere k) | ∃ u ∈ W, C = connectedComponentIn W u },
      ∃ σ : Fin m → Bool, (cell σ).Nonempty ∧ cell σ ⊆ C := by
    rintro C ⟨u, huW, rfl⟩
    have hC_open : IsOpen (connectedComponentIn W u) := isOpen_connectedComponentIn_arcSphere hW_open u
    have hC_ne : (connectedComponentIn W u).Nonempty := ⟨u, mem_connectedComponentIn huW⟩
    obtain ⟨v, hvC, hv_avoid⟩ := exists_mem_open_avoid_great_spheres hC_open hC_ne a ha
    let σ : Fin m → Bool := fun i => decide (⟪a i, v.toSphere.1⟫_ℝ < 0)
    have hv_cell : v ∈ cell σ := fun i => by
      by_cases hlt : ⟪a i, v.toSphere.1⟫_ℝ < 0
      · simp [σ, hlt]
      · simp only [σ, hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm (hv_avoid i))
    have hcell_sub_W : cell σ ⊆ W := by
      rcases hcompat σ with hsub | hdisj
      · exact hsub
      · exfalso
        exact Set.disjoint_left.mp hdisj hv_cell (connectedComponentIn_subset W u hvC)
    have hcell_pre : IsPreconnected (cell σ) := isPreconnected_sphere_sign_cell hk a σ
    have hcell_sub_C : cell σ ⊆ connectedComponentIn W u := by
      have hconn_eq : connectedComponentIn W u = connectedComponentIn W v :=
        connectedComponentIn_eq hvC
      rw [hconn_eq]
      exact hcell_pre.subset_connectedComponentIn hv_cell hcell_sub_W
    exact ⟨σ, ⟨v, hv_cell⟩, hcell_sub_C⟩
  have hfin : Finite (Fin m → Bool) := inferInstance
  -- Define an injection from `{ C // ... }` to `Fin m → Bool`!
  let S := { C : Set (ArcSphere k) | ∃ u ∈ W, C = connectedComponentIn W u }
  let f : S → (Fin m → Bool) := fun C => Classical.choose (hex_sig C.1 C.2)
  have hf_inj : Function.Injective f := by
    rintro ⟨C₁, u₁, hu₁, rfl⟩ ⟨C₂, u₂, hu₂, rfl⟩ heq
    have h1 := Classical.choose_spec (hex_sig _ ⟨u₁, hu₁, rfl⟩)
    have h2 := Classical.choose_spec (hex_sig _ ⟨u₂, hu₂, rfl⟩)
    change Classical.choose (hex_sig _ ⟨u₁, hu₁, rfl⟩) = Classical.choose (hex_sig _ ⟨u₂, hu₂, rfl⟩) at heq
    rw [heq] at h1
    obtain ⟨w, hw⟩ := h1.1
    have hw1 : w ∈ connectedComponentIn W u₁ := h1.2 hw
    have hw2 : w ∈ connectedComponentIn W u₂ := h2.2 hw
    apply Subtype.ext
    exact (connectedComponentIn_eq hw1).trans (connectedComponentIn_eq hw2).symm
  have : Finite S := Finite.of_injective f hf_inj
  exact Set.toFinite S

/-- Deduplicate the great-hypersphere arrangement of any `D : ProperSphericalDomain k`
    so `a i ≠ ± a j` for all `i ≠ j`, preserving cell-compatibility. -/
lemma dedup_spherical_arrangement {k : ℕ} (D : ProperSphericalDomain k) :
    ∃ (m' : ℕ) (a : Fin m' → EuclideanVec (k + 1)),
      (∀ i, ‖a i‖ = 1) ∧
      (∀ i j : Fin m', i ≠ j → a i ≠ a j ∧ a i ≠ -a j) ∧
      (∀ σ : Fin m' → Bool,
        let C : Set (ArcSphere k) :=
          { u | ∀ i, if σ i then ⟪a i, u.toSphere.1⟫_ℝ < 0 else 0 < ⟪a i, u.toSphere.1⟫_ℝ }
        C ⊆ D.U ∨ Disjoint C D.U) := by
  let Hset : Fin D.m → Set (EuclideanVec (k + 1)) := fun i => { v | ⟪D.hyp i, v⟫_ℝ = 0 }
  let S_H : Finset (Set (EuclideanVec (k + 1))) := Finset.univ.image Hset
  let e_H : Fin S_H.card ≃ { H // H ∈ S_H } := (Fintype.equivFinOfCardEq (Fintype.card_coe S_H)).symm
  have hex_rep : ∀ j : Fin S_H.card, ∃ i : Fin D.m, Hset i = (e_H j).1 := fun j => by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (e_H j).2; exact ⟨i, hi⟩
  choose rep hrep using hex_rep
  have hsame : ∀ i₁ i₂ : Fin D.m, Hset i₁ = Hset i₂ → D.hyp i₁ = D.hyp i₂ ∨ D.hyp i₁ = -D.hyp i₂ := by
    intro i₁ i₂ heq
    set c := ⟪D.hyp i₁, D.hyp i₂⟫_ℝ
    have h11 : ⟪D.hyp i₁, D.hyp i₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, D.hyp_unit i₁]; norm_num
    let w := D.hyp i₂ - c • D.hyp i₁
    have hw1 : ⟪D.hyp i₁, w⟫_ℝ = 0 := by simp [w, inner_sub_right, inner_smul_right, D.hyp_unit i₁, c]
    have hw2 : ⟪D.hyp i₂, w⟫_ℝ = 0 := by
      have : w ∈ Hset i₁ := hw1
      rw [heq] at this; exact this
    have hww : ⟪w, w⟫_ℝ = 0 := by
      calc ⟪w, w⟫_ℝ = ⟪D.hyp i₂ - c • D.hyp i₁, w⟫_ℝ := rfl
        _ = ⟪D.hyp i₂, w⟫_ℝ - c * ⟪D.hyp i₁, w⟫_ℝ := by rw [inner_sub_left, inner_smul_left]; simp
        _ = 0 := by rw [hw1, hw2]; ring
    have h2eq : D.hyp i₂ = c • D.hyp i₁ := sub_eq_zero.mp (inner_self_eq_zero.mp hww)
    have hc : |c| = 1 := by
      have := congrArg norm h2eq
      rw [D.hyp_unit i₂, norm_smul, Real.norm_eq_abs, D.hyp_unit i₁, mul_one] at this
      exact this.symm
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hc with h1 | hm1
    · left; rw [h2eq, h1, one_smul]
    · right; rw [h2eq, hm1, neg_one_smul, neg_neg]
  refine ⟨S_H.card, fun j => D.hyp (rep j), fun j => D.hyp_unit (rep j), ?_, ?_⟩
  · intro i j hij
    have hne : Hset (rep i) ≠ Hset (rep j) := fun heq => hij (e_H.injective (Subtype.ext (by rw [← hrep i, ← hrep j, heq])))
    refine ⟨fun h => hne (by simp [Hset, h]), fun h => hne (by
      ext v; simp only [Hset, Set.mem_ofPred_eq, h, inner_neg_left, neg_eq_zero])⟩
  · intro σ C
    let idxOf : Fin D.m → Fin S_H.card := fun i =>
      e_H.symm ⟨Hset i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
    have hidx : ∀ i, Hset i = Hset (rep (idxOf i)) := fun i => by rw [hrep (idxOf i)]; simp [idxOf]
    let σ₀ : Fin D.m → Bool := fun i =>
      if D.hyp i = D.hyp (rep (idxOf i)) then σ (idxOf i) else !(σ (idxOf i))
    have hC_sub : C ⊆ { u : ArcSphere k |
        ∀ i, if σ₀ i then ⟪D.hyp i, u.toSphere.1⟫_ℝ < 0 else 0 < ⟪D.hyp i, u.toSphere.1⟫_ℝ } := by
      intro u hu i
      have hi := hu (idxOf i)
      rcases hsame i (rep (idxOf i)) (hidx i) with heq | hneg
      · simp only [σ₀, heq, ↓reduceIte]; exact hi
      · have hne : D.hyp i ≠ D.hyp (rep (idxOf i)) := fun h => by
          have h2 : D.hyp (rep (idxOf i)) + D.hyp (rep (idxOf i)) = 0 := by
            conv_lhs => rhs; rw [← h, hneg]
            abel
          have h0 : D.hyp (rep (idxOf i)) = 0 :=
            smul_right_injective (EuclideanVec (k + 1)) (two_ne_zero (α := ℝ))
              (show (2 : ℝ) • D.hyp (rep (idxOf i)) = (2 : ℝ) • 0 by rw [two_smul, h2, smul_zero])
          have := D.hyp_unit (rep (idxOf i)); rw [h0, norm_zero] at this; norm_num at this
        simp only [σ₀, hne, ↓reduceIte]
        rw [hneg, inner_neg_left]
        cases hb : σ (idxOf i)
        · rw [hb] at hi; simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hi ⊢; linarith
        · rw [hb] at hi; simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true] at hi ⊢; linarith
    rcases D.cell_compat σ₀ with hsub | hdisj
    · exact Or.inl (hC_sub.trans hsub)
    · exact Or.inr (hdisj.mono_left hC_sub)

/-- **Euclidean Local Conical Decomposition (`d = k + 2`):**
    For any `Q : BoundedPolytope (k + 2) _` with hyperplane arrangement `(n, h)` and any
    `x ∈ frontier Q.carrier`, produces `ρ ∈ (0, 1 / 2]` and finitely many disjoint
    `ProperSphericalDomain (k + 1)` links `Λ : Fin s → ProperSphericalDomain (k + 1)` (`0 < s`)
    such that `x + r • ω ∈ interior Q.carrier ↔ ∃ a, ω ∈ (Λ a).U` for all `0 < r < 2 * ρ`! -/
theorem euclid_local_conical_decomp {k m : ℕ} (Q : BoundedPolytope (k + 2) (by omega))
    (n : Fin m → EuclideanVec (k + 2)) (h : Fin m → ℝ) (hn : ∀ i, ‖n i‖ = 1)
    (hcompat : ∀ σ : Fin m → Bool,
      let C : Set (EuclideanVec (k + 2)) :=
        { y | ∀ i, if σ i then ⟪n i, y⟫_ℝ < h i else h i < ⟪n i, y⟫_ℝ }
      C ⊆ interior Q.carrier ∨ Disjoint C Q.carrier)
    {x : EuclideanVec (k + 2)} (hx : x ∈ frontier Q.carrier) :
    ∃ (ρ : ℝ) (_ : 0 < ρ) (_ : ρ ≤ 1 / 2)
      (s : ℕ) (_ : 0 < s) (Λ : Fin s → ProperSphericalDomain (k + 1)),
      (∀ i : Fin m, ⟪n i, x⟫_ℝ ≠ h i → 2 * ρ < |⟪n i, x⟫_ℝ - h i|) ∧
      (∀ a b : Fin s, a ≠ b → Disjoint (Λ a).U (Λ b).U) ∧
      (∀ (r : ℝ), 0 < r → r < 2 * ρ → ∀ ω : ArcSphere (k + 1),
        x + r • ω.toSphere.1 ∈ interior Q.carrier ↔ ∃ a : Fin s, ω ∈ (Λ a).U) := by
  let Ω := interior Q.carrier
  have hreg : interior (closure Ω) = Ω := by rw [Q.closure_interior_eq]
  -- Choose `ρ ∈ (0, 1 / 2]` strictly smaller than `|⟪n i, x⟫ - h i| / 2` for all `i` with `⟪n i, x⟫ ≠ h i`.
  let offSet : Finset (Fin m) := Finset.univ.filter (fun i => ⟪n i, x⟫_ℝ ≠ h i)
  have hex_ρ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 2 ∧
      ∀ i : Fin m, ⟪n i, x⟫_ℝ ≠ h i → 2 * ρ < |⟪n i, x⟫_ℝ - h i| := by
    by_cases hemp : offSet = ∅
    · refine ⟨1 / 2, by positivity, le_rfl, fun i hi => ?_⟩
      exfalso
      have : i ∈ offSet := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      rw [hemp] at this; exact Finset.notMem_empty i this
    · have hne : offSet.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
      set d_min := offSet.inf' hne (fun i => |⟪n i, x⟫_ℝ - h i|)
      have hd_pos : 0 < d_min := by
        rw [Finset.lt_inf'_iff]; intro i hi
        exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hi).2)
      refine ⟨min (1 / 2) (d_min / 4), lt_min (by positivity) (by positivity), min_le_left _ _, fun i hi => ?_⟩
      have hle : d_min ≤ |⟪n i, x⟫_ℝ - h i| :=
        Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
      have hρ_le : min (1 / 2) (d_min / 4) ≤ d_min / 4 := min_le_right _ _
      linarith
  obtain ⟨ρ, hρ_pos, hρ_le, hρ_sep⟩ := hex_ρ
  -- Sign stability for `i ∉ I_x` inside `B(x, 2 ρ)`:
  have hoff_sign : ∀ (i : Fin m), ⟪n i, x⟫_ℝ ≠ h i → ∀ y ∈ Metric.ball x (2 * ρ),
      (⟪n i, y⟫_ℝ < h i ↔ ⟪n i, x⟫_ℝ < h i) ∧ (h i < ⟪n i, y⟫_ℝ ↔ h i < ⟪n i, x⟫_ℝ) := by
    intro i hi y hy
    have hdiff : |⟪n i, y - x⟫_ℝ| < |⟪n i, x⟫_ℝ - h i| := by
      have hcs := abs_real_inner_le_norm (n i) (y - x)
      rw [hn i, one_mul] at hcs
      have hyx : ‖y - x‖ < 2 * ρ := by rwa [Metric.mem_ball, dist_eq_norm] at hy
      exact lt_of_le_of_lt hcs (lt_trans hyx (hρ_sep i hi))
    rw [inner_sub_right] at hdiff
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · rw [abs_of_neg (sub_neg.mpr hlt)] at hdiff
      have h1 := (abs_lt.mp hdiff).2
      constructor <;> constructor <;> intro _ <;> linarith
    · rw [abs_of_pos (sub_pos.mpr hgt)] at hdiff
      have h1 := (abs_lt.mp hdiff).1
      constructor <;> constructor <;> intro _ <;> linarith
  -- Radial scaling preserves `Ω` inside `B(x, 2 ρ)`!
  have hscale_inv : ∀ (y : EuclideanVec (k + 2)) (lam : ℝ), 0 < lam →
      y ∈ Metric.ball x (2 * ρ) → x + lam • (y - x) ∈ Metric.ball x (2 * ρ) →
      (x + lam • (y - x) ∈ Ω ↔ y ∈ Ω) := by
    -- First show `T_lam(z) = x + lam • (z - x)` preserves `U_cells := ⋃_{C_σ ⊆ Ω} C_σ` inside `B(x, 2 ρ)`!
    let U_cells : Set (EuclideanVec (k + 2)) :=
      ⋃ (σ : Fin m → Bool) (_ : { z | ∀ i, if σ i then ⟪n i, z⟫_ℝ < h i else h i < ⟪n i, z⟫_ℝ } ⊆ Ω),
        { z | ∀ i, if σ i then ⟪n i, z⟫_ℝ < h i else h i < ⟪n i, z⟫_ℝ }
    have hU_sub : U_cells ⊆ Ω := Set.iUnion₂_subset fun _ hsub => hsub
    have hU_dense : closure U_cells = closure Ω := by
      apply Set.Subset.antisymm (closure_mono hU_sub)
      refine closure_minimal (fun z hzΩ => ?_) isClosed_closure
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hzΩ
      set r := min r₀ ε
      have hr : 0 < r := lt_min hr₀ hε
      -- `ball z r` has positive volume, while `⋃ i, H_i` has volume 0!
      have hnull : (volume : Measure (EuclideanVec (k + 2))) (⋃ i : Fin m, { w | ⟪n i, w⟫_ℝ = h i }) = 0 := by
        refine measure_iUnion_null fun i => ?_
        have hne_top : (ℝ ∙ n i)ᗮ ≠ (⊤ : Submodule ℝ (EuclideanVec (k + 2))) := fun htop => by
          have hmem : n i ∈ (ℝ ∙ n i)ᗮ := htop ▸ Submodule.mem_top
          rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hmem
          have := hn i; rw [inner_self_eq_zero.mp hmem, norm_zero] at this; norm_num at this
        let w₀ := (h i) • n i
        have hw₀ : ⟪n i, w₀⟫_ℝ = h i := by simp [w₀, inner_smul_right, real_inner_self_eq_norm_sq, hn i]
        have heq : { w : EuclideanVec (k + 2) | ⟪n i, w⟫_ℝ = h i } =
            (fun w => (-w₀) + w) ⁻¹' ((ℝ ∙ n i)ᗮ : Set (EuclideanVec (k + 2))) := by
          ext w; simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe,
            Submodule.mem_orthogonal_singleton_iff_inner_right, inner_add_right, inner_neg_right, hw₀]
          constructor <;> (intro h'; linarith)
        rw [heq, MeasureTheory.measure_preimage_add]
        exact Measure.addHaar_submodule volume _ hne_top
      have hne : (Metric.ball z r \ ⋃ i : Fin m, { w | ⟪n i, w⟫_ℝ = h i }).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty, Set.diff_eq_empty] at hemp
        exact (Metric.isOpen_ball.measure_ne_zero volume (Metric.nonempty_ball.mpr hr))
          (measure_mono_null hemp hnull)
      obtain ⟨w, hw_ball, hw_avoid⟩ := hne
      let σ : Fin m → Bool := fun i => decide (⟪n i, w⟫_ℝ < h i)
      have hw_cell : w ∈ { y | ∀ i, if σ i then ⟪n i, y⟫_ℝ < h i else h i < ⟪n i, y⟫_ℝ } := fun i => by
        by_cases hlt : ⟪n i, w⟫_ℝ < h i
        · simp [σ, hlt]
        · simp only [σ, hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hne' : ⟪n i, w⟫_ℝ ≠ h i := fun h' => hw_avoid (Set.mem_iUnion.mpr ⟨i, h'⟩)
          exact lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne')
      have hwΩ : w ∈ Ω := hball (Metric.ball_subset_ball (min_le_left _ _) hw_ball)
      have hcell_sub : { y | ∀ i, if σ i then ⟪n i, y⟫_ℝ < h i else h i < ⟪n i, y⟫_ℝ } ⊆ Ω := by
        rcases hcompat σ with hsub | hdisj
        · exact hsub
        · exfalso; exact Set.disjoint_left.mp hdisj hw_cell (interior_subset hwΩ)
      refine ⟨w, Set.mem_iUnion₂.mpr ⟨σ, hcell_sub, hw_cell⟩, ?_⟩
      rw [dist_comm]; exact lt_of_lt_of_le (Metric.mem_ball.mp hw_ball) (min_le_right _ _)
    have hT_cells : ∀ (lam : ℝ), 0 < lam → ∀ z ∈ Metric.ball x (2 * ρ),
        x + lam • (z - x) ∈ Metric.ball x (2 * ρ) → (x + lam • (z - x) ∈ U_cells ↔ z ∈ U_cells) := by
      intro lam hlam z hz hTz
      -- Every sign `⟪n i, z⟫ ≷ h i` equals `⟪n i, x + lam • (z - x)⟫ ≷ h i`!
      have hsign : ∀ i : Fin m,
          (⟪n i, x + lam • (z - x)⟫_ℝ < h i ↔ ⟪n i, z⟫_ℝ < h i) ∧
          (h i < ⟪n i, x + lam • (z - x)⟫_ℝ ↔ h i < ⟪n i, z⟫_ℝ) := by
        intro i
        by_cases hi : ⟪n i, x⟫_ℝ = h i
        · have hcalc : ⟪n i, x + lam • (z - x)⟫_ℝ - h i = lam * (⟪n i, z⟫_ℝ - h i) := by
            simp only [inner_add_right, inner_smul_right, inner_sub_right, hi]; ring
          constructor
          · constructor <;> intro h' <;> nlinarith
          · constructor <;> intro h' <;> nlinarith
        · have h1 := hoff_sign i hi z hz
          have h2 := hoff_sign i hi (x + lam • (z - x)) hTz
          exact ⟨h2.1.trans h1.1.symm, h2.2.trans h1.2.symm⟩
      simp only [U_cells, Set.mem_iUnion, Set.mem_ofPred_eq]
      refine exists_congr fun σ => exists_congr fun _ => forall_congr' fun i => ?_
      cases σ i
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact (hsign i).2
      · simp only [↓reduceIte]; exact (hsign i).1
    have hT_closure : ∀ (lam : ℝ), 0 < lam → ∀ z ∈ Metric.ball x (2 * ρ),
        x + lam • (z - x) ∈ Metric.ball x (2 * ρ) → (x + lam • (z - x) ∈ closure U_cells ↔ z ∈ closure U_cells) := by
      intro lam hlam z hz hTz
      let T : EuclideanVec (k + 2) ≃ₜ EuclideanVec (k + 2) :=
        { toFun := fun w => x + lam • (w - x)
          invFun := fun w => x + lam⁻¹ • (w - x)
          left_inv := fun w => by simp [smul_smul, inv_mul_cancel₀ hlam.ne']
          right_inv := fun w => by simp [smul_smul, mul_inv_cancel₀ hlam.ne']
          continuous_toFun := by fun_prop
          continuous_invFun := by fun_prop }
      let V : Set (EuclideanVec (k + 2)) := Metric.ball x (2 * ρ) ∩ T ⁻¹' Metric.ball x (2 * ρ)
      have hV_open : IsOpen V := Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage T.continuous)
      have hzV : z ∈ V := ⟨hz, hTz⟩
      rw [mem_closure_iff_nhds, mem_closure_iff_nhds]
      constructor
      · intro hT S hS
        have hTS : T '' (S ∩ V) ∈ 𝓝 (T z) := T.isOpenMap.image_mem_nhds (Filter.inter_mem hS (hV_open.mem_nhds hzV))
        obtain ⟨u, ⟨w, ⟨hwS, hwV⟩, rfl⟩, huU⟩ := hT (T '' (S ∩ V)) hTS
        exact ⟨w, hwS, (hT_cells lam hlam w hwV.1 hwV.2).mp huU⟩
      · intro hZ S hS
        have hpre : T ⁻¹' S ∩ V ∈ 𝓝 z := Filter.inter_mem (T.continuous.continuousAt.preimage_mem_nhds hS) (hV_open.mem_nhds hzV)
        obtain ⟨w, ⟨hwS, hwV⟩, hwU⟩ := hZ (T ⁻¹' S ∩ V) hpre
        exact ⟨T w, hwS, (hT_cells lam hlam w hwV.1 hwV.2).mpr hwU⟩
    -- Finally pass to `interior (closure U_cells) = interior (closure Ω) = Ω`!
    intro y lam hlam hy hTy
    let T : EuclideanVec (k + 2) ≃ₜ EuclideanVec (k + 2) :=
      { toFun := fun w => x + lam • (w - x)
        invFun := fun w => x + lam⁻¹ • (w - x)
        left_inv := fun w => by simp [smul_smul, inv_mul_cancel₀ hlam.ne']
        right_inv := fun w => by simp [smul_smul, mul_inv_cancel₀ hlam.ne']
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    let V : Set (EuclideanVec (k + 2)) := Metric.ball x (2 * ρ) ∩ T ⁻¹' Metric.ball x (2 * ρ)
    have hV_open : IsOpen V := Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage T.continuous)
    have hyV : y ∈ V := ⟨hy, hTy⟩
    rw [← hreg, ← hU_dense, mem_interior_iff_mem_nhds, mem_interior_iff_mem_nhds]
    constructor
    · intro hmem
      have h1 : T ⁻¹' closure U_cells ∩ V ∈ 𝓝 y :=
        Filter.inter_mem (T.continuous.continuousAt.preimage_mem_nhds hmem) (hV_open.mem_nhds hyV)
      exact Filter.mem_of_superset h1 fun w ⟨hw1, hwV⟩ => (hT_closure lam hlam w hwV.1 hwV.2).mp hw1
    · intro hmem
      have h1 : T '' (closure U_cells ∩ V) ∈ 𝓝 (T y) :=
        T.isOpenMap.image_mem_nhds (Filter.inter_mem hmem (hV_open.mem_nhds hyV))
      refine Filter.mem_of_superset h1 ?_
      rintro _ ⟨w, ⟨hw1, hwV⟩, rfl⟩
      exact (hT_closure lam hlam w hwV.1 hwV.2).mpr hw1
  -- Define `W := { ω ∈ ArcSphere (k + 1) | x + ρ • ω ∈ Ω }`.
  let W : Set (ArcSphere (k + 1)) := { ω | x + ρ • ω.toSphere.1 ∈ Ω }
  have hW_iff : ∀ (r : ℝ), 0 < r → r < 2 * ρ → ∀ ω : ArcSphere (k + 1),
      x + r • ω.toSphere.1 ∈ Ω ↔ ω ∈ W := by
    intro r hr0 hr ω
    have h1 : x + ρ • ω.toSphere.1 ∈ Metric.ball x (2 * ρ) := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ_pos.le,
        ω.norm_vec, mul_one]; linarith
    have h2 : x + r • ω.toSphere.1 ∈ Metric.ball x (2 * ρ) := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr0.le,
        ω.norm_vec, mul_one]; exact hr
    have heq : x + (r / ρ) • ((x + ρ • ω.toSphere.1) - x) = x + r • ω.toSphere.1 := by
      rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hρ_pos.ne']
    have hsc := hscale_inv (x + ρ • ω.toSphere.1) (r / ρ) (div_pos hr0 hρ_pos) h1 (heq ▸ h2)
    rwa [heq] at hsc
  have hW_open : IsOpen W := by
    have h1 : Continuous (fun ω : ArcSphere (k + 1) => ω.toSphere.1) :=
      continuous_subtypeVal.comp (ArcSphere.toSphereHomeo (k + 1)).continuous
    have hcont : Continuous (fun ω : ArcSphere (k + 1) => x + ρ • ω.toSphere.1) :=
      continuous_const.add (h1.const_smul ρ)
    exact isOpen_interior.preimage hcont
  have hcl_Q : closure Q.carrier = Q.carrier := by rw [← Q.closure_interior_eq, closure_closure]
  have hW_ne : W.Nonempty := by
    have hx_cl : x ∈ closure Ω := by rw [Q.closure_interior_eq]; exact hcl_Q ▸ hx.1
    obtain ⟨y, hyΩ, hyx⟩ := Metric.mem_closure_iff.mp hx_cl (2 * ρ) (by positivity)
    have hyne : y ≠ x := fun h => by subst h; exact hx.2 hyΩ
    have hr0 : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyne)
    have hr : ‖y - x‖ < 2 * ρ := by rwa [dist_comm, dist_eq_norm] at hyx
    let ω : ArcSphere (k + 1) := ⟨⟨‖y - x‖⁻¹ • (y - x), by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr0.le),
        inv_mul_cancel₀ hr0.ne']⟩⟩
    have hy_eq : x + ‖y - x‖ • ω.toSphere.1 = y := by
      simp only [ω, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]; abel
    exact ⟨ω, (hW_iff ‖y - x‖ hr0 hr ω).mp (hy_eq.symm ▸ hyΩ)⟩
  have hW_ne_univ : W ≠ Set.univ := by
    intro huniv
    have hball_cl : Metric.ball x (2 * ρ) ⊆ closure Ω := by
      intro y hy
      by_cases hyx : y = x
      · subst hyx; rw [Q.closure_interior_eq]; exact hcl_Q ▸ hx.1
      · have hr0 : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
        have hr : ‖y - x‖ < 2 * ρ := by rwa [Metric.mem_ball, dist_eq_norm] at hy
        let ω : ArcSphere (k + 1) := ⟨⟨‖y - x‖⁻¹ • (y - x), by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr0.le),
            inv_mul_cancel₀ hr0.ne']⟩⟩
        have hy_eq : x + ‖y - x‖ • ω.toSphere.1 = y := by
          simp only [ω, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]; abel
        exact subset_closure (hy_eq ▸ (hW_iff ‖y - x‖ hr0 hr ω).mpr (huniv ▸ Set.mem_univ ω))
    have hxΩ : x ∈ Ω := by
      rw [← hreg, mem_interior_iff_mem_nhds]
      exact Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity))) hball_cl
    exact hx.2 hxΩ
  have hW_reg : interior (closure W) = W := by
    apply Set.Subset.antisymm _ (interior_maximal subset_closure hW_open)
    intro ω₀ hω₀
    -- Open cone `(ρ / 2, 3 * ρ / 2) • interior (closure W)` around `x + ρ • ω₀` lies in `closure Ω`!
    obtain ⟨δ, hδ, hball_ω⟩ := Metric.isOpen_iff.mp isOpen_interior ω₀ hω₀
    -- Show `x + ρ • ω₀ ∈ interior (closure Ω) = Ω` via neighborhood in `ℝ^{k+2}`!
    let dir : EuclideanVec (k + 2) → ArcSphere (k + 1) := fun y =>
      if hy : y = x then ω₀
      else ⟨⟨‖y - x‖⁻¹ • (y - x), by
        have hpos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
          inv_mul_cancel₀ hpos.ne']⟩⟩
    have hcont_dir : ContinuousAt dir (x + ρ • ω₀.toSphere.1) := by
      have hne0 : x + ρ • ω₀.toSphere.1 - x ≠ 0 := by
        rw [add_sub_cancel_left]; exact smul_ne_zero hρ_pos.ne' (fun h0 => by have := ω₀.norm_vec; rw [h0, norm_zero] at this; norm_num at this)
      rw [← (ArcSphere.toSphereHomeo (k + 1)).comp_continuousAt_iff]
      have hev : (fun y : EuclideanVec (k + 2) => (dir y).toSphere.1) =ᶠ[𝓝 (x + ρ • ω₀.toSphere.1)]
          fun y => ‖y - x‖⁻¹ • (y - x) := by
        have hopen : IsOpen { y : EuclideanVec (k + 2) | y ≠ x } := isOpen_ne
        filter_upwards [hopen.mem_nhds (sub_ne_zero.mp hne0)] with y hy
        simp [dir, dif_neg hy]
      have hcont_vec : ContinuousAt (fun y : EuclideanVec (k + 2) => ‖y - x‖⁻¹ • (y - x))
          (x + ρ • ω₀.toSphere.1) :=
        ((continuous_norm.comp (continuous_id.sub continuous_const)).continuousAt.inv₀
          (norm_ne_zero_iff.mpr hne0)).smul (continuous_id.sub continuous_const).continuousAt
      exact tendsto_subtype_rng.mpr (hcont_vec.congr hev.symm)
    have hval0 : dir (x + ρ • ω₀.toSphere.1) = ω₀ := by
      have hne0 : x + ρ • ω₀.toSphere.1 ≠ x := fun h => by
        have h0 : ρ • ω₀.toSphere.1 = 0 := by simpa using congrArg (· - x) h
        have := congrArg norm h0; rw [norm_smul, Real.norm_of_nonneg hρ_pos.le, ω₀.norm_vec, mul_one, norm_zero] at this; linarith
      simp only [dir, dif_neg hne0]
      apply ArcSphere.ext; apply Subtype.ext
      simp [norm_smul, Real.norm_of_nonneg hρ_pos.le, ω₀.norm_vec, smul_smul, inv_mul_cancel₀ hρ_pos.ne']
    have hnhds1 : { y : EuclideanVec (k + 2) | 0 < ‖y - x‖ ∧ ‖y - x‖ < 2 * ρ } ∈ 𝓝 (x + ρ • ω₀.toSphere.1) := by
      refine (isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const)) |>.inter
        (isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const)).mem_nhds ?_
      have hω₀_ne : ω₀.toSphere.1 ≠ 0 := fun h0 => by have := ω₀.norm_vec; rw [h0, norm_zero] at this; norm_num at this
      simp [norm_smul, Real.norm_of_nonneg hρ_pos.le, ω₀.norm_vec, hρ_pos, hρ_pos.ne', hω₀_ne]
    have hnhds2 := hcont_dir.preimage_mem_nhds (by rw [hval0]; exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
    have hmem_int : x + ρ • ω₀.toSphere.1 ∈ interior (closure Ω) := by
      rw [mem_interior_iff_mem_nhds]
      refine Filter.mem_of_superset (Filter.inter_mem hnhds1 hnhds2) fun y ⟨⟨hy0, hy2ρ⟩, hy_dir⟩ => ?_
      have hyne : y ≠ x := fun h => by rw [h, sub_self, norm_zero] at hy0; exact lt_irrefl 0 hy0
      let ωy : ArcSphere (k + 1) := ⟨⟨‖y - x‖⁻¹ • (y - x), by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy0.le),
          inv_mul_cancel₀ hy0.ne']⟩⟩
      have hωy_cl : ωy ∈ closure W := interior_subset (hball_ω (by simpa [dir, dif_neg hyne, ωy] using hy_dir))
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨ω', hω'W, hω'd⟩ := Metric.mem_closure_iff.mp hωy_cl (ε / ‖y - x‖) (div_pos hε hy0)
      refine ⟨x + ‖y - x‖ • ω'.toSphere.1, (hW_iff ‖y - x‖ hy0 hy2ρ ω').mpr hω'W, ?_⟩
      have hdiff : y - (x + ‖y - x‖ • ω'.toSphere.1) = ‖y - x‖ • (ωy.toSphere.1 - ω'.toSphere.1) := by
        rw [smul_sub]
        have h1 : ‖y - x‖ • ωy.toSphere.1 = y - x := by
          simp only [ωy, smul_smul, mul_inv_cancel₀ hy0.ne', one_smul]
        rw [h1]; abel
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg hy0.le]
      have hnorm_le : ‖ωy.toSphere.1 - ω'.toSphere.1‖ ≤ dist ωy ω' :=
        hd_euclidean_norm_le_sphericalArcDist ωy.toSphere ω'.toSphere
      calc ‖y - x‖ * ‖ωy.toSphere.1 - ω'.toSphere.1‖ ≤ ‖y - x‖ * dist ωy ω' :=
            mul_le_mul_of_nonneg_left hnorm_le hy0.le
        _ < ‖y - x‖ * (ε / ‖y - x‖) := mul_lt_mul_of_pos_left hω'd hy0
        _ = ε := mul_div_cancel₀ ε hy0.ne'
    rwa [hreg] at hmem_int
  -- Arrangement of hyperplanes through `x`:
  let I_x : Finset (Fin m) := Finset.univ.filter (fun i => ⟪n i, x⟫_ℝ = h i)
  let e_I : Fin I_x.card ≃ { i : Fin m // i ∈ I_x } := (Fintype.equivFinOfCardEq (Fintype.card_coe I_x)).symm
  let a : Fin I_x.card → EuclideanVec (k + 2) := fun j => n (e_I j).1
  have ha_unit : ∀ j, ‖a j‖ = 1 := fun j => hn (e_I j).1
  have hW_compat : ∀ σ : Fin I_x.card → Bool,
      let C : Set (ArcSphere (k + 1)) :=
        { u | ∀ j, if σ j then ⟪a j, u.toSphere.1⟫_ℝ < 0 else 0 < ⟪a j, u.toSphere.1⟫_ℝ }
      C ⊆ W ∨ Disjoint C W := by
    intro σ C
    let σ_full : Fin m → Bool := fun i =>
      if hi : i ∈ I_x then σ (e_I.symm ⟨i, hi⟩) else decide (⟪n i, x⟫_ℝ < h i)
    have hmap_sub : (fun ω : ArcSphere (k + 1) => x + ρ • ω.toSphere.1) '' C ⊆
        { y | ∀ i, if σ_full i then ⟪n i, y⟫_ℝ < h i else h i < ⟪n i, y⟫_ℝ } := by
      rintro _ ⟨ω, hωC, rfl⟩ i
      by_cases hi : i ∈ I_x
      · have hix : ⟪n i, x⟫_ℝ = h i := (Finset.mem_filter.mp hi).2
        have hcalc : ⟪n i, x + ρ • ω.toSphere.1⟫_ℝ = h i + ρ * ⟪n i, ω.toSphere.1⟫_ℝ := by
          rw [inner_add_right, inner_smul_right, hix]
        have hj := hωC (e_I.symm ⟨i, hi⟩)
        simp only [a, Equiv.apply_symm_apply] at hj
        simp only [σ_full, hi, ↓reduceDIte, hcalc]
        cases hb : σ (e_I.symm ⟨i, hi⟩)
        · rw [hb] at hj; simp only [Bool.false_eq_true, ↓reduceIte] at hj ⊢; nlinarith
        · rw [hb] at hj; simp only [↓reduceIte] at hj ⊢; nlinarith
      · have hix_ne : ⟪n i, x⟫_ℝ ≠ h i := fun h' => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h'⟩)
        have hball : x + ρ • ω.toSphere.1 ∈ Metric.ball x (2 * ρ) := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ_pos.le,
            ω.norm_vec, mul_one]; linarith
        have hs := hoff_sign i hix_ne (x + ρ • ω.toSphere.1) hball
        simp only [σ_full, hi, ↓reduceDIte]
        by_cases hlt : ⟪n i, x⟫_ℝ < h i
        · simp only [hlt, decide_true, ↓reduceIte]; exact hs.1.mpr hlt
        · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact hs.2.mpr (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hix_ne))
    rcases hcompat σ_full with hsub | hdisj
    · left; intro ω hω; exact hsub (hmap_sub ⟨ω, hω, rfl⟩)
    · right; rw [Set.disjoint_left]; intro ω hωC hωW
      exact Set.disjoint_left.mp hdisj (hmap_sub ⟨ω, hωC, rfl⟩) (interior_subset hωW)
  -- Enumerate the finitely many connected components of `W`!
  let Comps : Set (Set (ArcSphere (k + 1))) := { C | ∃ ω ∈ W, C = connectedComponentIn W ω }
  have hComps_fin : Comps.Finite :=
    finite_connectedComponents_of_arrangement (by omega) hW_open a ha_unit hW_compat
  haveI : Fintype Comps := hComps_fin.fintype
  let s := Fintype.card Comps
  have hs_pos : 0 < s := by
    obtain ⟨ω₀, hω₀⟩ := hW_ne
    haveI : Nonempty Comps := ⟨⟨connectedComponentIn W ω₀, ω₀, hω₀, rfl⟩⟩
    exact Fintype.card_pos
  let e_C : Fin s ≃ Comps := (Fintype.equivFin Comps).symm
  let Λ : Fin s → ProperSphericalDomain (k + 1) := fun idx =>
    let C := (e_C idx).1
    have hC_ex : ∃ ω ∈ W, C = connectedComponentIn W ω := (e_C idx).2
    let ω₀ := Classical.choose hC_ex
    have hω₀W : ω₀ ∈ W := (Classical.choose_spec hC_ex).1
    have hC_eq : C = connectedComponentIn W ω₀ := (Classical.choose_spec hC_ex).2
    { U := C
      isOpen_U := hC_eq ▸ isOpen_connectedComponentIn_arcSphere hW_open ω₀
      nonempty_U := hC_eq ▸ ⟨ω₀, mem_connectedComponentIn hω₀W⟩
      isConnected_U := hC_eq ▸ isConnected_connectedComponentIn_iff.mpr hω₀W
      ne_univ := fun huniv => hW_ne_univ (Set.Subset.antisymm (Set.subset_univ _)
        (huniv ▸ hC_eq ▸ connectedComponentIn_subset W ω₀))
      regular_open := hC_eq ▸ regular_open_connectedComponent hW_open hW_reg hω₀W
      m := I_x.card
      hyp := a
      hyp_unit := ha_unit
      cell_compat := fun σ => by
        let cell : Set (ArcSphere (k + 1)) :=
          { u | ∀ j, if σ j then ⟪a j, u.toSphere.1⟫_ℝ < 0 else 0 < ⟪a j, u.toSphere.1⟫_ℝ }
        rcases hW_compat σ with hsubW | hdisjW
        · by_cases hinter : (cell ∩ C).Nonempty
          · left
            obtain ⟨u, hu_cell, huC⟩ := hinter
            rw [hC_eq, connectedComponentIn_eq (hC_eq ▸ huC)]
            exact (isPreconnected_sphere_sign_cell (by omega) a σ).subset_connectedComponentIn hu_cell hsubW
          · right
            exact Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hinter)
        · exact Or.inr (hdisjW.mono_right (hC_eq ▸ connectedComponentIn_subset W ω₀)) }
  refine ⟨ρ, hρ_pos, hρ_le, s, hs_pos, Λ, hρ_sep, ?_, ?_⟩
  · intro idx₁ idx₂ hne
    rw [Set.disjoint_left]
    intro ω hω1 hω2
    apply hne
    apply e_C.injective
    apply Subtype.ext
    obtain ⟨u₁, _, hu₁⟩ := (e_C idx₁).2
    obtain ⟨u₂, _, hu₂⟩ := (e_C idx₂).2
    change (e_C idx₁).1 = (e_C idx₂).1
    rw [hu₁, hu₂]
    have h1 : ω ∈ connectedComponentIn W u₁ := hu₁ ▸ hω1
    have h2 : ω ∈ connectedComponentIn W u₂ := hu₂ ▸ hω2
    exact (connectedComponentIn_eq h1).trans (connectedComponentIn_eq h2).symm
  · intro r hr0 hr ω
    rw [hW_iff r hr0 hr ω]
    constructor
    · intro hωW
      let idx : Fin s := e_C.symm ⟨connectedComponentIn W ω, ω, hωW, rfl⟩
      refine ⟨idx, ?_⟩
      change ω ∈ (e_C idx).1
      simp only [idx, Equiv.apply_symm_apply]
      exact mem_connectedComponentIn hωW
    · rintro ⟨idx, hωC⟩
      obtain ⟨u, _, hu⟩ := (e_C idx).2
      exact connectedComponentIn_subset W u (hu ▸ hωC)

/-- **Existence of a single-hyperplane frontier point in `Q` (`d = k + 2`):**
    produces an ambient facet point `IsAmbientFacetPoint Q x n h`! -/
theorem exists_ambientFacetPoint_of_boundedPolytope {k : ℕ}
    (Q : BoundedPolytope (k + 2) (by omega)) :
    ∃ (x n : EuclideanVec (k + 2)) (h : ℝ), IsAmbientFacetPoint Q x n h := by
  obtain ⟨m, n, h, hn, hdist, hcompat⟩ := boundedPolytope_hyperplane_arrangement Q
  let Z : Set (EuclideanVec (k + 2)) :=
    ⋃ (i : Fin m) (j : Fin m) (_ : i ≠ j), { x | ⟪n i, x⟫_ℝ = h i ∧ ⟪n j, x⟫_ℝ = h j }
  have hZc_conn : IsConnected Zᶜ := isConnected_compl_codim2_euclid (by omega) n h hn hdist
  have hfr_not_sub : ¬ (frontier Q.carrier ⊆ Z) := by
    intro hsub
    have hcl_eq : closure Q.carrier = Q.carrier := by
      rw [← Q.closure_interior_eq, closure_closure]
    have hQ_compact : IsCompact Q.carrier := by
      rw [Q.carrier_eq]
      exact Q.simplices.finite_toSet.isCompact_biUnion fun s _ =>
        (Set.finite_range s.points).isCompact_convexHull (𝕜 := ℝ)
    have hcompl_ne : Q.carrierᶜ.Nonempty := by
      obtain ⟨R, hR⟩ := hQ_compact.isBounded.subset_closedBall 0
      refine ⟨(R + 1) • stdBasisVec ⟨0, by omega⟩, fun hmem => ?_⟩
      have hle : ‖(R + 1) • stdBasisVec (N := k + 2) ⟨0, by omega⟩‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
      rw [norm_smul, show ‖stdBasisVec (N := k + 2) ⟨0, by omega⟩‖ = 1 by simp [stdBasisVec],
        mul_one] at hle
      have h0 : 0 ≤ R := le_trans (norm_nonneg _) hle
      rw [Real.norm_of_nonneg (by linarith)] at hle; linarith
    have hZ_null : (volume : Measure (EuclideanVec (k + 2))) Z = 0 := by
      refine measure_iUnion_null fun i => measure_iUnion_null fun j => measure_iUnion_null fun _ => ?_
      have hsubi : { x : EuclideanVec (k + 2) | ⟪n i, x⟫_ℝ = h i ∧ ⟪n j, x⟫_ℝ = h j } ⊆
          { x : EuclideanVec (k + 2) | ⟪n i, x⟫_ℝ = h i } := fun _ hx => hx.1
      have hne_top : (ℝ ∙ n i)ᗮ ≠ (⊤ : Submodule ℝ (EuclideanVec (k + 2))) := fun htop => by
        have hmem : n i ∈ (ℝ ∙ n i)ᗮ := htop ▸ Submodule.mem_top
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hmem
        have := hn i; rw [inner_self_eq_zero.mp hmem, norm_zero] at this; norm_num at this
      let w₀ := (h i) • n i
      have hw₀ : ⟪n i, w₀⟫_ℝ = h i := by simp [w₀, inner_smul_right, real_inner_self_eq_norm_sq, hn i]
      have heq : { w : EuclideanVec (k + 2) | ⟪n i, w⟫_ℝ = h i } =
          (fun w => (-w₀) + w) ⁻¹' ((ℝ ∙ n i)ᗮ : Set (EuclideanVec (k + 2))) := by
        ext w; simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe,
          Submodule.mem_orthogonal_singleton_iff_inner_right, inner_add_right, inner_neg_right, hw₀]
        constructor <;> (intro h'; linarith)
      refine measure_mono_null hsubi ?_
      rw [heq, MeasureTheory.measure_preimage_add]
      exact Measure.addHaar_submodule volume _ hne_top
    have hA_ne : (interior Q.carrier ∩ Zᶜ).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty,
        Set.disjoint_compl_right_iff_subset] at hemp
      exact (isOpen_interior.measure_ne_zero volume Q.nonempty_interior) (measure_mono_null hemp hZ_null)
    have hB_ne : (Q.carrierᶜ ∩ Zᶜ).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty,
        Set.disjoint_compl_right_iff_subset] at hemp
      exact (hQ_compact.isClosed.isOpen_compl.measure_ne_zero volume hcompl_ne)
        (measure_mono_null hemp hZ_null)
    have hcov : Zᶜ ⊆ interior Q.carrier ∪ Q.carrierᶜ := fun x hxZ => by
      by_cases hxQ : x ∈ Q.carrier
      · left
        by_contra hxnot
        exact hxZ (hsub ⟨hcl_eq.symm ▸ hxQ, hxnot⟩)
      · exact Or.inr hxQ
    have hdisj : (Zᶜ ∩ (interior Q.carrier ∩ Q.carrierᶜ)).Nonempty → False := by
      rintro ⟨x, _, hx1, hx2⟩; exact hx2 (interior_subset hx1)
    exact hdisj (hZc_conn.isPreconnected (interior Q.carrier) Q.carrierᶜ
      isOpen_interior hQ_compact.isClosed.isOpen_compl hcov
      (hA_ne.imp fun _ h => ⟨h.2, h.1⟩) (hB_ne.imp fun _ h => ⟨h.2, h.1⟩))
  rw [Set.not_subset] at hfr_not_sub
  obtain ⟨x, hx_fr, hx_notZ⟩ := hfr_not_sub
  -- `x` must lie on at least one hyperplane `H_i` (otherwise it lies in an open sign cell `C_σ`).
  have hex_i : ∃ i : Fin m, ⟪n i, x⟫_ℝ = h i := by
    by_contra hall; push Not at hall
    let σ : Fin m → Bool := fun i => decide (⟪n i, x⟫_ℝ < h i)
    let C : Set (EuclideanVec (k + 2)) :=
      { y | ∀ i, if σ i then ⟪n i, y⟫_ℝ < h i else h i < ⟪n i, y⟫_ℝ }
    have hxC : x ∈ C := fun i => by
      by_cases hlt : ⟪n i, x⟫_ℝ < h i
      · simp [σ, hlt]
      · simp only [σ, hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm (hall i))
    have hC_open : IsOpen C := by
      rw [show C = ⋂ i : Fin m, { y | if σ i then ⟪n i, y⟫_ℝ < h i else h i < ⟪n i, y⟫_ℝ } by ext y; simp [C]]
      refine isOpen_iInter_of_finite fun i => ?_
      cases σ i
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact isOpen_lt continuous_const (innerSL ℝ (n i)).continuous
      · simp only [↓reduceIte]; exact isOpen_lt (innerSL ℝ (n i)).continuous continuous_const
    rcases hcompat σ with hsub | hdisj
    · exact hx_fr.2 (hsub hxC)
    · have hcl : x ∈ closure Q.carrier := hx_fr.1
      obtain ⟨y, hyC, hyQ⟩ := mem_closure_iff.mp hcl C hC_open hxC
      exact Set.disjoint_left.mp hdisj hyC hyQ
  obtain ⟨i₀, hi₀⟩ := hex_i
  have huniq : ∀ j : Fin m, j ≠ i₀ → ⟪n j, x⟫_ℝ ≠ h j := fun j hj hjeq =>
    hx_notZ (Set.mem_iUnion.mpr ⟨i₀, Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hj.symm, hi₀, hjeq⟩⟩⟩)
  -- Pick `r > 0` separating `x` from all other hyperplanes `H_j` (`j ≠ i₀`).
  obtain ⟨ρ, hρ_pos, _, _, _, _, hρ_sep, _, _⟩ := euclid_local_conical_decomp Q n h hn hcompat hx_fr
  have hoff_ball : ∀ j : Fin m, j ≠ i₀ → ∀ y ∈ Metric.ball x (2 * ρ),
      (⟪n j, y⟫_ℝ < h j ↔ ⟪n j, x⟫_ℝ < h j) ∧ (h j < ⟪n j, y⟫_ℝ ↔ h j < ⟪n j, x⟫_ℝ) := by
    intro j hj y hy
    have hdiff : |⟪n j, y - x⟫_ℝ| < |⟪n j, x⟫_ℝ - h j| := by
      have hcs := abs_real_inner_le_norm (n j) (y - x)
      rw [hn j, one_mul] at hcs
      have hyx : ‖y - x‖ < 2 * ρ := by rwa [Metric.mem_ball, dist_eq_norm] at hy
      exact lt_of_le_of_lt hcs (lt_trans hyx (hρ_sep j (huniq j hj)))
    rw [inner_sub_right] at hdiff
    rcases lt_or_gt_of_ne (huniq j hj) with hlt | hgt
    · rw [abs_of_neg (sub_neg.mpr hlt)] at hdiff
      have h1 := (abs_lt.mp hdiff).2; constructor <;> constructor <;> intro _ <;> linarith
    · rw [abs_of_pos (sub_pos.mpr hgt)] at hdiff
      have h1 := (abs_lt.mp hdiff).1; constructor <;> constructor <;> intro _ <;> linarith
  let σ_lt : Fin m → Bool := fun j => if j = i₀ then true else decide (⟪n j, x⟫_ℝ < h j)
  let σ_gt : Fin m → Bool := fun j => if j = i₀ then false else decide (⟪n j, x⟫_ℝ < h j)
  have hmem_lt : ∀ y ∈ Metric.ball x (2 * ρ), ⟪n i₀, y⟫_ℝ < h i₀ →
      y ∈ { z | ∀ j, if σ_lt j then ⟪n j, z⟫_ℝ < h j else h j < ⟪n j, z⟫_ℝ } := by
    intro y hy hlt j
    by_cases hj : j = i₀
    · subst hj; simpa [σ_lt] using hlt
    · simp only [σ_lt, hj, ↓reduceIte]
      by_cases h1 : ⟪n j, x⟫_ℝ < h j
      · simp only [h1, decide_true, ↓reduceIte]; exact (hoff_ball j hj y hy).1.mpr h1
      · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact (hoff_ball j hj y hy).2.mpr (lt_of_le_of_ne (not_lt.mp h1) (Ne.symm (huniq j hj)))
  have hmem_gt : ∀ y ∈ Metric.ball x (2 * ρ), h i₀ < ⟪n i₀, y⟫_ℝ →
      y ∈ { z | ∀ j, if σ_gt j then ⟪n j, z⟫_ℝ < h j else h j < ⟪n j, z⟫_ℝ } := by
    intro y hy hgt j
    by_cases hj : j = i₀
    · subst hj; simpa [σ_gt] using hgt
    · simp only [σ_gt, hj, ↓reduceIte]
      by_cases h1 : ⟪n j, x⟫_ℝ < h j
      · simp only [h1, decide_true, ↓reduceIte]; exact (hoff_ball j hj y hy).1.mpr h1
      · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact (hoff_ball j hj y hy).2.mpr (lt_of_le_of_ne (not_lt.mp h1) (Ne.symm (huniq j hj)))
  rcases hcompat σ_lt with hlt_in | hlt_out <;> rcases hcompat σ_gt with hgt_in | hgt_out
  · -- Both sides in `interior Q.carrier` ⇒ `B(x, 2 ρ) ⊆ closure (interior Q.carrier) = Q.carrier`, contradicting `x ∈ frontier`!
    exfalso
    have hball_sub : Metric.ball x (2 * ρ) ⊆ Q.carrier := by
      intro y hy
      rw [← Q.closure_interior_eq, Metric.mem_closure_iff]
      intro ε hε
      by_cases heq : ⟪n i₀, y⟫_ℝ = h i₀
      · set δ := min (ε / 2) ((2 * ρ - dist y x) / 2)
        have hδ : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr (Metric.mem_ball.mp hy)))
        let z := y - δ • n i₀
        have hz_ball : z ∈ Metric.ball x (2 * ρ) := by
          rw [Metric.mem_ball]
          have h1 : dist z y = δ := by simp [z, dist_eq_norm, norm_smul, Real.norm_of_nonneg hδ.le, hn i₀]
          have h2 : δ ≤ (2 * ρ - dist y x) / 2 := min_le_right _ _
          linarith [dist_triangle z y x]
        have hz_lt : ⟪n i₀, z⟫_ℝ < h i₀ := by
          simp only [z, inner_sub_right, inner_smul_right, heq, real_inner_self_eq_norm_sq, hn i₀]; linarith
        refine ⟨z, hlt_in (hmem_lt z hz_ball hz_lt), ?_⟩
        rw [dist_comm]
        have h1 : dist z y = δ := by simp [z, dist_eq_norm, norm_smul, Real.norm_of_nonneg hδ.le, hn i₀]
        have h2 : δ ≤ ε / 2 := min_le_left _ _
        linarith
      · refine ⟨y, ?_, by simpa using hε⟩
        rcases lt_or_gt_of_ne heq with h1 | h1
        · exact hlt_in (hmem_lt y hy h1)
        · exact hgt_in (hmem_gt y hy h1)
    exact hx_fr.2 (mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity))) hball_sub))
  · -- `⟪n i₀, y⟫ < h i₀` is in `interior Q.carrier` and `h i₀ < ⟪n i₀, y⟫` is outside `Q.carrier`!
    refine ⟨x, n i₀, h i₀, hn i₀, hx_fr, hi₀, 2 * ρ, by positivity, fun y hy => ?_⟩
    constructor
    · intro hyΩ
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with heq | hgt
      · -- `y ∈ interior Q.carrier` and `⟪n i₀, y⟫ = h i₀`, so moving by `+ δ • n i₀` stays in `interior Q.carrier`, contradicting `hgt_out`!
        obtain ⟨r₀, hr₀, hball_y⟩ := Metric.isOpen_iff.mp isOpen_interior y hyΩ
        set δ := min (r₀ / 2) ((2 * ρ - dist y x) / 2)
        have hδ : 0 < δ := lt_min (half_pos hr₀) (half_pos (sub_pos.mpr (Metric.mem_ball.mp hy)))
        let z := y + δ • n i₀
        have hz_y : z ∈ Metric.ball y r₀ := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le, hn i₀, mul_one]
          linarith [min_le_left (r₀ / 2) ((2 * ρ - dist y x) / 2)]
        have hz_x : z ∈ Metric.ball x (2 * ρ) := by
          rw [Metric.mem_ball]
          have h1 : dist z y = δ := by simp [z, dist_eq_norm, norm_smul, Real.norm_of_nonneg hδ.le, hn i₀]
          linarith [dist_triangle z y x, min_le_right (r₀ / 2) ((2 * ρ - dist y x) / 2)]
        have hz_gt : h i₀ < ⟪n i₀, z⟫_ℝ := by
          simp only [z, inner_add_right, inner_smul_right, heq, real_inner_self_eq_norm_sq, hn i₀]; linarith
        exact Set.disjoint_left.mp hgt_out (hmem_gt z hz_x hz_gt) (interior_subset (hball_y hz_y))
      · exact Set.disjoint_left.mp hgt_out (hmem_gt y hy hgt) (interior_subset hyΩ)
    · exact fun hlt => hlt_in (hmem_lt y hy hlt)
  · -- Opposite side: normal is `-n i₀`, offset `-h i₀`!
    refine ⟨x, -n i₀, -h i₀, by rw [norm_neg]; exact hn i₀, hx_fr, by rw [inner_neg_left, hi₀],
      2 * ρ, by positivity, fun y hy => ?_⟩
    rw [inner_neg_left, neg_lt_neg_iff]
    constructor
    · intro hyΩ
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · obtain ⟨r₀, hr₀, hball_y⟩ := Metric.isOpen_iff.mp isOpen_interior y hyΩ
        set δ := min (r₀ / 2) ((2 * ρ - dist y x) / 2)
        have hδ : 0 < δ := lt_min (half_pos hr₀) (half_pos (sub_pos.mpr (Metric.mem_ball.mp hy)))
        let z := y - δ • n i₀
        have hz_y : z ∈ Metric.ball y r₀ := by
          rw [Metric.mem_ball, dist_eq_norm]
          have : z - y = -(δ • n i₀) := by simp [z]
          rw [this, norm_neg, norm_smul, Real.norm_of_nonneg hδ.le, hn i₀, mul_one]
          linarith [min_le_left (r₀ / 2) ((2 * ρ - dist y x) / 2)]
        have hz_x : z ∈ Metric.ball x (2 * ρ) := by
          rw [Metric.mem_ball]
          have h1 : dist z y = δ := by
            rw [dist_eq_norm]; have : z - y = -(δ • n i₀) := by simp [z]
            rw [this, norm_neg, norm_smul, Real.norm_of_nonneg hδ.le, hn i₀, mul_one]
          linarith [dist_triangle z y x, min_le_right (r₀ / 2) ((2 * ρ - dist y x) / 2)]
        have hz_lt : ⟪n i₀, z⟫_ℝ < h i₀ := by
          simp only [z, inner_sub_right, inner_smul_right, heq, real_inner_self_eq_norm_sq, hn i₀]; linarith
        exact Set.disjoint_left.mp hlt_out (hmem_lt z hz_x hz_lt) (interior_subset (hball_y hz_y))
      · exact Set.disjoint_left.mp hlt_out (hmem_lt y hy hlt) (interior_subset hyΩ)
    · exact fun hgt => hgt_in (hmem_gt y hy hgt)
  · -- Neither side in `interior Q.carrier` ⇒ `B(x, 2 ρ) ∩ interior Q.carrier = ∅`, contradicting `x ∈ closure (interior Q.carrier)`!
    exfalso
    have hx_cl : x ∈ closure (interior Q.carrier) := by
      have hcl_eq : closure Q.carrier = Q.carrier := by rw [← Q.closure_interior_eq, closure_closure]
      rw [Q.closure_interior_eq]; exact hcl_eq ▸ hx_fr.1
    obtain ⟨y, hy_ball, hyΩ⟩ := mem_closure_iff.mp hx_cl (Metric.ball x (2 * ρ)) Metric.isOpen_ball
      (Metric.mem_ball_self (by positivity))
    obtain ⟨r₀, hr₀, hball_y⟩ := Metric.isOpen_iff.mp isOpen_interior y hyΩ
    set δ := min (r₀ / 2) ((2 * ρ - dist y x) / 2)
    have hδ : 0 < δ := lt_min (half_pos hr₀) (half_pos (sub_pos.mpr (Metric.mem_ball.mp hy_ball)))
    by_cases heq : ⟪n i₀, y⟫_ℝ = h i₀
    · let z := y + δ • n i₀
      have hz_y : z ∈ Metric.ball y r₀ := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le, hn i₀, mul_one]
        linarith [min_le_left (r₀ / 2) ((2 * ρ - dist y x) / 2)]
      have hz_x : z ∈ Metric.ball x (2 * ρ) := by
        rw [Metric.mem_ball]
        have h1 : dist z y = δ := by simp [z, dist_eq_norm, norm_smul, Real.norm_of_nonneg hδ.le, hn i₀]
        linarith [dist_triangle z y x, min_le_right (r₀ / 2) ((2 * ρ - dist y x) / 2)]
      have hz_gt : h i₀ < ⟪n i₀, z⟫_ℝ := by
        simp only [z, inner_add_right, inner_smul_right, heq, real_inner_self_eq_norm_sq, hn i₀]; linarith
      exact Set.disjoint_left.mp hgt_out (hmem_gt z hz_x hz_gt) (interior_subset (hball_y hz_y))
    · rcases lt_or_gt_of_ne heq with hlt | hgt
      · exact Set.disjoint_left.mp hlt_out (hmem_lt y hy_ball hlt) (interior_subset hyΩ)
      · exact Set.disjoint_left.mp hgt_out (hmem_gt y hy_ball hgt) (interior_subset hyΩ)

/-- **Nonemptiness of singular locus `Σ` for every bounded polytope `Q ⊂ ℝ^{k+2}`:**
    at any point `x₀ ∈ Q.carrier` maximizing `‖x‖²`, no ball around `x₀` can contain an open
    half-ball `{ y ∈ B(x₀, r) | ⟪n, y - x₀⟫ < 0 }` inside `Q.carrier`! -/
theorem exists_nonHemisphere_frontier_euclid {k : ℕ}
    (Q : BoundedPolytope (k + 2) (by omega)) :
    ∃ x₀ ∈ frontier Q.carrier,
      ∀ (n : EuclideanVec (k + 2)), ‖n‖ = 1 → ∀ r > 0,
        ¬ ({ y ∈ Metric.ball x₀ r | ⟪n, y - x₀⟫_ℝ < 0 } ⊆ Q.carrier) := by
  have hQ_comp : IsCompact Q.carrier := by
    rw [Q.carrier_eq]
    exact Q.simplices.finite_toSet.isCompact_biUnion fun s _ =>
      (Set.finite_range s.points).isCompact_convexHull (𝕜 := ℝ)
  have hQ_ne : Q.carrier.Nonempty := Q.nonempty_interior.mono interior_subset
  obtain ⟨x₀, hx₀Q, hmax⟩ := hQ_comp.exists_isMaxOn hQ_ne (continuous_norm.pow 2).continuousOn
  have hx₀_fr : x₀ ∈ frontier Q.carrier := by
    refine ⟨subset_closure hx₀Q, fun hx₀int => ?_⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀int
    let u : EuclideanVec (k + 2) := if x₀ = 0 then stdBasisVec ⟨0, by omega⟩ else ‖x₀‖⁻¹ • x₀
    have hu1 : ‖u‖ = 1 := by
      dsimp only [u]; split_ifs with h0
      · simp [stdBasisVec]
      · have hp : 0 < ‖x₀‖ := norm_pos_iff.mpr h0
        simp [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']
    let y := x₀ + (r / 2) • u
    have hy_ball : y ∈ Metric.ball x₀ r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (half_pos hr).le, hu1, mul_one]; linarith
    have hy_norm : ‖y‖ ^ 2 > ‖x₀‖ ^ 2 := by
      have hcalc : ‖y‖ ^ 2 = ‖x₀‖ ^ 2 + r * ⟪x₀, u⟫_ℝ + (r / 2) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
        simp only [y, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real, real_inner_self_eq_norm_sq, hu1, real_inner_comm u x₀]
        ring
      have hxu : 0 ≤ ⟪x₀, u⟫_ℝ := by
        dsimp only [u]; split_ifs with h0
        · simp [h0]
        · rw [inner_smul_right, real_inner_self_eq_norm_sq]; positivity
      nlinarith
    have hle : ‖y‖ ^ 2 ≤ ‖x₀‖ ^ 2 := hmax (interior_subset (hball hy_ball))
    linarith
  refine ⟨x₀, hx₀_fr, fun n hn r hr hsub => ?_⟩
  -- Pick a unit vector `w ⊥ n` (exists since `k + 2 ≥ 2`) with `0 ≤ ⟪x₀, w⟫_ℝ`.
  have hnp_ne : (ℝ ∙ n)ᗮ ≠ (⊥ : Submodule ℝ (EuclideanVec (k + 2))) := by
    intro hbot
    have hfin := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ n)
    rw [hbot, finrank_bot, add_zero, finrank_euclideanSpace_fin] at hfin
    have hle1 : Module.finrank ℝ (ℝ ∙ n) ≤ 1 :=
      (finrank_span_singleton (fun h0 => by rw [h0, norm_zero] at hn; norm_num at hn)).le
    omega
  obtain ⟨w₀, hw₀_orth, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnp_ne
  have hw₀_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀_ne
  let w₁ : EuclideanVec (k + 2) := ‖w₀‖⁻¹ • w₀
  let w : EuclideanVec (k + 2) := if 0 ≤ ⟪x₀, w₁⟫_ℝ then w₁ else -w₁
  have hw1 : ‖w‖ = 1 := by
    have h1 : ‖w₁‖ = 1 := by
      simp [w₁, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw₀_pos.le), inv_mul_cancel₀ hw₀_pos.ne']
    dsimp only [w]; split_ifs <;> simp [h1]
  have hnw : ⟪n, w⟫_ℝ = 0 := by
    have h1 : ⟪n, w₁⟫_ℝ = 0 := by
      simp only [w₁, inner_smul_right, (Submodule.mem_orthogonal_singleton_iff_inner_right).mp hw₀_orth, mul_zero]
    dsimp only [w]; split_ifs <;> simp [h1]
  have hxw : 0 ≤ ⟪x₀, w⟫_ℝ := by
    dsimp only [w]; split_ifs with h
    · exact h
    · rw [inner_neg_right]; linarith
  -- Choose `t > 0` small enough so `y = x₀ + t • w - t^3 • n` lies in `{ y ∈ B(x₀, r) | ⟪n, y - x₀⟫ < 0 }`
  -- AND `‖y‖² = ‖x₀‖² + 2 t ⟪x₀, w⟫ + t² (1 - 2 t ⟪x₀, n⟫ + t⁴) > ‖x₀‖²`!
  set t := min (min (r / 4) (1 / 2)) (1 / (4 * (|⟪x₀, n⟫_ℝ| + 1)))
  have ht_pos : 0 < t := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have ht_le_r4 : t ≤ r / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have ht_le_half : t ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have ht_le_c : t ≤ 1 / (4 * (|⟪x₀, n⟫_ℝ| + 1)) := min_le_right _ _
  let y : EuclideanVec (k + 2) := x₀ + t • w - (t ^ 3) • n
  have hy_ball : y ∈ Metric.ball x₀ r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : y - x₀ = t • w - (t ^ 3) • n := by simp only [y]; abel
    rw [hdiff]
    have ht3_le : t ^ 3 ≤ t := by
      have ht2 : t ^ 2 ≤ 1 := by nlinarith
      nlinarith
    calc ‖t • w - (t ^ 3) • n‖ ≤ ‖t • w‖ + ‖(t ^ 3) • n‖ := norm_sub_le _ _
      _ = t + t ^ 3 := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ht_pos.le, Real.norm_of_nonneg (pow_nonneg ht_pos.le 3),
            hw1, hn, mul_one, mul_one]
      _ < r := by linarith
  have hy_half : ⟪n, y - x₀⟫_ℝ < 0 := by
    have hdiff : y - x₀ = t • w - (t ^ 3) • n := by simp only [y]; abel
    rw [hdiff, inner_sub_right, inner_smul_right, inner_smul_right, hnw, real_inner_self_eq_norm_sq, hn]
    have : 0 < t ^ 3 := pow_pos ht_pos 3
    linarith
  have hyQ : y ∈ Q.carrier := hsub ⟨hy_ball, hy_half⟩
  have hnorm_gt : ‖x₀‖ ^ 2 < ‖y‖ ^ 2 := by
    have hcalc : ‖y‖ ^ 2 = ‖x₀‖ ^ 2 + 2 * t * ⟪x₀, w⟫_ℝ + t ^ 2 * (1 - 2 * t * ⟪x₀, n⟫_ℝ + t ^ 4) := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      have hwn : ⟪w, n⟫_ℝ = 0 := by rw [real_inner_comm]; exact hnw
      simp only [y, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
        inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
        hw1, hn, hnw, hwn, real_inner_comm w x₀, real_inner_comm n x₀]
      ring
    have h2t : 2 * t * ⟪x₀, n⟫_ℝ ≤ 1 / 2 := by
      have hden : 0 < |⟪x₀, n⟫_ℝ| + 1 := by positivity
      have h1 : t * |⟪x₀, n⟫_ℝ| ≤ 1 / 4 := by
        calc t * |⟪x₀, n⟫_ℝ| ≤ (1 / (4 * (|⟪x₀, n⟫_ℝ| + 1))) * |⟪x₀, n⟫_ℝ| :=
              mul_le_mul_of_nonneg_right ht_le_c (abs_nonneg _)
          _ ≤ (1 / (4 * (|⟪x₀, n⟫_ℝ| + 1))) * (|⟪x₀, n⟫_ℝ| + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = 1 / 4 := by field_simp [hden.ne']
      have h2 : ⟪x₀, n⟫_ℝ ≤ |⟪x₀, n⟫_ℝ| := le_abs_self _
      nlinarith
    have hterm_pos : 0 < t ^ 2 * (1 - 2 * t * ⟪x₀, n⟫_ℝ + t ^ 4) :=
      mul_pos (sq_pos_of_pos ht_pos) (by nlinarith [pow_nonneg ht_pos.le 4])
    nlinarith [mul_nonneg (mul_nonneg two_pos.le ht_pos.le) hxw]
  have hle : ‖y‖ ^ 2 ≤ ‖x₀‖ ^ 2 := hmax hyQ
  linarith

/-- **Local hemisphere facet coincidence (`d = k + 2`):**
    For any `Q : BoundedPolytope (k + 2) _` with deduplicated arrangement `(n, h)`,
    if `x ∈ frontier Q.carrier` and `n_p` (`‖n_p‖ = 1`) is the outward unit normal of an open
    hemisphere local component of `Q` at `x` (so on `B(x, 2 ρ)`, `{⟪n_p, y - x⟫ < 0} ⊆ interior Q`
    and `{⟪n_p, y - x⟫ = 0} ∩ B(x, 2 ρ) ⊆ frontier Q`), then:
    1. `{ y | ⟪n_p, y - x⟫ = 0 }` equals one of the arrangement hyperplanes `H_{i₀}`;
    2. `IsAmbientFacetNormal Q n_p`;
    3. Every point `z ∈ B(x, 2 ρ) ∩ H_{i₀}` outside the codim-`≥ 2` intersection locus `Z` is an
       `IsAmbientFacetPoint Q z n_p ⟪n_p, x⟫`! -/
theorem local_hemisphere_hyperplane_and_facet {k m : ℕ}
    (Q : BoundedPolytope (k + 2) (by omega))
    (n : Fin m → EuclideanVec (k + 2)) (h : Fin m → ℝ) (hn : ∀ i, ‖n i‖ = 1)
    (hdist : ∀ i j : Fin m, i ≠ j →
      { y : EuclideanVec (k + 2) | ⟪n i, y⟫_ℝ = h i } ≠ { y : EuclideanVec (k + 2) | ⟪n j, y⟫_ℝ = h j })
    (hcompat : ∀ σ : Fin m → Bool,
      let C : Set (EuclideanVec (k + 2)) :=
        { y | ∀ i, if σ i then ⟪n i, y⟫_ℝ < h i else h i < ⟪n i, y⟫_ℝ }
      C ⊆ interior Q.carrier ∨ Disjoint C Q.carrier)
    {x n_p : EuclideanVec (k + 2)} (hn_p : ‖n_p‖ = 1) {ρ : ℝ} (hρ : 0 < ρ)
    (hinside : ∀ y ∈ Metric.ball x (2 * ρ), ⟪n_p, y - x⟫_ℝ < 0 → y ∈ interior Q.carrier)
    (hbdry : ∀ y ∈ Metric.ball x (2 * ρ), ⟪n_p, y - x⟫_ℝ = 0 → y ∈ frontier Q.carrier) :
    let Z : Set (EuclideanVec (k + 2)) :=
      ⋃ (i : Fin m) (j : Fin m) (_ : i ≠ j), { y | ⟪n i, y⟫_ℝ = h i ∧ ⟪n j, y⟫_ℝ = h j }
    (∃ i₀ : Fin m, { y | ⟪n_p, y - x⟫_ℝ = 0 } = { y | ⟪n i₀, y⟫_ℝ = h i₀ }) ∧
    IsAmbientFacetNormal Q n_p ∧
    (∀ z ∈ Metric.ball x (2 * ρ), ⟪n_p, z - x⟫_ℝ = 0 → z ∉ Z →
      IsAmbientFacetPoint Q z n_p ⟪n_p, x⟫_ℝ) := by
  intro Z
  -- Step 1: Identify `(ℝ ∙ n_p)ᗮ` with `EuclideanVec (k + 1)` so we can apply `exists_notMem_finite_hyperplanes` inside `{⟪n_p, y - x⟫ = 0}`!
  have hfin_orth : Module.finrank ℝ (ℝ ∙ n_p)ᗮ = k + 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ n_p)
    rw [finrank_euclideanSpace_fin, finrank_span_singleton (fun h0 => by rw [h0, norm_zero] at hn_p; norm_num at hn_p)] at hsum
    omega
  let e_H : EuclideanVec (k + 1) ≃ₗᵢ[ℝ] (ℝ ∙ n_p)ᗮ :=
    (((stdOrthonormalBasis ℝ (ℝ ∙ n_p)ᗮ).reindex (finCongr hfin_orth)).repr).symm
  -- Every point `y ∈ frontier Q.carrier` lies on `⋃ i, H_i`.
  have hfr_sub : frontier Q.carrier ⊆ ⋃ i : Fin m, { y | ⟪n i, y⟫_ℝ = h i } := by
    intro y hy
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at hnot
    let σ : Fin m → Bool := fun i => decide (⟪n i, y⟫_ℝ < h i)
    let C : Set (EuclideanVec (k + 2)) :=
      { z | ∀ i, if σ i then ⟪n i, z⟫_ℝ < h i else h i < ⟪n i, z⟫_ℝ }
    have hyC : y ∈ C := fun i => by
      by_cases hlt : ⟪n i, y⟫_ℝ < h i
      · simp [σ, hlt]
      · simp only [σ, hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm (hnot i))
    have hC_open : IsOpen C := by
      rw [show C = ⋂ i : Fin m, { z | if σ i then ⟪n i, z⟫_ℝ < h i else h i < ⟪n i, z⟫_ℝ } by ext z; simp [C]]
      refine isOpen_iInter_of_finite fun i => ?_
      cases σ i
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact isOpen_lt continuous_const (innerSL ℝ (n i)).continuous
      · simp only [↓reduceIte]; exact isOpen_lt (innerSL ℝ (n i)).continuous continuous_const
    rcases hcompat σ with hsub | hdisj
    · exact hy.2 (hsub hyC)
    · obtain ⟨w, hwC, hwQ⟩ := mem_closure_iff.mp hy.1 C hC_open hyC
      exact Set.disjoint_left.mp hdisj hwC hwQ
  -- Helper: any finite family of proper affine hyperplanes in `ℝ^{k+1}` cannot cover `Metric.ball 0 (2 * ρ)`.
  have hex_ball_avoid : ∀ {ι : Type} [Fintype ι] (a : ι → EuclideanVec (k + 1)) (c : ι → ℝ),
      (∀ i, a i ≠ 0) → ∃ v ∈ Metric.ball (0 : EuclideanVec (k + 1)) (2 * ρ), ∀ i, ⟪a i, v⟫_ℝ ≠ c i := by
    intro ι _ a c ha
    have hnull : (volume : Measure (EuclideanVec (k + 1))) (⋃ i : ι, { v | ⟪a i, v⟫_ℝ = c i }) = 0 := by
      refine measure_iUnion_null fun i => ?_
      have hne_top : (ℝ ∙ a i)ᗮ ≠ (⊤ : Submodule ℝ (EuclideanVec (k + 1))) := fun htop => by
        have hmem : a i ∈ (ℝ ∙ a i)ᗮ := htop ▸ Submodule.mem_top
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hmem
        exact ha i (inner_self_eq_zero.mp hmem)
      let v₀ := (c i / ‖a i‖ ^ 2) • a i
      have hv₀ : ⟪a i, v₀⟫_ℝ = c i := by
        simp only [v₀, inner_smul_right, real_inner_self_eq_norm_sq]
        exact div_mul_cancel₀ _ (sq_pos_of_pos (norm_pos_iff.mpr (ha i))).ne'
      have heq : { v : EuclideanVec (k + 1) | ⟪a i, v⟫_ℝ = c i } =
          (fun v => (-v₀) + v) ⁻¹' ((ℝ ∙ a i)ᗮ : Set (EuclideanVec (k + 1))) := by
        ext v; simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe,
          Submodule.mem_orthogonal_singleton_iff_inner_right, inner_add_right, inner_neg_right, hv₀]
        constructor <;> (intro h'; linarith)
      rw [heq, MeasureTheory.measure_preimage_add]
      exact Measure.addHaar_submodule volume _ hne_top
    have hne : (Metric.ball (0 : EuclideanVec (k + 1)) (2 * ρ) \ ⋃ i : ι, { v | ⟪a i, v⟫_ℝ = c i }).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty, Set.diff_eq_empty] at hemp
      exact (Metric.isOpen_ball.measure_ne_zero volume (Metric.nonempty_ball.mpr (by positivity)))
        (measure_mono_null hemp hnull)
    obtain ⟨v, hv_ball, hv_avoid⟩ := hne
    exact ⟨v, hv_ball, fun i h' => hv_avoid (Set.mem_iUnion.mpr ⟨i, h'⟩)⟩
  -- For each `i : Fin m`, define `a_i ∈ ℝ^{k+1}` by `⟪a_i, v⟫ = ⟪n i, (e_H v).1⟫`.
  let a : Fin m → EuclideanVec (k + 1) := fun i =>
    e_H.symm ⟨(ℝ ∙ n_p)ᗮ.starProjection (n i), (ℝ ∙ n_p)ᗮ.starProjection_apply_mem (n i)⟩
  have ha_inner : ∀ (i : Fin m) (v : EuclideanVec (k + 1)), ⟪a i, v⟫_ℝ = ⟪n i, (e_H v).1⟫_ℝ := by
    intro i v
    have h1 : ⟪a i, v⟫_ℝ = ⟪(ℝ ∙ n_p)ᗮ.starProjection (n i), (e_H v).1⟫_ℝ := by
      rw [← e_H.inner_map_map]; simp only [a, e_H.apply_symm_apply]; rfl
    rw [h1]
    have hsub : n i = (ℝ ∙ n_p)ᗮ.starProjection (n i) + (n i - (ℝ ∙ n_p)ᗮ.starProjection (n i)) := by abel
    have horth : ⟪n i - (ℝ ∙ n_p)ᗮ.starProjection (n i), (e_H v).1⟫_ℝ = 0 := by
      have hm := (ℝ ∙ n_p)ᗮ.sub_starProjection_mem_orthogonal (n i)
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).mp hm _ (e_H v).2
    conv_rhs => rw [hsub, inner_add_left, horth, add_zero]
  -- Step 1: Must exist `i₀` with `a i₀ = 0` and `⟪n i₀, x⟫ = h i₀`, giving `{⟪n_p, y - x⟫ = 0} = H_{i₀}`!
  have hex_i₀ : ∃ i₀ : Fin m, { y | ⟪n_p, y - x⟫_ℝ = 0 } = { y | ⟪n i₀, y⟫_ℝ = h i₀ } := by
    by_contra hnone
    push Not at hnone
    -- For every `i`, either `a i ≠ 0` or `⟪n i, x⟫ ≠ h i`!
    let I_nz := { i : Fin m // a i ≠ 0 }
    obtain ⟨v, hv_ball, hv_avoid⟩ := hex_ball_avoid (fun i : I_nz => a i.1)
      (fun i : I_nz => h i.1 - ⟪n i.1, x⟫_ℝ) (fun i => i.2)
    let y : EuclideanVec (k + 2) := x + (e_H v).1
    have hy_ball : y ∈ Metric.ball x (2 * ρ) := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      have hnv : ‖(e_H v).1‖ = ‖v‖ := e_H.norm_map v
      rw [hnv]; simpa [Metric.mem_ball, dist_zero_right] using hv_ball
    have hy_H : ⟪n_p, y - x⟫_ℝ = 0 := by
      rw [show y - x = (e_H v).1 by simp [y]]
      exact (Submodule.mem_orthogonal_singleton_iff_inner_right).mp (e_H v).2
    have hy_fr : y ∈ frontier Q.carrier := hbdry y hy_ball hy_H
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hfr_sub hy_fr)
    change ⟪n i, x + (e_H v).1⟫_ℝ = h i at hi
    rw [inner_add_right, ← ha_inner i v] at hi
    by_cases hai : a i = 0
    · -- Then `n i ⊥ (ℝ ∙ n_p)ᗮ`, so `n i = ± n_p` and `⟪n i, x⟫ = h i`, hence `H_i = {⟪n_p, y - x⟫ = 0}`!
      rw [hai, inner_zero_left, add_zero] at hi
      apply hnone i
      ext w
      simp only [Set.mem_ofPred_eq]
      have hproj0 : (ℝ ∙ n_p)ᗮ.starProjection (n i) = 0 := by
        have := congrArg (fun u => (e_H u).1) hai
        simpa [a] using this
      have hni_span : n i ∈ ℝ ∙ n_p := by
        have horth := (ℝ ∙ n_p)ᗮ.sub_starProjection_mem_orthogonal (n i)
        rw [hproj0, sub_zero] at horth
        rwa [Submodule.orthogonal_orthogonal] at horth
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hni_span
      have hc_ne : c ≠ 0 := fun hc0 => by
        have := hn i; rw [← hc, hc0, zero_smul, norm_zero] at this; norm_num at this
      have hcalc : ⟪n i, w⟫_ℝ - h i = c * ⟪n_p, w - x⟫_ℝ := by
        rw [← hi, ← hc, inner_sub_right, inner_smul_left, inner_smul_left, RCLike.conj_to_real]; ring
      constructor
      · intro hw; rw [hw, mul_zero] at hcalc; linarith
      · intro hw; exact (mul_eq_zero.mp (by linarith : c * ⟪n_p, w - x⟫_ℝ = 0)).resolve_left hc_ne
    · exact hv_avoid ⟨i, hai⟩ (by linarith)
  obtain ⟨i₀, hi₀⟩ := hex_i₀
  -- Step 3 (also gives Step 2!): any `z ∈ B(x, 2 ρ)` with `⟪n_p, z - x⟫ = 0` and `z ∉ Z` is `IsAmbientFacetPoint Q z n_p ⟪n_p, x⟫`!
  have hfacet_of_notZ : ∀ z ∈ Metric.ball x (2 * ρ), ⟪n_p, z - x⟫_ℝ = 0 → z ∉ Z →
      IsAmbientFacetPoint Q z n_p ⟪n_p, x⟫_ℝ := by
    intro z hz_ball hz_H hz_notZ
    have hz_i₀ : ⟪n i₀, z⟫_ℝ = h i₀ := by
      have : z ∈ { y | ⟪n_p, y - x⟫_ℝ = 0 } := hz_H
      rw [hi₀] at this; exact this
    have hz_uniq : ∀ j : Fin m, j ≠ i₀ → ⟪n j, z⟫_ℝ ≠ h j := fun j hj hjeq =>
      hz_notZ (Set.mem_iUnion.mpr ⟨i₀, Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hj.symm, hz_i₀, hjeq⟩⟩⟩)
    have hz_fr : z ∈ frontier Q.carrier := hbdry z hz_ball hz_H
    obtain ⟨ρz, hρz_pos, _, _, _, _, hρz_sep, _, _⟩ := euclid_local_conical_decomp Q n h hn hcompat hz_fr
    set r := min (2 * ρz) (2 * ρ - dist z x)
    have hr : 0 < r := lt_min (by positivity) (sub_pos.mpr (Metric.mem_ball.mp hz_ball))
    have hr_ball_x : Metric.ball z r ⊆ Metric.ball x (2 * ρ) := fun y hy => by
      rw [Metric.mem_ball] at hy ⊢
      have hle : r ≤ 2 * ρ - dist z x := min_le_right _ _
      linarith [dist_triangle y z x]
    have hz_inner : ⟪n_p, z⟫_ℝ = ⟪n_p, x⟫_ℝ := by rw [inner_sub_right] at hz_H; linarith
    refine ⟨hn_p, hz_fr, hz_inner, r, hr, fun y hy => ?_⟩
    have hy_x : y ∈ Metric.ball x (2 * ρ) := hr_ball_x hy
    constructor
    · intro hyΩ
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with heq | hgt
      · have hy_H : ⟪n_p, y - x⟫_ℝ = 0 := by rw [inner_sub_right]; linarith
        exact (hbdry y hy_x hy_H).2 hyΩ
      · -- Both `⟪n_p, w - x⟫ < 0` AND `y` (with `⟪n_p, y - x⟫ > 0`) lie in `interior Q.carrier`!
        -- Since `H_{i₀} = {⟪n_p, w - x⟫ = 0}` is the UNIQUE hyperplane through `z`, every sign cell on
        -- `{⟪n_p, w - x⟫ > 0} ∩ B(z, r)` is a SINGLE cell `C_{σ_gt}` which must therefore lie in `interior Q.carrier`,
        -- forcing `B(z, r) ⊆ closure (interior Q.carrier) = Q.carrier`, contradicting `z ∈ frontier`!
        have hoff : ∀ j : Fin m, j ≠ i₀ → ∀ w ∈ Metric.ball z r,
            (⟪n j, w⟫_ℝ < h j ↔ ⟪n j, z⟫_ℝ < h j) ∧ (h j < ⟪n j, w⟫_ℝ ↔ h j < ⟪n j, z⟫_ℝ) := by
          intro j hj w hw
          have hdiff : |⟪n j, w - z⟫_ℝ| < |⟪n j, z⟫_ℝ - h j| := by
            have hcs := abs_real_inner_le_norm (n j) (w - z)
            rw [hn j, one_mul] at hcs
            have hwz : ‖w - z‖ < 2 * ρz := lt_of_lt_of_le (by rwa [Metric.mem_ball, dist_eq_norm] at hw) (min_le_left _ _)
            exact lt_of_le_of_lt hcs (lt_trans hwz (hρz_sep j (hz_uniq j hj)))
          rw [inner_sub_right] at hdiff
          rcases lt_or_gt_of_ne (hz_uniq j hj) with h1 | h1
          · rw [abs_of_neg (sub_neg.mpr h1)] at hdiff
            have := (abs_lt.mp hdiff).2; constructor <;> constructor <;> intro _ <;> linarith
          · rw [abs_of_pos (sub_pos.mpr h1)] at hdiff
            have := (abs_lt.mp hdiff).1; constructor <;> constructor <;> intro _ <;> linarith
        -- `y` avoids `H_{i₀}` because `⟪n_p, y - x⟫ > 0` and `H_{i₀} = {⟪n_p, w - x⟫ = 0}`!
        have hy_not_i₀ : ⟪n i₀, y⟫_ℝ ≠ h i₀ := fun heq => by
          have : y ∈ { w | ⟪n_p, w - x⟫_ℝ = 0 } := hi₀.symm ▸ heq
          rw [Set.mem_ofPred_eq, inner_sub_right] at this; linarith
        let σy : Fin m → Bool := fun j => decide (⟪n j, y⟫_ℝ < h j)
        have hy_cell : y ∈ { w | ∀ j, if σy j then ⟪n j, w⟫_ℝ < h j else h j < ⟪n j, w⟫_ℝ } := fun j => by
          by_cases hlt : ⟪n j, y⟫_ℝ < h j
          · simp [σy, hlt]
          · simp only [σy, hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
            have hne : ⟪n j, y⟫_ℝ ≠ h j := by
              by_cases hj : j = i₀
              · subst hj; exact hy_not_i₀
              · intro heq
                rcases lt_or_gt_of_ne (hz_uniq j hj) with h1 | h1
                · linarith [(hoff j hj y hy).1.mpr h1]
                · linarith [(hoff j hj y hy).2.mpr h1]
            exact lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne)
        have hσy_in : { w | ∀ j, if σy j then ⟪n j, w⟫_ℝ < h j else h j < ⟪n j, w⟫_ℝ } ⊆ interior Q.carrier := by
          rcases hcompat σy with hsub | hdisj
          · exact hsub
          · exfalso; exact Set.disjoint_left.mp hdisj hy_cell (interior_subset hyΩ)
        -- Every `w ∈ B(z, r)` with `⟪n_p, w - x⟫ > 0` lies in the SAME cell `σy`!
        have hsame_side : ∀ w ∈ Metric.ball z r, ⟪n_p, x⟫_ℝ < ⟪n_p, w⟫_ℝ → w ∈ interior Q.carrier := by
          intro w hw hw_gt
          apply hσy_in
          intro j
          by_cases hj : j = i₀
          · rw [hj]
            -- Both `y` and `w` lie on `{⟪n_p, · - x⟫ > 0}`, which is connected and disjoint from `H_{i₀}`!
            have hsign_same : (⟪n i₀, w⟫_ℝ < h i₀ ↔ ⟪n i₀, y⟫_ℝ < h i₀) ∧
                (h i₀ < ⟪n i₀, w⟫_ℝ ↔ h i₀ < ⟪n i₀, y⟫_ℝ) := by
              -- For any `t ∈ [0, 1]`, `(1 - t) y + t w` has `⟪n_p, · - x⟫ > 0`, so `⟪n i₀, ·⟫ ≠ h i₀`!
              have hne_seg : ∀ t : Set.Icc (0 : ℝ) 1, ⟪n i₀, (1 - (t : ℝ)) • y + (t : ℝ) • w⟫_ℝ ≠ h i₀ := by
                intro t heq
                have hmem : (1 - (t : ℝ)) • y + (t : ℝ) • w ∈ { u | ⟪n_p, u - x⟫_ℝ = 0 } := hi₀.symm ▸ heq
                rw [Set.mem_ofPred_eq, inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right] at hmem
                have hpos : ⟪n_p, x⟫_ℝ < (1 - (t : ℝ)) * ⟪n_p, y⟫_ℝ + (t : ℝ) * ⟪n_p, w⟫_ℝ := by
                  rcases eq_or_lt_of_le t.2.1 with ht0 | ht_pos
                  · rw [← ht0]; linarith
                  · rcases eq_or_lt_of_le t.2.2 with ht1 | ht_lt
                    · rw [ht1]; linarith
                    · nlinarith
                linarith
              have hdiff_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) * (⟪n i₀, y⟫_ℝ - h i₀) + t * (⟪n i₀, w⟫_ℝ - h i₀) ≠ 0 := by
                intro t ht heq
                apply hne_seg ⟨t, ht⟩
                simp only [inner_add_right, inner_smul_right]; linarith
              -- If `⟪n i₀, y⟫ - h i₀` and `⟪n i₀, w⟫ - h i₀` had opposite signs, intermediate linear combination would be 0!
              have hpos_prod : 0 < (⟪n i₀, y⟫_ℝ - h i₀) * (⟪n i₀, w⟫_ℝ - h i₀) := by
                by_contra hle; push Not at hle
                have hy0 : ⟪n i₀, y⟫_ℝ - h i₀ ≠ 0 := sub_ne_zero.mpr hy_not_i₀
                have hw0 : ⟪n i₀, w⟫_ℝ - h i₀ ≠ 0 := sub_ne_zero.mpr (fun heq => by
                  have hmem : w ∈ { u | ⟪n_p, u - x⟫_ℝ = 0 } := hi₀.symm ▸ (heq : w ∈ { u | ⟪n i₀, u⟫_ℝ = h i₀ })
                  rw [Set.mem_ofPred_eq, inner_sub_right] at hmem; linarith)
                have hneg : (⟪n i₀, y⟫_ℝ - h i₀) * (⟪n i₀, w⟫_ℝ - h i₀) < 0 :=
                  lt_of_le_of_ne hle (mul_ne_zero hy0 hw0)
                set a1 := ⟪n i₀, y⟫_ℝ - h i₀
                set a2 := ⟪n i₀, w⟫_ℝ - h i₀
                have hdiff_ne0 : a1 - a2 ≠ 0 := fun h0 => by
                  have : a1 = a2 := sub_eq_zero.mp h0
                  rw [this] at hneg; nlinarith [sq_nonneg a2]
                set t := a1 / (a1 - a2)
                have htI : t ∈ Set.Icc (0 : ℝ) 1 := by
                  rcases lt_or_gt_of_ne hy0 with ha1 | ha1
                  · have ha2 : 0 < a2 := by nlinarith
                    exact ⟨div_nonneg_of_nonpos ha1.le (by linarith), (div_le_one_of_neg (by linarith)).mpr (by linarith)⟩
                  · have ha2 : a2 < 0 := by nlinarith
                    exact ⟨div_nonneg ha1.le (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
                exact hdiff_ne t htI (by dsimp only [t]; field_simp [hdiff_ne0]; ring)
              constructor
              · constructor <;> intro h' <;> nlinarith
              · constructor <;> intro h' <;> nlinarith
            by_cases hlt : ⟪n i₀, y⟫_ℝ < h i₀
            · simp only [σy, hlt, decide_true, ↓reduceIte]; exact hsign_same.1.mpr hlt
            · simp only [σy, hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
              exact hsign_same.2.mpr (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hy_not_i₀))
          · have h1 := hoff j hj y hy
            have h2 := hoff j hj w hw
            by_cases hlt : ⟪n j, y⟫_ℝ < h j
            · simp only [σy, hlt, decide_true, ↓reduceIte]; exact h2.1.mpr (h1.1.mp hlt)
            · simp only [σy, hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
              have hgt_z : h j < ⟪n j, z⟫_ℝ :=
                lt_of_le_of_ne (not_lt.mp (fun h' => hlt (h1.1.mpr h'))) (Ne.symm (hz_uniq j hj))
              exact h2.2.mpr hgt_z
        -- Now BOTH `{⟪n_p, w⟫ < ⟪n_p, x⟫}` and `{⟪n_p, w⟫ > ⟪n_p, x⟫}` inside `B(z, r)` lie in `interior Q.carrier`,
        -- so `B(z, r) ⊆ closure (interior Q.carrier) = Q.carrier`, contradicting `z ∈ frontier Q.carrier`!
        have hball_sub : Metric.ball z r ⊆ Q.carrier := by
          intro w hw
          rw [← Q.closure_interior_eq, Metric.mem_closure_iff]
          intro ε hε
          by_cases heq : ⟪n_p, w⟫_ℝ = ⟪n_p, x⟫_ℝ
          · set δ := min (ε / 2) ((r - dist w z) / 2)
            have hδ : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr (Metric.mem_ball.mp hw)))
            let u := w - δ • n_p
            have hu_z : u ∈ Metric.ball z r := by
              rw [Metric.mem_ball]
              have h1 : dist u w = δ := by
                rw [dist_eq_norm]; have : u - w = -(δ • n_p) := by simp [u]
                rw [this, norm_neg, norm_smul, Real.norm_of_nonneg hδ.le, hn_p, mul_one]
              linarith [dist_triangle u w z, min_le_right (ε / 2) ((r - dist w z) / 2)]
            have hu_lt : ⟪n_p, u - x⟫_ℝ < 0 := by
              rw [inner_sub_right]; simp only [u, inner_sub_right, inner_smul_right, heq,
                real_inner_self_eq_norm_sq, hn_p]; linarith
            refine ⟨u, hinside u (hr_ball_x hu_z) hu_lt, ?_⟩
            rw [dist_comm]
            have h1 : dist u w = δ := by
              rw [dist_eq_norm]; have : u - w = -(δ • n_p) := by simp [u]
              rw [this, norm_neg, norm_smul, Real.norm_of_nonneg hδ.le, hn_p, mul_one]
            linarith [min_le_left (ε / 2) ((r - dist w z) / 2)]
          · refine ⟨w, ?_, by simpa using hε⟩
            rcases lt_or_gt_of_ne heq with h1 | h1
            · exact hinside w (hr_ball_x hw) (by rw [inner_sub_right]; linarith)
            · exact hsame_side w hw h1
        exact hz_fr.2 (mem_interior_iff_mem_nhds.mpr
          (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)) hball_sub))
    · intro hlt; exact hinside y hy_x (by rw [inner_sub_right]; linarith)
  -- Pick a point `z ∈ B(x, 2 ρ) ∩ H_{i₀} \ Z` to witness `IsAmbientFacetNormal Q n_p`!
  let I_other := { j : Fin m // j ≠ i₀ }
  have ha_other_ne : ∀ j : I_other, a j.1 ≠ 0 → True := fun _ _ => trivial
  let I_nz := { j : I_other // a j.1 ≠ 0 }
  obtain ⟨v, hv_ball, hv_avoid⟩ := hex_ball_avoid (fun j : I_nz => a j.1.1)
    (fun j : I_nz => h j.1.1 - ⟪n j.1.1, x⟫_ℝ) (fun j => j.2)
  let z₀ : EuclideanVec (k + 2) := x + (e_H v).1
  have hz₀_ball : z₀ ∈ Metric.ball x (2 * ρ) := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    have hnv : ‖(e_H v).1‖ = ‖v‖ := e_H.norm_map v
    rw [hnv]; simpa [Metric.mem_ball, dist_zero_right] using hv_ball
  have hz₀_H : ⟪n_p, z₀ - x⟫_ℝ = 0 := by
    rw [show z₀ - x = (e_H v).1 by simp [z₀]]
    exact (Submodule.mem_orthogonal_singleton_iff_inner_right).mp (e_H v).2
  have hz₀_notZ : z₀ ∉ Z := by
    intro hmem
    simp only [Z, Set.mem_iUnion, Set.mem_ofPred_eq] at hmem
    rcases hmem with ⟨j₁, j₂, hjne, hj1, hj2⟩
    have hex_j : ∃ j : Fin m, j ≠ i₀ ∧ ⟪n j, z₀⟫_ℝ = h j := by
      by_cases h1 : j₁ = i₀
      · exact ⟨j₂, fun h2 => hjne (h1.trans h2.symm), hj2⟩
      · exact ⟨j₁, h1, hj1⟩
    obtain ⟨j, hjne', hjz⟩ := hex_j
    change ⟪n j, x + (e_H v).1⟫_ℝ = h j at hjz
    rw [inner_add_right, ← ha_inner j v] at hjz
    by_cases haj : a j = 0
    · rw [haj, inner_zero_left, add_zero] at hjz
      apply hdist j i₀ hjne'
      rw [← hi₀]
      ext w; simp only [Set.mem_ofPred_eq]
      have hproj0 : (ℝ ∙ n_p)ᗮ.starProjection (n j) = 0 := by
        have := congrArg (fun u => (e_H u).1) haj; simpa [a] using this
      have hnj_span : n j ∈ ℝ ∙ n_p := by
        have horth := (ℝ ∙ n_p)ᗮ.sub_starProjection_mem_orthogonal (n j)
        rw [hproj0, sub_zero] at horth; rwa [Submodule.orthogonal_orthogonal] at horth
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hnj_span
      have hc_ne : c ≠ 0 := fun hc0 => by
        have := hn j; rw [← hc, hc0, zero_smul, norm_zero] at this; norm_num at this
      have hcalc : ⟪n j, w⟫_ℝ - h j = c * ⟪n_p, w - x⟫_ℝ := by
        rw [← hjz, ← hc, inner_sub_right, inner_smul_left, inner_smul_left, RCLike.conj_to_real]; ring
      constructor
      · intro hw; exact (mul_eq_zero.mp (by linarith : c * ⟪n_p, w - x⟫_ℝ = 0)).resolve_left hc_ne
      · intro hw; rw [hw, mul_zero] at hcalc; linarith
    · exact hv_avoid ⟨⟨j, hjne'⟩, haj⟩ (by linarith)
  have hfp := hfacet_of_notZ z₀ hz₀_ball hz₀_H hz₀_notZ
  rcases hfp with ⟨hn1, hfr, hnx, r, hr, hball⟩
  exact ⟨⟨i₀, hi₀⟩, ⟨hn1, ⟪n_p, x⟫_ℝ, z₀, r, hr, hfr, hnx, hball⟩, hfacet_of_notZ⟩

end LocalConicalDecomposition

end PolyhedralBilliards

end
