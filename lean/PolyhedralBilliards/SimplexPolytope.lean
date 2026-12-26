-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.Defs
public import Mathlib.Analysis.Convex.Topology

/-!
# Concrete `BoundedPolytope` Construction for the 1D Hard-Point Gas Simplex

Proves that for every `N ≥ 2` and every positive mass tuple `M : MassTuple N`, the mass-weighted
`[0, 1]` hard-point gas domain `intervalSimplex M ⊂ ℝ^N` is a genuine `BoundedPolytope N`:
1. Explicit vertices `intervalVertices M : Fin (N + 1) → EuclideanVec N` are affinely independent
   (`intervalVertices_affineIndependent`), yielding `intervalAffineSimplex M : Affine.Simplex ℝ (EuclideanVec N) N`.
2. Exact set equality `convexHull ℝ (Set.range (intervalVertices M)) = intervalSimplex M`.
3. Exact interior characterization `interior (intervalSimplex M) = intervalSimplexOpen M` (nonempty,
   convex, hence connected, with `closure (interior (intervalSimplex M)) = intervalSimplex M`).
4. Bundled `intervalPolytope hN M : BoundedPolytope N hN` (providing a concrete compiled witness
   of `BoundedPolytope` in EVERY dimension `N ≥ 2`!).
5. Exact ambient facet normal verification: each outward normal `-intervalNormals hN M i` satisfies
   `IsAmbientFacetNormal (intervalPolytope hN M) (-intervalNormals hN M i)`.
-/

@[expose] public section

namespace PolyhedralBilliards

open scoped BigOperators InnerProductSpace
open Set Metric

section IntervalSimplexPolytope

variable {N : ℕ} (M : MassTuple N)

/-- Normalized physical coordinate `x_k(y) = y_k / √(m_k)` of `y ∈ ℝ^N`. -/
noncomputable def physCoord (y : EuclideanVec N) (k : Fin N) : ℝ :=
  y k / Real.sqrt (M.m k)

/-- Open interior of the mass-weighted `[0, 1]` hard-point gas simplex:
    `0 < y_0/√m_0 < y_1/√m_1 < ... < y_{N-1}/√m_{N-1} < 1`. -/
def intervalSimplexOpen : Set (EuclideanVec N) :=
  { y | (∀ k : Fin N, 0 < physCoord M y k) ∧
        (∀ k : Fin N, physCoord M y k < 1) ∧
        (∀ (k : Fin N) (hk : k.val + 1 < N),
          physCoord M y k < physCoord M y ⟨k.val + 1, hk⟩) }

/-- The `N + 1` vertices `v_0, ..., v_N ∈ ℝ^N` of `intervalSimplex M`:
    `(v_j)_k = √(m_k)` if `j ≤ k`, else `0`. -/
noncomputable def intervalVertices (j : Fin (N + 1)) : EuclideanVec N :=
  WithLp.toLp 2 (fun k : Fin N => if j.val ≤ k.val then Real.sqrt (M.m k) else 0)

lemma intervalVertices_apply (j : Fin (N + 1)) (k : Fin N) :
    intervalVertices M j k = if j.val ≤ k.val then Real.sqrt (M.m k) else 0 := rfl

lemma intervalVertices_last : intervalVertices M (Fin.last N) = 0 := by
  ext k
  have hlt : ¬ (N ≤ k.val) := not_le.mpr k.isLt
  simp [intervalVertices_apply, hlt]

/-- The `N + 1` vertices of `intervalSimplex M` are affinely independent in `ℝ^N`. -/
theorem intervalVertices_affineIndependent : AffineIndependent ℝ (intervalVertices M) := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ (intervalVertices M) (Fin.last N)]
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  -- Prove `g j = 0` by strong induction on `j.val.val` (from `0` up to `N - 1`).
  have hzero : ∀ (m : ℕ) (hm : m < N),
      g ⟨⟨m, by omega⟩, by intro h; have := congrArg Fin.val h; simp at this; omega⟩ = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      let idx : { j : Fin (N + 1) // j ≠ Fin.last N } :=
        ⟨⟨m, by omega⟩, by intro h; have := congrArg Fin.val h; simp at this; omega⟩
      -- Evaluate `hg` at coordinate `k = ⟨m, hm⟩`.
      have hcoord : (∑ j : { j : Fin (N + 1) // j ≠ Fin.last N },
          g j • (intervalVertices M j.1 -ᵥ intervalVertices M (Fin.last N))) ⟨m, hm⟩ = 0 := by
        rw [hg]; rfl
      have hsum_eval :
          (∑ j : { j : Fin (N + 1) // j ≠ Fin.last N },
            g j • (intervalVertices M j.1 -ᵥ intervalVertices M (Fin.last N))) ⟨m, hm⟩ =
          ∑ j : { j : Fin (N + 1) // j ≠ Fin.last N },
            g j * (if j.1.val ≤ m then Real.sqrt (M.m ⟨m, hm⟩) else 0) := by
        change (∑ j, g j • (intervalVertices M j.1 - intervalVertices M (Fin.last N))) ⟨m, hm⟩ = _
        simp only [intervalVertices_last, sub_zero]
        have hs : (∑ j : { j : Fin (N + 1) // j ≠ Fin.last N }, g j • intervalVertices M j.1) ⟨m, hm⟩ =
            ∑ j : { j : Fin (N + 1) // j ≠ Fin.last N }, (g j • intervalVertices M j.1) ⟨m, hm⟩ :=
          map_sum (EuclideanSpace.proj (⟨m, hm⟩ : Fin N)) _ _
        rw [hs]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [intervalVertices_apply]
      rw [hsum_eval] at hcoord
      have hsingle :
          ∑ j : { j : Fin (N + 1) // j ≠ Fin.last N },
            g j * (if j.1.val ≤ m then Real.sqrt (M.m ⟨m, hm⟩) else 0) =
          g idx * Real.sqrt (M.m ⟨m, hm⟩) := by
        rw [Finset.sum_eq_single idx]
        · simp [idx]
        · intro j _ hjne
          by_cases hle : j.1.val ≤ m
          · have hlt : j.1.val < m := by
              have hne : j.1.val ≠ m := fun h => hjne (Subtype.ext (Fin.ext h))
              omega
            have hj_eq : j = ⟨⟨j.1.val, by omega⟩, by intro h; have := congrArg Fin.val h; simp at this; omega⟩ :=
              Subtype.ext (Fin.ext rfl)
            rw [hj_eq, ih j.1.val hlt (by omega), zero_mul]
          · simp [hle]
        · intro h; exact (h (Finset.mem_univ idx)).elim
      rw [hsingle] at hcoord
      have hsq_pos : Real.sqrt (M.m ⟨m, hm⟩) ≠ 0 := (Real.sqrt_pos.mpr (M.pos _)).ne'
      exact (mul_eq_zero.mp hcoord).resolve_right hsq_pos
  have hi_lt : i.1.val < N := by
    have hle := i.1.isLt
    have hne : i.1.val ≠ N := fun h => i.2 (Fin.ext h)
    omega
  have hi_eq : i = ⟨⟨i.1.val, by omega⟩, by intro h; have := congrArg Fin.val h; simp at this; omega⟩ :=
    Subtype.ext (Fin.ext rfl)
  rw [hi_eq]
  exact hzero i.1.val hi_lt

/-- The affine `N`-simplex spanned by `intervalVertices M`. -/
noncomputable def intervalAffineSimplex : Affine.Simplex ℝ (EuclideanVec N) N :=
  ⟨intervalVertices M, intervalVertices_affineIndependent M⟩

/-- Exact set equality: `convexHull ℝ (Set.range (intervalVertices M)) = intervalSimplex M`. -/
theorem convexHull_intervalVertices_eq :
    convexHull ℝ (Set.range (intervalVertices M)) = intervalSimplex M := by
  apply Set.Subset.antisymm
  · -- `convexHull ⊆ intervalSimplex`: show `intervalSimplex` is convex and contains all vertices.
    refine convexHull_min ?_ ?_
    · rintro _ ⟨j, rfl⟩
      refine ⟨fun k => ?_, fun k => ?_, fun k hk => ?_⟩
      · have hpos := Real.sqrt_pos.mpr (M.pos k)
        simp only [intervalVertices_apply]
        split_ifs
        · rw [div_self hpos.ne']; exact zero_le_one
        · simp
      · have hpos := Real.sqrt_pos.mpr (M.pos k)
        simp only [intervalVertices_apply]
        split_ifs
        · rw [div_self hpos.ne']
        · simp
      · have hpos1 := Real.sqrt_pos.mpr (M.pos k)
        have hpos2 := Real.sqrt_pos.mpr (M.pos ⟨k.val + 1, hk⟩)
        simp only [intervalVertices_apply]
        split_ifs with h1 h2 h2
        · rw [div_self hpos1.ne', div_self hpos2.ne']
        · omega
        · rw [zero_div, div_self hpos2.ne']; exact zero_le_one
        · simp
    · -- Convexity of `intervalSimplex M`.
      intro y₁ hy₁ y₂ hy₂ a b ha hb hab
      refine ⟨fun k => ?_, fun k => ?_, fun k hk => ?_⟩
      · have hpos := Real.sqrt_pos.mpr (M.pos k)
        have h1 : (a • y₁ + b • y₂) k / Real.sqrt (M.m k) =
            a * (y₁ k / Real.sqrt (M.m k)) + b * (y₂ k / Real.sqrt (M.m k)) := by
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [h1]
        exact add_nonneg (mul_nonneg ha (hy₁.1 k)) (mul_nonneg hb (hy₂.1 k))
      · have h1 : (a • y₁ + b • y₂) k / Real.sqrt (M.m k) =
            a * (y₁ k / Real.sqrt (M.m k)) + b * (y₂ k / Real.sqrt (M.m k)) := by
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [h1]
        nlinarith [hy₁.2.1 k, hy₂.2.1 k]
      · have h1 : (a • y₁ + b • y₂) k / Real.sqrt (M.m k) =
            a * (y₁ k / Real.sqrt (M.m k)) + b * (y₂ k / Real.sqrt (M.m k)) := by
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        have h2 : (a • y₁ + b • y₂) ⟨k.val + 1, hk⟩ / Real.sqrt (M.m ⟨k.val + 1, hk⟩) =
            a * (y₁ ⟨k.val + 1, hk⟩ / Real.sqrt (M.m ⟨k.val + 1, hk⟩)) +
            b * (y₂ ⟨k.val + 1, hk⟩ / Real.sqrt (M.m ⟨k.val + 1, hk⟩)) := by
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [h1, h2]
        nlinarith [hy₁.2.2 k hk, hy₂.2.2 k hk]
  · -- `intervalSimplex ⊆ convexHull`: write `y` explicitly as barycentric combination of `intervalVertices M`.
    intro y hy
    by_cases hN0 : N = 0
    · subst hN0
      have hy0 : y = intervalVertices M 0 := by ext k; exact Fin.elim0 k
      rw [hy0]
      exact subset_convexHull ℝ _ ⟨0, rfl⟩
    · have hNpos : 0 < N := Nat.pos_of_ne_zero hN0
      let x : Fin N → ℝ := physCoord M y
      -- Define weights `w : Fin (N + 1) → ℝ`: `w 0 = x 0`, `w j = x j - x (j-1)` (`1 ≤ j < N`), `w N = 1 - x (N-1)`.
      let w : Fin (N + 1) → ℝ := fun j =>
        if h0 : j.val = 0 then x ⟨0, hNpos⟩
        else if hlast : j.val = N then 1 - x ⟨N - 1, by omega⟩
        else x ⟨j.val, by omega⟩ - x ⟨j.val - 1, by omega⟩
      have hw_nonneg : ∀ j ∈ (Finset.univ : Finset (Fin (N + 1))), 0 ≤ w j := by
        intro j _
        have hjlt : j.val < N + 1 := j.isLt
        dsimp only [w]
        split_ifs with h0 hlast
        · exact hy.1 ⟨0, hNpos⟩
        · have h1 := hy.2.1 ⟨N - 1, by omega⟩
          change x ⟨N - 1, by omega⟩ ≤ 1 at h1
          linarith
        · have hle := hy.2.2 ⟨j.val - 1, by omega⟩ (by dsimp; omega)
          have heq : (⟨j.val - 1 + 1, by omega⟩ : Fin N) = ⟨j.val, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [heq] at hle
          change x ⟨j.val - 1, by omega⟩ ≤ x ⟨j.val, by omega⟩ at hle
          linarith
      -- Partial sum helper: `∑_{j : Fin (N+1), j.val ≤ k} w j = x ⟨k, hk⟩` for `k < N`.
      have hpartial : ∀ (k : ℕ) (hk : k < N),
          ∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) => j.val ≤ k), w j = x ⟨k, hk⟩ := by
        intro k
        induction k with
        | zero =>
          intro hk
          have hfilt : Finset.univ.filter (fun j : Fin (N + 1) => j.val ≤ 0) = {⟨0, by omega⟩} := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
            omega
          rw [hfilt, Finset.sum_singleton]
          simp [w]
        | succ k ih =>
          intro hk
          have hfilt : Finset.univ.filter (fun j : Fin (N + 1) => j.val ≤ k + 1) =
              insert ⟨k + 1, by omega⟩ (Finset.univ.filter (fun j : Fin (N + 1) => j.val ≤ k)) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff]; omega
          have hnotmem : (⟨k + 1, by omega⟩ : Fin (N + 1)) ∉
              Finset.univ.filter (fun j : Fin (N + 1) => j.val ≤ k) := by
            simp
          rw [hfilt, Finset.sum_insert hnotmem, ih (by omega)]
          have hw_succ : w ⟨k + 1, by omega⟩ = x ⟨k + 1, hk⟩ - x ⟨k, by omega⟩ := by
            have h2 : k + 1 ≠ N := by omega
            simp [w, h2]
          rw [hw_succ]
          ring
      have hw_sum : ∑ j : Fin (N + 1), w j = 1 := by
        have huniv : (Finset.univ : Finset (Fin (N + 1))) =
            insert (Fin.last N) (Finset.univ.filter (fun j : Fin (N + 1) => j.val ≤ N - 1)) := by
          ext j
          have hjlt : j.val < N + 1 := j.isLt
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
            Fin.ext_iff, Fin.val_last, true_iff]
          omega
        have hnotmem : Fin.last N ∉ Finset.univ.filter (fun j : Fin (N + 1) => j.val ≤ N - 1) := by
          simp; omega
        rw [huniv, Finset.sum_insert hnotmem, hpartial (N - 1) (by omega)]
        have hwn : w (Fin.last N) = 1 - x ⟨N - 1, by omega⟩ := by
          have h1 : N ≠ 0 := hN0
          simp [w, h1]
        rw [hwn]
        ring
      have hcomb : ∑ j : Fin (N + 1), w j • intervalVertices M j = y := by
        ext k
        have hsum_k : (∑ j : Fin (N + 1), w j • intervalVertices M j) k =
            ∑ j : Fin (N + 1), (w j • intervalVertices M j) k :=
          map_sum (EuclideanSpace.proj k) _ _
        rw [hsum_k]
        have hpos := Real.sqrt_pos.mpr (M.pos k)
        have hlhs : ∑ j : Fin (N + 1), (w j • intervalVertices M j).ofLp k =
            (∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) => j.val ≤ k.val), w j) * Real.sqrt (M.m k) := by
          rw [Finset.sum_mul, ← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun j : Fin (N + 1) => j.val ≤ k.val)]
          have hzero_rest : ∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) => ¬ j.val ≤ k.val),
              (w j • intervalVertices M j).ofLp k = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            have hnot : ¬ j.val ≤ k.val := (Finset.mem_filter.mp hj).2
            simp [intervalVertices_apply, hnot]
          rw [hzero_rest, add_zero]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hle : j.val ≤ k.val := (Finset.mem_filter.mp hj).2
          simp [intervalVertices_apply, hle]
        rw [hlhs, hpartial k.val k.isLt]
        exact div_mul_cancel₀ (y k) hpos.ne'
      rw [← hcomb]
      have hcm := Finset.centerMass_mem_convexHull (R := ℝ) (t := Finset.univ)
        (w := w) (z := intervalVertices M) (s := Set.range (intervalVertices M))
        hw_nonneg (by rw [hw_sum]; norm_num) (fun j _ => ⟨j, rfl⟩)
      simpa [Finset.centerMass, hw_sum] using hcm

/-- `intervalSimplexOpen M` is open, convex, nonempty, and satisfies
    `interior (intervalSimplex M) = intervalSimplexOpen M` and
    `closure (intervalSimplexOpen M) = intervalSimplex M`. -/
theorem isOpen_intervalSimplexOpen : IsOpen (intervalSimplexOpen M) := by
  have hcont : ∀ k : Fin N, Continuous (fun y : EuclideanVec N => physCoord M y k) := fun k =>
    (EuclideanSpace.proj k).continuous.div_const _
  have h1 : IsOpen { y : EuclideanVec N | ∀ k : Fin N, 0 < physCoord M y k } := by
    rw [show { y | ∀ k : Fin N, 0 < physCoord M y k } = ⋂ k : Fin N, { y | 0 < physCoord M y k } by
      ext y; simp]
    exact isOpen_iInter_of_finite fun k => isOpen_lt continuous_const (hcont k)
  have h2 : IsOpen { y : EuclideanVec N | ∀ k : Fin N, physCoord M y k < 1 } := by
    rw [show { y | ∀ k : Fin N, physCoord M y k < 1 } = ⋂ k : Fin N, { y | physCoord M y k < 1 } by
      ext y; simp]
    exact isOpen_iInter_of_finite fun k => isOpen_lt (hcont k) continuous_const
  have h3 : IsOpen { y : EuclideanVec N | ∀ (k : Fin N) (hk : k.val + 1 < N),
      physCoord M y k < physCoord M y ⟨k.val + 1, hk⟩ } := by
    rw [show { y | ∀ (k : Fin N) (hk : k.val + 1 < N),
        physCoord M y k < physCoord M y ⟨k.val + 1, hk⟩ } =
        ⋂ (k : Fin N), ⋂ (hk : k.val + 1 < N),
          { y | physCoord M y k < physCoord M y ⟨k.val + 1, hk⟩ } by ext y; simp]
    exact isOpen_iInter_of_finite fun k => isOpen_iInter_of_finite fun hk =>
      isOpen_lt (hcont k) (hcont ⟨k.val + 1, hk⟩)
  exact h1.inter (h2.inter h3)

theorem convex_intervalSimplexOpen : Convex ℝ (intervalSimplexOpen M) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  have hlin : ∀ k : Fin N, physCoord M (a • y₁ + b • y₂) k =
      a * physCoord M y₁ k + b * physCoord M y₂ k := fun k => by
    simp only [physCoord, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  refine ⟨fun k => ?_, fun k => ?_, fun k hk => ?_⟩
  · rw [hlin k]
    by_cases ha0 : a = 0
    · rw [ha0] at hab; simp [ha0, show b = 1 by linarith, hy₂.1 k]
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      nlinarith [hy₁.1 k, hy₂.1 k]
  · rw [hlin k]
    by_cases ha0 : a = 0
    · rw [ha0] at hab; simp [ha0, show b = 1 by linarith, hy₂.2.1 k]
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      nlinarith [hy₁.2.1 k, hy₂.2.1 k]
  · rw [hlin k, hlin ⟨k.val + 1, hk⟩]
    by_cases ha0 : a = 0
    · rw [ha0] at hab; simp [ha0, show b = 1 by linarith, hy₂.2.2 k hk]
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      nlinarith [hy₁.2.2 k hk, hy₂.2.2 k hk]

/-- Explicit interior point `y_c` with `physCoord M y_c k = (k + 1) / (N + 1)`. -/
noncomputable def intervalCenter : EuclideanVec N :=
  WithLp.toLp 2 (fun k : Fin N => (((k.val : ℝ) + 1) / ((N : ℝ) + 1)) * Real.sqrt (M.m k))

theorem intervalCenter_mem_open : intervalCenter M ∈ intervalSimplexOpen M := by
  have hpc : ∀ k : Fin N, physCoord M (intervalCenter M) k = ((k.val : ℝ) + 1) / ((N : ℝ) + 1) := by
    intro k
    have hpos := Real.sqrt_pos.mpr (M.pos k)
    change ((((k.val : ℝ) + 1) / ((N : ℝ) + 1)) * Real.sqrt (M.m k)) / Real.sqrt (M.m k) = _
    exact mul_div_cancel_right₀ _ hpos.ne'
  refine ⟨fun k => ?_, fun k => ?_, fun k hk => ?_⟩
  · rw [hpc k]; positivity
  · rw [hpc k]
    rw [div_lt_one (by positivity)]
    have hklt : (k.val : ℝ) < (N : ℝ) := Nat.cast_lt.mpr k.isLt
    linarith
  · rw [hpc k, hpc ⟨k.val + 1, hk⟩]
    apply div_lt_div_of_pos_right _ (by positivity)
    push_cast
    linarith

theorem closure_intervalSimplexOpen_eq :
    closure (intervalSimplexOpen M) = intervalSimplex M := by
  have hsub : intervalSimplexOpen M ⊆ intervalSimplex M := fun y hy =>
    ⟨fun k => (hy.1 k).le, fun k => (hy.2.1 k).le, fun k hk => (hy.2.2 k hk).le⟩
  have hclosed : IsClosed (intervalSimplex M) := by
    have hcont : ∀ k : Fin N, Continuous (fun y : EuclideanVec N => physCoord M y k) := fun k =>
      (EuclideanSpace.proj k).continuous.div_const _
    have h1 : IsClosed { y : EuclideanVec N | ∀ k : Fin N, 0 ≤ physCoord M y k } := by
      rw [show { y | ∀ k : Fin N, 0 ≤ physCoord M y k } = ⋂ k : Fin N, { y | 0 ≤ physCoord M y k } by
        ext y; simp]
      exact isClosed_iInter fun k => isClosed_le continuous_const (hcont k)
    have h2 : IsClosed { y : EuclideanVec N | ∀ k : Fin N, physCoord M y k ≤ 1 } := by
      rw [show { y | ∀ k : Fin N, physCoord M y k ≤ 1 } = ⋂ k : Fin N, { y | physCoord M y k ≤ 1 } by
        ext y; simp]
      exact isClosed_iInter fun k => isClosed_le (hcont k) continuous_const
    have h3 : IsClosed { y : EuclideanVec N | ∀ (k : Fin N) (hk : k.val + 1 < N),
        physCoord M y k ≤ physCoord M y ⟨k.val + 1, hk⟩ } := by
      rw [show { y | ∀ (k : Fin N) (hk : k.val + 1 < N),
          physCoord M y k ≤ physCoord M y ⟨k.val + 1, hk⟩ } =
          ⋂ (k : Fin N), ⋂ (hk : k.val + 1 < N),
            { y | physCoord M y k ≤ physCoord M y ⟨k.val + 1, hk⟩ } by ext y; simp]
      exact isClosed_iInter fun k => isClosed_iInter fun hk =>
        isClosed_le (hcont k) (hcont ⟨k.val + 1, hk⟩)
    exact h1.inter (h2.inter h3)
  apply Set.Subset.antisymm (closure_minimal hsub hclosed)
  intro y hy
  -- Approach `y` along `(1 - t) • y + t • intervalCenter M` (`t ↓ 0`).
  rw [Metric.mem_closure_iff]
  intro ε hε
  let z := intervalCenter M
  have hz := intervalCenter_mem_open M
  let t : ℝ := min (1 / 2) (ε / (2 * (‖z - y‖ + 1)))
  have ht0 : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
  have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let p : EuclideanVec N := (1 - t) • y + t • z
  refine ⟨p, ?_, ?_⟩
  · have hlin : ∀ k : Fin N, physCoord M p k = (1 - t) * physCoord M y k + t * physCoord M z k := fun k => by
      simp only [p, physCoord, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    refine ⟨fun k => ?_, fun k => ?_, fun k hk => ?_⟩
    · have h1 := hy.1 k; change 0 ≤ physCoord M y k at h1; rw [hlin k]; nlinarith [hz.1 k]
    · have h1 := hy.2.1 k; change physCoord M y k ≤ 1 at h1; rw [hlin k]; nlinarith [hz.2.1 k]
    · have h1 := hy.2.2 k hk; change physCoord M y k ≤ physCoord M y ⟨k.val + 1, hk⟩ at h1
      rw [hlin k, hlin ⟨k.val + 1, hk⟩]; nlinarith [hz.2.2 k hk]
  · rw [dist_eq_norm]
    have hdiff : y - p = (-t) • (z - y) := by simp only [p]; module
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht0]
    have ht_le : t ≤ ε / (2 * (‖z - y‖ + 1)) := min_le_right _ _
    have hpos_den : 0 < ‖z - y‖ + 1 := by positivity
    calc t * ‖z - y‖ ≤ (ε / (2 * (‖z - y‖ + 1))) * ‖z - y‖ :=
          mul_le_mul_of_nonneg_right ht_le (norm_nonneg _)
      _ < (ε / (2 * (‖z - y‖ + 1))) * (‖z - y‖ + 1) :=
          mul_lt_mul_of_pos_left (by linarith) (div_pos hε (by positivity))
      _ = ε / 2 := by field_simp [hpos_den.ne']
      _ < ε := by linarith

theorem interior_intervalSimplex_eq :
    interior (intervalSimplex M) = intervalSimplexOpen M := by
  have hsub : intervalSimplexOpen M ⊆ intervalSimplex M := fun y hy =>
    ⟨fun k => (hy.1 k).le, fun k => (hy.2.1 k).le, fun k hk => (hy.2.2 k hk).le⟩
  apply Set.Subset.antisymm _ (interior_maximal hsub (isOpen_intervalSimplexOpen M))
  intro y hy
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hy
  obtain ⟨r, hr, hball⟩ := hy
  -- Perturb `y` along coordinate `e_k` inside `B(y, r)` to force strict inequalities.
  refine ⟨fun k => ?_, fun k => ?_, fun k hk => ?_⟩
  · by_contra hle
    push Not at hle
    have h0 : physCoord M y k = 0 := le_antisymm hle (hball (Metric.mem_ball_self hr) |>.1 k)
    let y' : EuclideanVec N := y - (r / 2) • stdBasisVec k
    have hy'_ball : y' ∈ Metric.ball y r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hd : y' - y = -(r / 2) • stdBasisVec k := by simp [y']
      rw [hd, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith),
        show ‖stdBasisVec k‖ = 1 by simp [stdBasisVec], mul_one]
      linarith
    have hnonneg := (hball hy'_ball).1 k
    change 0 ≤ physCoord M y' k at hnonneg
    have hneg : physCoord M y' k < 0 := by
      have hpos := Real.sqrt_pos.mpr (M.pos k)
      have heval : y' k = y k - r / 2 := by simp [y', stdBasisVec]
      change y' k / Real.sqrt (M.m k) < 0
      rw [heval, sub_div]
      change physCoord M y k - (r / 2) / Real.sqrt (M.m k) < 0
      rw [h0, zero_sub]
      linarith [div_pos (show 0 < r / 2 by linarith) hpos]
    linarith
  · by_contra hge
    push Not at hge
    have h1 : physCoord M y k = 1 := le_antisymm
      (hball (Metric.mem_ball_self hr) |>.2.1 k) hge
    let y' : EuclideanVec N := y + (r / 2) • stdBasisVec k
    have hy'_ball : y' ∈ Metric.ball y r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hd : y' - y = (r / 2) • stdBasisVec k := by simp [y']
      rw [hd, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith),
        show ‖stdBasisVec k‖ = 1 by simp [stdBasisVec], mul_one]
      linarith
    have hle1 := (hball hy'_ball).2.1 k
    change physCoord M y' k ≤ 1 at hle1
    have hgt1 : 1 < physCoord M y' k := by
      have hpos := Real.sqrt_pos.mpr (M.pos k)
      have heval : y' k = y k + r / 2 := by simp [y', stdBasisVec]
      change 1 < y' k / Real.sqrt (M.m k)
      rw [heval, add_div]
      change 1 < physCoord M y k + (r / 2) / Real.sqrt (M.m k)
      rw [h1]
      linarith [div_pos (show 0 < r / 2 by linarith) hpos]
    linarith
  · by_contra hge
    push Not at hge
    have heq : physCoord M y k = physCoord M y ⟨k.val + 1, hk⟩ := le_antisymm
      (hball (Metric.mem_ball_self hr) |>.2.2 k hk) hge
    let y' : EuclideanVec N := y + (r / 2) • stdBasisVec k
    have hy'_ball : y' ∈ Metric.ball y r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hd : y' - y = (r / 2) • stdBasisVec k := by simp [y']
      rw [hd, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith),
        show ‖stdBasisVec k‖ = 1 by simp [stdBasisVec], mul_one]
      linarith
    have hle := (hball hy'_ball).2.2 k hk
    have hpos := Real.sqrt_pos.mpr (M.pos k)
    have heval1 : y' k = y k + r / 2 := by simp [y', stdBasisVec]
    have hne : (⟨k.val + 1, hk⟩ : Fin N) ≠ k := by
      intro h; have hval : k.val + 1 = k.val := congrArg Fin.val h; omega
    have heval2 : y' ⟨k.val + 1, hk⟩ = y ⟨k.val + 1, hk⟩ := by
      simp [y', stdBasisVec, hne]
    have hgt : physCoord M y' ⟨k.val + 1, hk⟩ < physCoord M y' k := by
      change y' ⟨k.val + 1, hk⟩ / Real.sqrt (M.m ⟨k.val + 1, hk⟩) < y' k / Real.sqrt (M.m k)
      rw [heval1, heval2, add_div]
      change physCoord M y ⟨k.val + 1, hk⟩ < physCoord M y k + (r / 2) / Real.sqrt (M.m k)
      rw [heq]
      linarith [div_pos (show 0 < r / 2 by linarith) hpos]
    change physCoord M y' k ≤ physCoord M y' ⟨k.val + 1, hk⟩ at hle
    linarith

/-- **Concrete `BoundedPolytope N` instance for the `[0, 1]` hard-point gas simplex `Q(m_1, ..., m_N)`**
    for every `N ≥ 2` and every positive mass tuple `M : MassTuple N`! -/
noncomputable def intervalPolytope (hN : 2 ≤ N) : BoundedPolytope N hN where
  simplices := {intervalAffineSimplex M}
  carrier := intervalSimplex M
  carrier_eq := by
    simp only [Finset.mem_singleton, iUnion_iUnion_eq_left]
    exact (convexHull_intervalVertices_eq M).symm
  closure_interior_eq := by
    rw [interior_intervalSimplex_eq, closure_intervalSimplexOpen_eq]
  isConnected_interior := by
    rw [interior_intervalSimplex_eq]
    exact (convex_intervalSimplexOpen M).isConnected ⟨intervalCenter M, intervalCenter_mem_open M⟩
  nonempty_interior := by
    rw [interior_intervalSimplex_eq]
    exact ⟨intervalCenter M, intervalCenter_mem_open M⟩


/-! ### Ambient Facet Normals and Facet Reflection Group of `intervalSimplex M` -/

/-- Outward unit facet normals `u_i = -n_i` of `intervalSimplex M`. -/
noncomputable def outwardIntervalNormal (hN : 1 ≤ N) (i : Fin (N + 1)) : EuclideanVec N :=
  -(intervalNormals hN M i)

/-- Right-hand side `h_i` in the outward half-space description `⟪u_i, y⟫ ≤ h_i` of
    `intervalSimplex M`. -/
noncomputable def outwardIntervalRHS (hN : 1 ≤ N) (i : Fin (N + 1)) : ℝ :=
  if i.val = N then Real.sqrt (M.m ⟨N - 1, by omega⟩) else 0

lemma inner_stdBasisVec_right_simplex (k : Fin N) (y : EuclideanVec N) :
    ⟪stdBasisVec k, y⟫_ℝ = y k := by
  simp [stdBasisVec, EuclideanSpace.inner_single_left]

lemma inner_stdBasisVec_stdBasisVec_simplex (j k : Fin N) :
    ⟪stdBasisVec j, stdBasisVec k⟫_ℝ = if j = k then 1 else 0 := by
  simp [stdBasisVec, EuclideanSpace.inner_single_left, EuclideanSpace.single, PiLp.single_apply]

lemma norm_outwardIntervalNormal (hN : 1 ≤ N) (i : Fin (N + 1)) :
    ‖outwardIntervalNormal M hN i‖ = 1 := by
  unfold outwardIntervalNormal intervalNormals
  rw [norm_neg]
  split_ifs with h0 hlast
  · simp [stdBasisVec]
  · simp [stdBasisVec]
  · set k : Fin N := ⟨i.val - 1, by omega⟩
    set k1 : Fin N := ⟨i.val, by omega⟩
    have hne : k ≠ k1 := by intro h; have := congrArg Fin.val h; simp [k, k1] at this; omega
    have hpos : 0 < M.m k + M.m k1 := add_pos (M.pos k) (M.pos k1)
    have hsq : ‖(Real.sqrt (M.m k + M.m k1))⁻¹ •
        ((-Real.sqrt (M.m k1)) • stdBasisVec k + (Real.sqrt (M.m k)) • stdBasisVec k1)‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
        RCLike.conj_to_real, inner_stdBasisVec_stdBasisVec_simplex, ↓reduceIte, hne, hne.symm]
      have h1 : Real.sqrt (M.m k) * Real.sqrt (M.m k) = M.m k :=
        Real.mul_self_sqrt (le_of_lt (M.pos k))
      have h2 : Real.sqrt (M.m k1) * Real.sqrt (M.m k1) = M.m k1 :=
        Real.mul_self_sqrt (le_of_lt (M.pos k1))
      have h12 : Real.sqrt (M.m k + M.m k1) * Real.sqrt (M.m k + M.m k1) = M.m k + M.m k1 :=
        Real.mul_self_sqrt (le_of_lt hpos)
      have hsne : Real.sqrt (M.m k + M.m k1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
      field_simp
      nlinarith
    nlinarith [norm_nonneg ((Real.sqrt (M.m k + M.m k1))⁻¹ •
      ((-Real.sqrt (M.m k1)) • stdBasisVec k + (Real.sqrt (M.m k)) • stdBasisVec k1))]

lemma inner_outwardIntervalNormal_lt_iff (hN : 1 ≤ N) (y : EuclideanVec N) (i : Fin (N + 1)) :
    ⟪outwardIntervalNormal M hN i, y⟫_ℝ < outwardIntervalRHS M hN i ↔
      if _h0 : i.val = 0 then
        0 < physCoord M y ⟨0, by omega⟩
      else if _hlast : i.val = N then
        physCoord M y ⟨N - 1, by omega⟩ < 1
      else
        physCoord M y ⟨i.val - 1, by omega⟩ < physCoord M y ⟨i.val, by omega⟩ := by
  unfold outwardIntervalNormal intervalNormals outwardIntervalRHS
  by_cases h0 : i.val = 0
  · have h0neN : (0 : ℕ) ≠ N := by omega
    simp only [h0, h0neN, ↓reduceDIte, ↓reduceIte, inner_neg_left, inner_stdBasisVec_right_simplex,
      physCoord]
    have hpos : 0 < Real.sqrt (M.m ⟨0, by omega⟩) := Real.sqrt_pos.mpr (M.pos _)
    constructor
    · intro h; exact div_pos (by linarith) hpos
    · intro h
      have hy : 0 < y ⟨0, by omega⟩ := by
        have := mul_pos h hpos
        rwa [div_mul_cancel₀ _ hpos.ne'] at this
      linarith
  · by_cases hlast : i.val = N
    · have hN0 : N ≠ 0 := by omega
      simp only [hlast, hN0, ↓reduceDIte, ↓reduceIte, neg_neg, inner_stdBasisVec_right_simplex, physCoord]
      have hpos : 0 < Real.sqrt (M.m ⟨N - 1, by omega⟩) := Real.sqrt_pos.mpr (M.pos _)
      exact (div_lt_one hpos).symm
    · simp only [h0, ↓reduceDIte, hlast, ↓reduceIte, inner_neg_left, inner_smul_left,
        inner_add_left, RCLike.conj_to_real, inner_stdBasisVec_right_simplex, physCoord]
      set k : Fin N := ⟨i.val - 1, by omega⟩
      set k1 : Fin N := ⟨i.val, by omega⟩
      have hk : 0 < Real.sqrt (M.m k) := Real.sqrt_pos.mpr (M.pos k)
      have hk1 : 0 < Real.sqrt (M.m k1) := Real.sqrt_pos.mpr (M.pos k1)
      have hsum : 0 < Real.sqrt (M.m k + M.m k1) := Real.sqrt_pos.mpr (add_pos (M.pos k) (M.pos k1))
      have hinv : 0 < (Real.sqrt (M.m k + M.m k1))⁻¹ := inv_pos.mpr hsum
      have hiff1 : -((Real.sqrt (M.m k + M.m k1))⁻¹ *
          (-Real.sqrt (M.m k1) * y k + Real.sqrt (M.m k) * y k1)) < 0 ↔
          Real.sqrt (M.m k1) * y k < Real.sqrt (M.m k) * y k1 := by
        constructor
        · intro h
          have h1 : 0 < (Real.sqrt (M.m k + M.m k1))⁻¹ *
              (-Real.sqrt (M.m k1) * y k + Real.sqrt (M.m k) * y k1) := by linarith
          have h2 : 0 < -Real.sqrt (M.m k1) * y k + Real.sqrt (M.m k) * y k1 :=
            pos_of_mul_pos_right h1 hinv.le
          linarith
        · intro h
          have h2 : 0 < -Real.sqrt (M.m k1) * y k + Real.sqrt (M.m k) * y k1 := by linarith
          have h1 : 0 < (Real.sqrt (M.m k + M.m k1))⁻¹ *
              (-Real.sqrt (M.m k1) * y k + Real.sqrt (M.m k) * y k1) := mul_pos hinv h2
          linarith
      rw [hiff1, div_lt_div_iff₀ hk hk1]
      constructor <;> (intro h; linarith)

lemma inner_outwardIntervalNormal_le_iff (hN : 1 ≤ N) (y : EuclideanVec N) (i : Fin (N + 1)) :
    ⟪outwardIntervalNormal M hN i, y⟫_ℝ ≤ outwardIntervalRHS M hN i ↔
      if _h0 : i.val = 0 then
        0 ≤ physCoord M y ⟨0, by omega⟩
      else if _hlast : i.val = N then
        physCoord M y ⟨N - 1, by omega⟩ ≤ 1
      else
        physCoord M y ⟨i.val - 1, by omega⟩ ≤ physCoord M y ⟨i.val, by omega⟩ := by
  unfold outwardIntervalNormal intervalNormals outwardIntervalRHS
  by_cases h0 : i.val = 0
  · have h0neN : (0 : ℕ) ≠ N := by omega
    simp only [h0, h0neN, ↓reduceDIte, ↓reduceIte, inner_neg_left, inner_stdBasisVec_right_simplex,
      physCoord]
    have hpos : 0 < Real.sqrt (M.m ⟨0, by omega⟩) := Real.sqrt_pos.mpr (M.pos _)
    constructor
    · intro h; exact div_nonneg (by linarith) hpos.le
    · intro h
      have hy : 0 ≤ y ⟨0, by omega⟩ := by
        have := mul_nonneg h hpos.le
        rwa [div_mul_cancel₀ _ hpos.ne'] at this
      linarith
  · by_cases hlast : i.val = N
    · have hN0 : N ≠ 0 := by omega
      simp only [hlast, hN0, ↓reduceDIte, ↓reduceIte, neg_neg, inner_stdBasisVec_right_simplex, physCoord]
      have hpos : 0 < Real.sqrt (M.m ⟨N - 1, by omega⟩) := Real.sqrt_pos.mpr (M.pos _)
      exact (div_le_one hpos).symm
    · simp only [h0, ↓reduceDIte, hlast, ↓reduceIte, inner_neg_left, inner_smul_left,
        inner_add_left, RCLike.conj_to_real, inner_stdBasisVec_right_simplex, physCoord]
      set k : Fin N := ⟨i.val - 1, by omega⟩
      set k1 : Fin N := ⟨i.val, by omega⟩
      have hk : 0 < Real.sqrt (M.m k) := Real.sqrt_pos.mpr (M.pos k)
      have hk1 : 0 < Real.sqrt (M.m k1) := Real.sqrt_pos.mpr (M.pos k1)
      have hsum : 0 < Real.sqrt (M.m k + M.m k1) := Real.sqrt_pos.mpr (add_pos (M.pos k) (M.pos k1))
      have hinv : 0 < (Real.sqrt (M.m k + M.m k1))⁻¹ := inv_pos.mpr hsum
      have hiff1 : -((Real.sqrt (M.m k + M.m k1))⁻¹ *
          (-Real.sqrt (M.m k1) * y k + Real.sqrt (M.m k) * y k1)) ≤ 0 ↔
          Real.sqrt (M.m k1) * y k ≤ Real.sqrt (M.m k) * y k1 := by
        constructor
        · intro h
          have h1 : 0 ≤ (Real.sqrt (M.m k + M.m k1))⁻¹ *
              (-Real.sqrt (M.m k1) * y k + Real.sqrt (M.m k) * y k1) := by linarith
          have h2 : 0 ≤ -Real.sqrt (M.m k1) * y k + Real.sqrt (M.m k) * y k1 :=
            nonneg_of_mul_nonneg_right h1 hinv
          linarith
        · intro h
          have h2 : 0 ≤ -Real.sqrt (M.m k1) * y k + Real.sqrt (M.m k) * y k1 := by linarith
          have h1 : 0 ≤ (Real.sqrt (M.m k + M.m k1))⁻¹ *
              (-Real.sqrt (M.m k1) * y k + Real.sqrt (M.m k) * y k1) := mul_nonneg hinv.le h2
          linarith
      rw [hiff1, div_le_div_iff₀ hk hk1]
      constructor <;> (intro h; linarith)

lemma mem_intervalSimplexOpen_iff_outward (hN : 1 ≤ N) (y : EuclideanVec N) :
    y ∈ intervalSimplexOpen M ↔
      ∀ i : Fin (N + 1), ⟪outwardIntervalNormal M hN i, y⟫_ℝ < outwardIntervalRHS M hN i := by
  constructor
  · intro hy i
    rw [inner_outwardIntervalNormal_lt_iff]
    split_ifs with h0 hlast
    · exact hy.1 ⟨0, by omega⟩
    · exact hy.2.1 ⟨N - 1, by omega⟩
    · have hstep := hy.2.2 ⟨i.val - 1, by omega⟩ (by simp; omega)
      simpa [physCoord, Nat.sub_add_cancel (by omega : 1 ≤ i.val)] using hstep
  · intro hall
    have h0 : 0 < physCoord M y ⟨0, by omega⟩ := by
      have h := (inner_outwardIntervalNormal_lt_iff M hN y ⟨0, by omega⟩).mp (hall ⟨0, by omega⟩)
      simpa using h
    have hlast : physCoord M y ⟨N - 1, by omega⟩ < 1 := by
      have h := (inner_outwardIntervalNormal_lt_iff M hN y ⟨N, by omega⟩).mp (hall ⟨N, by omega⟩)
      have hne : (N : ℕ) ≠ 0 := by omega
      simpa [hne] using h
    have hstep : ∀ (k : Fin N) (hk : k.val + 1 < N),
        physCoord M y k < physCoord M y ⟨k.val + 1, hk⟩ := by
      intro k hk
      have h := (inner_outwardIntervalNormal_lt_iff M hN y ⟨k.val + 1, by omega⟩).mp
        (hall ⟨k.val + 1, by omega⟩)
      have hne0 : k.val + 1 ≠ 0 := by omega
      have hneN : k.val + 1 ≠ N := by omega
      simp only [hne0, ↓reduceDIte, hneN, Nat.add_sub_cancel] at h
      exact h
    have hmono : ∀ (a b : Fin N), a.val ≤ b.val → physCoord M y a ≤ physCoord M y b := by
      intro a b hab
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
      induction d generalizing a with
      | zero =>
        have hEq : a = b := Fin.ext (by omega)
        rw [hEq]
      | succ d ih =>
        have ha1 : a.val + 1 < N := by omega
        have hlt := hstep a ha1
        have hle := ih ⟨a.val + 1, ha1⟩ (by simp; omega) (by simp; omega)
        linarith
    refine ⟨fun k => lt_of_lt_of_le h0 (hmono ⟨0, by omega⟩ k (Nat.zero_le _)),
      fun k => lt_of_le_of_lt (hmono k ⟨N - 1, by omega⟩ (by simp; omega)) hlast,
      hstep⟩

lemma mem_intervalSimplex_iff_outward (hN : 1 ≤ N) (y : EuclideanVec N) :
    y ∈ intervalSimplex M ↔
      ∀ i : Fin (N + 1), ⟪outwardIntervalNormal M hN i, y⟫_ℝ ≤ outwardIntervalRHS M hN i := by
  constructor
  · intro hy i
    rw [inner_outwardIntervalNormal_le_iff]
    split_ifs with h0 hlast
    · exact hy.1 ⟨0, by omega⟩
    · exact hy.2.1 ⟨N - 1, by omega⟩
    · have hstep := hy.2.2 ⟨i.val - 1, by omega⟩ (by simp; omega)
      simpa [physCoord, Nat.sub_add_cancel (by omega : 1 ≤ i.val)] using hstep
  · intro hall
    have h0 : 0 ≤ physCoord M y ⟨0, by omega⟩ := by
      have h := (inner_outwardIntervalNormal_le_iff M hN y ⟨0, by omega⟩).mp (hall ⟨0, by omega⟩)
      simpa using h
    have hlast : physCoord M y ⟨N - 1, by omega⟩ ≤ 1 := by
      have h := (inner_outwardIntervalNormal_le_iff M hN y ⟨N, by omega⟩).mp (hall ⟨N, by omega⟩)
      have hne : (N : ℕ) ≠ 0 := by omega
      simpa [hne] using h
    have hstep : ∀ (k : Fin N) (hk : k.val + 1 < N),
        physCoord M y k ≤ physCoord M y ⟨k.val + 1, hk⟩ := by
      intro k hk
      have h := (inner_outwardIntervalNormal_le_iff M hN y ⟨k.val + 1, by omega⟩).mp
        (hall ⟨k.val + 1, by omega⟩)
      have hne0 : k.val + 1 ≠ 0 := by omega
      have hneN : k.val + 1 ≠ N := by omega
      simp only [hne0, ↓reduceDIte, hneN, Nat.add_sub_cancel] at h
      exact h
    have hmono : ∀ (a b : Fin N), a.val ≤ b.val → physCoord M y a ≤ physCoord M y b := by
      intro a b hab
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
      induction d generalizing a with
      | zero =>
        have hEq : a = b := Fin.ext (by omega)
        rw [hEq]
      | succ d ih =>
        have ha1 : a.val + 1 < N := by omega
        exact (hstep a ha1).trans (ih ⟨a.val + 1, ha1⟩ (by simp; omega) (by simp; omega))
    refine ⟨fun k => h0.trans (hmono ⟨0, by omega⟩ k (Nat.zero_le _)),
      fun k => (hmono k ⟨N - 1, by omega⟩ (by simp; omega)).trans hlast,
      hstep⟩

/-- Explicit interior point on the `i`-th facet of `intervalSimplex M`: equality holds ONLY at
    facet `i`, and strict inequality holds at all other `N` facets. -/
noncomputable def intervalFacetPoint (i : Fin (N + 1)) : EuclideanVec N :=
  WithLp.toLp 2 (fun k : Fin N =>
    let p : ℝ :=
      if i.val = 0 then (k.val : ℝ) / ((N : ℝ) + 1)
      else if i.val = N then ((k.val : ℝ) + 2) / ((N : ℝ) + 1)
      else (if k.val < i.val then (k.val : ℝ) + 1 else (k.val : ℝ)) / ((N : ℝ) + 1)
    p * Real.sqrt (M.m k))

lemma physCoord_intervalFacetPoint (i : Fin (N + 1)) (k : Fin N) :
    physCoord M (intervalFacetPoint M i) k =
      if i.val = 0 then (k.val : ℝ) / ((N : ℝ) + 1)
      else if i.val = N then ((k.val : ℝ) + 2) / ((N : ℝ) + 1)
      else (if k.val < i.val then (k.val : ℝ) + 1 else (k.val : ℝ)) / ((N : ℝ) + 1) := by
  have hpos : Real.sqrt (M.m k) ≠ 0 := (Real.sqrt_pos.mpr (M.pos k)).ne'
  change (_ * Real.sqrt (M.m k)) / Real.sqrt (M.m k) = _
  exact mul_div_cancel_right₀ _ hpos

lemma inner_outward_intervalFacetPoint_eq (hN : 2 ≤ N) (i : Fin (N + 1)) :
    ⟪outwardIntervalNormal M (by omega) i, intervalFacetPoint M i⟫_ℝ =
      outwardIntervalRHS M (by omega) i := by
  have hle : ⟪outwardIntervalNormal M (by omega) i, intervalFacetPoint M i⟫_ℝ ≤
      outwardIntervalRHS M (by omega) i := by
    rw [inner_outwardIntervalNormal_le_iff]
    split_ifs with h0 hlast
    · simp [physCoord_intervalFacetPoint, h0]
    · rw [physCoord_intervalFacetPoint]
      have hN0 : N ≠ 0 := by omega
      simp only [hlast, hN0, ↓reduceIte]
      have hden : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      rw [div_le_one hden]
      have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ N)]; norm_num
      rw [hcast]; linarith
    · rw [physCoord_intervalFacetPoint, physCoord_intervalFacetPoint]
      simp only [h0, ↓reduceIte, hlast]
      have hlt1 : i.val - 1 < i.val := by omega
      have hlt2 : ¬ i.val < i.val := lt_irrefl _
      simp only [hlt1, ↓reduceIte, hlt2]
      have hcast : ((i.val - 1 : ℕ) : ℝ) + 1 = (i.val : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ i.val)]; norm_num
      rw [hcast]
  have hnotlt : ¬ ⟪outwardIntervalNormal M (by omega) i, intervalFacetPoint M i⟫_ℝ <
      outwardIntervalRHS M (by omega) i := by
    rw [inner_outwardIntervalNormal_lt_iff]
    split_ifs with h0 hlast
    · simp [physCoord_intervalFacetPoint, h0]
    · rw [physCoord_intervalFacetPoint]
      have hN0 : N ≠ 0 := by omega
      simp only [hlast, hN0, ↓reduceIte]
      have hden : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      rw [div_lt_one hden]
      have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ N)]; norm_num
      rw [hcast]; linarith
    · rw [physCoord_intervalFacetPoint, physCoord_intervalFacetPoint]
      simp only [h0, ↓reduceIte, hlast]
      have hlt1 : i.val - 1 < i.val := by omega
      have hlt2 : ¬ i.val < i.val := lt_irrefl _
      simp only [hlt1, ↓reduceIte, hlt2]
      have hcast : ((i.val - 1 : ℕ) : ℝ) + 1 = (i.val : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ i.val)]; norm_num
      rw [hcast]; exact lt_irrefl _
  linarith

lemma inner_outward_intervalFacetPoint_lt (hN : 2 ≤ N) (i j : Fin (N + 1)) (hji : j ≠ i) :
    ⟪outwardIntervalNormal M (by omega) j, intervalFacetPoint M i⟫_ℝ <
      outwardIntervalRHS M (by omega) j := by
  have hden : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
  rw [inner_outwardIntervalNormal_lt_iff]
  split_ifs with hj0 hjlast
  · rw [physCoord_intervalFacetPoint]
    have hi0 : i.val ≠ 0 := by omega
    simp only [hi0, ↓reduceIte]
    by_cases hiN : i.val = N
    · simp only [hiN, ↓reduceIte]; exact div_pos (by norm_num) hden
    · have h0lt : (0 : ℕ) < i.val := by omega
      simp only [hiN, ↓reduceIte, h0lt]; exact div_pos (by norm_num) hden
  · rw [physCoord_intervalFacetPoint]
    have hiN : i.val ≠ N := by omega
    have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ N)]; norm_num
    by_cases hi0 : i.val = 0
    · simp only [hi0, ↓reduceIte]; rw [div_lt_one hden, hcast]; linarith
    · have hnotlt : ¬ (N - 1 < i.val) := by omega
      simp only [hi0, hiN, hnotlt, ↓reduceIte]; rw [div_lt_one hden, hcast]; linarith
  · rw [physCoord_intervalFacetPoint, physCoord_intervalFacetPoint]
    have hcast : ((j.val - 1 : ℕ) : ℝ) = (j.val : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ j.val)]; norm_num
    by_cases hi0 : i.val = 0
    · simp only [hi0, ↓reduceIte]
      apply div_lt_div_of_pos_right _ hden
      rw [hcast]; linarith
    · by_cases hiN : i.val = N
      · have hN0 : N ≠ 0 := by omega
        simp only [hiN, hN0, ↓reduceIte]
        apply div_lt_div_of_pos_right _ hden
        rw [hcast]; linarith
      · simp only [hi0, ↓reduceIte, hiN]
        apply div_lt_div_of_pos_right _ hden
        by_cases hlt : j.val < i.val
        · have h1 : j.val - 1 < i.val := by omega
          simp only [h1, hlt, ↓reduceIte, hcast]; linarith
        · have hgt : i.val < j.val := by omega
          have h1 : ¬ (j.val - 1 < i.val) := by omega
          simp only [h1, hlt, ↓reduceIte, hcast]; linarith

/-- **Exact characterization of ambient facet normals of any `BoundedPolytope` realizing
    `intervalSimplex M`:** the ambient facet normals are precisely the outward unit normals
    `-intervalNormals hN M i` (`i : Fin (N + 1)`). -/
theorem isAmbientFacetNormal_of_carrier_intervalSimplex (hN : 2 ≤ N)
    (Q : BoundedPolytope N hN) (hQ : Q.carrier = intervalSimplex M) (n : EuclideanVec N) :
    IsAmbientFacetNormal Q n ↔ ∃ i : Fin (N + 1), n = outwardIntervalNormal M (by omega) i := by
  have hint : interior Q.carrier = intervalSimplexOpen M := by
    rw [hQ, interior_intervalSimplex_eq]
  have hcl : closure Q.carrier = intervalSimplex M := by
    have hcl_eq : closure Q.carrier = Q.carrier := by
      rw [← Q.closure_interior_eq, closure_closure]
    rw [hcl_eq, hQ]
  have hfront : frontier Q.carrier = intervalSimplex M \ intervalSimplexOpen M := by
    rw [frontier, hcl, hint]
  constructor
  · rintro ⟨hn_norm, h, x, r, hr, hx_front, hnx, hball⟩
    rw [hfront] at hx_front
    have hx_cl : ∀ j : Fin (N + 1),
        ⟪outwardIntervalNormal M (by omega) j, x⟫_ℝ ≤ outwardIntervalRHS M (by omega) j :=
      (mem_intervalSimplex_iff_outward M (by omega) x).mp hx_front.1
    have hx_not_open : ¬ ∀ j : Fin (N + 1),
        ⟪outwardIntervalNormal M (by omega) j, x⟫_ℝ < outwardIntervalRHS M (by omega) j := by
      intro hall
      exact hx_front.2 ((mem_intervalSimplexOpen_iff_outward M (by omega) x).mpr hall)
    push Not at hx_not_open
    obtain ⟨i, hi_ge⟩ := hx_not_open
    set u : EuclideanVec N := outwardIntervalNormal M (by omega) i
    set hi : ℝ := outwardIntervalRHS M (by omega) i
    have hux : ⟪u, x⟫_ℝ = hi := le_antisymm (hx_cl i) hi_ge
    have hu_norm : ‖u‖ = 1 := norm_outwardIntervalNormal M (by omega) i
    -- Every vector `w` orthogonal to `n` satisfies `⟪u, w⟫_ℝ ≤ 0`.
    have horth_le : ∀ w : EuclideanVec N, ⟪n, w⟫_ℝ = 0 → ⟪u, w⟫_ℝ ≤ 0 := by
      intro w hnw
      set s : ℝ := (r / 2) / (‖w‖ + 1)
      have hs_pos : 0 < s := div_pos (by linarith) (by positivity)
      have hsw_norm : ‖s • w‖ < r / 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos]
        have hden : 0 < ‖w‖ + 1 := by positivity
        calc s * ‖w‖ < s * (‖w‖ + 1) := mul_lt_mul_of_pos_left (by linarith) hs_pos
          _ = r / 2 := div_mul_cancel₀ (r / 2) hden.ne'
      have hsw_le : s * ⟪u, w⟫_ℝ ≤ 0 := by
        by_contra hpos_sw
        push Not at hpos_sw
        set ε : ℝ := min (r / 4) ((s * ⟪u, w⟫_ℝ) / (2 * (|⟪u, n⟫_ℝ| + 1)))
        have hε_pos : 0 < ε := lt_min (by linarith) (div_pos hpos_sw (by positivity))
        have hε_lt : ε < r / 2 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
        let y : EuclideanVec N := x + s • w - ε • n
        have hy_ball : y ∈ Metric.ball x r := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hsub : y - x = s • w - ε • n := by simp only [y]; abel
          rw [hsub]
          calc ‖s • w - ε • n‖ ≤ ‖s • w‖ + ‖ε • n‖ := norm_sub_le _ _
            _ = ‖s • w‖ + ε := by congr 1; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos, hn_norm, mul_one]
            _ < r / 2 + r / 2 := by linarith
            _ = r := by ring
        have hny : ⟪n, y⟫_ℝ < h := by
          have hnn : ⟪n, n⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hn_norm]; norm_num
          simp only [y, inner_sub_right, inner_add_right, inner_smul_right, hnx, hnw, hnn]
          linarith
        have hy_open : y ∈ intervalSimplexOpen M := by
          rw [← hint]; exact (hball y hy_ball).mpr hny
        have huy : ⟪u, y⟫_ℝ < hi := (mem_intervalSimplexOpen_iff_outward M (by omega) y).mp hy_open i
        have huy_expand : ⟪u, y⟫_ℝ = hi + s * ⟪u, w⟫_ℝ - ε * ⟪u, n⟫_ℝ := by
          simp only [y, inner_sub_right, inner_add_right, inner_smul_right, hux]
        have hε_bound : ε * |⟪u, n⟫_ℝ| ≤ (s * ⟪u, w⟫_ℝ) / 2 := by
          have hε_le : ε ≤ (s * ⟪u, w⟫_ℝ) / (2 * (|⟪u, n⟫_ℝ| + 1)) := min_le_right _ _
          have hden : 0 < |⟪u, n⟫_ℝ| + 1 := by positivity
          calc ε * |⟪u, n⟫_ℝ|
              ≤ ((s * ⟪u, w⟫_ℝ) / (2 * (|⟪u, n⟫_ℝ| + 1))) * |⟪u, n⟫_ℝ| :=
                mul_le_mul_of_nonneg_right hε_le (abs_nonneg _)
            _ ≤ ((s * ⟪u, w⟫_ℝ) / (2 * (|⟪u, n⟫_ℝ| + 1))) * (|⟪u, n⟫_ℝ| + 1) :=
                mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hpos_sw.le (by positivity))
            _ = (s * ⟪u, w⟫_ℝ) / 2 := by field_simp [hden.ne']
        have hε_neg : -(ε * |⟪u, n⟫_ℝ|) ≤ -(ε * ⟪u, n⟫_ℝ) := by
          have := mul_le_mul_of_nonneg_left (le_abs_self ⟪u, n⟫_ℝ) hε_pos.le
          linarith
        linarith
      exact nonpos_of_mul_nonpos_right hsw_le hs_pos
    have horth_eq : ∀ w : EuclideanVec N, ⟪n, w⟫_ℝ = 0 → ⟪u, w⟫_ℝ = 0 := by
      intro w hnw
      have h1 := horth_le w hnw
      have h2 := horth_le (-w) (by rw [inner_neg_right, hnw, neg_zero])
      rw [inner_neg_right] at h2
      linarith
    -- Decompose `u = ⟪n, u⟫ n + w` with `w ⊥ n`; then `w = 0`.
    set c : ℝ := ⟪n, u⟫_ℝ
    set w : EuclideanVec N := u - c • n
    have hnn : ⟪n, n⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hn_norm]; norm_num
    have hnw : ⟪n, w⟫_ℝ = 0 := by
      simp only [w, inner_sub_right, inner_smul_right, hnn, c]; ring
    have huw : ⟪u, w⟫_ℝ = 0 := horth_eq w hnw
    have hww : ⟪w, w⟫_ℝ = 0 := by
      calc ⟪w, w⟫_ℝ = ⟪u - c • n, w⟫_ℝ := rfl
        _ = ⟪u, w⟫_ℝ - c * ⟪n, w⟫_ℝ := by rw [inner_sub_left, inner_smul_left]; simp
        _ = 0 := by rw [huw, hnw]; ring
    have hw0 : w = 0 := inner_self_eq_zero.mp hww
    have hu_eq : u = c • n := sub_eq_zero.mp hw0
    -- Test `y = x - (r / 2) • n ∈ B(x, r)` to show `c > 0`, hence `c = 1`.
    let y0 : EuclideanVec N := x - (r / 2) • n
    have hy0_ball : y0 ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : y0 - x = -(r / 2) • n := by simp [y0]
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith), hn_norm, mul_one]
      linarith
    have hny0 : ⟪n, y0⟫_ℝ < h := by
      simp only [y0, inner_sub_right, inner_smul_right, hnx, hnn]; linarith
    have hy0_open : y0 ∈ intervalSimplexOpen M := by
      rw [← hint]; exact (hball y0 hy0_ball).mpr hny0
    have huy0 : ⟪u, y0⟫_ℝ < hi := (mem_intervalSimplexOpen_iff_outward M (by omega) y0).mp hy0_open i
    have hc_pos : 0 < c := by
      have h1 : ⟪u, y0⟫_ℝ = hi - (r / 2) * c := by
        simp only [y0, inner_sub_right, inner_smul_right, hux, real_inner_comm u n, c]
      nlinarith
    have hc_abs : |c| = 1 := by
      have := congrArg norm hu_eq
      rw [hu_norm, norm_smul, Real.norm_eq_abs, hn_norm, mul_one] at this
      exact this.symm
    have hc_eq : c = 1 := by rwa [abs_of_pos hc_pos] at hc_abs
    refine ⟨i, ?_⟩
    have hu_n : u = n := by rw [hu_eq, hc_eq, one_smul]
    exact hu_n.symm
  · rintro ⟨i, rfl⟩
    refine ⟨norm_outwardIntervalNormal M (by omega) i,
      outwardIntervalRHS M (by omega) i, intervalFacetPoint M i, ?_⟩
    set S : Finset (Fin (N + 1)) := Finset.univ.filter (· ≠ i)
    have hS_ne : S.Nonempty := by
      by_cases hi0 : i.val = 0
      · refine ⟨⟨1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        intro h; have := congrArg Fin.val h; simp at this; omega
      · refine ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        intro h; have := congrArg Fin.val h; simp at this; omega
    set r : ℝ := S.inf' hS_ne (fun j =>
      outwardIntervalRHS M (by omega) j -
        ⟪outwardIntervalNormal M (by omega) j, intervalFacetPoint M i⟫_ℝ)
    have hr_pos : 0 < r := by
      rw [Finset.lt_inf'_iff]
      intro j hj
      have hji : j ≠ i := (Finset.mem_filter.mp hj).2
      linarith [inner_outward_intervalFacetPoint_lt M hN i j hji]
    refine ⟨r, hr_pos, ?_, inner_outward_intervalFacetPoint_eq M hN i, ?_⟩
    · rw [hfront]
      refine ⟨(mem_intervalSimplex_iff_outward M (by omega) _).mpr fun j => ?_, ?_⟩
      · by_cases hji : j = i
        · subst hji; exact (inner_outward_intervalFacetPoint_eq M hN j).le
        · exact (inner_outward_intervalFacetPoint_lt M hN i j hji).le
      · intro hopen
        have hlt := (mem_intervalSimplexOpen_iff_outward M (by omega) _).mp hopen i
        linarith [inner_outward_intervalFacetPoint_eq M hN i]
    · intro y hy_ball
      rw [hint, mem_intervalSimplexOpen_iff_outward M (by omega)]
      constructor
      · intro hall; exact hall i
      · intro hlt_i j
        by_cases hji : j = i
        · subst hji; exact hlt_i
        · have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji⟩
          have hr_le : r ≤ outwardIntervalRHS M (by omega) j -
              ⟪outwardIntervalNormal M (by omega) j, intervalFacetPoint M i⟫_ℝ :=
            Finset.inf'_le _ hjS
          have hdist : ‖y - intervalFacetPoint M i‖ < r := by
            rwa [Metric.mem_ball, dist_eq_norm] at hy_ball
          have hcs : ⟪outwardIntervalNormal M (by omega) j, y - intervalFacetPoint M i⟫_ℝ ≤
              ‖outwardIntervalNormal M (by omega) j‖ * ‖y - intervalFacetPoint M i‖ :=
            real_inner_le_norm _ _
          rw [norm_outwardIntervalNormal, one_mul] at hcs
          have hsplit : ⟪outwardIntervalNormal M (by omega) j, y⟫_ℝ =
              ⟪outwardIntervalNormal M (by omega) j, intervalFacetPoint M i⟫_ℝ +
              ⟪outwardIntervalNormal M (by omega) j, y - intervalFacetPoint M i⟫_ℝ := by
            rw [← inner_add_right, add_sub_cancel]
          linarith

/-- Reflection across `-u` equals reflection across `u`. -/
lemma reflOrth_neg_simplex {u : EuclideanVec N} (hu : ‖u‖ = 1) (hneg : ‖-u‖ = 1) :
    reflOrth (-u) hneg = reflOrth u hu := by
  apply Subtype.ext
  apply Units.ext
  apply ContinuousLinearMap.ext
  intro w
  change reflCLM (-u) w = reflCLM u w
  simp [reflCLM_apply, inner_neg_left]

/-- **Exact facet-reflection group equality:** for ANY `BoundedPolytope N` realizing
    `intervalSimplex M`, its ambient facet-reflection group `facetReflectionGroup Q` equals the
    reflection subgroup generated by `intervalNormals (by omega) M`. -/
theorem facetReflectionGroup_eq_of_carrier_intervalSimplex (hN : 2 ≤ N)
    (Q : BoundedPolytope N hN) (hQ : Q.carrier = intervalSimplex M)
    (hS : ∀ u ∈ Set.range (intervalNormals (by omega) M), ‖u‖ = 1) :
    facetReflectionGroup Q = reflectionSubgroup (Set.range (intervalNormals (by omega) M)) hS := by
  unfold facetReflectionGroup reflectionSubgroup
  congr 1
  ext g
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨n, hn, rfl⟩
    obtain ⟨i, rfl⟩ := (isAmbientFacetNormal_of_carrier_intervalSimplex M hN Q hQ n).mp hn
    refine ⟨intervalNormals (by omega) M i, ⟨i, rfl⟩, ?_⟩
    exact reflOrth_neg_simplex (hS _ ⟨i, rfl⟩) hn.1
  · rintro ⟨u, ⟨i, rfl⟩, rfl⟩
    have hn : IsAmbientFacetNormal Q (outwardIntervalNormal M (by omega) i) :=
      (isAmbientFacetNormal_of_carrier_intervalSimplex M hN Q hQ _).mpr ⟨i, rfl⟩
    refine ⟨outwardIntervalNormal M (by omega) i, hn, ?_⟩
    exact (reflOrth_neg_simplex (hS _ ⟨i, rfl⟩) hn.1).symm

end IntervalSimplexPolytope

end PolyhedralBilliards

end
