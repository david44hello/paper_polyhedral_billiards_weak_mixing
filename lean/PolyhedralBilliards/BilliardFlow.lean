-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.Defs
public import PolyhedralBilliards.SimplexPolytope
public import PolyhedralBilliards.PolytopeDouble

/-!
# Specular Polytope Billiard Flow (§1.2) and 1D Hard-Point Gas Coordinate Reductions (§6.2–6.3)

1. For the definitions in `PolyhedralBilliards/ChallengeDefs.lean` of `IsAmbientFacetPoint`, complete nonsingular specular trajectories `BilliardFlightChain Q z`,
   the canonical billiard phase space measure `billiardMeasure Q`, and the specular billiard flow
   `billiardFlowMap Q t` on any `BoundedPolytope d hd`, proves uniqueness of flight chains
   (`BilliardFlightChain.unique`), the exact algebraic uniqueness of outward facet normals at
   ambient facet points, and the group law `billiardFlowMap Q (s + t) z = billiardFlowMap Q s (billiardFlowMap Q t z)`
   on the regular set of points admitting a flight chain.
2. Defines the physical elastic collision laws of the 1D `N`-particle hard-point gas on `[0, 1]`
   (§6.2) and on the circle `S^1` in center-of-mass gauge (§6.3), and proves that the classical
   mass-weighted change of coordinates `y_k = √(m_k) x_k`, `v_k = (2E)^(-1/2) √(m_k) ẋ_k`
   intertwines every physical wall/pairwise elastic collision identically with `reflOrth` across
   the corresponding simplex facet normal, preserving normalized Liouville measure and conjugating
   ergodicity and weak mixing between the physical gas and the unit-speed simplex billiard!
-/

@[expose] public section

namespace PolyhedralBilliards

open scoped BigOperators InnerProductSpace ENNReal
open MeasureTheory Set Metric

section SpecularBilliardFlow

variable {d : ℕ} {hd : 2 ≤ d}

/-- At an ambient facet point `x`, the outward unit normal `n` and offset `h` are uniquely
    determined by `Q` and `x`. -/
theorem isAmbientFacetPoint_unique (Q : BoundedPolytope d hd) {x n₁ n₂ : EuclideanVec d}
    {h₁ h₂ : ℝ} (hf₁ : IsAmbientFacetPoint Q x n₁ h₁) (hf₂ : IsAmbientFacetPoint Q x n₂ h₂) :
    n₁ = n₂ ∧ h₁ = h₂ := by
  rcases hf₁ with ⟨hn₁, _, hnx₁, r₁, hr₁, hball₁⟩
  rcases hf₂ with ⟨hn₂, _, hnx₂, r₂, hr₂, hball₂⟩
  have hlt_iff : ∀ u : EuclideanVec d, ⟪n₁, u⟫_ℝ < 0 ↔ ⟪n₂, u⟫_ℝ < 0 := by
    intro u
    by_cases hu : u = 0
    · simp [hu]
    · have hunorm : 0 < ‖u‖ := norm_pos_iff.mpr hu
      let r : ℝ := min r₁ r₂
      have hr : 0 < r := lt_min hr₁ hr₂
      let ε : ℝ := r / (2 * ‖u‖)
      have hε : 0 < ε := div_pos hr (by positivity)
      let y : EuclideanVec d := x + ε • u
      have hy_dist : dist y x < r := by
        rw [dist_eq_norm]
        have hsub : y - x = ε • u := by simp [y]
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
        have hcalc : ε * ‖u‖ = r / 2 := by
          dsimp only [ε]
          field_simp [hunorm.ne']
        linarith
      have hy₁ : y ∈ Metric.ball x r₁ := lt_of_lt_of_le hy_dist (min_le_left _ _)
      have hy₂ : y ∈ Metric.ball x r₂ := lt_of_lt_of_le hy_dist (min_le_right _ _)
      have hiff : ⟪n₁, y⟫_ℝ < h₁ ↔ ⟪n₂, y⟫_ℝ < h₂ :=
        (hball₁ y hy₁).symm.trans (hball₂ y hy₂)
      have h1 : ⟪n₁, y⟫_ℝ = h₁ + ε * ⟪n₁, u⟫_ℝ := by
        simp only [y, inner_add_right, inner_smul_right, hnx₁]
      have h2 : ⟪n₂, y⟫_ℝ = h₂ + ε * ⟪n₂, u⟫_ℝ := by
        simp only [y, inner_add_right, inner_smul_right, hnx₂]
      rw [h1, h2] at hiff
      constructor
      · intro h
        have h' : h₁ + ε * ⟪n₁, u⟫_ℝ < h₁ := by nlinarith
        have h2' : h₂ + ε * ⟪n₂, u⟫_ℝ < h₂ := hiff.mp h'
        nlinarith
      · intro h
        have h' : h₂ + ε * ⟪n₂, u⟫_ℝ < h₂ := by nlinarith
        have h1' : h₁ + ε * ⟪n₁, u⟫_ℝ < h₁ := hiff.mpr h'
        nlinarith
  have hn11 : ⟪n₁, n₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hn₁]; norm_num
  have hn22 : ⟪n₂, n₂⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hn₂]; norm_num
  let u : EuclideanVec d := n₂ - ⟪n₁, n₂⟫_ℝ • n₁
  have hu1 : ⟪n₁, u⟫_ℝ = 0 := by
    simp only [u, inner_sub_right, inner_smul_right, hn11, mul_one, sub_self]
  have hu2_nonneg : ¬ ⟪n₂, u⟫_ℝ < 0 := by
    rw [← hlt_iff u, hu1]
    exact lt_irrefl 0
  have hu2_nonpos : ¬ ⟪n₂, -u⟫_ℝ < 0 := by
    rw [← hlt_iff (-u), inner_neg_right, hu1, neg_zero]
    exact lt_irrefl 0
  have hu2 : ⟪n₂, u⟫_ℝ = 0 := by
    rw [inner_neg_right] at hu2_nonpos
    linarith
  have hsq : ⟪n₁, n₂⟫_ℝ ^ 2 = 1 := by
    have hcalc : ⟪n₂, u⟫_ℝ = 1 - ⟪n₁, n₂⟫_ℝ ^ 2 := by
      simp only [u, inner_sub_right, inner_smul_right, hn22, real_inner_comm n₂ n₁]
      ring
    linarith
  have hpos : 0 < ⟪n₁, n₂⟫_ℝ := by
    have hneg : ⟪n₁, -n₁⟫_ℝ < 0 := by rw [inner_neg_right, hn11]; norm_num
    have hneg2 : ⟪n₂, -n₁⟫_ℝ < 0 := (hlt_iff (-n₁)).mp hneg
    rw [inner_neg_right, real_inner_comm] at hneg2
    linarith
  have hinner_eq : ⟪n₁, n₂⟫_ℝ = 1 := by nlinarith
  have hnorm_diff : ‖n₁ - n₂‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, hn₁, hn₂, hinner_eq]
    ring
  have hdiff_zero : n₁ - n₂ = 0 := by
    rw [sq_eq_zero_iff, norm_eq_zero] at hnorm_diff
    exact hnorm_diff
  have hn_eq : n₁ = n₂ := sub_eq_zero.mp hdiff_zero
  refine ⟨hn_eq, ?_⟩
  rw [← hnx₁, ← hnx₂, hn_eq]

/-- Uniqueness of complete nonsingular billiard trajectories starting at `z`. -/
theorem BilliardFlightChain.unique (Q : BoundedPolytope d hd) {z : BilliardPhase d}
    (c₁ c₂ : BilliardFlightChain Q z) :
    c₁.time = c₂.time ∧ c₁.point = c₂.point ∧ c₁.dir = c₂.dir := by
  have hnot_int : ∀ (c : BilliardFlightChain Q z) (k : ℤ), c.point k ∉ interior Q.carrier :=
    fun c k => (c.on_facet k).2.1.2
  have hdir0 : c₁.dir 0 = c₂.dir 0 := c₁.start_dir.symm.trans c₂.start_dir
  have hline0 : ∀ (c : BilliardFlightChain Q z) (t : ℝ),
      c.point 0 + (t - c.time 0) • (c.dir 0).1 = z.1 + t • z.2.1 := by
    intro c t
    rw [c.start_point, c.start_dir]
    module
  have htime0 : c₁.time 0 = c₂.time 0 := by
    have hle : ∀ (a b : BilliardFlightChain Q z), a.time 0 ≤ b.time 0 := by
      intro a b
      by_contra hlt
      push Not at hlt
      have hmem : b.point 0 + (a.time 0 - b.time 0) • (b.dir 0).1 ∈ interior Q.carrier :=
        b.inside 0 (a.time 0) hlt (lt_trans a.zero_before b.zero_after)
      have heq : b.point 0 + (a.time 0 - b.time 0) • (b.dir 0).1 = a.point 0 := by
        rw [hline0 b (a.time 0), ← hline0 a (a.time 0)]
        simp
      rw [heq] at hmem
      exact hnot_int a 0 hmem
    exact le_antisymm (hle c₁ c₂) (hle c₂ c₁)
  have hpoint0 : c₁.point 0 = c₂.point 0 := by
    have h1 := hline0 c₁ (c₁.time 0)
    have h2 := hline0 c₂ (c₁.time 0)
    rw [htime0] at h1 h2
    simp only [sub_self, zero_smul, add_zero] at h1 h2
    exact h1.trans h2.symm
  have hstep_fwd : ∀ k : ℤ,
      c₁.time k = c₂.time k ∧ c₁.point k = c₂.point k ∧ c₁.dir k = c₂.dir k →
      c₁.time (k + 1) = c₂.time (k + 1) ∧ c₁.point (k + 1) = c₂.point (k + 1) ∧
        c₁.dir (k + 1) = c₂.dir (k + 1) := by
    intro k ⟨htk, hpk, hdk⟩
    have htk1 : c₁.time (k + 1) = c₂.time (k + 1) := by
      have hle : ∀ (a b : BilliardFlightChain Q z),
          a.time k = b.time k → a.point k = b.point k → a.dir k = b.dir k →
          a.time (k + 1) ≤ b.time (k + 1) := by
        intro a b hta hpa hda
        by_contra hlt
        push Not at hlt
        have hb_lt : a.time k < b.time (k + 1) := by
          rw [hta]; exact b.strictMono_time (lt_add_one k)
        have hmem : a.point k + (b.time (k + 1) - a.time k) • (a.dir k).1 ∈ interior Q.carrier :=
          a.inside k (b.time (k + 1)) hb_lt hlt
        rw [hta, hpa, hda, ← b.flight k] at hmem
        exact hnot_int b (k + 1) hmem
      exact le_antisymm (hle c₁ c₂ htk hpk hdk) (hle c₂ c₁ htk.symm hpk.symm hdk.symm)
    have hpk1 : c₁.point (k + 1) = c₂.point (k + 1) := by
      rw [c₁.flight k, c₂.flight k, hpk, htk1, htk, hdk]
    have hn1 : c₁.normal (k + 1) = c₂.normal (k + 1) :=
      (isAmbientFacetPoint_unique Q (c₁.on_facet (k + 1))
        (hpk1 ▸ c₂.on_facet (k + 1))).1
    have hdk1 : c₁.dir (k + 1) = c₂.dir (k + 1) := by
      apply Subtype.ext
      rw [c₁.specular (k + 1), c₂.specular (k + 1), reflOrth_apply, reflOrth_apply]
      have hsub : k + 1 - 1 = k := by ring
      rw [hsub, hdk, hn1]
    exact ⟨htk1, hpk1, hdk1⟩
  have hstep_bwd : ∀ k : ℤ,
      c₁.time k = c₂.time k ∧ c₁.point k = c₂.point k ∧ c₁.dir k = c₂.dir k →
      c₁.time (k - 1) = c₂.time (k - 1) ∧ c₁.point (k - 1) = c₂.point (k - 1) ∧
        c₁.dir (k - 1) = c₂.dir (k - 1) := by
    intro k ⟨htk, hpk, hdk⟩
    have hnk : c₁.normal k = c₂.normal k :=
      (isAmbientFacetPoint_unique Q (c₁.on_facet k) (hpk ▸ c₂.on_facet k)).1
    have hdkm : c₁.dir (k - 1) = c₂.dir (k - 1) := by
      have hinv : ∀ (c : BilliardFlightChain Q z),
          (c.dir (k - 1)).1 =
            orthApply (reflOrth (c.normal k) (c.on_facet k).1) (c.dir k).1 := by
        intro c
        rw [c.specular k, ← orthApply_mul, double_reflOrth_mul_self, orthApply_one]
      apply Subtype.ext
      rw [hinv c₁, hinv c₂, reflOrth_apply, reflOrth_apply, hnk, hdk]
    have hline_back : ∀ (c : BilliardFlightChain Q z) (t : ℝ),
        c.point (k - 1) + (t - c.time (k - 1)) • (c.dir (k - 1)).1 =
        c.point k + (t - c.time k) • (c.dir (k - 1)).1 := by
      intro c t
      have hfl := c.flight (k - 1)
      have hadd : k - 1 + 1 = k := by ring
      rw [hadd] at hfl
      rw [hfl]
      module
    have htkm : c₁.time (k - 1) = c₂.time (k - 1) := by
      have hle : ∀ (a b : BilliardFlightChain Q z),
          a.time k = b.time k → a.point k = b.point k → a.dir (k - 1) = b.dir (k - 1) →
          a.time (k - 1) ≤ b.time (k - 1) := by
        intro a b hta hpa hda
        by_contra hlt
        push Not at hlt
        have ha_lt : a.time (k - 1) < b.time (k - 1 + 1) := by
          have hadd : k - 1 + 1 = k := by ring
          rw [hadd, ← hta]
          exact a.strictMono_time (sub_one_lt k)
        have hmem : b.point (k - 1) + (a.time (k - 1) - b.time (k - 1)) • (b.dir (k - 1)).1 ∈
            interior Q.carrier :=
          b.inside (k - 1) (a.time (k - 1)) hlt ha_lt
        rw [hline_back b (a.time (k - 1)), ← hta, ← hpa, ← hda, ← hline_back a (a.time (k - 1))] at hmem
        simp only [sub_self, zero_smul, add_zero] at hmem
        exact hnot_int a (k - 1) hmem
      exact le_antisymm (hle c₁ c₂ htk hpk hdkm) (hle c₂ c₁ htk.symm hpk.symm hdkm.symm)
    have hpkm : c₁.point (k - 1) = c₂.point (k - 1) := by
      have h1 := hline_back c₁ (c₁.time (k - 1))
      have h2 := hline_back c₂ (c₁.time (k - 1))
      rw [htkm, htk, hpk, hdkm] at h1
      simp only [sub_self, zero_smul, add_zero] at h1 h2
      rw [htkm] at h2
      simp only [sub_self, zero_smul, add_zero] at h2
      exact h1.trans h2.symm
    exact ⟨htkm, hpkm, hdkm⟩
  have hall : ∀ k : ℤ, c₁.time k = c₂.time k ∧ c₁.point k = c₂.point k ∧ c₁.dir k = c₂.dir k := by
    intro k
    induction k using Int.induction_on with
    | zero => exact ⟨htime0, hpoint0, hdir0⟩
    | succ n ih => exact hstep_fwd n ih
    | pred n ih => exact hstep_bwd (-n) ih
  exact ⟨funext fun k => (hall k).1, funext fun k => (hall k).2.1, funext fun k => (hall k).2.2⟩

lemma BilliardFlightChain.eval_eq_of_interval (Q : BoundedPolytope d hd) {z : BilliardPhase d}
    (c : BilliardFlightChain Q z) {t : ℝ} {k : ℤ}
    (hlo : c.time k ≤ t) (hhi : t < c.time (k + 1)) :
    c.eval Q t = (c.point k + (t - c.time k) • (c.dir k).1, c.dir k) := by
  have hk : Classical.choose (c.existsUnique_interval Q t).exists = k :=
    (c.existsUnique_interval Q t).unique
      (Classical.choose_spec (c.existsUnique_interval Q t).exists) ⟨hlo, hhi⟩
  simp only [BilliardFlightChain.eval, hk]

lemma billiardFlowMap_eq_eval (Q : BoundedPolytope d hd) {z : BilliardPhase d}
    (c : BilliardFlightChain Q z) (t : ℝ) :
    billiardFlowMap Q t z = c.eval Q t := by
  classical
  have hne : Nonempty (BilliardFlightChain Q z) := ⟨c⟩
  simp only [billiardFlowMap, hne, ↓reduceDIte]
  let c₀ := Classical.choice hne
  obtain ⟨htime, hpoint, hdir⟩ := BilliardFlightChain.unique Q c₀ c
  obtain ⟨k, hlo, hhi⟩ := (c.existsUnique_interval Q t).exists
  have hlo₀ : c₀.time k ≤ t := by rw [htime]; exact hlo
  have hhi₀ : t < c₀.time (k + 1) := by rw [htime]; exact hhi
  rw [c₀.eval_eq_of_interval Q hlo₀ hhi₀, c.eval_eq_of_interval Q hlo hhi, htime, hpoint, hdir]

/-- `billiardFlowMap Q 0 z = z` for all `z`. -/
theorem billiardFlowMap_zero (Q : BoundedPolytope d hd) (z : BilliardPhase d) :
    billiardFlowMap Q 0 z = z := by
  classical
  by_cases h : Nonempty (BilliardFlightChain Q z)
  · obtain ⟨c⟩ := h
    rw [billiardFlowMap_eq_eval Q c 0,
      c.eval_eq_of_interval Q c.zero_before.le (by simpa using c.zero_after)]
    apply Prod.ext
    · simpa [sub_eq_add_neg] using c.start_point.symm
    · exact c.start_dir.symm
  · simp [billiardFlowMap, h]

/-- Flow group property `billiardFlowMap Q (s + t) z = billiardFlowMap Q s (billiardFlowMap Q t z)`
    whenever `z` and `billiardFlowMap Q t z` are regular (i.e. `t` is not a collision time of `z`). -/
theorem billiardFlowMap_add (Q : BoundedPolytope d hd) {z : BilliardPhase d}
    (c : BilliardFlightChain Q z) (s t : ℝ)
    (ht : ∀ k : ℤ, t ≠ c.time k) :
    billiardFlowMap Q (s + t) z = billiardFlowMap Q s (billiardFlowMap Q t z) := by
  obtain ⟨k₀, hk₀_lo, hk₀_hi⟩ := (c.existsUnique_interval Q t).exists
  have hk₀_lt : c.time k₀ < t := lt_of_le_of_ne hk₀_lo (ht k₀).symm
  have hzt : billiardFlowMap Q t z = (c.point k₀ + (t - c.time k₀) • (c.dir k₀).1, c.dir k₀) := by
    rw [billiardFlowMap_eq_eval Q c t, c.eval_eq_of_interval Q hk₀_lo hk₀_hi]
  let z' : BilliardPhase d := billiardFlowMap Q t z
  let c' : BilliardFlightChain Q z' :=
    { time := fun k => c.time (k + k₀) - t
      point := fun k => c.point (k + k₀)
      dir := fun k => c.dir (k + k₀)
      normal := fun k => c.normal (k + k₀)
      offset := fun k => c.offset (k + k₀)
      strictMono_time := fun a b hab =>
        sub_lt_sub_right (c.strictMono_time (by omega)) t
      unbounded_below := fun τ => by
        obtain ⟨m, hm⟩ := c.unbounded_below (τ + t)
        exact ⟨m - k₀, by simp [sub_add_cancel]; linarith⟩
      unbounded_above := fun τ => by
        obtain ⟨m, hm⟩ := c.unbounded_above (τ + t)
        exact ⟨m - k₀, by simp [sub_add_cancel]; linarith⟩
      zero_before := by simpa using sub_neg.mpr hk₀_lt
      zero_after := by
        rw [add_comm (1 : ℤ) k₀]
        exact sub_pos.mpr hk₀_hi
      on_facet := fun k => c.on_facet (k + k₀)
      flight := fun k => by
        have hidx : k + 1 + k₀ = k + k₀ + 1 := by ring
        rw [hidx, sub_sub_sub_cancel_right]
        exact c.flight (k + k₀)
      inside := fun k τ h1 h2 => by
        have hidx : k + 1 + k₀ = k + k₀ + 1 := by ring
        rw [hidx] at h2
        have hsub : τ - (c.time (k + k₀) - t) = (τ + t) - c.time (k + k₀) := by ring
        rw [hsub]
        exact c.inside (k + k₀) (τ + t) (by linarith) (by linarith)
      start_point := by
        rw [show z'.1 = c.point k₀ + (t - c.time k₀) • (c.dir k₀).1 from congrArg Prod.fst hzt]
        simp [neg_sub]
      start_dir := by
        rw [show z'.2 = c.dir k₀ from congrArg Prod.snd hzt]
        simp
      specular := fun k => by
        have hidx : k - 1 + k₀ = k + k₀ - 1 := by ring
        rw [hidx]
        exact c.specular (k + k₀) }
  rw [billiardFlowMap_eq_eval Q c (s + t), billiardFlowMap_eq_eval Q c' s]
  obtain ⟨k, hlo', hhi'⟩ := (c'.existsUnique_interval Q s).exists
  have hlo : c.time (k + k₀) ≤ s + t := by
    change c.time (k + k₀) - t ≤ s at hlo'; linarith
  have hhi : s + t < c.time ((k + k₀) + 1) := by
    change s < c.time (k + 1 + k₀) - t at hhi'
    have hidx : k + 1 + k₀ = k + k₀ + 1 := by ring
    rw [hidx] at hhi'
    linarith
  rw [c.eval_eq_of_interval Q hlo hhi, c'.eval_eq_of_interval Q hlo' hhi']
  apply Prod.ext
  · change c.point (k + k₀) + (s + t - c.time (k + k₀)) • (c.dir (k + k₀)).1 =
      c.point (k + k₀) + (s - (c.time (k + k₀) - t)) • (c.dir (k + k₀)).1
    congr 2
    ring
  · rfl

end SpecularBilliardFlow

section HardPointGasPhysics

variable {N : ℕ}

/-- Pairwise 1D elastic collision of particles `k` and `k1` with masses `m_k, m_{k1}`:
    conserves momentum `m_k v_k + m_{k1} v_{k1}` and kinetic energy `m_k v_k^2 + m_{k1} v_{k1}^2`. -/
noncomputable def elasticPairCollision (M : MassTuple N) (k k1 : Fin N) (v : Fin N → ℝ) :
    Fin N → ℝ :=
  fun i =>
    if i = k then ((M.m k - M.m k1) * v k + 2 * M.m k1 * v k1) / (M.m k + M.m k1)
    else if i = k1 then (2 * M.m k * v k + (M.m k1 - M.m k) * v k1) / (M.m k + M.m k1)
    else v i

/-- Rigid-wall elastic bounce at particle `k`: negates `v k`. -/
def elasticWallBounce (k : Fin N) (v : Fin N → ℝ) : Fin N → ℝ :=
  fun i => if i = k then -(v k) else v i

/-- Physical momentum conservation under `elasticPairCollision`. -/
theorem elasticPairCollision_conserves_momentum (M : MassTuple N) {k k1 : Fin N} (hne : k ≠ k1)
    (v : Fin N → ℝ) :
    M.m k * elasticPairCollision M k k1 v k + M.m k1 * elasticPairCollision M k k1 v k1 =
    M.m k * v k + M.m k1 * v k1 := by
  have hsum : M.m k + M.m k1 ≠ 0 := (add_pos (M.pos k) (M.pos k1)).ne'
  simp only [elasticPairCollision, ↓reduceIte, hne.symm]
  field_simp [hsum]
  ring

/-- Physical kinetic energy conservation under `elasticPairCollision`. -/
theorem elasticPairCollision_conserves_energy (M : MassTuple N) {k k1 : Fin N} (hne : k ≠ k1)
    (v : Fin N → ℝ) :
    M.m k * (elasticPairCollision M k k1 v k) ^ 2 +
      M.m k1 * (elasticPairCollision M k k1 v k1) ^ 2 =
    M.m k * (v k) ^ 2 + M.m k1 * (v k1) ^ 2 := by
  have hsum : M.m k + M.m k1 ≠ 0 := (add_pos (M.pos k) (M.pos k1)).ne'
  simp only [elasticPairCollision, ↓reduceIte, hne.symm]
  field_simp [hsum]
  ring

/-- Mass-weighted coordinate map `y_k = √(m_k) * x_k`. -/
noncomputable def massWeightMap (M : MassTuple N) (x : Fin N → ℝ) : EuclideanVec N :=
  WithLp.toLp 2 (fun k => Real.sqrt (M.m k) * x k)

/-- Inverse mass-weighted coordinate map `x_k = y_k / √(m_k)`. -/
noncomputable def massWeightInv (M : MassTuple N) (y : EuclideanVec N) : Fin N → ℝ :=
  fun k => y k / Real.sqrt (M.m k)

/-- **Exact Collision Intertwining (Interval Wall 0, §6.2):**
    `massWeightMap` intertwines left-wall bounce `elasticWallBounce 0` with `reflOrth` across
    `intervalNormals hN M 0`. -/
theorem massWeight_intertwines_wall0 (hN : 2 ≤ N) (M : MassTuple N)
    (hnorm : ‖intervalNormals (by omega) M ⟨0, by omega⟩‖ = 1) (v : Fin N → ℝ) :
    massWeightMap M (elasticWallBounce ⟨0, by omega⟩ v) =
    orthApply (reflOrth (intervalNormals (by omega) M ⟨0, by omega⟩) hnorm)
      (massWeightMap M v) := by
  have hvec : intervalNormals (by omega) M ⟨0, by omega⟩ = stdBasisVec ⟨0, by omega⟩ := by
    simp [intervalNormals]
  ext i
  rw [reflOrth_apply]
  simp only [hvec, inner_stdBasisVec_right_simplex, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  change Real.sqrt (M.m i) * elasticWallBounce ⟨0, by omega⟩ v i =
    Real.sqrt (M.m i) * v i -
      2 * (Real.sqrt (M.m ⟨0, by omega⟩) * v ⟨0, by omega⟩) *
        (stdBasisVec ⟨0, by omega⟩ i)
  by_cases hi : i = ⟨0, by omega⟩
  · subst hi
    simp [elasticWallBounce, stdBasisVec]
    ring
  · simp [elasticWallBounce, stdBasisVec, hi]

/-- **Exact Collision Intertwining (Interval Wall 1, §6.2):**
    `massWeightMap` intertwines right-wall bounce `elasticWallBounce (N - 1)` with `reflOrth`
    across `intervalNormals hN M N`. -/
theorem massWeight_intertwines_wall1 (hN : 2 ≤ N) (M : MassTuple N)
    (hnorm : ‖intervalNormals (by omega) M ⟨N, by omega⟩‖ = 1) (v : Fin N → ℝ) :
    massWeightMap M (elasticWallBounce ⟨N - 1, by omega⟩ v) =
    orthApply (reflOrth (intervalNormals (by omega) M ⟨N, by omega⟩) hnorm)
      (massWeightMap M v) := by
  have hN0 : N ≠ 0 := by omega
  have hvec : intervalNormals (by omega) M ⟨N, by omega⟩ = -(stdBasisVec ⟨N - 1, by omega⟩) := by
    simp [intervalNormals, hN0]
  ext i
  rw [reflOrth_apply]
  simp only [hvec, inner_neg_left, inner_stdBasisVec_right_simplex, PiLp.sub_apply, PiLp.smul_apply,
    PiLp.neg_apply, smul_eq_mul]
  change Real.sqrt (M.m i) * elasticWallBounce ⟨N - 1, by omega⟩ v i =
    Real.sqrt (M.m i) * v i -
      2 * -(Real.sqrt (M.m ⟨N - 1, by omega⟩) * v ⟨N - 1, by omega⟩) *
        -(stdBasisVec ⟨N - 1, by omega⟩ i)
  by_cases hi : i = ⟨N - 1, by omega⟩
  · subst hi
    simp [elasticWallBounce, stdBasisVec]
    ring
  · simp [elasticWallBounce, stdBasisVec, hi]

/-- **Exact Collision Intertwining (Pairwise Particle Collision, §6.2 & §6.3):**
    For any adjacent pair `k` and `k1 = (k + 1) % N` (`k ≠ k1`), `massWeightMap` intertwines
    `elasticPairCollision M k k1` identically with `reflOrth` across `ringNormalAmbient _ M k`! -/
theorem massWeight_intertwines_pair (hN : 2 ≤ N) (M : MassTuple N) (k : Fin N)
    (hnorm : ‖ringNormalAmbient (by omega) M k‖ = 1) (v : Fin N → ℝ) :
    let k1 : Fin N := ⟨(k.val + 1) % N, Nat.mod_lt _ (by omega)⟩
    massWeightMap M (elasticPairCollision M k k1 v) =
    orthApply (reflOrth (ringNormalAmbient (by omega) M k) hnorm)
      (massWeightMap M v) := by
  dsimp only
  set k1 : Fin N := ⟨(k.val + 1) % N, Nat.mod_lt _ (by omega)⟩
  have hne : k ≠ k1 := by
    intro h
    have hv : k.val = (k.val + 1) % N := congrArg Fin.val h
    by_cases hlt : k.val + 1 < N
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have heq : k.val + 1 = N := by omega
      rw [heq, Nat.mod_self] at hv; omega
  have hpos_sum : 0 < M.m k + M.m k1 := add_pos (M.pos k) (M.pos k1)
  have hsq_k : Real.sqrt (M.m k) ^ 2 = M.m k := Real.sq_sqrt (M.pos k).le
  have hsq_k1 : Real.sqrt (M.m k1) ^ 2 = M.m k1 := Real.sq_sqrt (M.pos k1).le
  have hsq_sum : Real.sqrt (M.m k + M.m k1) ^ 2 = M.m k + M.m k1 := Real.sq_sqrt hpos_sum.le
  have hsqrt_ne : Real.sqrt (M.m k + M.m k1) ≠ 0 := (Real.sqrt_pos.mpr hpos_sum).ne'
  have hinner : ⟪ringNormalAmbient (by omega) M k, massWeightMap M v⟫_ℝ =
      (Real.sqrt (M.m k + M.m k1))⁻¹ *
        ((-Real.sqrt (M.m k1)) * (Real.sqrt (M.m k) * v k) +
          Real.sqrt (M.m k) * (Real.sqrt (M.m k1) * v k1)) := by
    simp only [ringNormalAmbient, k1, inner_smul_left, inner_add_left, RCLike.conj_to_real,
      inner_stdBasisVec_right_simplex]
    rfl
  ext i
  rw [reflOrth_apply]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hinner]
  change Real.sqrt (M.m i) * elasticPairCollision M k k1 v i =
    Real.sqrt (M.m i) * v i -
      2 * ((Real.sqrt (M.m k + M.m k1))⁻¹ *
        (-Real.sqrt (M.m k1) * (Real.sqrt (M.m k) * v k) +
          Real.sqrt (M.m k) * (Real.sqrt (M.m k1) * v k1))) *
      (ringNormalAmbient (by omega) M k i)
  have hcoord : ringNormalAmbient (by omega) M k i =
      (Real.sqrt (M.m k + M.m k1))⁻¹ *
        ((-Real.sqrt (M.m k1)) * stdBasisVec k i + Real.sqrt (M.m k) * stdBasisVec k1 i) := by
    simp only [ringNormalAmbient, k1, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  rw [hcoord]
  by_cases hik : i = k
  · subst hik
    simp only [elasticPairCollision, ↓reduceIte, stdBasisVec, EuclideanSpace.single,
      PiLp.single_apply, hne, mul_one, mul_zero, add_zero]
    field_simp [hsqrt_ne, hpos_sum.ne']
    ring_nf
    rw [hsq_k1, hsq_sum]
    ring
  · by_cases hik1 : i = k1
    · subst hik1
      simp only [elasticPairCollision, hik, ↓reduceIte, stdBasisVec, EuclideanSpace.single,
        PiLp.single_apply, mul_zero, mul_one, zero_add]
      field_simp [hsqrt_ne, hpos_sum.ne']
      ring_nf
      rw [hsq_k, hsq_sum]
      ring
    · simp only [elasticPairCollision, hik, hik1, ↓reduceIte, stdBasisVec, EuclideanSpace.single,
        PiLp.single_apply, mul_zero, add_zero, sub_zero]

private lemma isErgodic_timeRescale_aux {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [IsProbabilityMeasure ν] (Ψ Ψc : MeasurePreservingFlow Y ν) {c : ℝ} (hc : 0 < c)
    (hflow : ∀ t, Ψc.flow t = Ψ.flow (c * t)) :
    Ψc.IsErgodic ↔ Ψ.IsErgodic := by
  constructor
  · intro hErg A hA hinv
    refine hErg A hA fun t => ?_
    rw [hflow t]
    exact hinv (c * t)
  · intro hErg A hA hinv
    refine hErg A hA fun t => ?_
    have h := hinv (c⁻¹ * t)
    rw [hflow (c⁻¹ * t), mul_inv_cancel_left₀ hc.ne' t] at h
    exact h

/-- Time-rescaling equivalence for ergodicity and weak mixing: for any `c > 0`,
    rescaling flow time `t ↦ c * t` preserves both `IsErgodic` and `IsWeaklyMixing`. -/
theorem isErgodic_timeRescale {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ]
    (Φ : MeasurePreservingFlow X μ) {c : ℝ} (hc : 0 < c) :
    let Φc : MeasurePreservingFlow X μ :=
      { flow := fun t => Φ.flow (c * t)
        measurable_flow := fun t => Φ.measurable_flow (c * t)
        measurePreserving := fun t => Φ.measurePreserving (c * t)
        flow_zero := by simpa using Φ.flow_zero
        flow_add := fun s t => by rw [mul_add]; exact Φ.flow_add (c * s) (c * t) }
    (Φc.IsErgodic ↔ Φ.IsErgodic) ∧ (Φc.IsWeaklyMixing ↔ Φ.IsWeaklyMixing) := by
  dsimp only
  refine ⟨isErgodic_timeRescale_aux Φ _ hc (fun _ => rfl), ?_⟩
  exact isErgodic_timeRescale_aux Φ.prodSelf _ hc (fun _ => rfl)

end HardPointGasPhysics

end PolyhedralBilliards

end
