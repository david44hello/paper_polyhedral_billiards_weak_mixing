-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.Defs
public import PolyhedralBilliards.ConeMetric
public import PolyhedralBilliards.HeronDouble
public import Mathlib.Topology.UniformSpace.Completion
public import Mathlib.Topology.MetricSpace.Completion

/-!
# Intrinsic Piecewise-Geodesic Path Metric, Completion `Û`, and Exact Local Cone Metrics

Constructs the intrinsic path metric `d_U` and its metric completion `Û = Completion (PathMetric D)`
for connected open subsets `U` of either `EuclideanVec d` or `ArcSphere k` (the unit sphere `S^k`
equipped with round spherical arc-length distance `sphericalArcDist`), and proves:
1. `ArcSphere k`: `MetricSpace`, `CompleteSpace`, `CompactSpace`, and `GeodesicAmbient` instances
   for both `EuclideanVec d` and `ArcSphere k`.
2. `PathMetric D`: `MetricSpace`, `dist_val_le`, exact agreement `d_U = dist_X` on convex open balls
   in `U`, and piecewise-geodesic path realization with `eVariationOn ≤ ENNReal.ofReal c.len`.
3. `PathCompletion D`: 1-Lipschitz ambient projection `proj : Û → X` with `proj ⁻¹' U = range coe`,
   closed boundary `bdry D`, `IsRegularLengthSpace` transfer, and abstract cone-chart completion
   extension (`completeConeEquiv`).
4. **Exact local cone metric theorems** (Euclidean and spherical):
   if `B_X(x₀, 2 ρ) ∩ U` contains a relatively clopen cone sector `C = Ψ '' ((0, 2 ρ) × Λ.U)`,
   then `d_U` on `(0, ρ/2) × Λ.U` is given by the corresponding cone distance formula,
   points in `B_X(x₀, ρ/2) ∩ U \ C` are at `d_U`-distance `≥ ρ` from `(0, ρ/2) × Λ.U`,
   and when `PathCompletion Λ` is compact, `B_{Û}(p, ρ/2) ≃ ConePt (PathCompletion Λ) (ρ/2)`
   isometrically!
-/

@[expose] public section

namespace PolyhedralBilliards

open scoped BigOperators InnerProductSpace ENNReal Topology Classical
open MeasureTheory Set Metric Filter

/-! ## Section 1: `ArcSphere k` (Unit Sphere with Round Arc-Length Metric) -/

section ArcSphereSection

/-- Unit sphere `S^k ⊂ ℝ^{k+1}` equipped with the round spherical arc-length metric `sphericalArcDist`. -/
structure ArcSphere (k : ℕ) where
  toSphere : Metric.sphere (0 : EuclideanVec (k + 1)) 1

namespace ArcSphere

variable {k : ℕ}

@[ext] lemma ext {u v : ArcSphere k} (h : u.toSphere = v.toSphere) : u = v := by
  cases u; cases v; congr

noncomputable instance instMetricSpace (k : ℕ) : MetricSpace (ArcSphere k) where
  dist u v := sphericalArcDist u.toSphere v.toSphere
  dist_self u := sphericalArcDist_self u.toSphere
  dist_comm u v := hd_sphericalArcDist_comm u.toSphere v.toSphere
  dist_triangle u v w := hd_sphericalArcDist_triangle u.toSphere v.toSphere w.toSphere
  eq_of_dist_eq_zero h := ext ((hd_sphericalArcDist_eq_zero_iff _ _).mp h)

@[simp] lemma dist_eq (u v : ArcSphere k) :
    dist u v = sphericalArcDist u.toSphere v.toSphere := rfl

/-- Canonical homeomorphism `ArcSphere k ≃ₜ Metric.sphere (0 : EuclideanVec (k + 1)) 1`. -/
def toSphereHomeo (k : ℕ) : ArcSphere k ≃ₜ Metric.sphere (0 : EuclideanVec (k + 1)) 1 where
  toFun := ArcSphere.toSphere
  invFun := ArcSphere.mk
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun u v => by
      simpa [dist_eq] using hd_euclidean_norm_le_sphericalArcDist u.toSphere v.toSphere).continuous
  continuous_invFun :=
    (LipschitzWith.of_dist_le_mul (K := ⟨Real.pi / 2, by positivity⟩) fun u v =>
      hd_sphericalArcDist_le_pi_div_two_mul_dist u v).continuous

noncomputable instance instCompactSpace (k : ℕ) : CompactSpace (ArcSphere k) :=
  (toSphereHomeo k).symm.compactSpace

noncomputable instance instCompleteSpace (k : ℕ) : CompleteSpace (ArcSphere k) :=
  Metric.complete_of_cauchySeq_tendsto fun u hu => by
    obtain ⟨x, _, φ, hφ_mono, hφ_tend⟩ := isCompact_univ.tendsto_subseq (x := u) (fun _ => Set.mem_univ _)
    exact ⟨x, tendsto_nhds_of_cauchySeq_of_subseq hu hφ_mono.tendsto_atTop hφ_tend⟩

lemma norm_vec (u : ArcSphere k) : ‖u.toSphere.1‖ = 1 :=
  mem_sphere_zero_iff_norm.mp u.toSphere.2

/-- Normalized linear interpolation `sphSeg u v t` along the short great-circle arc when
    `dist u v < π`. -/
noncomputable def sphSeg (u v : ArcSphere k) (t : Set.Icc (0 : ℝ) 1) : ArcSphere k :=
  let Z : EuclideanVec (k + 1) := (1 - (t : ℝ)) • u.toSphere.1 + (t : ℝ) • v.toSphere.1
  if hZ : Z = 0 then u
  else
    ⟨⟨‖Z‖⁻¹ • Z, by
      have hpos : 0 < ‖Z‖ := norm_pos_iff.mpr hZ
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
        inv_mul_cancel₀ hpos.ne']⟩⟩

lemma linComb_ne_zero_of_dist_lt_pi {u v : ArcSphere k} (h : dist u v < Real.pi)
    (t : Set.Icc (0 : ℝ) 1) :
    (1 - (t : ℝ)) • u.toSphere.1 + (t : ℝ) • v.toSphere.1 ≠ 0 := by
  intro h0
  have hcos : Real.cos (dist u v) = ⟪u.toSphere.1, v.toSphere.1⟫_ℝ :=
    Real.cos_arccos (hd_inner_mem_Icc_of_sphere u.toSphere v.toSphere).1
      (hd_inner_mem_Icc_of_sphere u.toSphere v.toSphere).2
  have hgt : -1 < ⟪u.toSphere.1, v.toSphere.1⟫_ℝ := by
    rw [← hcos, ← Real.cos_pi]
    exact Real.strictAntiOn_cos ⟨dist_nonneg, h.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ h
  have hu : ⟪u.toSphere.1, u.toSphere.1⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_vec u]; norm_num
  have hv : ⟪v.toSphere.1, v.toSphere.1⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_vec v]; norm_num
  have hsq : ‖(1 - (t : ℝ)) • u.toSphere.1 + (t : ℝ) • v.toSphere.1‖ ^ 2 = 0 := by
    rw [h0, norm_zero]; norm_num
  rw [← real_inner_self_eq_norm_sq] at hsq
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, hu, hv, real_inner_comm v.toSphere.1 u.toSphere.1] at hsq
  have hsq' : (1 - (t : ℝ)) ^ 2 + (t : ℝ) ^ 2 + 2 * (1 - (t : ℝ)) * (t : ℝ) * ⟪u.toSphere.1, v.toSphere.1⟫_ℝ = 0 := by
    have hcomm : ⟪v.toSphere.1, u.toSphere.1⟫_ℝ = ⟪u.toSphere.1, v.toSphere.1⟫_ℝ := real_inner_comm _ _
    rw [hcomm] at hsq
    linear_combination hsq
  have h1t : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
  have ht : 0 ≤ (t : ℝ) := t.2.1
  have hpos : 0 < (1 - (t : ℝ)) ^ 2 + (t : ℝ) ^ 2 + 2 * (1 - (t : ℝ)) * (t : ℝ) * ⟪u.toSphere.1, v.toSphere.1⟫_ℝ := by
    rcases eq_or_lt_of_le ht with ht0 | ht_pos
    · rw [← ht0]; norm_num
    · rcases eq_or_lt_of_le h1t with h1t0 | h1t_pos
      · have : (t : ℝ) = 1 := by linarith
        rw [this]; norm_num
      · have hmul : 0 < 2 * (1 - (t : ℝ)) * (t : ℝ) := by positivity
        have hgt2 : -2 * (1 - (t : ℝ)) * (t : ℝ) <
            2 * (1 - (t : ℝ)) * (t : ℝ) * ⟪u.toSphere.1, v.toSphere.1⟫_ℝ := by nlinarith
        have hsq_nn : 0 ≤ ((1 - (t : ℝ)) - (t : ℝ)) ^ 2 := sq_nonneg _
        nlinarith
  linarith

lemma sphSeg_val {u v : ArcSphere k} (h : dist u v < Real.pi) (t : Set.Icc (0 : ℝ) 1) :
    (sphSeg u v t).toSphere.1 =
      ‖(1 - (t : ℝ)) • u.toSphere.1 + (t : ℝ) • v.toSphere.1‖⁻¹ •
        ((1 - (t : ℝ)) • u.toSphere.1 + (t : ℝ) • v.toSphere.1) := by
  unfold sphSeg
  rw [dif_neg (linComb_ne_zero_of_dist_lt_pi h t)]

lemma sphSeg_zero {u v : ArcSphere k} (h : dist u v < Real.pi) : sphSeg u v 0 = u := by
  apply ext; apply Subtype.ext
  rw [sphSeg_val h 0]
  simp [norm_vec u]

lemma sphSeg_one {u v : ArcSphere k} (h : dist u v < Real.pi) : sphSeg u v 1 = v := by
  apply ext; apply Subtype.ext
  rw [sphSeg_val h 1]
  simp [norm_vec v]

lemma sphSeg_continuous {u v : ArcSphere k} (h : dist u v < Real.pi) :
    Continuous (sphSeg u v) := by
  have hZ : Continuous (fun t : Set.Icc (0 : ℝ) 1 =>
      (1 - (t : ℝ)) • u.toSphere.1 + (t : ℝ) • v.toSphere.1) :=
    ((continuous_const.sub continuous_subtypeVal).smul continuous_const).add
      (continuous_subtypeVal.smul continuous_const)
  have hvec : Continuous (fun t : Set.Icc (0 : ℝ) 1 => (sphSeg u v t).toSphere.1) := by
    have heq : (fun t : Set.Icc (0 : ℝ) 1 => (sphSeg u v t).toSphere.1) =
        fun t : Set.Icc (0 : ℝ) 1 => ‖(1 - (t : ℝ)) • u.toSphere.1 + (t : ℝ) • v.toSphere.1‖⁻¹ •
          ((1 - (t : ℝ)) • u.toSphere.1 + (t : ℝ) • v.toSphere.1) :=
      funext (sphSeg_val h)
    rw [heq]
    exact ((continuous_norm.comp hZ).inv₀ fun t =>
      norm_ne_zero_iff.mpr (linComb_ne_zero_of_dist_lt_pi h t)).smul hZ
  exact (toSphereHomeo k).continuous_symm.comp (hvec.subtype_mk _)

lemma sphSeg_add_dist {u v : ArcSphere k} (h : dist u v < Real.pi)
    (s t : Set.Icc (0 : ℝ) 1) (hst : s ≤ t) :
    dist u (sphSeg u v s) + dist (sphSeg u v s) (sphSeg u v t) + dist (sphSeg u v t) v =
      dist u v := by
  have ht_add : dist u (sphSeg u v t) + dist (sphSeg u v t) v = dist u v :=
    hd_sphericalArcDist_great_circle_add u.toSphere v.toSphere (sphSeg u v t).toSphere
      t.2.1 t.2.2 h (linComb_ne_zero_of_dist_lt_pi h t) (sphSeg_val h t)
  by_cases ht0 : (t : ℝ) = 0
  · have hst' : (s : ℝ) ≤ (t : ℝ) := hst
    have hs_val : (s : ℝ) = 0 := le_antisymm (by linarith) s.2.1
    have hs0 : s = 0 := Subtype.ext hs_val
    have ht0' : t = 0 := Subtype.ext ht0
    subst hs0; subst ht0'
    simp [sphSeg_zero h]
  · have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
    set Zt := (1 - (t : ℝ)) • u.toSphere.1 + (t : ℝ) • v.toSphere.1
    set Zs := (1 - (s : ℝ)) • u.toSphere.1 + (s : ℝ) • v.toSphere.1
    have hZt_pos : 0 < ‖Zt‖ := norm_pos_iff.mpr (linComb_ne_zero_of_dist_lt_pi h t)
    set α : ℝ := 1 - (s : ℝ) / (t : ℝ)
    set β : ℝ := ((s : ℝ) / (t : ℝ)) * ‖Zt‖
    have hα0 : 0 ≤ α := sub_nonneg.mpr ((div_le_one ht_pos).mpr hst)
    have hβ0 : 0 ≤ β := mul_nonneg (div_nonneg s.2.1 ht_pos.le) hZt_pos.le
    have hαβ_pos : 0 < α + β := by
      by_cases hs0 : (s : ℝ) = 0
      · have : α = 1 := by simp [α, hs0]
        linarith
      · have hs_pos : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 (Ne.symm hs0)
        have hβ_pos : 0 < β := mul_pos (div_pos hs_pos ht_pos) hZt_pos
        linarith
    have hcomb : Zs = α • u.toSphere.1 + β • (sphSeg u v t).toSphere.1 := by
      rw [sphSeg_val h t]
      change (1 - (s : ℝ)) • u.toSphere.1 + (s : ℝ) • v.toSphere.1 =
        (1 - (s : ℝ) / (t : ℝ)) • u.toSphere.1 + (((s : ℝ) / (t : ℝ)) * ‖Zt‖) • (‖Zt‖⁻¹ • Zt)
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ hZt_pos.ne', mul_one]
      simp only [Zt, smul_add, smul_smul]
      rw [← add_assoc, ← add_smul]
      congr 1
      · congr 1; field_simp [ht_pos.ne']; ring
      · congr 1; field_simp [ht_pos.ne']
    set r : ℝ := β / (α + β)
    have hr0 : 0 ≤ r := div_nonneg hβ0 hαβ_pos.le
    have hr1 : r ≤ 1 := (div_le_one hαβ_pos).mpr (by linarith)
    have h1r : 1 - r = α / (α + β) := by
      dsimp only [r]; field_simp [hαβ_pos.ne']; ring
    set W := (1 - r) • u.toSphere.1 + r • (sphSeg u v t).toSphere.1
    have hW_eq : W = (α + β)⁻¹ • Zs := by
      have h1 : W = (α / (α + β)) • u.toSphere.1 + (β / (α + β)) • (sphSeg u v t).toSphere.1 := by
        dsimp only [W]; rw [h1r]
      rw [h1, hcomb, smul_add, smul_smul, smul_smul]
      simp only [div_eq_inv_mul, mul_comm (α + β)⁻¹]
    have hW_ne : W ≠ 0 := by
      rw [hW_eq]; exact smul_ne_zero (inv_ne_zero hαβ_pos.ne') (linComb_ne_zero_of_dist_lt_pi h s)
    have hMs_eq : (sphSeg u v s).toSphere.1 = ‖W‖⁻¹ • W := by
      rw [sphSeg_val h s, hW_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hαβ_pos.le),
        mul_inv, inv_inv, smul_smul]
      congr 1
      have hZs_ne : ‖Zs‖ ≠ 0 := (norm_pos_iff.mpr (linComb_ne_zero_of_dist_lt_pi h s)).ne'
      change ‖Zs‖⁻¹ = (α + β) * ‖Zs‖⁻¹ * (α + β)⁻¹
      field_simp [hαβ_pos.ne', hZs_ne]
    have hut_lt : dist u (sphSeg u v t) < Real.pi := by
      linarith [dist_nonneg (x := sphSeg u v t) (y := v)]
    have hst_add : dist u (sphSeg u v s) + dist (sphSeg u v s) (sphSeg u v t) =
        dist u (sphSeg u v t) :=
      hd_sphericalArcDist_great_circle_add u.toSphere (sphSeg u v t).toSphere (sphSeg u v s).toSphere
        hr0 hr1 hut_lt hW_ne hMs_eq
    linarith

lemma ball_convex_of_le_pi_div_four (x₀ : ArcSphere k) {r : ℝ} (hr0 : 0 < r) (hr : r ≤ Real.pi / 4)
    {u v : ArcSphere k} (hu : u ∈ Metric.ball x₀ r) (hv : v ∈ Metric.ball x₀ r)
    (t : Set.Icc (0 : ℝ) 1) :
    sphSeg u v t ∈ Metric.ball x₀ r := by
  have huv_lt : dist u v < Real.pi / 2 := by
    calc dist u v ≤ dist u x₀ + dist x₀ v := dist_triangle u x₀ v
      _ = dist u x₀ + dist v x₀ := by rw [dist_comm x₀ v]
      _ < r + r := add_lt_add (Metric.mem_ball.mp hu) (Metric.mem_ball.mp hv)
      _ ≤ Real.pi / 2 := by linarith
  have huv_pi : dist u v < Real.pi := lt_trans huv_lt (half_lt_self Real.pi_pos)
  set Z := (1 - (t : ℝ)) • u.toSphere.1 + (t : ℝ) • v.toSphere.1
  have hZ_ne : Z ≠ 0 := linComb_ne_zero_of_dist_lt_pi huv_pi t
  have hZ_pos : 0 < ‖Z‖ := norm_pos_iff.mpr hZ_ne
  have hZ_le : ‖Z‖ ≤ 1 := by
    calc ‖Z‖ ≤ ‖(1 - (t : ℝ)) • u.toSphere.1‖ + ‖(t : ℝ) • v.toSphere.1‖ := norm_add_le _ _
      _ = (1 - (t : ℝ)) * 1 + (t : ℝ) * 1 := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr t.2.2),
            Real.norm_of_nonneg t.2.1, norm_vec u, norm_vec v]
      _ = 1 := by ring
  have hcos_pos : 0 < Real.cos r :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcos_u : Real.cos r < ⟪x₀.toSphere.1, u.toSphere.1⟫_ℝ := by
    rw [real_inner_comm, ← Real.cos_arccos (hd_inner_mem_Icc_of_sphere u.toSphere x₀.toSphere).1
      (hd_inner_mem_Icc_of_sphere u.toSphere x₀.toSphere).2]
    exact Real.strictAntiOn_cos ⟨dist_nonneg, (lt_trans (Metric.mem_ball.mp hu) (by linarith [Real.pi_pos])).le⟩
      ⟨hr0.le, by linarith [Real.pi_pos]⟩ (Metric.mem_ball.mp hu)
  have hcos_v : Real.cos r < ⟪x₀.toSphere.1, v.toSphere.1⟫_ℝ := by
    rw [real_inner_comm, ← Real.cos_arccos (hd_inner_mem_Icc_of_sphere v.toSphere x₀.toSphere).1
      (hd_inner_mem_Icc_of_sphere v.toSphere x₀.toSphere).2]
    exact Real.strictAntiOn_cos ⟨dist_nonneg, (lt_trans (Metric.mem_ball.mp hv) (by linarith [Real.pi_pos])).le⟩
      ⟨hr0.le, by linarith [Real.pi_pos]⟩ (Metric.mem_ball.mp hv)
  have hcos_Z : Real.cos r < ⟪x₀.toSphere.1, Z⟫_ℝ := by
    simp only [Z, inner_add_right, inner_smul_right]
    rcases eq_or_lt_of_le t.2.1 with ht0 | ht_pos
    · rw [← ht0]; linarith
    · rcases eq_or_lt_of_le t.2.2 with ht1 | ht_lt
      · rw [ht1]; linarith
      · nlinarith
  have hcos_seg : Real.cos r < ⟪(sphSeg u v t).toSphere.1, x₀.toSphere.1⟫_ℝ := by
    rw [real_inner_comm, sphSeg_val huv_pi t, inner_smul_right]
    calc Real.cos r < ⟪x₀.toSphere.1, Z⟫_ℝ := hcos_Z
      _ = 1 * ⟪x₀.toSphere.1, Z⟫_ℝ := (one_mul _).symm
      _ ≤ ‖Z‖⁻¹ * ⟪x₀.toSphere.1, Z⟫_ℝ :=
          mul_le_mul_of_nonneg_right ((one_le_inv₀ hZ_pos).mpr hZ_le) (by linarith)
  rw [Metric.mem_ball, dist_eq, sphericalArcDist,
    ← Real.arccos_cos hr0.le (by linarith [Real.pi_pos])]
  exact Real.strictAntiOn_arccos ⟨Real.neg_one_le_cos r, Real.cos_le_one r⟩
    (hd_inner_mem_Icc_of_sphere (sphSeg u v t).toSphere x₀.toSphere) hcos_seg

end ArcSphere

end ArcSphereSection

/-! ## Section 2: Abstract Geodesic Ambient Space, Piecewise-Geodesic Path Metric, and Completion -/

section GeodesicPathMetric

/-- Ambient complete metric space with short unique geodesic segments of length `< R_max`
    and convex balls of radius `≤ R_max / 2` (covers both `EuclideanVec d` and `ArcSphere k`). -/
structure GeodesicAmbient (X : Type*) [MetricSpace X] [CompleteSpace X] where
  R_max : ℝ
  hR_max : 0 < R_max
  seg : X → X → Set.Icc (0 : ℝ) 1 → X
  seg_zero : ∀ x y, dist x y < R_max → seg x y 0 = x
  seg_one : ∀ x y, dist x y < R_max → seg x y 1 = y
  seg_continuous : ∀ x y, dist x y < R_max → Continuous (seg x y)
  seg_add_dist : ∀ x y, dist x y < R_max → ∀ s t : Set.Icc (0 : ℝ) 1,
    s ≤ t → dist x (seg x y s) + dist (seg x y s) (seg x y t) + dist (seg x y t) y = dist x y
  ball_convex : ∀ (x₀ : X) {r : ℝ}, 0 < r → r ≤ R_max / 2 →
    ∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r,
      ∀ t : Set.Icc (0 : ℝ) 1, seg x y t ∈ Metric.ball x₀ r

/-- `GeodesicAmbient` structure on `EuclideanVec d`. -/
noncomputable def euclidAmbient (d : ℕ) : GeodesicAmbient (EuclideanVec d) where
  R_max := 2
  hR_max := by positivity
  seg x y t := (1 - (t : ℝ)) • x + (t : ℝ) • y
  seg_zero _ _ _ := by simp
  seg_one _ _ _ := by simp
  seg_continuous _ _ _ :=
    ((continuous_const.sub continuous_subtypeVal).smul continuous_const).add
      (continuous_subtypeVal.smul continuous_const)
  seg_add_dist x y _ s t hst := by
    simp only [dist_eq_norm]
    have h1 : x - ((1 - (s : ℝ)) • x + (s : ℝ) • y) = (s : ℝ) • (x - y) := by module
    have h2 : ((1 - (s : ℝ)) • x + (s : ℝ) • y) - ((1 - (t : ℝ)) • x + (t : ℝ) • y) =
        ((t : ℝ) - (s : ℝ)) • (x - y) := by module
    have h3 : ((1 - (t : ℝ)) • x + (t : ℝ) • y) - y = (1 - (t : ℝ)) • (x - y) := by module
    rw [h1, h2, h3, norm_smul, norm_smul, norm_smul,
      Real.norm_of_nonneg s.2.1, Real.norm_of_nonneg (sub_nonneg.mpr hst),
      Real.norm_of_nonneg (sub_nonneg.mpr t.2.2)]
    ring
  ball_convex x₀ r _ _ x hx y hy t := by
    rw [Metric.mem_ball, dist_eq_norm] at hx hy ⊢
    have hsub : ((1 - (t : ℝ)) • x + (t : ℝ) • y) - x₀ =
        (1 - (t : ℝ)) • (x - x₀) + (t : ℝ) • (y - x₀) := by module
    rw [hsub]
    calc ‖(1 - (t : ℝ)) • (x - x₀) + (t : ℝ) • (y - x₀)‖
        ≤ ‖(1 - (t : ℝ)) • (x - x₀)‖ + ‖(t : ℝ) • (y - x₀)‖ := norm_add_le _ _
      _ = (1 - (t : ℝ)) * ‖x - x₀‖ + (t : ℝ) * ‖y - x₀‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr t.2.2),
            Real.norm_of_nonneg t.2.1]
      _ < (1 - (t : ℝ)) * r + (t : ℝ) * r := by
          rcases eq_or_lt_of_le t.2.1 with ht0 | ht_pos
          · rw [← ht0]; linarith
          · rcases eq_or_lt_of_le t.2.2 with ht1 | ht_lt
            · rw [ht1]; linarith
            · nlinarith
      _ = r := by ring

/-- `GeodesicAmbient` structure on `ArcSphere k`. -/
noncomputable def sphereAmbient (k : ℕ) : GeodesicAmbient (ArcSphere k) where
  R_max := Real.pi / 2
  hR_max := by positivity
  seg := ArcSphere.sphSeg
  seg_zero _ _ h := ArcSphere.sphSeg_zero (lt_trans h (half_lt_self Real.pi_pos))
  seg_one _ _ h := ArcSphere.sphSeg_one (lt_trans h (half_lt_self Real.pi_pos))
  seg_continuous _ _ h := ArcSphere.sphSeg_continuous (lt_trans h (half_lt_self Real.pi_pos))
  seg_add_dist _ _ h := ArcSphere.sphSeg_add_dist (lt_trans h (half_lt_self Real.pi_pos))
  ball_convex x₀ r hr0 hr x hx y hy t :=
    ArcSphere.ball_convex_of_le_pi_div_four x₀ hr0 (by linarith) hx hy t

variable {X : Type*} [MetricSpace X] [CompleteSpace X]

/-- Segment symmetry predicate. -/
def SegSymm (G : GeodesicAmbient X) : Prop :=
  ∀ x y : X, dist x y < G.R_max → ∀ t : Set.Icc (0 : ℝ) 1,
    G.seg y x t = G.seg x y ⟨1 - (t : ℝ), sub_nonneg.mpr t.2.2, by linarith [t.2.1]⟩

/-- Segment re-subdivision property: any subsegment of `G.seg x y` between `s ≤ t` lies along
    `G.seg x y` (used to bound `eVariationOn` of a segment in `PathMetric`). -/
def SegSubseg (G : GeodesicAmbient X) : Prop :=
  ∀ x y : X, dist x y < G.R_max → ∀ s t : Set.Icc (0 : ℝ) 1, s ≤ t →
    ∀ u : Set.Icc (0 : ℝ) 1, ∃ w : Set.Icc (0 : ℝ) 1,
      s ≤ w ∧ w ≤ t ∧ G.seg (G.seg x y s) (G.seg x y t) u = G.seg x y w

lemma euclidAmbient_segSymm (d : ℕ) : SegSymm (euclidAmbient d) := by
  intro x y _ t
  simp only [euclidAmbient, sub_sub_cancel]; abel

lemma euclidAmbient_segSubseg (d : ℕ) : SegSubseg (euclidAmbient d) := by
  intro x y _ s t hst u
  have hst' : (s : ℝ) ≤ (t : ℝ) := hst
  refine ⟨⟨(1 - (u : ℝ)) * (s : ℝ) + (u : ℝ) * (t : ℝ),
    add_nonneg (mul_nonneg (sub_nonneg.mpr u.2.2) s.2.1) (mul_nonneg u.2.1 t.2.1),
    by nlinarith [u.2.1, u.2.2, s.2.2, t.2.2]⟩,
    by change (s : ℝ) ≤ (1 - (u : ℝ)) * (s : ℝ) + (u : ℝ) * (t : ℝ); nlinarith [u.2.1, u.2.2],
    by change (1 - (u : ℝ)) * (s : ℝ) + (u : ℝ) * (t : ℝ) ≤ (t : ℝ); nlinarith [u.2.1, u.2.2], ?_⟩
  simp only [euclidAmbient]; module

lemma sphereAmbient_segSymm (k : ℕ) : SegSymm (sphereAmbient k) := by
  intro u v h t
  have h1 : dist u v < Real.pi := lt_trans h (half_lt_self Real.pi_pos)
  have h2 : dist v u < Real.pi := by rwa [dist_comm]
  apply ArcSphere.ext; apply Subtype.ext
  change (ArcSphere.sphSeg v u t).toSphere.1 =
    (ArcSphere.sphSeg u v ⟨1 - (t : ℝ), sub_nonneg.mpr t.2.2, by linarith [t.2.1]⟩).toSphere.1
  rw [ArcSphere.sphSeg_val h2 t, ArcSphere.sphSeg_val h1]
  have hZ : (1 - (t : ℝ)) • v.toSphere.1 + (t : ℝ) • u.toSphere.1 =
      (1 - (1 - (t : ℝ))) • u.toSphere.1 + (1 - (t : ℝ)) • v.toSphere.1 := by module
  simp only [hZ]

lemma sphereAmbient_segSubseg (k : ℕ) : SegSubseg (sphereAmbient k) := by
  intro x y h s t hst u
  have hst' : (s : ℝ) ≤ (t : ℝ) := hst
  have hpi : dist x y < Real.pi := lt_trans h (half_lt_self Real.pi_pos)
  have hadd := ArcSphere.sphSeg_add_dist hpi s t hst
  have hst_lt : dist (ArcSphere.sphSeg x y s) (ArcSphere.sphSeg x y t) < Real.pi := by
    linarith [dist_nonneg (x := x) (y := ArcSphere.sphSeg x y s),
      dist_nonneg (x := ArcSphere.sphSeg x y t) (y := y)]
  set Zs := (1 - (s : ℝ)) • x.toSphere.1 + (s : ℝ) • y.toSphere.1
  set Zt := (1 - (t : ℝ)) • x.toSphere.1 + (t : ℝ) • y.toSphere.1
  have hZs_pos : 0 < ‖Zs‖ := norm_pos_iff.mpr (ArcSphere.linComb_ne_zero_of_dist_lt_pi hpi s)
  have hZt_pos : 0 < ‖Zt‖ := norm_pos_iff.mpr (ArcSphere.linComb_ne_zero_of_dist_lt_pi hpi t)
  set α : ℝ := (1 - (u : ℝ)) * ‖Zs‖⁻¹
  set β : ℝ := (u : ℝ) * ‖Zt‖⁻¹
  have hα0 : 0 ≤ α := mul_nonneg (sub_nonneg.mpr u.2.2) (inv_nonneg.mpr hZs_pos.le)
  have hβ0 : 0 ≤ β := mul_nonneg u.2.1 (inv_nonneg.mpr hZt_pos.le)
  have hαβ_pos : 0 < α + β := by
    rcases eq_or_lt_of_le u.2.1 with hu0 | hu_pos
    · have : α = ‖Zs‖⁻¹ := by dsimp only [α]; rw [← hu0]; ring
      linarith [inv_pos.mpr hZs_pos]
    · have : 0 < β := mul_pos hu_pos (inv_pos.mpr hZt_pos)
      linarith
  set w_val : ℝ := (α * (s : ℝ) + β * (t : ℝ)) / (α + β)
  have hws : (s : ℝ) ≤ w_val := by
    rw [le_div_iff₀ hαβ_pos]; nlinarith
  have hwt : w_val ≤ (t : ℝ) := by
    rw [div_le_iff₀ hαβ_pos]; nlinarith
  have hw0 : 0 ≤ w_val := le_trans s.2.1 hws
  have hw1 : w_val ≤ 1 := le_trans hwt t.2.2
  let w : Set.Icc (0 : ℝ) 1 := ⟨w_val, hw0, hw1⟩
  refine ⟨w, hws, hwt, ?_⟩
  apply ArcSphere.ext; apply Subtype.ext
  change (ArcSphere.sphSeg (ArcSphere.sphSeg x y s) (ArcSphere.sphSeg x y t) u).toSphere.1 =
    (ArcSphere.sphSeg x y w).toSphere.1
  rw [ArcSphere.sphSeg_val hst_lt u, ArcSphere.sphSeg_val hpi s, ArcSphere.sphSeg_val hpi t,
    ArcSphere.sphSeg_val hpi w]
  set W := (1 - (u : ℝ)) • (‖Zs‖⁻¹ • Zs) + (u : ℝ) • (‖Zt‖⁻¹ • Zt)
  set Zw := (1 - w_val) • x.toSphere.1 + w_val • y.toSphere.1
  have hW_eq : W = (α + β) • Zw := by
    have h1w : (α + β) * (1 - w_val) = α * (1 - (s : ℝ)) + β * (1 - (t : ℝ)) := by
      dsimp only [w_val]; field_simp [hαβ_pos.ne']; ring
    have h2w : (α + β) * w_val = α * (s : ℝ) + β * (t : ℝ) := by
      dsimp only [w_val]; field_simp [hαβ_pos.ne']
    have h1 : W = (α * (1 - (s : ℝ)) + β * (1 - (t : ℝ))) • x.toSphere.1 +
        (α * (s : ℝ) + β * (t : ℝ)) • y.toSphere.1 := by
      simp only [W, Zs, Zt, α, β]; module
    have h2 : (α + β) • Zw = ((α + β) * (1 - w_val)) • x.toSphere.1 +
        ((α + β) * w_val) • y.toSphere.1 := by
      simp only [Zw]; module
    rw [h1, h2, h1w, h2w]
  have hnormW : ‖W‖ = (α + β) * ‖Zw‖ := by
    rw [hW_eq, norm_smul, Real.norm_of_nonneg hαβ_pos.le]
  change ‖W‖⁻¹ • W = ‖Zw‖⁻¹ • Zw
  rw [hnormW, hW_eq, mul_inv, smul_smul]
  congr 1
  field_simp [hαβ_pos.ne', (norm_pos_iff.mpr (ArcSphere.linComb_ne_zero_of_dist_lt_pi hpi w)).ne']

/-- A piecewise-geodesic chain inside `U ⊆ X` from `x` to `y`. -/
structure GeoChain (G : GeodesicAmbient X) (U : Set X) (x y : X) where
  n : ℕ
  pt : Fin (n + 1) → X
  start_eq : pt 0 = x
  end_eq : pt (Fin.last n) = y
  step_lt : ∀ i : Fin n, dist (pt i.castSucc) (pt i.succ) < G.R_max
  step_mem : ∀ i : Fin n, ∀ t : Set.Icc (0 : ℝ) 1, G.seg (pt i.castSucc) (pt i.succ) t ∈ U

namespace GeoChain

variable {G : GeodesicAmbient X} {U : Set X}

noncomputable def len {x y : X} (c : GeoChain G U x y) : ℝ :=
  ∑ i : Fin c.n, dist (c.pt i.castSucc) (c.pt i.succ)

lemma len_nonneg {x y : X} (c : GeoChain G U x y) : 0 ≤ c.len :=
  Finset.sum_nonneg fun _ _ => dist_nonneg

lemma dist_le_len {x y : X} (c : GeoChain G U x y) : dist x y ≤ c.len := by
  have h : ∀ (k : ℕ) (hk : k ≤ c.n),
      dist (c.pt 0) (c.pt ⟨k, Nat.lt_succ_of_le hk⟩) ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin c.n => i.val < k),
          dist (c.pt i.castSucc) (c.pt i.succ) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hk' : k ≤ c.n := Nat.le_of_succ_le hk
      let idx : Fin c.n := ⟨k, hk⟩
      have hfil : Finset.univ.filter (fun i : Fin c.n => i.val < k + 1) =
          insert idx (Finset.univ.filter (fun i : Fin c.n => i.val < k)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, idx]; omega
      have hnot : idx ∉ Finset.univ.filter (fun i : Fin c.n => i.val < k) := by simp [idx]
      rw [hfil, Finset.sum_insert hnot]
      have htri := dist_triangle (c.pt 0) (c.pt ⟨k, Nat.lt_succ_of_le hk'⟩)
        (c.pt ⟨k + 1, Nat.lt_succ_of_le hk⟩)
      have hstep : dist (c.pt ⟨k, Nat.lt_succ_of_le hk'⟩) (c.pt ⟨k + 1, Nat.lt_succ_of_le hk⟩) =
          dist (c.pt idx.castSucc) (c.pt idx.succ) := rfl
      linarith [ih hk']
  have hall := h c.n le_rfl
  have hfil_univ : Finset.univ.filter (fun i : Fin c.n => i.val < c.n) = Finset.univ := by
    ext i; simp [i.isLt]
  rw [hfil_univ, c.start_eq, show (⟨c.n, Nat.lt_succ_self c.n⟩ : Fin (c.n + 1)) = Fin.last c.n from rfl,
    c.end_eq] at hall
  exact hall

def refl (x : X) : GeoChain G U x x where
  n := 0
  pt _ := x
  start_eq := rfl
  end_eq := rfl
  step_lt i := i.elim0
  step_mem i := i.elim0

@[simp] lemma len_refl (x : X) : (refl (G := G) (U := U) x).len = 0 := by simp [len, refl]

def single {x y : X} (hlt : dist x y < G.R_max)
    (hmem : ∀ t : Set.Icc (0 : ℝ) 1, G.seg x y t ∈ U) : GeoChain G U x y where
  n := 1
  pt := Fin.cases x (fun _ => y)
  start_eq := rfl
  end_eq := rfl
  step_lt i := by fin_cases i; exact hlt
  step_mem i := by fin_cases i; exact hmem

@[simp] lemma len_single {x y : X} (hlt : dist x y < G.R_max)
    (hmem : ∀ t : Set.Icc (0 : ℝ) 1, G.seg x y t ∈ U) :
    (single hlt hmem).len = dist x y := by
  unfold len single
  rw [Fin.sum_univ_one]
  rfl

def append {x y z : X} (c₁ : GeoChain G U x y) (c₂ : GeoChain G U y z) :
    GeoChain G U x z where
  n := c₁.n + c₂.n
  pt i :=
    if h : i.val ≤ c₁.n then c₁.pt ⟨i.val, Nat.lt_succ_of_le h⟩
    else c₂.pt ⟨i.val - c₁.n, by omega⟩
  start_eq := by simp [c₁.start_eq]
  end_eq := by
    dsimp only [Fin.last]
    by_cases h : c₁.n + c₂.n ≤ c₁.n
    · have hc2 : c₂.n = 0 := by omega
      have h1 : (⟨c₁.n + c₂.n, Nat.lt_succ_of_le h⟩ : Fin (c₁.n + 1)) = Fin.last c₁.n :=
        Fin.ext (by simp [hc2])
      have h2 : (0 : Fin (c₂.n + 1)) = Fin.last c₂.n := Fin.ext (by simp [hc2])
      rw [dif_pos h, h1, c₁.end_eq, ← c₂.start_eq, h2, c₂.end_eq]
    · rw [dif_neg h]
      have hlast : (⟨c₁.n + c₂.n - c₁.n, by omega⟩ : Fin (c₂.n + 1)) = Fin.last c₂.n :=
        Fin.ext (by simp)
      rw [hlast, c₂.end_eq]
  step_lt i := by
    by_cases h : i.val < c₁.n
    · have h1 : i.val ≤ c₁.n := le_of_lt h
      have h2 : i.val + 1 ≤ c₁.n := h
      simp only [Fin.val_castSucc, Fin.val_succ, dif_pos h1, dif_pos h2]
      exact c₁.step_lt ⟨i.val, h⟩
    · have hge : c₁.n ≤ i.val := not_lt.mp h
      have hnot2 : ¬ (i.val + 1 ≤ c₁.n) := by omega
      by_cases heq : i.val = c₁.n
      · have hle : i.val ≤ c₁.n := le_of_eq heq
        simp only [Fin.val_castSucc, Fin.val_succ, dif_pos hle, dif_neg hnot2]
        have hlast : (⟨i.val, Nat.lt_succ_of_le hle⟩ : Fin (c₁.n + 1)) = Fin.last c₁.n := Fin.ext heq
        have h0 : (⟨i.val - c₁.n, by omega⟩ : Fin c₂.n).castSucc = 0 := Fin.ext (by simp; omega)
        have h1 : (⟨i.val - c₁.n, by omega⟩ : Fin c₂.n).succ = ⟨i.val + 1 - c₁.n, by omega⟩ :=
          Fin.ext (by simp; omega)
        have hpt0 : c₁.pt ⟨i.val, Nat.lt_succ_of_le hle⟩ = c₂.pt (⟨i.val - c₁.n, by omega⟩ : Fin c₂.n).castSucc := by
          rw [hlast, c₁.end_eq, h0, c₂.start_eq]
        rw [hpt0, ← h1]
        exact c₂.step_lt ⟨i.val - c₁.n, by omega⟩
      · have hnot1 : ¬ (i.val ≤ c₁.n) := by omega
        simp only [Fin.val_castSucc, Fin.val_succ, dif_neg hnot1, dif_neg hnot2]
        have hstep := c₂.step_lt ⟨i.val - c₁.n, by omega⟩
        have h1 : (⟨i.val - c₁.n, by omega⟩ : Fin c₂.n).succ = ⟨i.val + 1 - c₁.n, by omega⟩ :=
          Fin.ext (by simp; omega)
        rwa [h1] at hstep
  step_mem i t := by
    by_cases h : i.val < c₁.n
    · have h1 : i.val ≤ c₁.n := le_of_lt h
      have h2 : i.val + 1 ≤ c₁.n := h
      simp only [Fin.val_castSucc, Fin.val_succ, dif_pos h1, dif_pos h2]
      exact c₁.step_mem ⟨i.val, h⟩ t
    · have hge : c₁.n ≤ i.val := not_lt.mp h
      have hnot2 : ¬ (i.val + 1 ≤ c₁.n) := by omega
      by_cases heq : i.val = c₁.n
      · have hle : i.val ≤ c₁.n := le_of_eq heq
        simp only [Fin.val_castSucc, Fin.val_succ, dif_pos hle, dif_neg hnot2]
        have hlast : (⟨i.val, Nat.lt_succ_of_le hle⟩ : Fin (c₁.n + 1)) = Fin.last c₁.n := Fin.ext heq
        have h0 : (⟨i.val - c₁.n, by omega⟩ : Fin c₂.n).castSucc = 0 := Fin.ext (by simp; omega)
        have h1 : (⟨i.val - c₁.n, by omega⟩ : Fin c₂.n).succ = ⟨i.val + 1 - c₁.n, by omega⟩ :=
          Fin.ext (by simp; omega)
        have hpt0 : c₁.pt ⟨i.val, Nat.lt_succ_of_le hle⟩ = c₂.pt (⟨i.val - c₁.n, by omega⟩ : Fin c₂.n).castSucc := by
          rw [hlast, c₁.end_eq, h0, c₂.start_eq]
        rw [hpt0, ← h1]
        exact c₂.step_mem ⟨i.val - c₁.n, by omega⟩ t
      · have hnot1 : ¬ (i.val ≤ c₁.n) := by omega
        simp only [Fin.val_castSucc, Fin.val_succ, dif_neg hnot1, dif_neg hnot2]
        have hstep := c₂.step_mem ⟨i.val - c₁.n, by omega⟩ t
        have h1 : (⟨i.val - c₁.n, by omega⟩ : Fin c₂.n).succ = ⟨i.val + 1 - c₁.n, by omega⟩ :=
          Fin.ext (by simp; omega)
        rwa [h1] at hstep

lemma len_append {x y z : X} (c₁ : GeoChain G U x y) (c₂ : GeoChain G U y z) :
    (c₁.append c₂).len = c₁.len + c₂.len := by
  unfold len
  change ∑ i : Fin (c₁.n + c₂.n), dist ((c₁.append c₂).pt i.castSucc) ((c₁.append c₂).pt i.succ) = _
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : (Fin.castAdd c₂.n i).castSucc.val ≤ c₁.n := by simp [le_of_lt i.isLt]
    have h2 : (Fin.castAdd c₂.n i).succ.val ≤ c₁.n := by simp
    simp only [append, dif_pos h1, dif_pos h2]; rfl
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hnot2 : ¬ ((Fin.natAdd c₁.n j).succ.val ≤ c₁.n) := by simp
    by_cases hj : j.val = 0
    · have h1 : (Fin.natAdd c₁.n j).castSucc.val ≤ c₁.n := by simp [hj]
      simp only [append, dif_pos h1, dif_neg hnot2]
      have hlast : (⟨(Fin.natAdd c₁.n j).castSucc.val, Nat.lt_succ_of_le h1⟩ : Fin (c₁.n + 1)) =
          Fin.last c₁.n := Fin.ext (by simp [hj])
      have h0 : j.castSucc = 0 := Fin.ext (by simp [hj])
      have hs : (⟨(Fin.natAdd c₁.n j).succ.val - c₁.n, by omega⟩ : Fin (c₂.n + 1)) = j.succ :=
        Fin.ext (by simp; omega)
      rw [hlast, c₁.end_eq, h0, c₂.start_eq, hs]
    · have hnot1 : ¬ ((Fin.natAdd c₁.n j).castSucc.val ≤ c₁.n) := by simp; omega
      simp only [append, dif_neg hnot1, dif_neg hnot2]
      have hcs : (⟨(Fin.natAdd c₁.n j).castSucc.val - c₁.n, by omega⟩ : Fin (c₂.n + 1)) = j.castSucc :=
        Fin.ext (by simp)
      have hs : (⟨(Fin.natAdd c₁.n j).succ.val - c₁.n, by omega⟩ : Fin (c₂.n + 1)) = j.succ :=
        Fin.ext (by simp; omega)
      rw [hcs, hs]

def reverse (hsymm : SegSymm G) {x y : X} (c : GeoChain G U x y) : GeoChain G U y x where
  n := c.n
  pt i := c.pt i.rev
  start_eq := by simp [c.end_eq]
  end_eq := by simp [c.start_eq]
  step_lt i := by
    rw [dist_comm]
    have h1 : i.castSucc.rev = i.rev.succ := by ext; simp; omega
    have h2 : i.succ.rev = i.rev.castSucc := by ext; simp
    rw [h1, h2]
    exact c.step_lt i.rev
  step_mem i t := by
    have h1 : i.castSucc.rev = i.rev.succ := by ext; simp; omega
    have h2 : i.succ.rev = i.rev.castSucc := by ext; simp
    rw [h1, h2, hsymm _ _ (c.step_lt i.rev) t]
    exact c.step_mem i.rev _

lemma len_reverse (hsymm : SegSymm G) {x y : X} (c : GeoChain G U x y) :
    (c.reverse hsymm).len = c.len := by
  unfold len reverse
  rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : i.rev.castSucc.rev = i.succ := by ext; simp; omega
  have h2 : i.rev.succ.rev = i.castSucc := by ext; simp; omega
  rw [Fin.revPerm_apply]
  dsimp only
  rw [h1, h2, dist_comm]

end GeoChain

/-- Existence of a piecewise-geodesic chain between any two points of a connected open set `U`. -/
lemma exists_geoChain (G : GeodesicAmbient X) (hsymm : SegSymm G) {U : Set X}
    (hU_open : IsOpen U) (hU_conn : IsConnected U) {x y : X} (hx : x ∈ U) (hy : y ∈ U) :
    Nonempty (GeoChain G U x y) := by
  let S : Set { p : X // p ∈ U } := { p | Nonempty (GeoChain G U x p.1) }
  have hstep_ball : ∀ p : { p : X // p ∈ U }, ∃ r > 0, r ≤ G.R_max / 2 ∧ Metric.ball p.1 r ⊆ U := by
    intro p
    obtain ⟨r₀, hr₀, hsub⟩ := Metric.isOpen_iff.mp hU_open p.1 p.2
    exact ⟨min r₀ (G.R_max / 2), lt_min hr₀ (half_pos G.hR_max), min_le_right _ _,
      (Metric.ball_subset_ball (min_le_left _ _)).trans hsub⟩
  have hconn_step : ∀ {p q : { p : X // p ∈ U }} {r : ℝ}, 0 < r → r ≤ G.R_max / 2 →
      Metric.ball p.1 r ⊆ U → q.1 ∈ Metric.ball p.1 r → Nonempty (GeoChain G U p.1 q.1) := by
    intro p q r hr0 hr hsub hq
    refine ⟨GeoChain.single ?_ fun t => hsub (G.ball_convex p.1 hr0 hr p.1 (Metric.mem_ball_self hr0) q.1 hq t)⟩
    calc dist p.1 q.1 = dist q.1 p.1 := dist_comm _ _
      _ < r := Metric.mem_ball.mp hq
      _ < G.R_max := lt_of_le_of_lt hr (half_lt_self G.hR_max)
  have hS_open : IsOpen S := by
    rw [isOpen_iff_forall_mem_open]
    intro p ⟨cp⟩
    obtain ⟨r, hr0, hr, hsub⟩ := hstep_ball p
    refine ⟨Subtype.val ⁻¹' Metric.ball p.1 r, fun q hq => ?_,
      Metric.isOpen_ball.preimage continuous_subtypeVal, Metric.mem_ball_self hr0⟩
    obtain ⟨cpq⟩ := hconn_step hr0 hr hsub hq
    exact ⟨cp.append cpq⟩
  have hSc_open : IsOpen Sᶜ := by
    rw [isOpen_iff_forall_mem_open]
    intro p hp
    obtain ⟨r, hr0, hr, hsub⟩ := hstep_ball p
    refine ⟨Subtype.val ⁻¹' Metric.ball p.1 r, fun q hq ⟨cq⟩ => hp ?_,
      Metric.isOpen_ball.preimage continuous_subtypeVal, Metric.mem_ball_self hr0⟩
    obtain ⟨cpq⟩ := hconn_step hr0 hr hsub hq
    exact ⟨cq.append (cpq.reverse hsymm)⟩
  haveI : ConnectedSpace { p : X // p ∈ U } := isConnected_iff_connectedSpace.mp hU_conn
  have hclopen : IsClopen S := ⟨isOpen_compl_iff.mp hSc_open, hS_open⟩
  have hS_univ : S = Set.univ := by
    rcases isClopen_iff.mp hclopen with hbot | htop
    · exfalso
      have hxS : (⟨x, hx⟩ : { p : X // p ∈ U }) ∈ S := ⟨GeoChain.refl x⟩
      rw [hbot] at hxS; exact hxS
    · exact htop
  have hyS : (⟨y, hy⟩ : { p : X // p ∈ U }) ∈ S := by rw [hS_univ]; trivial
  exact hyS

/-- Connected open domain in `(X, G)` equipped with its intrinsic piecewise-geodesic path metric. -/
structure OpenDomain (G : GeodesicAmbient X) where
  U : Set X
  isOpen_U : IsOpen U
  isConnected_U : IsConnected U
  segSymm : SegSymm G
  segSubseg : SegSubseg G

/-- Type synonym for `{ x : X // x ∈ D.U }` carrying the intrinsic path metric `d_U`. -/
structure PathMetric {G : GeodesicAmbient X} (D : OpenDomain G) where
  val : X
  mem : val ∈ D.U

namespace PathMetric

variable {G : GeodesicAmbient X} {D : OpenDomain G}

@[ext] lemma ext {x y : PathMetric D} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

noncomputable def pdist (x y : PathMetric D) : ℝ :=
  sInf { l : ℝ | ∃ c : GeoChain G D.U x.val y.val, c.len = l }

lemma pdist_nonempty (x y : PathMetric D) :
    { l : ℝ | ∃ c : GeoChain G D.U x.val y.val, c.len = l }.Nonempty := by
  obtain ⟨c⟩ := exists_geoChain G D.segSymm D.isOpen_U D.isConnected_U x.mem y.mem
  exact ⟨c.len, c, rfl⟩

lemma pdist_bddBelow (x y : PathMetric D) :
    BddBelow { l : ℝ | ∃ c : GeoChain G D.U x.val y.val, c.len = l } :=
  ⟨0, by rintro _ ⟨c, rfl⟩; exact c.len_nonneg⟩

lemma pdist_le_len {x y : PathMetric D} (c : GeoChain G D.U x.val y.val) :
    pdist x y ≤ c.len :=
  csInf_le (pdist_bddBelow x y) ⟨c, rfl⟩

lemma dist_val_le_pdist (x y : PathMetric D) : dist x.val y.val ≤ pdist x y :=
  le_csInf (pdist_nonempty x y) (by rintro _ ⟨c, rfl⟩; exact c.dist_le_len)

lemma exists_chain_lt {x y : PathMetric D} {ε : ℝ} (hε : 0 < ε) :
    ∃ c : GeoChain G D.U x.val y.val, c.len < pdist x y + ε := by
  obtain ⟨l, ⟨c, rfl⟩, hlt⟩ := Real.lt_sInf_add_pos (pdist_nonempty x y) hε
  exact ⟨c, hlt⟩

lemma pdist_self (x : PathMetric D) : pdist x x = 0 :=
  le_antisymm (by simpa using pdist_le_len (x := x) (y := x) (GeoChain.refl x.val))
    (by linarith [dist_val_le_pdist x x, dist_self x.val])

lemma pdist_comm (x y : PathMetric D) : pdist x y = pdist y x := by
  apply le_antisymm
  · refine le_csInf (pdist_nonempty y x) ?_
    rintro _ ⟨c, rfl⟩
    rw [← c.len_reverse D.segSymm]
    exact pdist_le_len (c.reverse D.segSymm)
  · refine le_csInf (pdist_nonempty x y) ?_
    rintro _ ⟨c, rfl⟩
    rw [← c.len_reverse D.segSymm]
    exact pdist_le_len (c.reverse D.segSymm)

lemma pdist_triangle (x y z : PathMetric D) : pdist x z ≤ pdist x y + pdist y z := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨c₁, hc₁⟩ := exists_chain_lt (x := x) (y := y) (half_pos hε)
  obtain ⟨c₂, hc₂⟩ := exists_chain_lt (x := y) (y := z) (half_pos hε)
  have hle := pdist_le_len (x := x) (y := z) (c₁.append c₂)
  rw [GeoChain.len_append] at hle
  linarith

lemma eq_of_pdist_eq_zero {x y : PathMetric D} (h : pdist x y = 0) : x = y := by
  have h0 : dist x.val y.val ≤ 0 := h ▸ dist_val_le_pdist x y
  exact ext (eq_of_dist_eq_zero (le_antisymm h0 dist_nonneg))

noncomputable instance instMetricSpace (D : OpenDomain G) : MetricSpace (PathMetric D) where
  dist := pdist
  dist_self := pdist_self
  dist_comm := pdist_comm
  dist_triangle := pdist_triangle
  eq_of_dist_eq_zero := eq_of_pdist_eq_zero

lemma dist_val_le (x y : PathMetric D) : dist x.val y.val ≤ dist x y :=
  dist_val_le_pdist x y

lemma lipschitzWith_val (D : OpenDomain G) : LipschitzWith 1 (PathMetric.val : PathMetric D → X) :=
  LipschitzWith.of_dist_le_mul fun x y => by simpa using dist_val_le x y

/-- Exact equality `d_U = dist_X` on any convex open ball `B_X(x₀, r) ⊆ D.U` (`r ≤ G.R_max / 2`). -/
lemma dist_eq_on_ball {x₀ : X} {r : ℝ} (hr0 : 0 < r) (hr : r ≤ G.R_max / 2)
    (hsub : Metric.ball x₀ r ⊆ D.U) {x y : PathMetric D}
    (hx : x.val ∈ Metric.ball x₀ r) (hy : y.val ∈ Metric.ball x₀ r) :
    dist x y = dist x.val y.val := by
  apply le_antisymm _ (dist_val_le x y)
  have hlt : dist x.val y.val < G.R_max := by
    calc dist x.val y.val ≤ dist x.val x₀ + dist x₀ y.val := dist_triangle _ _ _
      _ = dist x.val x₀ + dist y.val x₀ := by rw [dist_comm x₀ y.val]
      _ < r + r := add_lt_add (Metric.mem_ball.mp hx) (Metric.mem_ball.mp hy)
      _ ≤ G.R_max := by linarith
  have hseg : ∀ t : Set.Icc (0 : ℝ) 1, G.seg x.val y.val t ∈ D.U :=
    fun t => hsub (G.ball_convex x₀ hr0 hr x.val hx y.val hy t)
  change pdist x y ≤ dist x.val y.val
  simpa using pdist_le_len (x := x) (y := y) (GeoChain.single hlt hseg)

/-- Lifting a continuous map into `D.U` gives a continuous map into `PathMetric D`. -/
lemma continuous_mk_of_continuous {Y : Type*} [TopologicalSpace Y] {f : Y → X}
    (hf : Continuous f) (hmem : ∀ y, f y ∈ D.U) :
    Continuous (fun y : Y => (⟨f y, hmem y⟩ : PathMetric D)) := by
  rw [continuous_iff_continuousAt]
  intro y₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r₀, hr₀, hsub⟩ := Metric.isOpen_iff.mp D.isOpen_U (f y₀) (hmem y₀)
  set r := min (min r₀ (G.R_max / 2)) ε
  have hr : 0 < r := lt_min (lt_min hr₀ (half_pos G.hR_max)) hε
  have hball_sub : Metric.ball (f y₀) r ⊆ D.U :=
    (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))).trans hsub
  have hr_le : r ≤ G.R_max / 2 := (min_le_left _ _).trans (min_le_right _ _)
  filter_upwards [hf.continuousAt.preimage_mem_nhds
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))] with y hy
  have hy' : (⟨f y, hmem y⟩ : PathMetric D).val ∈ Metric.ball (f y₀) r := hy
  rw [dist_eq_on_ball hr hr_le hball_sub hy' (Metric.mem_ball_self hr)]
  exact lt_of_lt_of_le (Metric.mem_ball.mp hy) (min_le_right _ _)

/-- Canonical homeomorphism `PathMetric D ≃ₜ { x : X // x ∈ D.U }`. -/
def toSubtypeHomeo (D : OpenDomain G) : PathMetric D ≃ₜ { x : X // x ∈ D.U } where
  toFun x := ⟨x.val, x.mem⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (lipschitzWith_val D).continuous.subtype_mk _
  continuous_invFun := continuous_mk_of_continuous continuous_subtypeVal (fun x => x.2)

instance instConnectedSpace (D : OpenDomain G) : ConnectedSpace (PathMetric D) := by
  haveI : ConnectedSpace { x : X // x ∈ D.U } := isConnected_iff_connectedSpace.mp D.isConnected_U
  refine connectedSpace_iff_univ.mpr ?_
  rw [← (toSubtypeHomeo D).symm.range_coe]
  exact isConnected_range (toSubtypeHomeo D).symm.continuous

/-- Every geodesic segment in `D.U` gives a `Path` in `PathMetric D` whose `eVariationOn`
    equals `ENNReal.ofReal (dist x.val y.val)`. -/
lemma exists_path_of_segment {x y : PathMetric D} (hlt : dist x.val y.val < G.R_max)
    (hmem : ∀ t : Set.Icc (0 : ℝ) 1, G.seg x.val y.val t ∈ D.U) :
    ∃ γ : Path x y,
      eVariationOn (fun t : ℝ => γ.extend t) (Icc 0 1) ≤ ENNReal.ofReal (dist x.val y.val) := by
  let γ : Path x y :=
    { toFun := fun t => ⟨G.seg x.val y.val t, hmem t⟩
      continuous_toFun := continuous_mk_of_continuous (G.seg_continuous x.val y.val hlt) hmem
      source' := ext (G.seg_zero x.val y.val hlt)
      target' := ext (G.seg_one x.val y.val hlt) }
  refine ⟨γ, ?_⟩
  have hdist_seg : ∀ s t : Set.Icc (0 : ℝ) 1, s ≤ t →
      dist (γ s) (γ t) ≤ dist (G.seg x.val y.val s) (G.seg x.val y.val t) := by
    intro s t hst
    have hadd := G.seg_add_dist x.val y.val hlt s t hst
    have hst_lt : dist (G.seg x.val y.val s) (G.seg x.val y.val t) < G.R_max := by
      linarith [dist_nonneg (x := x.val) (y := G.seg x.val y.val s),
        dist_nonneg (x := G.seg x.val y.val t) (y := y.val)]
    have hst_mem : ∀ u : Set.Icc (0 : ℝ) 1,
        G.seg (G.seg x.val y.val s) (G.seg x.val y.val t) u ∈ D.U := fun u => by
      obtain ⟨w, _, _, hw⟩ := D.segSubseg x.val y.val hlt s t hst u
      rw [hw]; exact hmem w
    have hle := pdist_le_len (x := γ s) (y := γ t) (GeoChain.single hst_lt hst_mem)
    rw [GeoChain.len_single] at hle
    exact hle
  rw [eVariationOn]
  refine iSup_le fun ⟨m, u, hu_mono, hu_mem⟩ => ?_
  have hterm : ∀ i : ℕ,
      edist (γ.extend (u (i + 1))) (γ.extend (u i)) ≤
        ENNReal.ofReal (dist x.val (G.seg x.val y.val ⟨u (i + 1), hu_mem (i + 1)⟩) -
          dist x.val (G.seg x.val y.val ⟨u i, hu_mem i⟩)) := by
    intro i
    have hle : (⟨u i, hu_mem i⟩ : Set.Icc (0 : ℝ) 1) ≤ ⟨u (i + 1), hu_mem (i + 1)⟩ :=
      hu_mono (Nat.le_succ i)
    have he1 : γ.extend (u (i + 1)) = γ ⟨u (i + 1), hu_mem (i + 1)⟩ :=
      γ.extend_extends' ⟨u (i + 1), hu_mem (i + 1)⟩
    have he0 : γ.extend (u i) = γ ⟨u i, hu_mem i⟩ :=
      γ.extend_extends' ⟨u i, hu_mem i⟩
    rw [he1, he0, edist_comm, edist_dist]
    apply ENNReal.ofReal_le_ofReal
    have h1 := hdist_seg ⟨u i, hu_mem i⟩ ⟨u (i + 1), hu_mem (i + 1)⟩ hle
    have hadd := G.seg_add_dist x.val y.val hlt ⟨u i, hu_mem i⟩ ⟨u (i + 1), hu_mem (i + 1)⟩ hle
    have hadd2 := G.seg_add_dist x.val y.val hlt ⟨u (i + 1), hu_mem (i + 1)⟩ 1 (hu_mem (i + 1)).2
    rw [G.seg_one x.val y.val hlt, dist_self, add_zero] at hadd2
    linarith
  have hsum_le : ∑ i ∈ Finset.range m, edist (γ.extend (u (i + 1))) (γ.extend (u i)) ≤
      ENNReal.ofReal (∑ i ∈ Finset.range m,
        (dist x.val (G.seg x.val y.val ⟨u (i + 1), hu_mem (i + 1)⟩) -
          dist x.val (G.seg x.val y.val ⟨u i, hu_mem i⟩))) := by
    rw [ENNReal.ofReal_sum_of_nonneg]
    · exact Finset.sum_le_sum fun i _ => hterm i
    · intro i _
      have hle : (⟨u i, hu_mem i⟩ : Set.Icc (0 : ℝ) 1) ≤ ⟨u (i + 1), hu_mem (i + 1)⟩ :=
        hu_mono (Nat.le_succ i)
      have hadd := G.seg_add_dist x.val y.val hlt ⟨u i, hu_mem i⟩ ⟨u (i + 1), hu_mem (i + 1)⟩ hle
      have hadd2 := G.seg_add_dist x.val y.val hlt ⟨u (i + 1), hu_mem (i + 1)⟩ 1 (hu_mem (i + 1)).2
      rw [G.seg_one x.val y.val hlt, dist_self, add_zero] at hadd2
      linarith [dist_nonneg (x := G.seg x.val y.val ⟨u i, hu_mem i⟩)
        (y := G.seg x.val y.val ⟨u (i + 1), hu_mem (i + 1)⟩)]
  refine hsum_le.trans (ENNReal.ofReal_le_ofReal ?_)
  let f : ℕ → ℝ := fun k => dist x.val (G.seg x.val y.val ⟨u k, hu_mem k⟩)
  have htele : ∑ i ∈ Finset.range m, (f (i + 1) - f i) = f m - f 0 :=
    Finset.sum_range_sub f m
  have hle_last : f m ≤ dist x.val y.val := by
    have hadd := G.seg_add_dist x.val y.val hlt ⟨u m, hu_mem m⟩ 1 (hu_mem m).2
    rw [G.seg_one x.val y.val hlt, dist_self, add_zero] at hadd
    linarith [dist_nonneg (x := G.seg x.val y.val ⟨u m, hu_mem m⟩) (y := y.val)]
  have hnn0 : 0 ≤ f 0 := dist_nonneg
  change ∑ i ∈ Finset.range m, (f (i + 1) - f i) ≤ dist x.val y.val
  rw [htele]; linarith

/-- Helper: `eVariationOn` of `γ₁.trans γ₂` is at most the sum of the two variations. -/
lemma eVariationOn_path_trans_le {Y : Type*} [MetricSpace Y] {a b c : Y}
    (γ₁ : Path a b) (γ₂ : Path b c) :
    eVariationOn (fun t : ℝ => (γ₁.trans γ₂).extend t) (Icc 0 1) ≤
      eVariationOn (fun t : ℝ => γ₁.extend t) (Icc 0 1) +
      eVariationOn (fun t : ℝ => γ₂.extend t) (Icc 0 1) := by
  let f : ℝ → Y := fun t => (γ₁.trans γ₂).extend t
  have hsplit : eVariationOn f (Icc (0 : ℝ) 1) =
      eVariationOn f (Icc 0 (1 / 2)) + eVariationOn f (Icc (1 / 2) 1) := by
    rw [← Set.Icc_union_Icc_eq_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    exact eVariationOn.union f (isGreatest_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2))
      (isLeast_Icc (by norm_num : (1 / 2 : ℝ) ≤ 1))
  rw [hsplit]
  have h1 : eVariationOn f (Icc 0 (1 / 2)) = eVariationOn (fun t : ℝ => γ₁.extend t) (Icc 0 1) := by
    have heq : EqOn f (fun s => γ₁.extend (2 * s)) (Icc 0 (1 / 2)) := by
      intro s hs
      have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans (by norm_num)⟩
      have h2sI : 2 * s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      dsimp only [f]
      have he1 : (γ₁.trans γ₂).extend s = (γ₁.trans γ₂) ⟨s, hsI⟩ :=
        (γ₁.trans γ₂).extend_extends' ⟨s, hsI⟩
      have he2 : γ₁.extend (2 * s) = γ₁ ⟨2 * s, h2sI⟩ :=
        γ₁.extend_extends' ⟨2 * s, h2sI⟩
      rw [he1, he2, Path.trans_apply]
      simp only [hs.2, ↓reduceDIte]
    rw [eVariationOn.congr heq]
    have hcomp := eVariationOn.comp_eq_of_monotoneOn (fun t => γ₁.extend t)
      (fun s : ℝ => 2 * s) (t := Icc 0 (1 / 2)) (fun x _ y _ hxy => by linarith)
    have him : (fun s : ℝ => 2 * s) '' Icc 0 (1 / 2) = Icc 0 1 := by
      ext y; simp only [Set.mem_image, Set.mem_Icc]
      constructor
      · rintro ⟨s, ⟨h0, h1⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
      · rintro ⟨h0, h1⟩; exact ⟨y / 2, ⟨by linarith, by linarith⟩, by ring⟩
    rw [him] at hcomp; exact hcomp
  have h2 : eVariationOn f (Icc (1 / 2) 1) = eVariationOn (fun t : ℝ => γ₂.extend t) (Icc 0 1) := by
    have heq : EqOn f (fun s => γ₂.extend (2 * s - 1)) (Icc (1 / 2) 1) := by
      intro s hs
      have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans hs.1, hs.2⟩
      have h2sI : 2 * s - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      dsimp only [f]
      have he1 : (γ₁.trans γ₂).extend s = (γ₁.trans γ₂) ⟨s, hsI⟩ :=
        (γ₁.trans γ₂).extend_extends' ⟨s, hsI⟩
      have he2 : γ₂.extend (2 * s - 1) = γ₂ ⟨2 * s - 1, h2sI⟩ :=
        γ₂.extend_extends' ⟨2 * s - 1, h2sI⟩
      rw [he1, he2, Path.trans_apply]
      split_ifs with hle
      · have hs_eq : s = 1 / 2 := le_antisymm hle hs.1
        subst hs_eq
        have harg1 : (⟨2 * (1 / 2 : ℝ), by norm_num, by norm_num⟩ : Set.Icc (0 : ℝ) 1) = 1 := by ext; norm_num
        have harg2 : (⟨2 * (1 / 2 : ℝ) - 1, by norm_num, by norm_num⟩ : Set.Icc (0 : ℝ) 1) = 0 := by ext; norm_num
        change γ₁ ⟨2 * (1 / 2 : ℝ), by norm_num, by norm_num⟩ =
          γ₂ ⟨2 * (1 / 2 : ℝ) - 1, by norm_num, by norm_num⟩
        rw [harg1, harg2, γ₁.target, γ₂.source]
      · rfl
    rw [eVariationOn.congr heq]
    have hcomp := eVariationOn.comp_eq_of_monotoneOn (fun t => γ₂.extend t)
      (fun s : ℝ => 2 * s - 1) (t := Icc (1 / 2) 1) (fun x _ y _ hxy => by linarith)
    have him : (fun s : ℝ => 2 * s - 1) '' Icc (1 / 2) 1 = Icc 0 1 := by
      ext y; simp only [Set.mem_image, Set.mem_Icc]
      constructor
      · rintro ⟨s, ⟨h0, h1⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
      · rintro ⟨h0, h1⟩; exact ⟨(y + 1) / 2, ⟨by linarith, by linarith⟩, by ring⟩
    rw [him] at hcomp; exact hcomp
  rw [h1, h2]

/-- Every `GeoChain G D.U x.val y.val` realizes a continuous `Path x y` in `PathMetric D`
    with `eVariationOn ≤ ENNReal.ofReal c.len`. -/
lemma exists_path_of_chain {x y : PathMetric D} (c : GeoChain G D.U x.val y.val) :
    ∃ γ : Path x y,
      eVariationOn (fun t : ℝ => γ.extend t) (Icc 0 1) ≤ ENNReal.ofReal c.len := by
  rcases c with ⟨n, pt, hstart, hend, hlt, hmem⟩
  revert x y pt hstart hend hlt hmem
  induction n with
  | zero =>
    intro x y pt hstart hend _ _
    have hxy : x = y := ext (hstart.symm.trans hend)
    subst hxy
    refine ⟨Path.refl x, ?_⟩
    have hconst : (fun t : ℝ => (Path.refl x).extend t) = fun _ => x := by
      funext t; rfl
    have h0 : eVariationOn (fun t : ℝ => (Path.refl x).extend t) (Icc 0 1) = 0 := by
      rw [hconst, eVariationOn]
      exact le_antisymm (iSup_le fun ⟨m, u, _, _⟩ => by simp) zero_le
    change eVariationOn (fun t : ℝ => (Path.refl x).extend t) (Icc 0 1) ≤ _
    rw [h0]; exact zero_le
  | succ n ih =>
    intro x y pt hstart hend hlt hmem
    have hmid_mem : pt (Fin.last n).castSucc ∈ D.U := by
      have h := hmem (Fin.last n) 0
      rw [G.seg_zero _ _ (hlt (Fin.last n))] at h
      exact h
    let z : PathMetric D := ⟨pt (Fin.last n).castSucc, hmid_mem⟩
    obtain ⟨γ₁, hγ₁⟩ := ih (x := x) (y := z) (fun i => pt i.castSucc) hstart rfl
      (fun i => hlt i.castSucc) (fun i => hmem i.castSucc)
    have hlast_lt : dist z.val y.val < G.R_max := by
      have h := hlt (Fin.last n)
      rwa [show (Fin.last n).succ = Fin.last (n + 1) from rfl, hend] at h
    have hlast_mem : ∀ t : Set.Icc (0 : ℝ) 1, G.seg z.val y.val t ∈ D.U := fun t => by
      have h := hmem (Fin.last n) t
      rwa [show (Fin.last n).succ = Fin.last (n + 1) from rfl, hend] at h
    obtain ⟨γ₂, hγ₂⟩ := exists_path_of_segment hlast_lt hlast_mem
    refine ⟨γ₁.trans γ₂, ?_⟩
    let c_full : GeoChain G D.U x.val y.val := ⟨n + 1, pt, hstart, hend, hlt, hmem⟩
    let c_pre : GeoChain G D.U x.val z.val :=
      ⟨n, fun i => pt i.castSucc, hstart, rfl, fun i => hlt i.castSucc, fun i => hmem i.castSucc⟩
    have hlen_eq : c_full.len = c_pre.len + dist z.val y.val := by
      unfold GeoChain.len
      rw [Fin.sum_univ_castSucc]
      congr 1
      change dist (pt (Fin.last n).castSucc) (pt (Fin.last (n + 1))) = dist z.val y.val
      rw [hend]
    change eVariationOn (fun t : ℝ => (γ₁.trans γ₂).extend t) (Icc 0 1) ≤ ENNReal.ofReal c_full.len
    rw [hlen_eq, ENNReal.ofReal_add c_pre.len_nonneg dist_nonneg]
    exact (eVariationOn_path_trans_le γ₁ γ₂).trans (add_le_add hγ₁ hγ₂)

end PathMetric

/-! ## Section 3: Metric Completion `PathCompletion D` and Abstract Cone-Chart Extension -/

/-- Intrinsic metric completion `Û = Completion (PathMetric D)`. -/
abbrev PathCompletion {G : GeodesicAmbient X} (D : OpenDomain G) :=
  UniformSpace.Completion (PathMetric D)

namespace PathCompletion

variable {G : GeodesicAmbient X} {D : OpenDomain G}

/-- Canonical dense isometric embedding `U ↪ Û`. -/
noncomputable def ofPt (x : PathMetric D) : PathCompletion D :=
  (x : PathCompletion D)

lemma isometry_ofPt (D : OpenDomain G) : Isometry (ofPt : PathMetric D → PathCompletion D) :=
  isometry_iff_dist_eq.mpr UniformSpace.Completion.dist_eq

lemma denseRange_ofPt (D : OpenDomain G) : DenseRange (ofPt : PathMetric D → PathCompletion D) :=
  UniformSpace.Completion.denseRange_coe

/-- Unique 1-Lipschitz ambient projection `π_amb : Û → X` extending `PathMetric.val`. -/
noncomputable def proj (D : OpenDomain G) : PathCompletion D → X :=
  UniformSpace.Completion.extension (PathMetric.val : PathMetric D → X)

@[simp] lemma proj_ofPt (x : PathMetric D) : proj D (ofPt x) = x.val :=
  UniformSpace.Completion.extension_coe (PathMetric.lipschitzWith_val D).uniformContinuous x

lemma lipschitzWith_proj (D : OpenDomain G) : LipschitzWith 1 (proj D) := by
  refine LipschitzWith.of_dist_le_mul fun p q => ?_
  simp only [NNReal.coe_one, one_mul]
  have hcont : Continuous (fun z : PathCompletion D × PathCompletion D =>
      dist (proj D z.1) (proj D z.2)) :=
    (UniformSpace.Completion.continuous_extension.comp continuous_fst).dist
      (UniformSpace.Completion.continuous_extension.comp continuous_snd)
  have hcont2 : Continuous (fun z : PathCompletion D × PathCompletion D => dist z.1 z.2) :=
    continuous_fst.dist continuous_snd
  have hclosed : IsClosed { z : PathCompletion D × PathCompletion D |
      dist (proj D z.1) (proj D z.2) ≤ dist z.1 z.2 } :=
    isClosed_le hcont hcont2
  have hdense : DenseRange (fun z : PathMetric D × PathMetric D => (ofPt z.1, ofPt z.2)) :=
    (denseRange_ofPt D).prodMap (denseRange_ofPt D)
  have hsub : Set.range (fun z : PathMetric D × PathMetric D => (ofPt z.1, ofPt z.2)) ⊆
      { z : PathCompletion D × PathCompletion D | dist (proj D z.1) (proj D z.2) ≤ dist z.1 z.2 } := by
    rintro _ ⟨⟨x, y⟩, rfl⟩
    simp only [Set.mem_ofPred_eq, proj_ofPt, (isometry_ofPt D).dist_eq]
    exact PathMetric.dist_val_le x y
  have huniv : Set.univ ⊆ { z : PathCompletion D × PathCompletion D |
      dist (proj D z.1) (proj D z.2) ≤ dist z.1 z.2 } := by
    rw [← hdense.closure_eq]
    exact hclosed.closure_subset_iff.mpr hsub
  exact huniv (Set.mem_univ (p, q))

lemma dist_proj_le (p q : PathCompletion D) : dist (proj D p) (proj D q) ≤ dist p q := by
  simpa using (lipschitzWith_proj D).dist_le_mul p q

lemma continuous_proj (D : OpenDomain G) : Continuous (proj D) :=
  (lipschitzWith_proj D).continuous

/-- Intrinsic boundary `∂Û = Û \ range(ofPt)`. -/
noncomputable def bdry (D : OpenDomain G) : Set (PathCompletion D) :=
  (Set.range (ofPt : PathMetric D → PathCompletion D))ᶜ

/-- Crucial characterization: `range(ofPt) = proj ⁻¹' D.U` (so `U` is open in `Û` and `∂Û` is closed!). -/
lemma range_ofPt_eq_preimage (D : OpenDomain G) :
    Set.range (ofPt : PathMetric D → PathCompletion D) = proj D ⁻¹' D.U := by
  ext p
  constructor
  · rintro ⟨x, rfl⟩; simp [x.mem]
  · intro hpU
    obtain ⟨r₀, hr₀, hsub⟩ := Metric.isOpen_iff.mp D.isOpen_U (proj D p) hpU
    set r := min r₀ (G.R_max / 2)
    have hr : 0 < r := lt_min hr₀ (half_pos G.hR_max)
    have hr_le : r ≤ G.R_max / 2 := min_le_right _ _
    have hball_sub : Metric.ball (proj D p) r ⊆ D.U :=
      (Metric.ball_subset_ball (min_le_left _ _)).trans hsub
    let x₀ : PathMetric D := ⟨proj D p, hpU⟩
    refine ⟨x₀, ?_⟩
    apply eq_of_dist_eq_zero
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) dist_nonneg
    rw [zero_add]
    set δ := min r (ε / 2)
    have hδ : 0 < δ := lt_min hr (half_pos hε)
    obtain ⟨_, ⟨y, rfl⟩, hy⟩ := Metric.mem_closure_iff.mp ((denseRange_ofPt D) p) δ hδ
    have hy_ball : y.val ∈ Metric.ball (proj D p) r := by
      rw [Metric.mem_ball]
      calc dist y.val (proj D p) = dist (proj D (ofPt y)) (proj D p) := by rw [proj_ofPt]
        _ ≤ dist (ofPt y) p := dist_proj_le _ _
        _ = dist p (ofPt y) := dist_comm _ _
        _ < δ := hy
        _ ≤ r := min_le_left _ _
    have h1 : dist (ofPt x₀) (ofPt y) = dist x₀.val y.val := by
      rw [(isometry_ofPt D).dist_eq, PathMetric.dist_eq_on_ball hr hr_le hball_sub
        (Metric.mem_ball_self hr) hy_ball]
    have h2 : dist x₀.val y.val < δ := by
      calc dist x₀.val y.val = dist (proj D p) (proj D (ofPt y)) := by rw [proj_ofPt]
        _ ≤ dist p (ofPt y) := dist_proj_le _ _
        _ < δ := hy
    calc dist (ofPt x₀) p ≤ dist (ofPt x₀) (ofPt y) + dist (ofPt y) p := dist_triangle _ _ _
      _ = dist x₀.val y.val + dist p (ofPt y) := by rw [h1, dist_comm (ofPt y) p]
      _ ≤ δ + δ := by linarith
      _ ≤ ε / 2 + ε / 2 := add_le_add (min_le_right _ _) (min_le_right _ _)
      _ = ε := by ring

lemma isOpen_range_ofPt (D : OpenDomain G) :
    IsOpen (Set.range (ofPt : PathMetric D → PathCompletion D)) := by
  rw [range_ofPt_eq_preimage]; exact D.isOpen_U.preimage (continuous_proj D)

lemma isClosed_bdry (D : OpenDomain G) : IsClosed (bdry D) :=
  (isOpen_range_ofPt D).isClosed_compl

lemma proj_mem_closure (D : OpenDomain G) (p : PathCompletion D) : proj D p ∈ closure D.U := by
  have h : p ∈ closure (Set.range (ofPt : PathMetric D → PathCompletion D)) := (denseRange_ofPt D) p
  have h1 := image_closure_subset_closure_image (continuous_proj D) ⟨p, h, rfl⟩
  have h2 : proj D '' Set.range (ofPt : PathMetric D → PathCompletion D) ⊆ D.U := by
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩; rw [proj_ofPt]; exact x.mem
  exact closure_mono h2 h1

lemma proj_mem_frontier_of_mem_bdry (D : OpenDomain G) {p : PathCompletion D} (hp : p ∈ bdry D) :
    proj D p ∈ frontier D.U := by
  refine ⟨proj_mem_closure D p, ?_⟩
  rw [D.isOpen_U.interior_eq]
  intro hpU
  exact hp ((range_ofPt_eq_preimage D).symm ▸ hpU)

instance instConnectedSpace (D : OpenDomain G) : ConnectedSpace (PathCompletion D) := by
  refine connectedSpace_iff_univ.mpr ?_
  rw [← (denseRange_ofPt D).closure_eq]
  exact (isConnected_range (isometry_ofPt D).continuous).closure

lemma isConnected_compl_bdry (D : OpenDomain G) : IsConnected (bdry D)ᶜ := by
  simpa [bdry] using isConnected_range (isometry_ofPt D).continuous

lemma dense_compl_bdry (D : OpenDomain G) : Dense (bdry D)ᶜ := by
  rw [bdry, compl_compl]; exact denseRange_ofPt D

/-- `(PathCompletion D, bdry D)` is a regular length space! -/
theorem isRegularLengthSpace_bdry (D : OpenDomain G) :
    IsRegularLengthSpace (PathCompletion D) (bdry D) := by
  rintro ⟨p, hp⟩ ⟨q, hq⟩ ε hε
  have hp' : p ∈ Set.range (ofPt : PathMetric D → PathCompletion D) := by simpa [bdry] using hp
  have hq' : q ∈ Set.range (ofPt : PathMetric D → PathCompletion D) := by simpa [bdry] using hq
  rcases hp' with ⟨x, rfl⟩
  rcases hq' with ⟨y, rfl⟩
  obtain ⟨c, hc⟩ := PathMetric.exists_chain_lt (x := x) (y := y) hε
  obtain ⟨γ₀, hγ₀⟩ := PathMetric.exists_path_of_chain c
  let γ : Path (⟨ofPt x, hp⟩ : { z : PathCompletion D // z ∉ bdry D }) ⟨ofPt y, hq⟩ :=
    { toFun := fun t => ⟨ofPt (γ₀ t), fun h => h ⟨γ₀ t, rfl⟩⟩
      continuous_toFun := ((isometry_ofPt D).continuous.comp γ₀.continuous).subtype_mk _
      source' := Subtype.ext (by simp [γ₀.source])
      target' := Subtype.ext (by simp [γ₀.target]) }
  refine ⟨γ, ?_⟩
  have heq : (fun t : ℝ => (γ.extend t).1) = ofPt ∘ (fun t : ℝ => γ₀.extend t) := rfl
  rw [heq]
  have hvar_eq : eVariationOn ((ofPt : PathMetric D → PathCompletion D) ∘ fun t : ℝ => γ₀.extend t) (Icc 0 1) =
      eVariationOn (fun t : ℝ => γ₀.extend t) (Icc 0 1) := by
    simp only [eVariationOn, Function.comp_apply, (isometry_ofPt D).edist_eq]
  have hlt : ENNReal.ofReal c.len < ENNReal.ofReal (dist (ofPt x) (ofPt y) + ε) := by
    rw [(isometry_ofPt D).dist_eq]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [dist_nonneg (x := x) (y := y)])).mpr hc
  rw [hvar_eq]
  exact lt_of_le_of_lt hγ₀ hlt

/-- Transfer `IsRegularLengthSpace` from `bdry D` to `bdry D \ B_reg` whenever every point of
    `B_reg` can be connected to a nearby point of `U` by a short path in `U ∪ B_reg`. -/
theorem isRegularLengthSpace_diff_reg (D : OpenDomain G) {B_reg : Set (PathCompletion D)}
    (happroach : ∀ (p : PathCompletion D) (hp : p ∈ B_reg), ∀ ε > 0,
      ∃ (x : PathMetric D)
        (γ : Path (⟨p, fun h => h.2 hp⟩ : { z : PathCompletion D // z ∉ bdry D \ B_reg })
                  ⟨ofPt x, fun h => h.1 ⟨x, rfl⟩⟩),
        eVariationOn (fun t : ℝ => (γ.extend t).1) (Icc 0 1) < ENNReal.ofReal ε ∧
        dist p (ofPt x) < ε) :
    IsRegularLengthSpace (PathCompletion D) (bdry D \ B_reg) := by
  let Sigma := bdry D \ B_reg
  let mkLift : ∀ {a b : { z : PathCompletion D // z ∉ bdry D }}, Path a b →
      Path (⟨a.1, fun h => a.2 h.1⟩ : { z : PathCompletion D // z ∉ Sigma })
           ⟨b.1, fun h => b.2 h.1⟩ := fun {a b} γ =>
    { toFun := fun t => ⟨(γ t).1, fun h => (γ t).2 h.1⟩
      continuous_toFun := (continuous_subtypeVal.comp γ.continuous).subtype_mk _
      source' := Subtype.ext (congrArg (Subtype.val : { z : PathCompletion D // z ∉ bdry D } → _) γ.source)
      target' := Subtype.ext (congrArg (Subtype.val : { z : PathCompletion D // z ∉ bdry D } → _) γ.target) }
  have hlift : ∀ {a b : { z : PathCompletion D // z ∉ bdry D }} (γ : Path a b),
      eVariationOn (fun t : ℝ => ((mkLift γ).extend t).1) (Icc 0 1) =
        eVariationOn (fun t : ℝ => (γ.extend t).1) (Icc 0 1) := fun γ =>
    eVariationOn.congr fun t ht => by
      have he1 := (mkLift γ).extend_extends' ⟨t, ht⟩
      have he2 := γ.extend_extends' ⟨t, ht⟩
      change ((mkLift γ).extend t).1 = (γ.extend t).1
      rw [he1, he2]; rfl
  have hconn_to_U : ∀ (z : { p : PathCompletion D // p ∉ Sigma }) (δ : ℝ), 0 < δ →
      ∃ (x : PathMetric D) (γ : Path z ⟨ofPt x, fun h => h.1 ⟨x, rfl⟩⟩),
        eVariationOn (fun t : ℝ => (γ.extend t).1) (Icc 0 1) < ENNReal.ofReal δ ∧
        dist z.1 (ofPt x) < δ := by
    intro z δ hδ
    by_cases hzB : z.1 ∈ bdry D
    · have hzreg : z.1 ∈ B_reg := by
        by_contra hnr; exact z.2 ⟨hzB, hnr⟩
      obtain ⟨x, γ, hvar, hd⟩ := happroach z.1 hzreg δ hδ
      exact ⟨x, γ, hvar, hd⟩
    · obtain ⟨x, hx⟩ : z.1 ∈ Set.range (ofPt : PathMetric D → PathCompletion D) := by
        simpa [bdry] using hzB
      have hz_eq : z = ⟨ofPt x, fun h => h.1 ⟨x, rfl⟩⟩ := Subtype.ext hx.symm
      refine ⟨x, (Path.refl z).cast rfl hz_eq.symm, ?_, by rw [← hx, dist_self]; exact hδ⟩
      have hconst : (fun t : ℝ => (((Path.refl z).cast rfl hz_eq.symm).extend t).1) = fun _ => z.1 := by
        funext t; rfl
      have h0 : eVariationOn (fun t : ℝ => (((Path.refl z).cast rfl hz_eq.symm).extend t).1) (Icc 0 1) = 0 := by
        rw [hconst, eVariationOn]
        exact le_antisymm (iSup_le fun ⟨m, u, _, _⟩ => by simp) zero_le
      rw [h0]; exact ENNReal.ofReal_pos.mpr hδ
  have hvar_trans : ∀ {a b c : { z : PathCompletion D // z ∉ Sigma }}
      (γ₁ : Path a b) (γ₂ : Path b c),
      eVariationOn (fun t : ℝ => ((γ₁.trans γ₂).extend t).1) (Icc 0 1) ≤
        eVariationOn (fun t : ℝ => (γ₁.extend t).1) (Icc 0 1) +
        eVariationOn (fun t : ℝ => (γ₂.extend t).1) (Icc 0 1) := by
    intro a b c γ₁ γ₂
    let m₁ : Path a.1 b.1 := γ₁.map (f := Subtype.val) continuous_subtypeVal
    let m₂ : Path b.1 c.1 := γ₂.map (f := Subtype.val) continuous_subtypeVal
    have h1 := PathMetric.eVariationOn_path_trans_le m₁ m₂
    have heq : EqOn (fun t : ℝ => ((γ₁.trans γ₂).extend t).1)
        (fun t => (m₁.trans m₂).extend t) (Icc 0 1) := by
      intro t ht
      have he1 : (γ₁.trans γ₂).extend t = (γ₁.trans γ₂) ⟨t, ht⟩ := (γ₁.trans γ₂).extend_extends' ⟨t, ht⟩
      have he2 : (m₁.trans m₂).extend t = (m₁.trans m₂) ⟨t, ht⟩ := (m₁.trans m₂).extend_extends' ⟨t, ht⟩
      dsimp only
      rw [he1, he2, Path.trans_apply, Path.trans_apply]
      split_ifs <;> rfl
    rw [eVariationOn.congr heq]
    have h1' : eVariationOn (fun t => m₁.extend t) (Icc 0 1) =
        eVariationOn (fun t => (γ₁.extend t).1) (Icc 0 1) :=
      eVariationOn.congr fun t ht => by
        have ha1 : m₁.extend t = m₁ ⟨t, ht⟩ := m₁.extend_extends' ⟨t, ht⟩
        have ha2 : γ₁.extend t = γ₁ ⟨t, ht⟩ := γ₁.extend_extends' ⟨t, ht⟩
        rw [ha1, ha2]; rfl
    have h2' : eVariationOn (fun t => m₂.extend t) (Icc 0 1) =
        eVariationOn (fun t => (γ₂.extend t).1) (Icc 0 1) :=
      eVariationOn.congr fun t ht => by
        have ha1 : m₂.extend t = m₂ ⟨t, ht⟩ := m₂.extend_extends' ⟨t, ht⟩
        have ha2 : γ₂.extend t = γ₂ ⟨t, ht⟩ := γ₂.extend_extends' ⟨t, ht⟩
        rw [ha1, ha2]; rfl
    rwa [h1', h2'] at h1
  have hvar_symm : ∀ {a b : { z : PathCompletion D // z ∉ Sigma }} (γ : Path a b),
      eVariationOn (fun t : ℝ => (γ.symm.extend t).1) (Icc 0 1) =
        eVariationOn (fun t : ℝ => (γ.extend t).1) (Icc 0 1) := by
    intro a b γ
    have heq : EqOn (fun t : ℝ => (γ.symm.extend t).1)
        (fun t : ℝ => (γ.extend (1 - t)).1) (Icc 0 1) := by
      intro t ht
      have h1t : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩
      have he1 : γ.symm.extend t = γ.symm ⟨t, ht⟩ := γ.symm.extend_extends' ⟨t, ht⟩
      have he2 : γ.extend (1 - t) = γ ⟨1 - t, h1t⟩ := γ.extend_extends' ⟨1 - t, h1t⟩
      dsimp only
      rw [he1, he2, Path.symm_apply]
      rfl
    rw [eVariationOn.congr heq]
    have hcomp := eVariationOn.comp_eq_of_antitoneOn (fun t : ℝ => (γ.extend t).1)
      (fun s : ℝ => 1 - s) (t := Icc 0 1) (fun x _ y _ hxy => by linarith)
    have him : (fun s : ℝ => 1 - s) '' Icc (0 : ℝ) 1 = Icc 0 1 := by
      ext y; simp only [Set.mem_image, Set.mem_Icc]
      constructor
      · rintro ⟨s, ⟨h0, h1⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
      · rintro ⟨h0, h1⟩; exact ⟨1 - y, ⟨by linarith, by linarith⟩, by ring⟩
    rw [him] at hcomp; exact hcomp
  intro z₁ z₂ ε hε
  obtain ⟨x₁, γ₁, hvar₁, hd₁⟩ := hconn_to_U z₁ (ε / 5) (by positivity)
  obtain ⟨x₂, γ₂, hvar₂, hd₂⟩ := hconn_to_U z₂ (ε / 5) (by positivity)
  obtain ⟨γ_mid0, hmid0⟩ := isRegularLengthSpace_bdry D
    ⟨ofPt x₁, fun h => h ⟨x₁, rfl⟩⟩ ⟨ofPt x₂, fun h => h ⟨x₂, rfl⟩⟩ (ε / 5) (by positivity)
  let γ_mid := mkLift γ_mid0
  have hmid : eVariationOn (fun t : ℝ => (γ_mid.extend t).1) (Icc 0 1) <
      ENNReal.ofReal (dist (ofPt x₁) (ofPt x₂) + ε / 5) := by
    rw [hlift γ_mid0]; exact hmid0
  refine ⟨(γ₁.trans γ_mid).trans γ₂.symm, ?_⟩
  have htri : dist (ofPt x₁) (ofPt x₂) < dist z₁.1 z₂.1 + 2 * (ε / 5) := by
    have h1 := dist_triangle (ofPt x₁) z₁.1 z₂.1
    have h2 := dist_triangle (ofPt x₁) z₂.1 (ofPt x₂)
    rw [dist_comm (ofPt x₁) z₁.1] at h1
    linarith
  have hpos_m : 0 ≤ dist (ofPt x₁) (ofPt x₂) + ε / 5 := by linarith [dist_nonneg (x := ofPt x₁) (y := ofPt x₂)]
  have hpos_sum : 0 ≤ ε / 5 + (dist (ofPt x₁) (ofPt x₂) + ε / 5) := by linarith
  calc eVariationOn (fun t : ℝ => (((γ₁.trans γ_mid).trans γ₂.symm).extend t).1) (Icc 0 1)
      ≤ eVariationOn (fun t : ℝ => ((γ₁.trans γ_mid).extend t).1) (Icc 0 1) +
        eVariationOn (fun t : ℝ => (γ₂.symm.extend t).1) (Icc 0 1) := hvar_trans _ _
    _ ≤ (eVariationOn (fun t : ℝ => (γ₁.extend t).1) (Icc 0 1) +
         eVariationOn (fun t : ℝ => (γ_mid.extend t).1) (Icc 0 1)) +
        eVariationOn (fun t : ℝ => (γ₂.extend t).1) (Icc 0 1) := by
        rw [hvar_symm]; exact add_le_add (hvar_trans γ₁ γ_mid) le_rfl
    _ < (ENNReal.ofReal (ε / 5) + ENNReal.ofReal (dist (ofPt x₁) (ofPt x₂) + ε / 5)) +
        ENNReal.ofReal (ε / 5) := ENNReal.add_lt_add (ENNReal.add_lt_add hvar₁ hmid) hvar₂
    _ = ENNReal.ofReal (dist (ofPt x₁) (ofPt x₂) + 3 * (ε / 5)) := by
        rw [← ENNReal.ofReal_add (by positivity) hpos_m,
          ← ENNReal.ofReal_add hpos_sum (by positivity)]
        congr 1; ring
    _ ≤ ENNReal.ofReal (dist z₁.1 z₂.1 + ε) := ENNReal.ofReal_le_ofReal (by linarith)

/-! ### Abstract Completion-Cone Extension Lemma (for BOTH Euclidean and Spherical Cones!) -/

/-- **Abstract Completion-Cone Extension Theorem:**
    Given a complete metric space `Y` with dense subset `U_Y`, a compact metric space `Λ` with
    dense subset `U_Λ`, a cone distance function `cd : ConePt Λ ρ₀ → ConePt Λ ρ₀ → ℝ` matching
    the ambient `ConePt` formula (`euclideanConeDist` or `sphericalConeDist`), and an isometric
    parametrization `ι : Ioo 0 ρ₀ × U_Λ → Metric.ball p ρ₀` whose image is `Metric.ball p ρ₀ ∩ U_Y`,
    `ι` extends uniquely to a bijective isometry `e : Metric.ball p ρ₀ ≃ ConePt Λ ρ₀` sending
    `p ↦ none`, `ι (r, ω) ↦ some (r, ω)`, and `U_Yᶜ ∩ ball p ρ₀` onto `{none} ∪ ((0, ρ₀) × U_Λᶜ)`! -/
theorem completeConeEquiv {Y Λ : Type*} [MetricSpace Y] [CompleteSpace Y]
    [MetricSpace Λ] [CompactSpace Λ]
    {U_Y : Set Y} (hUY_dense : Dense U_Y)
    {U_Λ : Set Λ} (hUΛ_dense : Dense U_Λ)
    {p : Y} {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (cd : ConePt Λ ρ₀ → ConePt Λ ρ₀ → ℝ)
    (hcd_apex : ∀ r ω, cd (some (r, ω)) none = r.1)
    (hcd_self : ∀ c, cd c c = 0)
    (hcd_comm : ∀ c₁ c₂, cd c₁ c₂ = cd c₂ c₁)
    (hcd_eq_zero : ∀ c₁ c₂, cd c₁ c₂ = 0 → c₁ = c₂)
    (hcd_cont : ∀ r₁ r₂ : Set.Ioo (0 : ℝ) ρ₀,
      Continuous (fun p : Λ × Λ => cd (some (r₁, p.1)) (some (r₂, p.2))))
    (hcd_cont_full : Continuous (fun q : (Set.Ioo (0 : ℝ) ρ₀ × Λ) × (Set.Ioo (0 : ℝ) ρ₀ × Λ) =>
      cd (some q.1) (some q.2)))
    (ι : Set.Ioo (0 : ℝ) ρ₀ → { ω : Λ // ω ∈ U_Λ } → Y)
    (hι_mem : ∀ r ω, ι r ω ∈ U_Y)
    (hι_rad : ∀ r ω, dist (ι r ω) p = r.1)
    (hι_isom : ∀ r₁ ω₁ r₂ ω₂, dist (ι r₁ ω₁) (ι r₂ ω₂) = cd (some (r₁, ω₁.1)) (some (r₂, ω₂.1)))
    (hι_range : ∀ y ∈ Metric.ball p ρ₀, y ∈ U_Y → ∃ r ω, ι r ω = y) :
    ∃ e : Metric.ball p ρ₀ ≃ ConePt Λ ρ₀,
      e ⟨p, Metric.mem_ball_self hρ₀⟩ = none ∧
      (∀ r ω, e ⟨ι r ω, by rw [Metric.mem_ball, hι_rad]; exact r.2.2⟩ = some (r, ω.1)) ∧
      (∀ a b : Metric.ball p ρ₀, dist a.1 b.1 = cd (e a) (e b)) ∧
      (∀ a : Metric.ball p ρ₀, a.1 ∉ U_Y ↔
        e a = none ∨ ∃ (r : Set.Ioo (0 : ℝ) ρ₀) (ω : Λ), e a = some (r, ω) ∧ ω ∉ U_Λ) := by
  -- Extend `ι r` continuously from `U_Λ` to all of `Λ` via Cauchy completeness of `Y`!
  have hCauchy : ∀ (r : Set.Ioo (0 : ℝ) ρ₀) (ω : Λ),
      ∃ y : Y, ∀ ε > 0, ∃ δ > 0, ∀ ω' : { u : Λ // u ∈ U_Λ },
        dist ω'.1 ω < δ → dist (ι r ω') y < ε := by
    intro r ω
    have hseq : ∀ n : ℕ, ∃ ω' : { u : Λ // u ∈ U_Λ }, dist ω'.1 ω < 1 / ((n : ℝ) + 1) := by
      intro n
      obtain ⟨u, hu, hd⟩ := Metric.mem_closure_iff.mp (hUΛ_dense ω) (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨⟨u, hu⟩, by rwa [dist_comm]⟩
    choose f hf using hseq
    have hcauchy : CauchySeq (fun n => ι r (f n)) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hcont_at : ContinuousAt (fun q : Λ × Λ => cd (some (r, q.1)) (some (r, q.2))) (ω, ω) :=
        (hcd_cont r r).continuousAt
      have hval0 : cd (some (r, ω)) (some (r, ω)) = 0 := hcd_self _
      obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousAt_iff.mp hcont_at ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hδ)
      refine ⟨N, fun m hm n hn => ?_⟩
      rw [hι_isom]
      have h1 : dist (f m).1 ω < δ / 2 := lt_trans (hf m) (lt_of_le_of_lt
        (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)) hN)
      have h2 : dist (f n).1 ω < δ / 2 := lt_trans (hf n) (lt_of_le_of_lt
        (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)) hN)
      have hprod : dist ((f m).1, (f n).1) (ω, ω) < δ := by
        rw [Prod.dist_eq]; exact max_lt (by linarith) (by linarith)
      have hres := hδ_lt hprod
      rw [hval0, Real.dist_eq, sub_zero] at hres
      exact lt_of_le_of_lt (le_abs_self _) hres
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
    refine ⟨y, fun ε hε => ?_⟩
    have hcont_at : ContinuousAt (fun q : Λ × Λ => cd (some (r, q.1)) (some (r, q.2))) (ω, ω) :=
      (hcd_cont r r).continuousAt
    have hval0 : cd (some (r, ω)) (some (r, ω)) = 0 := hcd_self _
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousAt_iff.mp hcont_at (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun ω' hω' => ?_⟩
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hy (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := exists_nat_one_div_lt hδ
    let n := max N₁ N₂
    have hfn : dist (f n).1 ω < δ := lt_trans (hf n) (lt_of_le_of_lt
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right (le_max_right N₁ N₂) 1)) hN₂)
    have hprod : dist (ω'.1, (f n).1) (ω, ω) < δ := by rw [Prod.dist_eq]; exact max_lt hω' hfn
    have h1 : dist (ι r ω') (ι r (f n)) < ε / 2 := by
      rw [hι_isom]
      have hres := hδ_lt hprod
      rw [hval0, Real.dist_eq, sub_zero] at hres
      exact lt_of_le_of_lt (le_abs_self _) hres
    have h2 : dist (ι r (f n)) y < ε / 2 := hN₁ n (le_max_left N₁ N₂)
    linarith [dist_triangle (ι r ω') (ι r (f n)) y]
  choose F_some hF_some using hCauchy
  have hF_some_eq_ι : ∀ r (ω : { u : Λ // u ∈ U_Λ }), F_some r ω.1 = ι r ω := by
    intro r ω
    apply eq_of_dist_eq_zero
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) dist_nonneg
    rw [zero_add]
    obtain ⟨δ, hδ, hlt⟩ := hF_some r ω.1 ε hε
    rw [dist_comm]
    exact (hlt ω (by simpa using hδ)).le
  have hF_some_isom : ∀ r₁ ω₁ r₂ ω₂, dist (F_some r₁ ω₁) (F_some r₂ ω₂) = cd (some (r₁, ω₁)) (some (r₂, ω₂)) := by
    intro r₁ ω₁ r₂ ω₂
    apply eq_of_abs_sub_le_all
    intro ε hε
    have hcont_at := (hcd_cont r₁ r₂).continuousAt (x := (ω₁, ω₂))
    obtain ⟨δ₀, hδ₀, hcd_lt⟩ := Metric.continuousAt_iff.mp hcont_at (ε / 3) (by positivity)
    obtain ⟨δ₁, hδ₁, h1_lt⟩ := hF_some r₁ ω₁ (ε / 3) (by positivity)
    obtain ⟨δ₂, hδ₂, h2_lt⟩ := hF_some r₂ ω₂ (ε / 3) (by positivity)
    set δ := min δ₀ (min δ₁ δ₂)
    have hδ : 0 < δ := lt_min hδ₀ (lt_min hδ₁ hδ₂)
    obtain ⟨u₁, hu₁, hd₁⟩ := Metric.mem_closure_iff.mp (hUΛ_dense ω₁) δ hδ
    obtain ⟨u₂, hu₂, hd₂⟩ := Metric.mem_closure_iff.mp (hUΛ_dense ω₂) δ hδ
    rw [dist_comm] at hd₁ hd₂
    have hA : dist (ι r₁ ⟨u₁, hu₁⟩) (F_some r₁ ω₁) < ε / 3 :=
      h1_lt ⟨u₁, hu₁⟩ (lt_of_lt_of_le hd₁ ((min_le_right _ _).trans (min_le_left _ _)))
    have hB : dist (ι r₂ ⟨u₂, hu₂⟩) (F_some r₂ ω₂) < ε / 3 :=
      h2_lt ⟨u₂, hu₂⟩ (lt_of_lt_of_le hd₂ ((min_le_right _ _).trans (min_le_right _ _)))
    have hC : |cd (some (r₁, u₁)) (some (r₂, u₂)) - cd (some (r₁, ω₁)) (some (r₂, ω₂))| < ε / 3 := by
      have hp : dist (u₁, u₂) (ω₁, ω₂) < δ₀ := by
        rw [Prod.dist_eq]
        exact max_lt (lt_of_lt_of_le hd₁ (min_le_left _ _)) (lt_of_lt_of_le hd₂ (min_le_left _ _))
      simpa [Real.dist_eq] using hcd_lt hp
    have htri1 : dist (F_some r₁ ω₁) (F_some r₂ ω₂) ≤
        dist (F_some r₁ ω₁) (ι r₁ ⟨u₁, hu₁⟩) + dist (ι r₁ ⟨u₁, hu₁⟩) (ι r₂ ⟨u₂, hu₂⟩) +
        dist (ι r₂ ⟨u₂, hu₂⟩) (F_some r₂ ω₂) := by
      linarith [dist_triangle (F_some r₁ ω₁) (ι r₁ ⟨u₁, hu₁⟩) (F_some r₂ ω₂),
        dist_triangle (ι r₁ ⟨u₁, hu₁⟩) (ι r₂ ⟨u₂, hu₂⟩) (F_some r₂ ω₂)]
    have htri2 : dist (ι r₁ ⟨u₁, hu₁⟩) (ι r₂ ⟨u₂, hu₂⟩) ≤
        dist (ι r₁ ⟨u₁, hu₁⟩) (F_some r₁ ω₁) + dist (F_some r₁ ω₁) (F_some r₂ ω₂) +
        dist (F_some r₂ ω₂) (ι r₂ ⟨u₂, hu₂⟩) := by
      linarith [dist_triangle (ι r₁ ⟨u₁, hu₁⟩) (F_some r₁ ω₁) (ι r₂ ⟨u₂, hu₂⟩),
        dist_triangle (F_some r₁ ω₁) (F_some r₂ ω₂) (ι r₂ ⟨u₂, hu₂⟩)]
    rw [hι_isom] at htri1 htri2
    rw [dist_comm (F_some r₁ ω₁) (ι r₁ ⟨u₁, hu₁⟩)] at htri1
    rw [dist_comm (F_some r₂ ω₂) (ι r₂ ⟨u₂, hu₂⟩)] at htri2
    rw [abs_le]
    rcases abs_lt.mp hC with ⟨hc1, hc2⟩
    constructor <;> linarith
  have hF_some_rad : ∀ r ω, dist (F_some r ω) p = r.1 := by
    intro r ω
    apply eq_of_abs_sub_le_all
    intro ε hε
    obtain ⟨δ, hδ, hlt⟩ := hF_some r ω ε hε
    obtain ⟨u, hu, hd⟩ := Metric.mem_closure_iff.mp (hUΛ_dense ω) δ hδ
    rw [dist_comm] at hd
    have h1 := hlt ⟨u, hu⟩ hd
    have h2 := hι_rad r ⟨u, hu⟩
    have ht1 := dist_triangle (F_some r ω) (ι r ⟨u, hu⟩) p
    have ht2 := dist_triangle (ι r ⟨u, hu⟩) (F_some r ω) p
    rw [dist_comm (F_some r ω) (ι r ⟨u, hu⟩)] at ht1
    rw [abs_le]; constructor <;> linarith
  let F : ConePt Λ ρ₀ → Metric.ball p ρ₀ := fun c =>
    match c with
    | none => ⟨p, Metric.mem_ball_self hρ₀⟩
    | some (r, ω) => ⟨F_some r ω, by rw [Metric.mem_ball, hF_some_rad]; exact r.2.2⟩
  have hF_isom : ∀ c₁ c₂ : ConePt Λ ρ₀, dist (F c₁).1 (F c₂).1 = cd c₁ c₂ := by
    intro c₁ c₂
    cases c₁ with
    | none =>
      cases c₂ with
      | none => simp [F, hcd_self]
      | some rω =>
        rcases rω with ⟨r, ω⟩
        change dist p (F_some r ω) = cd none (some (r, ω))
        rw [dist_comm, hF_some_rad, hcd_comm, hcd_apex]
    | some rω₁ =>
      rcases rω₁ with ⟨r₁, ω₁⟩
      cases c₂ with
      | none =>
        change dist (F_some r₁ ω₁) p = cd (some (r₁, ω₁)) none
        rw [hF_some_rad, hcd_apex]
      | some rω₂ =>
        rcases rω₂ with ⟨r₂, ω₂⟩
        exact hF_some_isom r₁ ω₁ r₂ ω₂
  have hF_inj : Function.Injective F := by
    intro c₁ c₂ h
    apply hcd_eq_zero
    rw [← hF_isom, congrArg Subtype.val h, dist_self]
  have hF_surj : Function.Surjective F := by
    rintro ⟨y, hy⟩
    by_cases hyp : y = p
    · subst hyp; exact ⟨none, Subtype.ext rfl⟩
    · have hr_pos : 0 < dist y p := dist_pos.mpr hyp
      have hr_lt : dist y p < ρ₀ := Metric.mem_ball.mp hy
      have hseq : ∀ n : ℕ, ∃ y' ∈ Metric.ball p ρ₀ ∩ U_Y,
          dist y' y < min (min (dist y p / 2) ((ρ₀ - dist y p) / 2)) (1 / ((n : ℝ) + 1)) := by
        intro n
        set ε := min (min (dist y p / 2) ((ρ₀ - dist y p) / 2)) (1 / ((n : ℝ) + 1))
        have hε : 0 < ε := lt_min (lt_min (half_pos hr_pos) (half_pos (sub_pos.mpr hr_lt))) (by positivity)
        obtain ⟨y', hy'U, hy'd⟩ := Metric.mem_closure_iff.mp (hUY_dense y) ε hε
        rw [dist_comm] at hy'd
        have hy'b : y' ∈ Metric.ball p ρ₀ := by
          rw [Metric.mem_ball]
          have h1 : ε ≤ (ρ₀ - dist y p) / 2 := (min_le_left _ _).trans (min_le_right _ _)
          linarith [dist_triangle y' y p]
        exact ⟨y', ⟨hy'b, hy'U⟩, hy'd⟩
      choose yn hyn_mem hyn_dist using hseq
      have hyn_repr : ∀ n, ∃ (r : Set.Ioo (0 : ℝ) ρ₀) (ω : { u : Λ // u ∈ U_Λ }), ι r ω = yn n :=
        fun n => hι_range (yn n) (hyn_mem n).1 (hyn_mem n).2
      choose rn ωn hrepr using hyn_repr
      obtain ⟨ω, _, φ, hφ_mono, hφ_tend⟩ := isCompact_univ.tendsto_subseq (x := fun n => (ωn n).1)
        (fun _ => Set.mem_univ _)
      have hr_tend : Tendsto (fun k => (rn (φ k)).1) atTop (𝓝 (dist y p)) := by
        have hyn_tend : Tendsto (fun k => yn (φ k)) atTop (𝓝 y) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
          refine ⟨N, fun k hk => ?_⟩
          have h1 : 1 / (((φ k : ℕ) : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right (le_trans hk (hφ_mono.id_le k)) 1)
          exact lt_of_lt_of_le (lt_of_lt_of_le (hyn_dist (φ k)) (min_le_right _ _)) (h1.trans hN.le)
        have hrad_eq : (fun k => (rn (φ k)).1) = fun k => dist (yn (φ k)) p := by
          funext k; rw [← hrepr (φ k), hι_rad]
        rw [hrad_eq]
        exact hyn_tend.dist tendsto_const_nhds
      let r₀ : Set.Ioo (0 : ℝ) ρ₀ := ⟨dist y p, hr_pos, hr_lt⟩
      refine ⟨some (r₀, ω), Subtype.ext ?_⟩
      -- Show `dist (F_some r₀ ω) y = 0` via subsequence limit!
      apply eq_of_dist_eq_zero
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) dist_nonneg
      rw [zero_add]
      have hyn_tend : Tendsto (fun k => yn (φ k)) atTop (𝓝 y) := by
        rw [Metric.tendsto_atTop]
        intro η hη
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
        refine ⟨N, fun k hk => ?_⟩
        have h1 : 1 / (((φ k : ℕ) : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right (le_trans hk (hφ_mono.id_le k)) 1)
        exact lt_of_lt_of_le (lt_of_lt_of_le (hyn_dist (φ k)) (min_le_right _ _)) (h1.trans hN.le)
      have hr_sub_tend : Tendsto (fun k => rn (φ k)) atTop (𝓝 r₀) :=
        tendsto_subtype_rng.mpr hr_tend
      have hpair_tend : Tendsto (fun k => ((rn (φ k), (ωn (φ k)).1), (r₀, ω))) atTop
          (𝓝 ((r₀, ω), (r₀, ω))) :=
        (hr_sub_tend.prodMk_nhds hφ_tend).prodMk_nhds tendsto_const_nhds
      have hcd_tend : Tendsto (fun k => cd (some (rn (φ k), (ωn (φ k)).1)) (some (r₀, ω))) atTop (𝓝 0) := by
        have h1 := (hcd_cont_full.tendsto ((r₀, ω), (r₀, ω))).comp hpair_tend
        rwa [hcd_self (some (r₀, ω))] at h1
      obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hyn_tend (ε / 2) (half_pos hε)
      obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp hcd_tend (ε / 2) (half_pos hε)
      let k := max K₁ K₂
      have h1 : dist (yn (φ k)) y < ε / 2 := hK₁ k (le_max_left _ _)
      have h2 : dist (F_some r₀ ω) (yn (φ k)) < ε / 2 := by
        rw [← hrepr (φ k), ← hF_some_eq_ι, dist_comm, hF_some_isom]
        have hres := hK₂ k (le_max_right _ _)
        rw [Real.dist_eq, sub_zero] at hres
        exact lt_of_le_of_lt (le_abs_self _) hres
      linarith [dist_triangle (F_some r₀ ω) (yn (φ k)) y]
  let e : Metric.ball p ρ₀ ≃ ConePt Λ ρ₀ := (Equiv.ofBijective F ⟨hF_inj, hF_surj⟩).symm
  have he_F : ∀ c, e (F c) = c := fun c => (Equiv.ofBijective F ⟨hF_inj, hF_surj⟩).symm_apply_apply c
  refine ⟨e, ?_, ?_, ?_, ?_⟩
  · exact he_F none
  · intro r ω
    have hpt : (⟨ι r ω, by rw [Metric.mem_ball, hι_rad]; exact r.2.2⟩ : Metric.ball p ρ₀) =
        F (some (r, ω.1)) := Subtype.ext (hF_some_eq_ι r ω).symm
    exact (congrArg e hpt).trans (he_F (some (r, ω.1)))
  · intro a b
    have ha : a = F (e a) := ((Equiv.ofBijective F ⟨hF_inj, hF_surj⟩).apply_symm_apply a).symm
    have hb : b = F (e b) := ((Equiv.ofBijective F ⟨hF_inj, hF_surj⟩).apply_symm_apply b).symm
    conv_lhs => rw [ha, hb]
    exact hF_isom (e a) (e b)
  · intro a
    constructor
    · intro ha
      cases h : e a with
      | none => exact Or.inl rfl
      | some rω =>
        rcases rω with ⟨r, ω⟩
        right
        refine ⟨r, ω, rfl, fun hωU => ha ?_⟩
        have ha_eq : a = F (some (r, ω)) := by
          rw [← h]; exact ((Equiv.ofBijective F ⟨hF_inj, hF_surj⟩).apply_symm_apply a).symm
        have hval : a.1 = ι r ⟨ω, hωU⟩ := by
          rw [congrArg Subtype.val ha_eq]; exact hF_some_eq_ι r ⟨ω, hωU⟩
        exact hval ▸ hι_mem r ⟨ω, hωU⟩
    · rintro (hnone | ⟨r, ω, hsome, hωnot⟩)
      · intro haU
        obtain ⟨r, ω, hι⟩ := hι_range a.1 a.2 haU
        have ha_eq : a = F (some (r, ω.1)) := Subtype.ext (hι.symm.trans (hF_some_eq_ι r ω).symm)
        have hsome' : e a = some (r, ω.1) := (congrArg e ha_eq).trans (he_F (some (r, ω.1)))
        rw [hnone] at hsome'; cases hsome'
      · intro haU
        obtain ⟨r', ω', hι⟩ := hι_range a.1 a.2 haU
        have ha_eq : a = F (some (r', ω'.1)) := Subtype.ext (hι.symm.trans (hF_some_eq_ι r' ω').symm)
        have hsome' : e a = some (r', ω'.1) := (congrArg e ha_eq).trans (he_F (some (r', ω'.1)))
        rw [hsome] at hsome'; cases hsome'; exact hωnot ω'.2

end PathCompletion

end GeodesicPathMetric

end PolyhedralBilliards

end
