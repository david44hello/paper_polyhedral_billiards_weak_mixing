-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.Defs
public import PolyhedralBilliards.ConeMetric
public import PolyhedralBilliards.HeronDouble
public import PolyhedralBilliards.PathMetricCompletion

/-!
# Exact Local Cone Metrics and Completion Cone Charts (Euclidean & Spherical)

Proves the exact local cone metric identification for intrinsic path metrics `d_U` and their
completions `Û = PathCompletion D`:
1. **Euclidean local cone metric (`euclid_cone_dist_eq`, `euclid_cone_sep`,
   `euclid_completion_cone_chart`):**
   for a relatively clopen cone sector `C = { x₀ + r • ω | 0 < r < 2 ρ, ω ∈ Λ.U }` inside
   `B(x₀, 2 ρ) ∩ D.U` (`0 < ρ ≤ 1/2`), proves `d_U` on `(0, ρ/2) × Λ.U` equals
   `euclideanConeDistFormula r₁ r₂ (d_Λ(ω₁, ω₂))`, distinct sectors are separated by `≥ ρ`,
   and when `PathCompletion Λ` is compact, `B_{Û}(p, ρ/2) ≃ ConePt (PathCompletion Λ) (ρ/2)`
   isometrically.
2. **Spherical local cone metric (`sphere_cone_dist_eq`, `sphere_cone_sep`,
   `sphere_completion_cone_chart`):**
   the exact spherical counterpart on `ArcSphere (k + 1)` (`0 < ρ < π / 4`), proving `d_U` on
   `(0, ρ/2) × Λ.U` equals `sphericalConeDistFormula r₁ r₂ (d_Λ(ω₁, ω₂))` and constructing the
   exact spherical cone chart `B_{Û}(p, ρ/2) ≃ ConePt (PathCompletion Λ) (ρ/2)`.
-/

@[expose] public section

namespace PolyhedralBilliards

open scoped BigOperators InnerProductSpace ENNReal Topology Classical
open Set Metric Filter

/-! ## Section 1: Elementary Trigonometric & Unfolding Helpers -/

section UnfoldingHelpers

lemma geoChain_len_single {X : Type*} [MetricSpace X] [CompleteSpace X] {G : GeodesicAmbient X} {U : Set X}
    {x y : X} (hlt : dist x y < G.R_max) (hmem : ∀ t : Set.Icc (0 : ℝ) 1, G.seg x y t ∈ U) :
    (GeoChain.single hlt hmem).len = dist x y := by
  unfold GeoChain.len GeoChain.single
  rw [Fin.sum_univ_one]; rfl

lemma sphSeg_self {k : ℕ} (ω : ArcSphere k) (u : Set.Icc (0 : ℝ) 1) :
    ArcSphere.sphSeg ω ω u = ω := by
  apply ArcSphere.ext; apply Subtype.ext
  rw [ArcSphere.sphSeg_val (by rw [dist_self]; exact Real.pi_pos) u]
  have hlin : (1 - (u : ℝ)) • ω.toSphere.1 + (u : ℝ) • ω.toSphere.1 = ω.toSphere.1 := by
    rw [← add_smul, sub_add_cancel, one_smul]
  rw [hlin, ω.norm_vec, inv_one, one_smul]

private lemma sin_sub_sin_id (A B L : ℝ) :
    Real.sin A * Real.sin (L - B) - Real.sin B * Real.sin (L - A) =
      Real.sin (A - B) * Real.sin L := by
  rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]
  ring

/-- Induction bound: for any sequence of radii `ρ : Fin (m + 1) → ℝ` (`> 0`) and angles
    `α : Fin m → ℝ` (`≥ 0`), `euclideanConeDistFormula (ρ 0) (ρ (last m)) (∑ α)` is at most
    `∑ euclideanConeDistFormula (ρ i) (ρ (i+1)) (α i)`. -/
lemma euclideanConeDistFormula_chain_le : ∀ {m : ℕ} (ρ : Fin (m + 1) → ℝ)
    (hρ : ∀ i, 0 < ρ i) (α : Fin m → ℝ) (hα : ∀ i, 0 ≤ α i),
    euclideanConeDistFormula (ρ 0) (ρ (Fin.last m)) (∑ i : Fin m, α i) ≤
      ∑ i : Fin m, euclideanConeDistFormula (ρ i.castSucc) (ρ i.succ) (α i)
  | 0, ρ, hρ, _, _ => by
      simp only [Finset.univ_eq_empty, Finset.sum_empty, euclideanConeDistFormula,
        min_eq_left Real.pi_pos.le, Real.cos_zero, mul_one, Fin.last_zero]
      have : ρ 0 ^ 2 + ρ 0 ^ 2 - 2 * ρ 0 * ρ 0 = 0 := by ring
      rw [this, Real.sqrt_zero]
  | m + 1, ρ, hρ, α, hα => by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      have hih := euclideanConeDistFormula_chain_le (fun i => ρ i.castSucc)
        (fun i => hρ i.castSucc) (fun i => α i.castSucc) (fun i => hα i.castSucc)
      have hsum_nn : 0 ≤ ∑ i : Fin m, α i.castSucc := Finset.sum_nonneg fun i _ => hα i.castSucc
      have hunf := (euclidean_cone_unfolding_all (hρ 0) (hρ (Fin.last (m + 1)))
        hsum_nn (hα (Fin.last m))).1 (ρ (Fin.last m).castSucc) (hρ (Fin.last m).castSucc).le
      have hsym : euclideanConeDistFormula (ρ (Fin.last (m + 1))) (ρ (Fin.last m).castSucc) (α (Fin.last m)) =
          euclideanConeDistFormula (ρ (Fin.last m).castSucc) (ρ (Fin.last (m + 1))) (α (Fin.last m)) := by
        unfold euclideanConeDistFormula; congr 1; ring
      rw [hsym] at hunf
      exact hunf.trans (add_le_add hih le_rfl)

/-- Spherical analogue of `euclideanConeDistFormula_chain_le` for radii in `(0, π / 2)`. -/
lemma sphericalConeDistFormula_chain_le : ∀ {m : ℕ} (ρ : Fin (m + 1) → ℝ)
    (hρ0 : ∀ i, 0 < ρ i) (hρpi : ∀ i, ρ i < Real.pi / 2)
    (α : Fin m → ℝ) (hα : ∀ i, 0 ≤ α i),
    sphericalConeDistFormula (ρ 0) (ρ (Fin.last m)) (∑ i : Fin m, α i) ≤
      ∑ i : Fin m, sphericalConeDistFormula (ρ i.castSucc) (ρ i.succ) (α i)
  | 0, ρ, hρ0, hρpi, _, _ => by
      simp only [Finset.univ_eq_empty, Finset.sum_empty, sphericalConeDistFormula,
        min_eq_left Real.pi_pos.le, Real.cos_zero, mul_one, Fin.last_zero]
      have hsc := Real.sin_sq_add_cos_sq (ρ 0)
      have h1 : Real.cos (ρ 0) * Real.cos (ρ 0) + Real.sin (ρ 0) * Real.sin (ρ 0) = 1 := by nlinarith
      rw [h1, Real.arccos_one]
  | m + 1, ρ, hρ0, hρpi, α, hα => by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      have hih := sphericalConeDistFormula_chain_le (fun i => ρ i.castSucc)
        (fun i => hρ0 i.castSucc) (fun i => hρpi i.castSucc)
        (fun i => α i.castSucc) (fun i => hα i.castSucc)
      have hsum_nn : 0 ≤ ∑ i : Fin m, α i.castSucc := Finset.sum_nonneg fun i _ => hα i.castSucc
      have hunf := (spherical_cone_unfolding_all (hρ0 0) (hρpi 0)
        (hρ0 (Fin.last (m + 1))) (hρpi (Fin.last (m + 1)))
        hsum_nn (hα (Fin.last m))).1 (ρ (Fin.last m).castSucc)
        (hρ0 (Fin.last m).castSucc).le (hρpi (Fin.last m).castSucc).le
      have hsym : sphericalConeDistFormula (ρ (Fin.last (m + 1))) (ρ (Fin.last m).castSucc) (α (Fin.last m)) =
          sphericalConeDistFormula (ρ (Fin.last m).castSucc) (ρ (Fin.last (m + 1))) (α (Fin.last m)) := by
        unfold sphericalConeDistFormula; congr 1; ring
      rw [hsym] at hunf
      exact hunf.trans (add_le_add hih le_rfl)

/-- Distance formula between two Euclidean cone points `x₀ + r₁ • ω₁` and `x₀ + r₂ • ω₂`. -/
lemma dist_euclid_cone_pts {k : ℕ} (x₀ : EuclideanVec (k + 2)) {r₁ r₂ : ℝ}
    (ω₁ ω₂ : ArcSphere (k + 1)) :
    dist (x₀ + r₁ • ω₁.toSphere.1) (x₀ + r₂ • ω₂.toSphere.1) =
      euclideanConeDistFormula r₁ r₂ (dist ω₁ ω₂) := by
  unfold euclideanConeDistFormula
  have hle_pi : dist ω₁ ω₂ ≤ Real.pi := hd_sphericalArcDist_le_pi ω₁.toSphere ω₂.toSphere
  rw [min_eq_left hle_pi]
  have hcos : Real.cos (dist ω₁ ω₂) = ⟪ω₁.toSphere.1, ω₂.toSphere.1⟫_ℝ :=
    Real.cos_arccos (hd_inner_mem_Icc_of_sphere ω₁.toSphere ω₂.toSphere).1
      (hd_inner_mem_Icc_of_sphere ω₁.toSphere ω₂.toSphere).2
  rw [hcos, dist_eq_norm, add_sub_add_left_eq_sub]
  have hsq : ‖r₁ • ω₁.toSphere.1 - r₂ • ω₂.toSphere.1‖ ^ 2 =
      r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * ⟪ω₁.toSphere.1, ω₂.toSphere.1⟫_ℝ := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, ω₁.norm_vec, ω₂.norm_vec, mul_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]
    ring
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Spherical cone parametrization `(r, ω) ↦ cos r • x₀ + sin r • e_x(ω)` on `ArcSphere (k + 1)`. -/
noncomputable def sphConePt {k : ℕ} (x₀ : ArcSphere (k + 1))
    (e_x : EuclideanVec (k + 1) ≃ₗᵢ[ℝ] (ℝ ∙ x₀.toSphere.1)ᗮ)
    (r : ℝ) (ω : ArcSphere k) : ArcSphere (k + 1) :=
  ⟨⟨Real.cos r • x₀.toSphere.1 + Real.sin r • (e_x ω.toSphere.1).1, by
    rw [mem_sphere_zero_iff_norm]
    have hx1 : ‖x₀.toSphere.1‖ = 1 := x₀.norm_vec
    have he1 : ‖(e_x ω.toSphere.1).1‖ = 1 := by
      change ‖e_x ω.toSphere.1‖ = 1; rw [e_x.norm_map, ω.norm_vec]
    have horth : ⟪x₀.toSphere.1, (e_x ω.toSphere.1).1⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal_singleton_iff_inner_right).mp (e_x ω.toSphere.1).2
    have horth' : ⟪(e_x ω.toSphere.1).1, x₀.toSphere.1⟫_ℝ = 0 := by rw [real_inner_comm]; exact horth
    have hsq : ‖Real.cos r • x₀.toSphere.1 + Real.sin r • (e_x ω.toSphere.1).1‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq, hx1, he1, horth, horth']
      nlinarith [Real.sin_sq_add_cos_sq r]
    nlinarith [norm_nonneg (Real.cos r • x₀.toSphere.1 + Real.sin r • (e_x ω.toSphere.1).1)]⟩⟩

lemma dist_sphConePt_apex {k : ℕ} (x₀ : ArcSphere (k + 1))
    (e_x : EuclideanVec (k + 1) ≃ₗᵢ[ℝ] (ℝ ∙ x₀.toSphere.1)ᗮ)
    {r : ℝ} (hr0 : 0 ≤ r) (hrpi : r ≤ Real.pi) (ω : ArcSphere k) :
    dist (sphConePt x₀ e_x r ω) x₀ = r := by
  have hx1 : ⟪x₀.toSphere.1, x₀.toSphere.1⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, x₀.norm_vec]; norm_num
  have horth : ⟪(e_x ω.toSphere.1).1, x₀.toSphere.1⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact (Submodule.mem_orthogonal_singleton_iff_inner_right).mp (e_x ω.toSphere.1).2
  change Real.arccos ⟪Real.cos r • x₀.toSphere.1 + Real.sin r • (e_x ω.toSphere.1).1, x₀.toSphere.1⟫_ℝ = r
  simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, hx1, horth, mul_one, mul_zero, add_zero]
  exact Real.arccos_cos hr0 hrpi

lemma dist_sphConePt {k : ℕ} (x₀ : ArcSphere (k + 1))
    (e_x : EuclideanVec (k + 1) ≃ₗᵢ[ℝ] (ℝ ∙ x₀.toSphere.1)ᗮ)
    (r₁ r₂ : ℝ) (ω₁ ω₂ : ArcSphere k) :
    dist (sphConePt x₀ e_x r₁ ω₁) (sphConePt x₀ e_x r₂ ω₂) =
      sphericalConeDistFormula r₁ r₂ (dist ω₁ ω₂) := by
  unfold sphericalConeDistFormula
  have hle_pi : dist ω₁ ω₂ ≤ Real.pi := hd_sphericalArcDist_le_pi ω₁.toSphere ω₂.toSphere
  rw [min_eq_left hle_pi]
  have hcos : Real.cos (dist ω₁ ω₂) = ⟪ω₁.toSphere.1, ω₂.toSphere.1⟫_ℝ :=
    Real.cos_arccos (hd_inner_mem_Icc_of_sphere ω₁.toSphere ω₂.toSphere).1
      (hd_inner_mem_Icc_of_sphere ω₁.toSphere ω₂.toSphere).2
  rw [hcos]
  have hx1 : ⟪x₀.toSphere.1, x₀.toSphere.1⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, x₀.norm_vec]; norm_num
  have horth1 : ⟪x₀.toSphere.1, (e_x ω₂.toSphere.1).1⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal_singleton_iff_inner_right).mp (e_x ω₂.toSphere.1).2
  have horth2 : ⟪(e_x ω₁.toSphere.1).1, x₀.toSphere.1⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact (Submodule.mem_orthogonal_singleton_iff_inner_right).mp (e_x ω₁.toSphere.1).2
  have he_inner : ⟪(e_x ω₁.toSphere.1).1, (e_x ω₂.toSphere.1).1⟫_ℝ = ⟪ω₁.toSphere.1, ω₂.toSphere.1⟫_ℝ :=
    e_x.inner_map_map ω₁.toSphere.1 ω₂.toSphere.1
  change Real.arccos ⟪Real.cos r₁ • x₀.toSphere.1 + Real.sin r₁ • (e_x ω₁.toSphere.1).1,
    Real.cos r₂ • x₀.toSphere.1 + Real.sin r₂ • (e_x ω₂.toSphere.1).1⟫_ℝ = _
  congr 1
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, hx1, horth1, horth2, he_inner, mul_one, mul_zero, add_zero, zero_add]
  ring

end UnfoldingHelpers

/-! ## Section 2: Exact Euclidean Local Cone Metric & Completion Cone Chart -/

section EuclidLocalCone

variable {k : ℕ}

/-- **Euclidean cone sector separation:**
    If `C = { x₀ + r • ω | 0 < r < 2 ρ, ω ∈ Λ.U }` is relatively clopen in `B(x₀, 2 ρ) ∩ D.U`,
    then any point `z₁ ∈ C ∩ B(x₀, ρ / 2)` and any `z₂ ∈ (D.U \ C) ∩ B(x₀, ρ / 2)` have
    intrinsic distance `d_D(z₁, z₂) ≥ ρ`. -/
theorem euclid_cone_sep (D : OpenDomain (euclidAmbient (k + 2)))
    (x₀ : EuclideanVec (k + 2)) {ρ : ℝ} (hρ : 0 < ρ)
    (Λ : OpenDomain (sphereAmbient (k + 1)))
    (hC_sub : ∀ r : ℝ, 0 < r → r < 2 * ρ → ∀ ω : ArcSphere (k + 1), ω ∈ Λ.U →
      x₀ + r • ω.toSphere.1 ∈ D.U)
    (hC_clopen : ∀ (a b : EuclideanVec (k + 2)), dist a b < 2 →
      (∀ t : Set.Icc (0 : ℝ) 1, (1 - (t : ℝ)) • a + (t : ℝ) • b ∈ Metric.ball x₀ (2 * ρ) ∩ D.U) →
      (∃ (r : ℝ) (ω : ArcSphere (k + 1)), 0 < r ∧ r < 2 * ρ ∧ ω ∈ Λ.U ∧ a = x₀ + r • ω.toSphere.1) →
      ∀ t : Set.Icc (0 : ℝ) 1, ∃ (r : ℝ) (ω : ArcSphere (k + 1)), 0 < r ∧ r < 2 * ρ ∧ ω ∈ Λ.U ∧
        (1 - (t : ℝ)) • a + (t : ℝ) • b = x₀ + r • ω.toSphere.1)
    {z₁ z₂ : PathMetric D}
    (hz₁_rad : dist z₁.val x₀ < ρ / 2) (hz₂_rad : dist z₂.val x₀ < ρ / 2)
    (hz₁C : ∃ (r : ℝ) (ω : ArcSphere (k + 1)), 0 < r ∧ r < 2 * ρ ∧ ω ∈ Λ.U ∧ z₁.val = x₀ + r • ω.toSphere.1)
    (hz₂notC : ¬ ∃ (r : ℝ) (ω : ArcSphere (k + 1)), 0 < r ∧ r < 2 * ρ ∧ ω ∈ Λ.U ∧ z₂.val = x₀ + r • ω.toSphere.1) :
    ρ ≤ dist z₁ z₂ := by
  refine le_csInf (PathMetric.pdist_nonempty z₁ z₂) ?_
  rintro _ ⟨c, rfl⟩
  -- Some point `q = (1 - t) • c.pt i + t • c.pt (i+1)` on `c` must exit `Metric.ball x₀ (2 * ρ)`!
  have hexit : ∃ (i : Fin c.n) (t : Set.Icc (0 : ℝ) 1),
      2 * ρ ≤ dist ((1 - (t : ℝ)) • c.pt i.castSucc + (t : ℝ) • c.pt i.succ) x₀ := by
    by_contra hall
    push Not at hall
    have hstay : ∀ (j : ℕ) (hj : j ≤ c.n),
        ∃ (r : ℝ) (ω : ArcSphere (k + 1)), 0 < r ∧ r < 2 * ρ ∧ ω ∈ Λ.U ∧
          c.pt ⟨j, Nat.lt_succ_of_le hj⟩ = x₀ + r • ω.toSphere.1 := by
      intro j
      induction j with
      | zero => intro _; simpa [c.start_eq] using hz₁C
      | succ j ih =>
        intro hj
        have hj' : j ≤ c.n := Nat.le_of_succ_le hj
        let idx : Fin c.n := ⟨j, hj⟩
        have hstep := hC_clopen (c.pt idx.castSucc) (c.pt idx.succ) (c.step_lt idx)
          (fun t => ⟨Metric.mem_ball.mpr (hall idx t), c.step_mem idx t⟩) (ih hj') 1
        simpa [idx] using hstep
    have hlast := hstay c.n le_rfl
    rw [show (⟨c.n, Nat.lt_succ_self c.n⟩ : Fin (c.n + 1)) = Fin.last c.n from rfl, c.end_eq] at hlast
    exact hz₂notC hlast
  obtain ⟨i₀, t₀, hge⟩ := hexit
  set q := (1 - (t₀ : ℝ)) • c.pt i₀.castSucc + (t₀ : ℝ) • c.pt i₀.succ
  -- `dist z₁.val q + dist q z₂.val ≤ c.len`!
  have h1 : dist z₁.val (c.pt i₀.castSucc) ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin c.n => i.val < i₀.val), dist (c.pt i.castSucc) (c.pt i.succ) := by
    let c_pre : GeoChain (euclidAmbient (k + 2)) D.U z₁.val (c.pt i₀.castSucc) :=
      { n := i₀.val
        pt := fun j => c.pt ⟨j.val, by omega⟩
        start_eq := c.start_eq
        end_eq := rfl
        step_lt := fun j => c.step_lt ⟨j.val, by omega⟩
        step_mem := fun j t => c.step_mem ⟨j.val, by omega⟩ t }
    have hle := c_pre.dist_le_len
    refine hle.trans (le_of_eq ?_)
    unfold GeoChain.len
    refine Finset.sum_nbij (fun j : Fin i₀.val => (⟨j.val, by omega⟩ : Fin c.n))
      (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
      (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin c.n → ℕ) h))
      (fun j hj => ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  have h2 : dist (c.pt i₀.succ) z₂.val ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin c.n => i₀.val < i.val), dist (c.pt i.castSucc) (c.pt i.succ) := by
    let m' := c.n - (i₀.val + 1)
    let c_suf : GeoChain (euclidAmbient (k + 2)) D.U (c.pt i₀.succ) z₂.val :=
      { n := m'
        pt := fun j => c.pt ⟨i₀.val + 1 + j.val, by omega⟩
        start_eq := by congr 1
        end_eq := by
          have hl : (⟨i₀.val + 1 + (Fin.last m').val, by dsimp only [m']; omega⟩ : Fin (c.n + 1)) =
              Fin.last c.n := Fin.ext (by dsimp only [Fin.val_last, m']; omega)
          exact (congrArg c.pt hl).trans c.end_eq
        step_lt := fun j => by
          have h1 : (⟨i₀.val + 1 + j.castSucc.val, by omega⟩ : Fin (c.n + 1)) =
              (⟨i₀.val + 1 + j.val, by omega⟩ : Fin c.n).castSucc := Fin.ext (by simp)
          have h2 : (⟨i₀.val + 1 + j.succ.val, by omega⟩ : Fin (c.n + 1)) =
              (⟨i₀.val + 1 + j.val, by omega⟩ : Fin c.n).succ := Fin.ext (by simp; omega)
          rw [h1, h2]; exact c.step_lt ⟨i₀.val + 1 + j.val, by omega⟩
        step_mem := fun j t => by
          have h1 : (⟨i₀.val + 1 + j.castSucc.val, by omega⟩ : Fin (c.n + 1)) =
              (⟨i₀.val + 1 + j.val, by omega⟩ : Fin c.n).castSucc := Fin.ext (by simp)
          have h2 : (⟨i₀.val + 1 + j.succ.val, by omega⟩ : Fin (c.n + 1)) =
              (⟨i₀.val + 1 + j.val, by omega⟩ : Fin c.n).succ := Fin.ext (by simp; omega)
          rw [h1, h2]; exact c.step_mem ⟨i₀.val + 1 + j.val, by omega⟩ t }
    have hle := c_suf.dist_le_len
    refine hle.trans (le_of_eq ?_)
    unfold GeoChain.len
    refine Finset.sum_nbij (fun j : Fin m' => (⟨i₀.val + 1 + j.val, by omega⟩ : Fin c.n))
      (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩)
      (fun _ _ _ _ h => Fin.ext (by have := congrArg (Fin.val : Fin c.n → ℕ) h; dsimp only at this; omega))
      (fun j hj => ⟨⟨j.val - (i₀.val + 1), by have := (Finset.mem_filter.mp hj).2; dsimp only [c_suf, m']; omega⟩,
        Finset.mem_univ _, Fin.ext (by have := (Finset.mem_filter.mp hj).2; dsimp only; omega)⟩)
      (fun j _ => by
        have hjlt : j.val < m' := j.isLt
        dsimp only [c_suf]
        have h1 : (⟨i₀.val + 1 + j.castSucc.val, by simp only [Fin.val_castSucc]; dsimp only [m'] at hjlt; omega⟩ : Fin (c.n + 1)) =
            (⟨i₀.val + 1 + j.val, by dsimp only [m'] at hjlt; omega⟩ : Fin c.n).castSucc := Fin.ext (by simp)
        have h2 : (⟨i₀.val + 1 + j.succ.val, by simp only [Fin.val_succ]; dsimp only [m'] at hjlt; omega⟩ : Fin (c.n + 1)) =
            (⟨i₀.val + 1 + j.val, by dsimp only [m'] at hjlt; omega⟩ : Fin c.n).succ := Fin.ext (by simp; omega)
        rw [h1, h2])
  have hmid : dist (c.pt i₀.castSucc) q + dist q (c.pt i₀.succ) = dist (c.pt i₀.castSucc) (c.pt i₀.succ) := by
    have hadd := (euclidAmbient (k + 2)).seg_add_dist (c.pt i₀.castSucc) (c.pt i₀.succ) (c.step_lt i₀) t₀ t₀ le_rfl
    simpa [q, euclidAmbient, dist_self] using hadd
  have hsum_split : c.len =
      (∑ i ∈ Finset.univ.filter (fun i : Fin c.n => i.val < i₀.val), dist (c.pt i.castSucc) (c.pt i.succ)) +
      dist (c.pt i₀.castSucc) (c.pt i₀.succ) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin c.n => i₀.val < i.val), dist (c.pt i.castSucc) (c.pt i.succ)) := by
    unfold GeoChain.len
    have huniv : (Finset.univ : Finset (Fin c.n)) =
        (Finset.univ.filter (fun i : Fin c.n => i.val < i₀.val)) ∪
        ({i₀} ∪ Finset.univ.filter (fun i : Fin c.n => i₀.val < i.val)) := by
      ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
        true_and, true_iff, Fin.ext_iff]; omega
    conv_lhs => rw [huniv]
    rw [Finset.sum_union, Finset.sum_union, Finset.sum_singleton]
    · ring
    · rw [Finset.disjoint_left]; intro i hi1 hi2
      rw [Finset.mem_singleton] at hi1; subst hi1; exact lt_irrefl _ (Finset.mem_filter.mp hi2).2
    · rw [Finset.disjoint_left]; intro i hi1 hi2
      have h1' := (Finset.mem_filter.mp hi1).2
      rcases Finset.mem_union.mp hi2 with h2' | h2'
      · rw [Finset.mem_singleton] at h2'; subst h2'; exact lt_irrefl _ h1'
      · exact lt_asymm h1' (Finset.mem_filter.mp h2').2
  have htri1 := dist_triangle z₁.val (c.pt i₀.castSucc) q
  have htri2 := dist_triangle q (c.pt i₀.succ) z₂.val
  have hq1 := dist_triangle q z₁.val x₀
  have hq2 := dist_triangle q z₂.val x₀
  rw [dist_comm q z₁.val] at hq1
  linarith

set_option maxHeartbeats 800000 in
/-- **Exact Euclidean local cone metric:**
    Under the hypotheses of `euclid_cone_sep` (with `ρ ≤ 1 / 2`), for all `r₁, r₂ ∈ (0, ρ / 2)`
    and `ω₁, ω₂ : PathMetric Λ`,
    `dist (x₀ + r₁ • ω₁) (x₀ + r₂ • ω₂) = euclideanConeDistFormula r₁ r₂ (dist ω₁ ω₂)`! -/
theorem euclid_cone_dist_eq (D : OpenDomain (euclidAmbient (k + 2)))
    (x₀ : EuclideanVec (k + 2)) {ρ : ℝ} (hρ : 0 < ρ) (hρ_le : ρ ≤ 1 / 2)
    (Λ : OpenDomain (sphereAmbient (k + 1)))
    (hC_sub : ∀ r : ℝ, 0 < r → r < 2 * ρ → ∀ ω : ArcSphere (k + 1), ω ∈ Λ.U →
      x₀ + r • ω.toSphere.1 ∈ D.U)
    (hC_clopen : ∀ (a b : EuclideanVec (k + 2)), dist a b < 2 →
      (∀ t : Set.Icc (0 : ℝ) 1, (1 - (t : ℝ)) • a + (t : ℝ) • b ∈ Metric.ball x₀ (2 * ρ) ∩ D.U) →
      (∃ (r : ℝ) (ω : ArcSphere (k + 1)), 0 < r ∧ r < 2 * ρ ∧ ω ∈ Λ.U ∧ a = x₀ + r • ω.toSphere.1) →
      ∀ t : Set.Icc (0 : ℝ) 1, ∃ (r : ℝ) (ω : ArcSphere (k + 1)), 0 < r ∧ r < 2 * ρ ∧ ω ∈ Λ.U ∧
        (1 - (t : ℝ)) • a + (t : ℝ) • b = x₀ + r • ω.toSphere.1)
    (r₁ r₂ : Set.Ioo (0 : ℝ) (ρ / 2)) (ω₁ ω₂ : PathMetric Λ) :
    let p₁ : PathMetric D := ⟨x₀ + r₁.1 • ω₁.val.toSphere.1, hC_sub r₁.1 r₁.2.1 (by linarith [r₁.2.2]) ω₁.val ω₁.mem⟩
    let p₂ : PathMetric D := ⟨x₀ + r₂.1 • ω₂.val.toSphere.1, hC_sub r₂.1 r₂.2.1 (by linarith [r₂.2.2]) ω₂.val ω₂.mem⟩
    dist p₁ p₂ = euclideanConeDistFormula r₁.1 r₂.1 (dist ω₁ ω₂) := by
  intro p₁ p₂
  apply le_antisymm
  · -- Direction 1 (`≤`): unfold any chain `c` in `Λ.U` from `ω₁` to `ω₂`!
    -- Helper: lift any step `(a, η_a) → (b, η_b)` with `0 < a, b < ρ / 2` and `dist η_a η_b < π / 2` and `sphSeg ⊆ Λ.U`.
    have hstep_in_C : ∀ {a b : ℝ}, 0 < a → a < ρ / 2 → 0 < b → b < ρ / 2 →
        ∀ {η₁ η₂ : ArcSphere (k + 1)}, dist η₁ η₂ < Real.pi / 2 →
        (∀ u : Set.Icc (0 : ℝ) 1, ArcSphere.sphSeg η₁ η₂ u ∈ Λ.U) →
        dist (x₀ + a • η₁.toSphere.1) (x₀ + b • η₂.toSphere.1) < 2 ∧
        ∀ t : Set.Icc (0 : ℝ) 1,
          (1 - (t : ℝ)) • (x₀ + a • η₁.toSphere.1) + (t : ℝ) • (x₀ + b • η₂.toSphere.1) ∈ D.U := by
      intro a b ha0 ha hb0 hb η₁ η₂ hlt hseg
      refine ⟨?_, fun t => ?_⟩
      · calc dist (x₀ + a • η₁.toSphere.1) (x₀ + b • η₂.toSphere.1)
            ≤ dist (x₀ + a • η₁.toSphere.1) x₀ + dist x₀ (x₀ + b • η₂.toSphere.1) := dist_triangle _ _ _
          _ = a + b := by
              rw [dist_comm x₀, dist_eq_norm, dist_eq_norm, add_sub_cancel_left, add_sub_cancel_left,
                norm_smul, norm_smul, Real.norm_of_nonneg ha0.le, Real.norm_of_nonneg hb0.le,
                η₁.norm_vec, η₂.norm_vec, mul_one, mul_one]
          _ < 2 := by linarith
      · set v := (1 - (t : ℝ)) • (a • η₁.toSphere.1) + (t : ℝ) • (b • η₂.toSphere.1)
        have hcomb : (1 - (t : ℝ)) • (x₀ + a • η₁.toSphere.1) + (t : ℝ) • (x₀ + b • η₂.toSphere.1) =
            x₀ + v := by simp only [v]; module
        rw [hcomb]
        set D0 := (1 - (t : ℝ)) * a + (t : ℝ) * b
        have hD0_pos : 0 < D0 := by
          dsimp only [D0]
          rcases eq_or_lt_of_le t.2.1 with ht0 | ht_pos
          · rw [← ht0]; linarith
          · rcases eq_or_lt_of_le t.2.2 with ht1 | ht_lt
            · rw [ht1]; linarith
            · nlinarith
        set u_val := ((t : ℝ) * b) / D0
        have hu0 : 0 ≤ u_val := div_nonneg (mul_nonneg t.2.1 hb0.le) hD0_pos.le
        have hu1 : u_val ≤ 1 := (div_le_one hD0_pos).mpr (by dsimp only [D0]; linarith [mul_nonneg (sub_nonneg.mpr t.2.2) ha0.le])
        let u : Set.Icc (0 : ℝ) 1 := ⟨u_val, hu0, hu1⟩
        have h1u : 1 - u_val = ((1 - (t : ℝ)) * a) / D0 := by
          dsimp only [u_val]
          rw [sub_eq_iff_eq_add, ← add_div, eq_div_iff hD0_pos.ne']
          dsimp only [D0]; ring
        set Z := (1 - u_val) • η₁.toSphere.1 + u_val • η₂.toSphere.1
        have hZ_ne : Z ≠ 0 := ArcSphere.linComb_ne_zero_of_dist_lt_pi (lt_trans hlt (half_lt_self Real.pi_pos)) u
        have hZ_pos : 0 < ‖Z‖ := norm_pos_iff.mpr hZ_ne
        have hv_eq : v = (D0 * ‖Z‖) • (ArcSphere.sphSeg η₁ η₂ u).toSphere.1 := by
          rw [ArcSphere.sphSeg_val (lt_trans hlt (half_lt_self Real.pi_pos)) u]
          change (1 - (t : ℝ)) • (a • η₁.toSphere.1) + (t : ℝ) • (b • η₂.toSphere.1) =
            (D0 * ‖Z‖) • (‖Z‖⁻¹ • Z)
          conv_rhs => rw [smul_smul, mul_assoc, mul_inv_cancel₀ hZ_pos.ne', mul_one]
          simp only [Z, h1u, u_val, smul_add, smul_smul]
          congr 1 <;> (congr 1; field_simp [hD0_pos.ne'])
        have hnorm_v : D0 * ‖Z‖ < 2 * ρ := by
          have hZ_le : ‖Z‖ ≤ 1 := by
            calc ‖Z‖ ≤ ‖(1 - u_val) • η₁.toSphere.1‖ + ‖u_val • η₂.toSphere.1‖ := norm_add_le _ _
              _ = (1 - u_val) + u_val := by
                  rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hu1),
                    Real.norm_of_nonneg hu0, η₁.norm_vec, η₂.norm_vec, mul_one, mul_one]
              _ = 1 := by ring
          have hD0_lt : D0 < ρ / 2 := by
            dsimp only [D0]
            rcases eq_or_lt_of_le t.2.1 with ht0 | ht_pos
            · rw [← ht0]; linarith
            · rcases eq_or_lt_of_le t.2.2 with ht1 | ht_lt
              · rw [ht1]; linarith
              · nlinarith
          nlinarith
        rw [hv_eq]
        exact hC_sub (D0 * ‖Z‖) (mul_pos hD0_pos hZ_pos) hnorm_v (ArcSphere.sphSeg η₁ η₂ u) (hseg u)
    -- Show `dist p₁ p₂ ≤ euclideanConeDistFormula r₁.1 r₂.1 c.len` for every chain `c` in `Λ.U`!
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hcont := (continuous_euclideanConeDistFormula_angle r₁.1 r₂.1).continuousAt (x := dist ω₁ ω₂)
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousAt_iff.mp hcont ε hε
    obtain ⟨c, hc⟩ := PathMetric.exists_chain_lt (x := ω₁) (y := ω₂) hδ
    have hcd_le : euclideanConeDistFormula r₁.1 r₂.1 c.len ≤
        euclideanConeDistFormula r₁.1 r₂.1 (dist ω₁ ω₂) + ε := by
      have hle_ω : dist ω₁ ω₂ ≤ c.len := PathMetric.pdist_le_len c
      have hc' : c.len < dist ω₁ ω₂ + δ := hc
      have hres := hδ_lt (x := c.len) (by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle_ω)]
        linarith)
      rw [Real.dist_eq] at hres
      linarith [(abs_lt.mp hres).2]
    refine le_trans ?_ hcd_le
    -- Split into `c.len = 0`, `0 < c.len < π`, and `π ≤ c.len`.
    rcases lt_or_ge c.len Real.pi with hL_pi | hL_ge
    · by_cases hL0 : c.len = 0
      · have hωeq : ω₁.val = ω₂.val :=
          eq_of_dist_eq_zero (le_antisymm (hL0 ▸ c.dist_le_len) dist_nonneg)
        have hstep := hstep_in_C r₁.2.1 r₁.2.2 r₂.2.1 r₂.2.2 (η₁ := ω₁.val) (η₂ := ω₂.val)
          (by rw [hωeq, dist_self]; positivity)
          (fun u => by rw [hωeq, sphSeg_self]; exact ω₂.mem)
        have hle : dist p₁ p₂ ≤ (GeoChain.single (G := euclidAmbient (k + 2)) (U := D.U) hstep.1 hstep.2).len :=
          PathMetric.pdist_le_len (x := p₁) (y := p₂) (GeoChain.single hstep.1 hstep.2)
        have hls := geoChain_len_single (G := euclidAmbient (k + 2)) (U := D.U) hstep.1 hstep.2
        rw [hls] at hle
        refine hle.trans (le_of_eq ?_)
        rw [dist_euclid_cone_pts x₀ ω₁.val ω₂.val, hL0]
        congr 1; rw [hωeq, dist_self]
      · have hL_pos : 0 < c.len := lt_of_le_of_ne c.len_nonneg (Ne.symm hL0)
        -- Unfold `c` along the 2D straight segment from `A = (r₁, 0)` to `B = (r₂ cos L, r₂ sin L)`!
        let Φ : Fin (c.n + 1) → ℝ := fun j =>
          ∑ i ∈ Finset.univ.filter (fun i : Fin c.n => i.val < j.val), dist (c.pt i.castSucc) (c.pt i.succ)
        have hΦ0 : Φ 0 = 0 := by simp [Φ]
        have hΦlast : Φ (Fin.last c.n) = c.len := by
          unfold Φ GeoChain.len
          congr 1; ext i; simp [i.isLt]
        have hΦ_mono : Monotone Φ := fun a b hab => Finset.sum_le_sum_of_subset_of_nonneg
          (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hab⟩)
          (fun _ _ _ => dist_nonneg)
        have hΦ_step : ∀ i : Fin c.n, Φ i.succ - Φ i.castSucc = dist (c.pt i.castSucc) (c.pt i.succ) := by
          intro i
          have hfil : Finset.univ.filter (fun j : Fin c.n => j.val < i.val + 1) =
              insert i (Finset.univ.filter (fun j : Fin c.n => j.val < i.val)) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
          have hnot : i ∉ Finset.univ.filter (fun j : Fin c.n => j.val < i.val) := by simp
          dsimp only [Φ]; rw [Fin.val_succ, Fin.val_castSucc, hfil, Finset.sum_insert hnot]; ring
        have hsinL : 0 < Real.sin c.len := Real.sin_pos_of_pos_of_lt_pi hL_pos hL_pi
        let Den : Fin (c.n + 1) → ℝ := fun j => r₁.1 * Real.sin (Φ j) + r₂.1 * Real.sin (c.len - Φ j)
        have hΦ_le : ∀ j, Φ j ≤ c.len := fun j => hΦlast ▸ hΦ_mono (Fin.le_last j)
        have hΦ_nn : ∀ j, 0 ≤ Φ j := fun j => hΦ0 ▸ hΦ_mono (Fin.zero_le j)
        have hr1_pos : 0 < r₁.1 := r₁.2.1
        have hr2_pos : 0 < r₂.1 := r₂.2.1
        have hDen_pos : ∀ j, 0 < Den j := by
          intro j
          rcases eq_or_lt_of_le (hΦ_nn j) with h0 | hpos
          · dsimp only [Den]; rw [← h0, Real.sin_zero, sub_zero, mul_zero, zero_add]; exact mul_pos hr2_pos hsinL
          · rcases eq_or_lt_of_le (hΦ_le j) with hL | hlt
            · dsimp only [Den]; rw [hL, sub_self, Real.sin_zero, mul_zero, add_zero]; exact mul_pos hr1_pos hsinL
            · have hs1 : 0 < Real.sin (Φ j) := Real.sin_pos_of_pos_of_lt_pi hpos (lt_trans hlt hL_pi)
              have hs2 : 0 < Real.sin (c.len - Φ j) := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hlt) (by linarith)
              dsimp only [Den]; positivity
        let s : Fin (c.n + 1) → ℝ := fun j => (r₁.1 * Real.sin (Φ j)) / Den j
        let rad : Fin (c.n + 1) → ℝ := fun j => (r₁.1 * r₂.1 * Real.sin c.len) / Den j
        have hrad_pos : ∀ j, 0 < rad j := fun j => div_pos (mul_pos (mul_pos hr1_pos hr2_pos) hsinL) (hDen_pos j)
        have hrad0 : rad 0 = r₁.1 := by
          dsimp only [rad, Den]; rw [hΦ0, Real.sin_zero, sub_zero, mul_zero, zero_add]
          field_simp [hr2_pos.ne', hsinL.ne']
        have hradlast : rad (Fin.last c.n) = r₂.1 := by
          dsimp only [rad, Den]; rw [hΦlast, sub_self, Real.sin_zero, mul_zero, add_zero]
          field_simp [hr1_pos.ne', hsinL.ne']
        let A2 : EuclideanVec 2 := WithLp.toLp 2 ![r₁.1, 0]
        let B2 : EuclideanVec 2 := WithLp.toLp 2 ![r₂.1 * Real.cos c.len, r₂.1 * Real.sin c.len]
        let P2 : Fin (c.n + 1) → EuclideanVec 2 := fun j => (1 - s j) • A2 + s j • B2
        have h1s : ∀ j, 1 - s j = (r₂.1 * Real.sin (c.len - Φ j)) / Den j := fun j => by
          dsimp only [s]
          rw [sub_eq_iff_eq_add, ← add_div, eq_div_iff (hDen_pos j).ne']
          dsimp only [Den]; ring
        have hP2_polar : ∀ j, P2 j = WithLp.toLp 2 ![rad j * Real.cos (Φ j), rad j * Real.sin (Φ j)] := by
          intro j; ext idx; fin_cases idx
          · change (1 - s j) * r₁.1 + s j * (r₂.1 * Real.cos c.len) = rad j * Real.cos (Φ j)
            rw [h1s j]; dsimp only [s, rad]
            have htrig : Real.sin (c.len - Φ j) + Real.sin (Φ j) * Real.cos c.len =
                Real.sin c.len * Real.cos (Φ j) := by rw [Real.sin_sub]; ring
            rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_mul_eq_mul_div]
            congr 1; linear_combination r₁.1 * r₂.1 * htrig
          · change (1 - s j) * 0 + s j * (r₂.1 * Real.sin c.len) = rad j * Real.sin (Φ j)
            dsimp only [s, rad]; ring
        have hrad_lt : ∀ j, rad j < ρ / 2 := by
          intro j
          have hP2_norm : ‖P2 j‖ = rad j := by
            rw [hP2_polar j, EuclideanSpace.norm_eq, Fin.sum_univ_two]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
            have hsc := Real.sin_sq_add_cos_sq (Φ j)
            rw [show (rad j * Real.cos (Φ j)) ^ 2 + (rad j * Real.sin (Φ j)) ^ 2 = rad j ^ 2 by nlinarith,
              Real.sqrt_sq (hrad_pos j).le]
          have hs0 : 0 ≤ s j := div_nonneg (mul_nonneg r₁.2.1.le (Real.sin_nonneg_of_nonneg_of_le_pi (hΦ_nn j) ((hΦ_le j).trans hL_pi.le))) (hDen_pos j).le
          have hs1 : s j ≤ 1 := by
            rw [sub_nonneg.symm, h1s j]
            exact div_nonneg (mul_nonneg r₂.2.1.le (Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr (hΦ_le j)) (by linarith [hΦ_nn j]))) (hDen_pos j).le
          have hA2 : ‖A2‖ = r₁.1 := by
            rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [A2, Real.sqrt_sq r₁.2.1.le]
          have hB2 : ‖B2‖ = r₂.1 := by
            rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
            simp only [B2, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
            have hsc := Real.sin_sq_add_cos_sq c.len
            rw [show (r₂.1 * Real.cos c.len) ^ 2 + (r₂.1 * Real.sin c.len) ^ 2 = r₂.1 ^ 2 by nlinarith,
              Real.sqrt_sq r₂.2.1.le]
          calc rad j = ‖P2 j‖ := hP2_norm.symm
            _ ≤ ‖(1 - s j) • A2‖ + ‖s j • B2‖ := norm_add_le _ _
            _ = (1 - s j) * r₁.1 + s j * r₂.1 := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs1),
                  Real.norm_of_nonneg hs0, hA2, hB2]
            _ < (1 - s j) * (ρ / 2) + s j * (ρ / 2) := by
                rcases eq_or_lt_of_le hs0 with h0 | hpos
                · rw [← h0]; linarith [r₁.2.2]
                · rcases eq_or_lt_of_le hs1 with h1 | hlt
                  · rw [h1]; linarith [r₂.2.2]
                  · nlinarith [r₁.2.2, r₂.2.2]
            _ = ρ / 2 := by ring
        -- Lift `j ↦ x₀ + rad j • c.pt j` to a `GeoChain` in `D.U`!
        let c_lift : GeoChain (euclidAmbient (k + 2)) D.U p₁.val p₂.val :=
          { n := c.n
            pt := fun j => x₀ + rad j • (c.pt j).toSphere.1
            start_eq := by simp [p₁, hrad0, c.start_eq]
            end_eq := by simp [p₂, hradlast, c.end_eq]
            step_lt := fun i => (hstep_in_C (hrad_pos i.castSucc) (hrad_lt i.castSucc)
              (hrad_pos i.succ) (hrad_lt i.succ) (c.step_lt i) (c.step_mem i)).1
            step_mem := fun i => (hstep_in_C (hrad_pos i.castSucc) (hrad_lt i.castSucc)
              (hrad_pos i.succ) (hrad_lt i.succ) (c.step_lt i) (c.step_mem i)).2 }
        -- `c_lift.len = ∑ dist (P2 i) (P2 (i+1)) = dist A2 B2 = euclideanConeDistFormula r₁ r₂ c.len`!
        have hs_mono : ∀ i : Fin c.n, s i.castSucc ≤ s i.succ := by
          intro i
          rw [← sub_nonneg]
          dsimp only [s]
          have hdiff : r₁.1 * Real.sin (Φ i.succ) / Den i.succ -
              r₁.1 * Real.sin (Φ i.castSucc) / Den i.castSucc =
              r₁.1 * r₂.1 * Real.sin (Φ i.succ - Φ i.castSucc) * Real.sin c.len /
                (Den i.succ * Den i.castSucc) := by
            have hid := sin_sub_sin_id (Φ i.succ) (Φ i.castSucc) c.len
            rw [div_sub_div _ _ (hDen_pos i.succ).ne' (hDen_pos i.castSucc).ne']
            congr 1; dsimp only [Den]; linear_combination r₁.1 * r₂.1 * hid
          rw [hdiff]
          have hα_nn : 0 ≤ Φ i.succ - Φ i.castSucc := by rw [hΦ_step i]; exact dist_nonneg
          have hα_pi : Φ i.succ - Φ i.castSucc ≤ Real.pi := by
            rw [hΦ_step i]; exact hd_sphericalArcDist_le_pi _ _
          have hsin_α : 0 ≤ Real.sin (Φ i.succ - Φ i.castSucc) :=
            Real.sin_nonneg_of_nonneg_of_le_pi hα_nn hα_pi
          have hd1 := hDen_pos i.succ
          have hd2 := hDen_pos i.castSucc
          positivity
        have hstep_eq : ∀ i : Fin c.n,
            dist (c_lift.pt i.castSucc) (c_lift.pt i.succ) = (s i.succ - s i.castSucc) * dist A2 B2 := by
          intro i
          have h1 : dist (c_lift.pt i.castSucc) (c_lift.pt i.succ) = dist (P2 i.castSucc) (P2 i.succ) := by
            change dist (x₀ + rad i.castSucc • (c.pt i.castSucc).toSphere.1)
              (x₀ + rad i.succ • (c.pt i.succ).toSphere.1) = _
            rw [dist_euclid_cone_pts, hP2_polar i.castSucc, hP2_polar i.succ, dist_eq_norm,
              EuclideanSpace.norm_eq, Fin.sum_univ_two]
            unfold euclideanConeDistFormula
            have hle_pi : dist (c.pt i.castSucc) (c.pt i.succ) ≤ Real.pi := hd_sphericalArcDist_le_pi _ _
            rw [min_eq_left hle_pi, ← hΦ_step i]
            congr 1
            simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
            have hsc1 := Real.sin_sq_add_cos_sq (Φ i.castSucc)
            have hsc2 := Real.sin_sq_add_cos_sq (Φ i.succ)
            rw [Real.cos_sub]
            nlinarith
          rw [h1, dist_eq_norm, dist_eq_norm]
          have hsub : P2 i.castSucc - P2 i.succ = (s i.succ - s i.castSucc) • (A2 - B2) := by
            simp only [P2]; module
          rw [hsub, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (hs_mono i))]
        have hlen_eq : c_lift.len = dist A2 B2 := by
          unfold GeoChain.len
          simp_rw [hstep_eq]
          rw [← Finset.sum_mul]
          have htele : ∀ (m : ℕ) (f : Fin (m + 1) → ℝ),
              ∑ i : Fin m, (f i.succ - f i.castSucc) = f (Fin.last m) - f 0 := by
            intro m f; induction m with
            | zero => simp
            | succ m ih =>
              rw [Fin.sum_univ_castSucc]
              have hsc : ∀ i : Fin m, f i.castSucc.succ - f i.castSucc.castSucc =
                  f i.succ.castSucc - f i.castSucc.castSucc := fun i => by rw [Fin.succ_castSucc]
              simp_rw [hsc]
              rw [ih (fun j => f j.castSucc)]
              change (f (Fin.last m).castSucc - f 0) + (f (Fin.last (m + 1)) - f (Fin.last m).castSucc) = _
              ring
          rw [htele c.n s]
          have hs0 : s 0 = 0 := by simp [s, hΦ0]
          have hslast : s (Fin.last c.n) = 1 := by
            dsimp only [s, Den]; rw [hΦlast, sub_self, Real.sin_zero, mul_zero, add_zero]
            exact div_self (mul_pos r₁.2.1 hsinL).ne'
          rw [hs0, hslast, sub_zero, one_mul]
        have hAB2 : dist A2 B2 = euclideanConeDistFormula r₁.1 r₂.1 c.len := by
          rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
          unfold euclideanConeDistFormula
          rw [min_eq_left hL_pi.le]
          congr 1
          simp only [A2, B2, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Real.norm_eq_abs, sq_abs, zero_sub, neg_sq]
          have hsc := Real.sin_sq_add_cos_sq c.len
          nlinarith
        have hle := PathMetric.pdist_le_len (x := p₁) (y := p₂) c_lift
        rwa [hlen_eq, hAB2] at hle
    · -- `π ≤ c.len`: `euclideanConeDistFormula r₁ r₂ c.len = r₁ + r₂`!
      -- Walk radially in to tiny `δ`, follow `c` at constant radius `δ`, walk radially out!
      have hval : euclideanConeDistFormula r₁.1 r₂.1 c.len = r₁.1 + r₂.1 := by
        unfold euclideanConeDistFormula
        rw [min_eq_right hL_ge, Real.cos_pi,
          show r₁.1 ^ 2 + r₂.1 ^ 2 - 2 * r₁.1 * r₂.1 * -1 = (r₁.1 + r₂.1) ^ 2 by ring,
          Real.sqrt_sq (add_nonneg r₁.2.1.le r₂.2.1.le)]
      rw [hval]
      refine le_of_forall_pos_le_add fun η hη => ?_
      set δ := min (min (r₁.1 / 2) (r₂.1 / 2)) (η / (2 * (c.len + 1)))
      have hδ0 : 0 < δ := lt_min (lt_min (half_pos r₁.2.1) (half_pos r₂.2.1))
        (div_pos hη (by linarith [c.len_nonneg]))
      have hδ_lt : δ < ρ / 2 := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _))
        (lt_trans (half_lt_self r₁.2.1) r₁.2.2)
      have hstep1 := hstep_in_C r₁.2.1 r₁.2.2 hδ0 hδ_lt (η₁ := ω₁.val) (η₂ := ω₁.val)
        (by rw [dist_self]; positivity)
        (fun u => by rw [sphSeg_self]; exact ω₁.mem)
      have hstep2 := hstep_in_C hδ0 hδ_lt r₂.2.1 r₂.2.2 (η₁ := ω₂.val) (η₂ := ω₂.val)
        (by rw [dist_self]; positivity)
        (fun u => by rw [sphSeg_self]; exact ω₂.mem)
      let c_mid : GeoChain (euclidAmbient (k + 2)) D.U
          (x₀ + δ • ω₁.val.toSphere.1) (x₀ + δ • ω₂.val.toSphere.1) :=
        { n := c.n
          pt := fun j => x₀ + δ • (c.pt j).toSphere.1
          start_eq := by simp [c.start_eq]
          end_eq := by simp [c.end_eq]
          step_lt := fun i => (hstep_in_C hδ0 hδ_lt hδ0 hδ_lt (c.step_lt i) (c.step_mem i)).1
          step_mem := fun i => (hstep_in_C hδ0 hδ_lt hδ0 hδ_lt (c.step_lt i) (c.step_mem i)).2 }
      have hc_mid_len : c_mid.len ≤ δ * c.len := by
        unfold GeoChain.len
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        change dist (x₀ + δ • (c.pt i.castSucc).toSphere.1) (x₀ + δ • (c.pt i.succ).toSphere.1) ≤ _
        rw [dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hδ0.le]
        exact mul_le_mul_of_nonneg_left (hd_euclidean_norm_le_sphericalArcDist _ _) hδ0.le
      let c_tot := ((GeoChain.single (G := euclidAmbient (k + 2)) (U := D.U) hstep1.1 hstep1.2).append c_mid).append
        (GeoChain.single (G := euclidAmbient (k + 2)) (U := D.U) hstep2.1 hstep2.2)
      have hle : dist p₁ p₂ ≤ c_tot.len := PathMetric.pdist_le_len (x := p₁) (y := p₂) c_tot
      dsimp only [c_tot] at hle
      have hls1 := geoChain_len_single (G := euclidAmbient (k + 2)) (U := D.U) hstep1.1 hstep1.2
      have hls2 := geoChain_len_single (G := euclidAmbient (k + 2)) (U := D.U) hstep2.1 hstep2.2
      rw [GeoChain.len_append, GeoChain.len_append, hls1, hls2] at hle
      have hd1 : dist p₁.val (x₀ + δ • ω₁.val.toSphere.1) = r₁.1 - δ := by
        change dist (x₀ + r₁.1 • ω₁.val.toSphere.1) (x₀ + δ • ω₁.val.toSphere.1) = r₁.1 - δ
        have hδr1 : δ ≤ r₁.1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
        rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, ω₁.val.norm_vec, mul_one,
          Real.norm_of_nonneg (by linarith)]
      have hd2 : dist (x₀ + δ • ω₂.val.toSphere.1) p₂.val = r₂.1 - δ := by
        change dist (x₀ + δ • ω₂.val.toSphere.1) (x₀ + r₂.1 • ω₂.val.toSphere.1) = r₂.1 - δ
        have hδr2 : δ ≤ r₂.1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
        rw [dist_comm, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, ω₂.val.norm_vec, mul_one,
          Real.norm_of_nonneg (by linarith)]
      have hδc : δ * c.len ≤ η := by
        have h1 : δ ≤ η / (2 * (c.len + 1)) := min_le_right _ _
        have hpos : 0 < 2 * (c.len + 1) := by linarith [c.len_nonneg]
        calc δ * c.len ≤ (η / (2 * (c.len + 1))) * c.len := mul_le_mul_of_nonneg_right h1 c.len_nonneg
          _ ≤ (η / (2 * (c.len + 1))) * (2 * (c.len + 1)) :=
              mul_le_mul_of_nonneg_left (by linarith [c.len_nonneg]) (div_nonneg hη.le hpos.le)
          _ = η := div_mul_cancel₀ η hpos.ne'
      linarith
  · -- Direction 2 (`≥`): any chain `c` in `D.U` from `p₁` to `p₂` either exits `B(x₀, ρ)` (length `> r₁ + r₂`),
    -- or stays in `C ∩ B(x₀, ρ)` and projects radially to a `GeoChain` in `Λ.U`!
    refine le_csInf (PathMetric.pdist_nonempty p₁ p₂) ?_
    rintro _ ⟨c, rfl⟩
    by_cases hexit : ∃ (i : Fin c.n) (t : Set.Icc (0 : ℝ) 1),
        ρ ≤ dist ((1 - (t : ℝ)) • c.pt i.castSucc + (t : ℝ) • c.pt i.succ) x₀
    · -- Exiting `B(x₀, ρ)` gives `c.len ≥ (ρ - r₁) + (ρ - r₂) > r₁ + r₂ ≥ euclideanConeDistFormula r₁ r₂ _`.
      obtain ⟨i₀, t₀, hge⟩ := hexit
      set q := (1 - (t₀ : ℝ)) • c.pt i₀.castSucc + (t₀ : ℝ) • c.pt i₀.succ
      have h1 : dist p₁.val (c.pt i₀.castSucc) ≤
          ∑ i ∈ Finset.univ.filter (fun i : Fin c.n => i.val < i₀.val), dist (c.pt i.castSucc) (c.pt i.succ) := by
        let c_pre : GeoChain (euclidAmbient (k + 2)) D.U p₁.val (c.pt i₀.castSucc) :=
          { n := i₀.val, pt := fun j => c.pt ⟨j.val, by omega⟩, start_eq := c.start_eq, end_eq := rfl,
            step_lt := fun j => c.step_lt ⟨j.val, by omega⟩, step_mem := fun j t => c.step_mem ⟨j.val, by omega⟩ t }
        refine c_pre.dist_le_len.trans (le_of_eq ?_)
        unfold GeoChain.len
        refine Finset.sum_nbij (fun j : Fin i₀.val => (⟨j.val, by omega⟩ : Fin c.n))
          (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
          (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin c.n → ℕ) h))
          (fun j hj => ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
      have h2 : dist (c.pt i₀.succ) p₂.val ≤
          ∑ i ∈ Finset.univ.filter (fun i : Fin c.n => i₀.val < i.val), dist (c.pt i.castSucc) (c.pt i.succ) := by
        let m' := c.n - (i₀.val + 1)
        let c_suf : GeoChain (euclidAmbient (k + 2)) D.U (c.pt i₀.succ) p₂.val :=
          { n := m', pt := fun j => c.pt ⟨i₀.val + 1 + j.val, by omega⟩,
            start_eq := by congr 1
            end_eq := by
              have hl : (⟨i₀.val + 1 + (Fin.last m').val, by dsimp only [m']; omega⟩ : Fin (c.n + 1)) =
                  Fin.last c.n := Fin.ext (by dsimp only [Fin.val_last, m']; omega)
              exact (congrArg c.pt hl).trans c.end_eq
            step_lt := fun j => by
              have h1 : (⟨i₀.val + 1 + j.castSucc.val, by omega⟩ : Fin (c.n + 1)) =
                  (⟨i₀.val + 1 + j.val, by omega⟩ : Fin c.n).castSucc := Fin.ext (by simp)
              have h2 : (⟨i₀.val + 1 + j.succ.val, by omega⟩ : Fin (c.n + 1)) =
                  (⟨i₀.val + 1 + j.val, by omega⟩ : Fin c.n).succ := Fin.ext (by simp; omega)
              rw [h1, h2]; exact c.step_lt ⟨i₀.val + 1 + j.val, by omega⟩
            step_mem := fun j t => by
              have h1 : (⟨i₀.val + 1 + j.castSucc.val, by omega⟩ : Fin (c.n + 1)) =
                  (⟨i₀.val + 1 + j.val, by omega⟩ : Fin c.n).castSucc := Fin.ext (by simp)
              have h2 : (⟨i₀.val + 1 + j.succ.val, by omega⟩ : Fin (c.n + 1)) =
                  (⟨i₀.val + 1 + j.val, by omega⟩ : Fin c.n).succ := Fin.ext (by simp; omega)
              rw [h1, h2]; exact c.step_mem ⟨i₀.val + 1 + j.val, by omega⟩ t }
        refine c_suf.dist_le_len.trans (le_of_eq ?_)
        unfold GeoChain.len
        refine Finset.sum_nbij (fun j : Fin m' => (⟨i₀.val + 1 + j.val, by omega⟩ : Fin c.n))
          (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩)
          (fun _ _ _ _ h => Fin.ext (by have := congrArg (Fin.val : Fin c.n → ℕ) h; dsimp only at this; omega))
          (fun j hj => ⟨⟨j.val - (i₀.val + 1), by have := (Finset.mem_filter.mp hj).2; dsimp only [c_suf, m']; omega⟩,
            Finset.mem_univ _, Fin.ext (by have := (Finset.mem_filter.mp hj).2; dsimp only; omega)⟩)
          (fun j _ => by
            have hjlt : j.val < m' := j.isLt
            dsimp only [c_suf]
            have h1 : (⟨i₀.val + 1 + j.castSucc.val, by simp only [Fin.val_castSucc]; dsimp only [m'] at hjlt; omega⟩ : Fin (c.n + 1)) =
                (⟨i₀.val + 1 + j.val, by dsimp only [m'] at hjlt; omega⟩ : Fin c.n).castSucc := Fin.ext (by simp)
            have h2 : (⟨i₀.val + 1 + j.succ.val, by simp only [Fin.val_succ]; dsimp only [m'] at hjlt; omega⟩ : Fin (c.n + 1)) =
                (⟨i₀.val + 1 + j.val, by dsimp only [m'] at hjlt; omega⟩ : Fin c.n).succ := Fin.ext (by simp; omega)
            rw [h1, h2])
      have hmid : dist (c.pt i₀.castSucc) q + dist q (c.pt i₀.succ) = dist (c.pt i₀.castSucc) (c.pt i₀.succ) := by
        simpa [q, euclidAmbient, dist_self] using
          (euclidAmbient (k + 2)).seg_add_dist (c.pt i₀.castSucc) (c.pt i₀.succ) (c.step_lt i₀) t₀ t₀ le_rfl
      have hsum_split : c.len =
          (∑ i ∈ Finset.univ.filter (fun i : Fin c.n => i.val < i₀.val), dist (c.pt i.castSucc) (c.pt i.succ)) +
          dist (c.pt i₀.castSucc) (c.pt i₀.succ) +
          (∑ i ∈ Finset.univ.filter (fun i : Fin c.n => i₀.val < i.val), dist (c.pt i.castSucc) (c.pt i.succ)) := by
        unfold GeoChain.len
        have huniv : (Finset.univ : Finset (Fin c.n)) =
            (Finset.univ.filter (fun i : Fin c.n => i.val < i₀.val)) ∪
            ({i₀} ∪ Finset.univ.filter (fun i : Fin c.n => i₀.val < i.val)) := by
          ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
            true_and, true_iff, Fin.ext_iff]; omega
        conv_lhs => rw [huniv]
        rw [Finset.sum_union, Finset.sum_union, Finset.sum_singleton]
        · ring
        · rw [Finset.disjoint_left]; intro i hi1 hi2
          rw [Finset.mem_singleton] at hi1; subst hi1; exact lt_irrefl _ (Finset.mem_filter.mp hi2).2
        · rw [Finset.disjoint_left]; intro i hi1 hi2
          have h1' := (Finset.mem_filter.mp hi1).2
          rcases Finset.mem_union.mp hi2 with h2' | h2'
          · rw [Finset.mem_singleton] at h2'; subst h2'; exact lt_irrefl _ h1'
          · exact lt_asymm h1' (Finset.mem_filter.mp h2').2
      have hp1x : dist p₁.val x₀ = r₁.1 := by
        simp [p₁, dist_eq_norm, norm_smul, Real.norm_of_nonneg r₁.2.1.le, ω₁.val.norm_vec]
      have hp2x : dist p₂.val x₀ = r₂.1 := by
        simp [p₂, dist_eq_norm, norm_smul, Real.norm_of_nonneg r₂.2.1.le, ω₂.val.norm_vec]
      have htri1 := dist_triangle p₁.val (c.pt i₀.castSucc) q
      have htri2 := dist_triangle q (c.pt i₀.succ) p₂.val
      have hq1 := dist_triangle q p₁.val x₀
      have hq2 := dist_triangle q p₂.val x₀
      rw [dist_comm q p₁.val] at hq1
      have hle_max := euclideanConeDistFormula_mono r₁.2.1.le r₂.2.1.le dist_nonneg
        (le_max_left (dist ω₁ ω₂) Real.pi)
      have hmax : euclideanConeDistFormula r₁.1 r₂.1 (max (dist ω₁ ω₂) Real.pi) = r₁.1 + r₂.1 := by
        unfold euclideanConeDistFormula
        rw [min_eq_right (le_max_right _ _), Real.cos_pi,
          show r₁.1 ^ 2 + r₂.1 ^ 2 - 2 * r₁.1 * r₂.1 * -1 = (r₁.1 + r₂.1) ^ 2 by ring,
          Real.sqrt_sq (add_nonneg r₁.2.1.le r₂.2.1.le)]
      linarith [r₁.2.2, r₂.2.2]
    · -- Every segment of `c` stays inside `B(x₀, ρ) ∩ D.U`, hence inside `C`!
      push Not at hexit
      have hstay_pt : ∀ (j : ℕ) (hj : j ≤ c.n),
          ∃ (r : ℝ) (ω : ArcSphere (k + 1)), 0 < r ∧ r < 2 * ρ ∧ ω ∈ Λ.U ∧
            c.pt ⟨j, Nat.lt_succ_of_le hj⟩ = x₀ + r • ω.toSphere.1 := by
        intro j
        induction j with
        | zero => intro _; exact ⟨r₁.1, ω₁.val, r₁.2.1, by linarith [r₁.2.2], ω₁.mem, c.start_eq⟩
        | succ j ih =>
          intro hj
          let idx : Fin c.n := ⟨j, hj⟩
          have hstep := hC_clopen (c.pt idx.castSucc) (c.pt idx.succ) (c.step_lt idx)
            (fun t => ⟨Metric.mem_ball.mpr (lt_trans (hexit idx t) (by linarith)), c.step_mem idx t⟩)
            (ih (Nat.le_of_succ_le hj)) 1
          simpa [idx] using hstep
      -- For each step `i : Fin c.n`, every point on `[c.pt i, c.pt (i+1)]` lies in `C`,
      -- so subdividing `[c.pt i, c.pt (i+1)]` finely projects radially to a `GeoChain` in `Λ.U`!
      have hrad_dir : ∀ (y : EuclideanVec (k + 2)),
          (∃ (r : ℝ) (ω : ArcSphere (k + 1)), 0 < r ∧ r < 2 * ρ ∧ ω ∈ Λ.U ∧ y = x₀ + r • ω.toSphere.1) →
          ∃ (r : ℝ) (ω : ArcSphere (k + 1)), 0 < r ∧ ω ∈ Λ.U ∧ y = x₀ + r • ω.toSphere.1 := by
        rintro y ⟨r, ω, hr, _, hω, hy⟩; exact ⟨r, ω, hr, hω, hy⟩
      have hstep_proj : ∀ (a b : EuclideanVec (k + 2)), dist a b < 2 →
          (∀ t : Set.Icc (0 : ℝ) 1, ∃ (r : ℝ) (ω : ArcSphere (k + 1)), 0 < r ∧ r < 2 * ρ ∧ ω ∈ Λ.U ∧
            (1 - (t : ℝ)) • a + (t : ℝ) • b = x₀ + r • ω.toSphere.1) →
          ∀ (ra rb : ℝ) (ωa ωb : ArcSphere (k + 1)),
            0 < ra → 0 < rb → a = x₀ + ra • ωa.toSphere.1 → b = x₀ + rb • ωb.toSphere.1 →
            ∃ c_ω : GeoChain (sphereAmbient (k + 1)) Λ.U ωa ωb,
              euclideanConeDistFormula ra rb c_ω.len ≤ dist a b := by
        intro a b _ hseg ra rb ωa ωb hra hrb ha hb
        -- Continuous radial projection `dirSeg : [0, 1] → ArcSphere (k + 1)` is uniformly continuous on compact `[0, 1]`.
        let segPt : Set.Icc (0 : ℝ) 1 → EuclideanVec (k + 2) := fun t => (1 - (t : ℝ)) • a + (t : ℝ) • b
        have hne_x₀ : ∀ t : Set.Icc (0 : ℝ) 1, segPt t - x₀ ≠ 0 := fun t => by
          obtain ⟨r, ω, hr, _, _, heq⟩ := hseg t
          rw [show segPt t - x₀ = r • ω.toSphere.1 by dsimp only [segPt]; rw [heq]; abel]
          exact smul_ne_zero hr.ne' (fun h0 => by have := ω.norm_vec; rw [h0, norm_zero] at this; norm_num at this)
        let dirSeg : Set.Icc (0 : ℝ) 1 → ArcSphere (k + 1) := fun t =>
          ⟨⟨‖segPt t - x₀‖⁻¹ • (segPt t - x₀), by
            have hp : 0 < ‖segPt t - x₀‖ := norm_pos_iff.mpr (hne_x₀ t)
            rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
              inv_mul_cancel₀ hp.ne']⟩⟩
        have hdir_mem : ∀ t, dirSeg t ∈ Λ.U := fun t => by
          obtain ⟨r, ω, hr, _, hω, heq⟩ := hseg t
          have hsub : segPt t - x₀ = r • ω.toSphere.1 := by dsimp only [segPt]; rw [heq]; abel
          have hdir_eq : dirSeg t = ω := by
            apply ArcSphere.ext; apply Subtype.ext
            simp only [dirSeg, hsub, norm_smul, Real.norm_of_nonneg hr.le, ω.norm_vec, mul_one,
              smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
          rwa [hdir_eq]
        have hdir_cont : Continuous dirSeg := by
          rw [← (ArcSphere.toSphereHomeo (k + 1)).comp_continuous_iff]
          refine Continuous.subtype_mk ?_ _
          have hseg_c : Continuous (fun t : Set.Icc (0 : ℝ) 1 => segPt t - x₀) :=
            (((continuous_const.sub continuous_subtypeVal).smul continuous_const).add
              (continuous_subtypeVal.smul continuous_const)).sub continuous_const
          exact ((continuous_norm.comp hseg_c).inv₀ fun t => norm_ne_zero_iff.mpr (hne_x₀ t)).smul hseg_c
        have huc := isCompact_univ.uniformContinuousOn_of_continuous hdir_cont.continuousOn
        rw [Metric.uniformContinuousOn_iff] at huc
        obtain ⟨δ, hδ, hδ_lt⟩ := huc (Real.pi / 2) (by positivity)
        obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hδ
        let N := N₀ + 1
        have hN : 0 < N := Nat.succ_pos N₀
        have h1N : (1 : ℝ) / (N : ℝ) < δ := by simpa [N, Nat.cast_add, Nat.cast_one] using hN₀
        let grid : Fin (N + 1) → Set.Icc (0 : ℝ) 1 := fun j =>
          ⟨(j.val : ℝ) / (N : ℝ), by positivity, (div_le_one (Nat.cast_pos.mpr hN)).mpr (by exact_mod_cast Nat.le_of_lt_succ j.isLt)⟩
        have hgrid0 : dirSeg (grid 0) = ωa := by
          apply ArcSphere.ext; apply Subtype.ext
          have h0 : segPt (grid 0) - x₀ = ra • ωa.toSphere.1 := by
            simp [segPt, grid, ha]
          simp [dirSeg, h0, norm_smul, Real.norm_of_nonneg hra.le, ωa.norm_vec, smul_smul, inv_mul_cancel₀ hra.ne']
        have hgridN : dirSeg (grid (Fin.last N)) = ωb := by
          apply ArcSphere.ext; apply Subtype.ext
          have h1 : (grid (Fin.last N) : ℝ) = 1 := by simp [grid, div_self ((Nat.cast_ne_zero (R := ℝ)).mpr hN.ne')]
          have hlast : segPt (grid (Fin.last N)) - x₀ = rb • ωb.toSphere.1 := by
            simp [segPt, h1, hb]
          simp [dirSeg, hlast, norm_smul, Real.norm_of_nonneg hrb.le, ωb.norm_vec, smul_smul, inv_mul_cancel₀ hrb.ne']
        have hstep_ang : ∀ i : Fin N, dist (dirSeg (grid i.castSucc)) (dirSeg (grid i.succ)) < Real.pi / 2 := by
          intro i
          apply hδ_lt (grid i.castSucc) (Set.mem_univ _) (grid i.succ) (Set.mem_univ _)
          rw [Subtype.dist_eq, Real.dist_eq]
          change |((i.val : ℝ) / (N : ℝ)) - (((i.val + 1 : ℕ) : ℝ) / (N : ℝ))| < δ
          rw [show ((i.val : ℝ) / (N : ℝ)) - (((i.val + 1 : ℕ) : ℝ) / (N : ℝ)) = -(1 / (N : ℝ)) by push_cast; ring,
            abs_neg, abs_of_pos (by positivity)]
          exact h1N
        have hstep_seg : ∀ i : Fin N, ∀ u : Set.Icc (0 : ℝ) 1,
            ArcSphere.sphSeg (dirSeg (grid i.castSucc)) (dirSeg (grid i.succ)) u ∈ Λ.U := by
          intro i u
          -- Find `v ∈ [0, 1]` such that `(1 - v) (segPt (grid i) - x₀) + v (segPt (grid (i+1)) - x₀)`
          -- points in direction `sphSeg (dirSeg (grid i)) (dirSeg (grid (i+1))) u`!
          set r_i := ‖segPt (grid i.castSucc) - x₀‖
          set r_i1 := ‖segPt (grid i.succ) - x₀‖
          have hr_i : 0 < r_i := norm_pos_iff.mpr (hne_x₀ (grid i.castSucc))
          have hr_i1 : 0 < r_i1 := norm_pos_iff.mpr (hne_x₀ (grid i.succ))
          set D0 := (1 - (u : ℝ)) * r_i1 + (u : ℝ) * r_i
          have hD0 : 0 < D0 := by
            dsimp only [D0]
            rcases eq_or_lt_of_le u.2.1 with hu0 | hu_pos
            · rw [← hu0]; linarith
            · rcases eq_or_lt_of_le u.2.2 with hu1 | hu_lt
              · rw [hu1]; linarith
              · nlinarith
          set v_val := ((u : ℝ) * r_i) / D0
          have hv0 : 0 ≤ v_val := div_nonneg (mul_nonneg u.2.1 hr_i.le) hD0.le
          have hv1 : v_val ≤ 1 := (div_le_one hD0).mpr (by dsimp only [D0]; linarith [mul_nonneg (sub_nonneg.mpr u.2.2) hr_i1.le])
          have h1v : 1 - v_val = ((1 - (u : ℝ)) * r_i1) / D0 := by
            dsimp only [v_val]; rw [sub_eq_iff_eq_add, ← add_div, eq_div_iff hD0.ne']; dsimp only [D0]; ring
          let w : Set.Icc (0 : ℝ) 1 := ⟨(1 - v_val) * (grid i.castSucc : ℝ) + v_val * (grid i.succ : ℝ),
            add_nonneg (mul_nonneg (sub_nonneg.mpr hv1) (grid i.castSucc).2.1) (mul_nonneg hv0 (grid i.succ).2.1),
            by nlinarith [hv0, hv1, (grid i.castSucc).2.2, (grid i.succ).2.2]⟩
          have hseg_w : segPt w - x₀ =
              (r_i * r_i1 / D0) • ((1 - (u : ℝ)) • (dirSeg (grid i.castSucc)).toSphere.1 +
                (u : ℝ) • (dirSeg (grid i.succ)).toSphere.1) := by
            have hlin : segPt w - x₀ = (1 - v_val) • (segPt (grid i.castSucc) - x₀) +
                v_val • (segPt (grid i.succ) - x₀) := by simp only [segPt, w]; module
            rw [hlin, h1v]
            change (((1 - (u : ℝ)) * r_i1) / D0) • (segPt (grid i.castSucc) - x₀) +
                (((u : ℝ) * r_i) / D0) • (segPt (grid i.succ) - x₀) =
              (r_i * r_i1 / D0) • ((1 - (u : ℝ)) • (r_i⁻¹ • (segPt (grid i.castSucc) - x₀)) +
                (u : ℝ) • (r_i1⁻¹ • (segPt (grid i.succ) - x₀)))
            simp only [smul_add, smul_smul]
            congr 1 <;> (congr 1; field_simp [hD0.ne', hr_i.ne', hr_i1.ne'])
          have hdir_w : dirSeg w = ArcSphere.sphSeg (dirSeg (grid i.castSucc)) (dirSeg (grid i.succ)) u := by
            apply ArcSphere.ext; apply Subtype.ext
            rw [ArcSphere.sphSeg_val (lt_trans (hstep_ang i) (half_lt_self Real.pi_pos)) u]
            change ‖segPt w - x₀‖⁻¹ • (segPt w - x₀) = _
            have hcpos : 0 < r_i * r_i1 / D0 := div_pos (mul_pos hr_i hr_i1) hD0
            rw [hseg_w, norm_smul, Real.norm_of_nonneg hcpos.le, mul_inv, smul_smul]
            congr 1; rw [mul_comm (r_i * r_i1 / D0)⁻¹, mul_assoc, inv_mul_cancel₀ hcpos.ne', mul_one]
          rw [← hdir_w]; exact hdir_mem w
        let c_ω : GeoChain (sphereAmbient (k + 1)) Λ.U ωa ωb :=
          { n := N
            pt := fun j => dirSeg (grid j)
            start_eq := hgrid0
            end_eq := hgridN
            step_lt := hstep_ang
            step_mem := hstep_seg }
        refine ⟨c_ω, ?_⟩
        let rad_g : Fin (N + 1) → ℝ := fun j => ‖segPt (grid j) - x₀‖
        have hrad_g_pos : ∀ j, 0 < rad_g j := fun j => norm_pos_iff.mpr (hne_x₀ (grid j))
        have hrad_g0 : rad_g 0 = ra := by
          simp [rad_g, segPt, grid, ha, norm_smul, Real.norm_of_nonneg hra.le, ωa.norm_vec]
        have hrad_gN : rad_g (Fin.last N) = rb := by
          have h1 : (grid (Fin.last N) : ℝ) = 1 := by simp [grid, div_self ((Nat.cast_ne_zero (R := ℝ)).mpr hN.ne')]
          simp [rad_g, segPt, h1, hb, norm_smul, Real.norm_of_nonneg hrb.le, ωb.norm_vec]
        have hchain := euclideanConeDistFormula_chain_le rad_g hrad_g_pos
          (fun i => dist (dirSeg (grid i.castSucc)) (dirSeg (grid i.succ))) (fun _ => dist_nonneg)
        rw [hrad_g0, hrad_gN] at hchain
        refine hchain.trans (le_of_eq ?_)
        have hterm : ∀ i : Fin N,
            euclideanConeDistFormula (rad_g i.castSucc) (rad_g i.succ)
              (dist (dirSeg (grid i.castSucc)) (dirSeg (grid i.succ))) =
            dist (segPt (grid i.castSucc)) (segPt (grid i.succ)) := fun i => by
          rw [← dist_euclid_cone_pts x₀]
          have heq_pt : ∀ j : Fin (N + 1), x₀ + rad_g j • (dirSeg (grid j)).toSphere.1 = segPt (grid j) := fun j => by
            simp only [rad_g, dirSeg, smul_smul, mul_inv_cancel₀ (norm_pos_iff.mpr (hne_x₀ (grid j))).ne', one_smul]
            abel
          rw [heq_pt, heq_pt]
        simp_rw [hterm]
        have hdist_step : ∀ i : Fin N, dist (segPt (grid i.castSucc)) (segPt (grid i.succ)) =
            (1 / (N : ℝ)) * dist a b := fun i => by
          simp only [segPt, grid, dist_eq_norm, Fin.val_castSucc, Fin.val_succ]
          have hsub : ((1 - (i.val : ℝ) / (N : ℝ)) • a + ((i.val : ℝ) / (N : ℝ)) • b) -
              ((1 - ((i.val + 1 : ℕ) : ℝ) / (N : ℝ)) • a + (((i.val + 1 : ℕ) : ℝ) / (N : ℝ)) • b) =
              ((1 / (N : ℝ)) : ℝ) • (a - b) := by
            have h1 : (((i.val + 1 : ℕ) : ℝ) / (N : ℝ)) - ((i.val : ℝ) / (N : ℝ)) = 1 / (N : ℝ) := by
              push_cast; ring
            rw [← h1]; module
          rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity)]
        simp_rw [hdist_step]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          mul_one_div_cancel ((Nat.cast_ne_zero (R := ℝ)).mpr hN.ne'), one_mul]
      -- Assemble all steps of `c` by induction on `c.n`!
      have hex_step_all : ∀ j : Fin (c.n + 1), ∃ (r : ℝ) (ω : ArcSphere (k + 1)),
          0 < r ∧ ω ∈ Λ.U ∧ c.pt j = x₀ + r • ω.toSphere.1 := fun j =>
        hrad_dir (c.pt j) (hstay_pt j.val (Nat.le_of_lt_succ j.isLt))
      choose r_pt ω_pt hr_pt hω_pt hpt_eq using hex_step_all
      have hω0 : ω_pt 0 = ω₁.val ∧ r_pt 0 = r₁.1 := by
        have h := (hpt_eq 0).symm.trans c.start_eq
        have hsub : r_pt 0 • (ω_pt 0).toSphere.1 = r₁.1 • ω₁.val.toSphere.1 := by
          have := congrArg (· - x₀) h; simpa [p₁] using this
        have hr_eq : r_pt 0 = r₁.1 := by
          have := congrArg norm hsub
          simpa [norm_smul, Real.norm_of_nonneg (hr_pt 0).le, Real.norm_of_nonneg r₁.2.1.le,
            (ω_pt 0).norm_vec, ω₁.val.norm_vec] using this
        rw [hr_eq] at hsub
        exact ⟨ArcSphere.ext (Subtype.ext (smul_right_injective _ r₁.2.1.ne' hsub)), hr_eq⟩
      have hωN : ω_pt (Fin.last c.n) = ω₂.val ∧ r_pt (Fin.last c.n) = r₂.1 := by
        have h := (hpt_eq (Fin.last c.n)).symm.trans c.end_eq
        have hsub : r_pt (Fin.last c.n) • (ω_pt (Fin.last c.n)).toSphere.1 = r₂.1 • ω₂.val.toSphere.1 := by
          have := congrArg (· - x₀) h; simpa [p₂] using this
        have hr_eq : r_pt (Fin.last c.n) = r₂.1 := by
          have := congrArg norm hsub
          simpa [norm_smul, Real.norm_of_nonneg (hr_pt (Fin.last c.n)).le, Real.norm_of_nonneg r₂.2.1.le,
            (ω_pt (Fin.last c.n)).norm_vec, ω₂.val.norm_vec] using this
        rw [hr_eq] at hsub
        exact ⟨ArcSphere.ext (Subtype.ext (smul_right_injective _ r₂.2.1.ne' hsub)), hr_eq⟩
      have hstep_chains : ∀ i : Fin c.n, ∃ c_i : GeoChain (sphereAmbient (k + 1)) Λ.U (ω_pt i.castSucc) (ω_pt i.succ),
          euclideanConeDistFormula (r_pt i.castSucc) (r_pt i.succ) c_i.len ≤
            dist (c.pt i.castSucc) (c.pt i.succ) := fun i =>
        hstep_proj (c.pt i.castSucc) (c.pt i.succ) (c.step_lt i)
          (hC_clopen (c.pt i.castSucc) (c.pt i.succ) (c.step_lt i)
            (fun t => ⟨Metric.mem_ball.mpr (lt_trans (hexit i t) (by linarith)), c.step_mem i t⟩)
            (hstay_pt i.val (le_of_lt i.isLt)))
          (r_pt i.castSucc) (r_pt i.succ) (ω_pt i.castSucc) (ω_pt i.succ)
          (hr_pt i.castSucc) (hr_pt i.succ) (hpt_eq i.castSucc) (hpt_eq i.succ)
      choose c_step hc_step using hstep_chains
      have hdist_le_sum : dist ω₁ ω₂ ≤ ∑ i : Fin c.n, (c_step i).len := by
        have htri : ∀ (j : ℕ) (hj : j ≤ c.n),
            dist (⟨ω_pt 0, hω_pt 0⟩ : PathMetric Λ) ⟨ω_pt ⟨j, Nat.lt_succ_of_le hj⟩, hω_pt _⟩ ≤
              ∑ i ∈ Finset.univ.filter (fun i : Fin c.n => i.val < j), (c_step i).len := by
          intro j; induction j with
          | zero => intro _; simp
          | succ j ih =>
            intro hj
            let idx : Fin c.n := ⟨j, hj⟩
            have hfil : Finset.univ.filter (fun i : Fin c.n => i.val < j + 1) =
                insert idx (Finset.univ.filter (fun i : Fin c.n => i.val < j)) := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, idx]; omega
            rw [hfil, Finset.sum_insert (by simp [idx])]
            have h1 := dist_triangle (⟨ω_pt 0, hω_pt 0⟩ : PathMetric Λ)
              ⟨ω_pt idx.castSucc, hω_pt idx.castSucc⟩ ⟨ω_pt idx.succ, hω_pt idx.succ⟩
            have h2 : dist (⟨ω_pt idx.castSucc, hω_pt idx.castSucc⟩ : PathMetric Λ)
                ⟨ω_pt idx.succ, hω_pt idx.succ⟩ ≤ (c_step idx).len :=
              PathMetric.pdist_le_len (x := ⟨ω_pt idx.castSucc, hω_pt idx.castSucc⟩)
                (y := ⟨ω_pt idx.succ, hω_pt idx.succ⟩) (c_step idx)
            have hih : dist (⟨ω_pt 0, hω_pt 0⟩ : PathMetric Λ) ⟨ω_pt idx.castSucc, hω_pt idx.castSucc⟩ ≤
                ∑ i ∈ Finset.univ.filter (fun i : Fin c.n => i.val < j), (c_step i).len :=
              ih (Nat.le_of_succ_le hj)
            change dist (⟨ω_pt 0, hω_pt 0⟩ : PathMetric Λ) ⟨ω_pt idx.succ, hω_pt idx.succ⟩ ≤ _
            linarith
        have hall := htri c.n le_rfl
        have hfil : Finset.univ.filter (fun i : Fin c.n => i.val < c.n) = Finset.univ := by ext i; simp [i.isLt]
        rw [hfil] at hall
        have h0eq : (⟨ω_pt 0, hω_pt 0⟩ : PathMetric Λ) = ω₁ := PathMetric.ext hω0.1
        have hNeq : (⟨ω_pt ⟨c.n, Nat.lt_succ_self c.n⟩, hω_pt _⟩ : PathMetric Λ) = ω₂ := PathMetric.ext hωN.1
        rwa [h0eq, hNeq] at hall
      calc euclideanConeDistFormula r₁.1 r₂.1 (dist ω₁ ω₂)
          ≤ euclideanConeDistFormula r₁.1 r₂.1 (∑ i : Fin c.n, (c_step i).len) :=
            euclideanConeDistFormula_mono r₁.2.1.le r₂.2.1.le dist_nonneg hdist_le_sum
        _ = euclideanConeDistFormula (r_pt 0) (r_pt (Fin.last c.n)) (∑ i : Fin c.n, (c_step i).len) := by
            rw [hω0.2, hωN.2]
        _ ≤ ∑ i : Fin c.n, euclideanConeDistFormula (r_pt i.castSucc) (r_pt i.succ) (c_step i).len :=
            euclideanConeDistFormula_chain_le r_pt hr_pt (fun i => (c_step i).len) (fun i => (c_step i).len_nonneg)
        _ ≤ ∑ i : Fin c.n, dist (c.pt i.castSucc) (c.pt i.succ) := Finset.sum_le_sum fun i _ => hc_step i

/-- **Euclidean Completion Cone Chart:**
    Under the hypotheses of `euclid_cone_dist_eq`, assuming `CompactSpace (PathCompletion Λ)` and
    `x₀ ∉ D.U`, there exists a unique apex `p ∈ PathCompletion.bdry D` with `proj D p = x₀` and a
    bijective isometry `e : Metric.ball p (ρ / 2) ≃ ConePt (PathCompletion Λ) (ρ / 2)` sending
    `p ↦ none`, `ofPt (x₀ + r • ω) ↦ some (r, ofPt ω)`, and `bdry D ∩ ball p (ρ / 2)` onto
    `{none} ∪ ((0, ρ / 2) × bdry Λ)`! -/
theorem euclid_completion_cone_chart (D : OpenDomain (euclidAmbient (k + 2)))
    (x₀ : EuclideanVec (k + 2)) (hx₀_notU : x₀ ∉ D.U) {ρ : ℝ} (hρ : 0 < ρ) (hρ_le : ρ ≤ 1 / 2)
    (Λ : OpenDomain (sphereAmbient (k + 1))) [CompactSpace (PathCompletion Λ)]
    (hΛ_ne : Λ.U.Nonempty)
    (hC_sub : ∀ r : ℝ, 0 < r → r < 2 * ρ → ∀ ω : ArcSphere (k + 1), ω ∈ Λ.U →
      x₀ + r • ω.toSphere.1 ∈ D.U)
    (hC_clopen : ∀ (a b : EuclideanVec (k + 2)), dist a b < 2 →
      (∀ t : Set.Icc (0 : ℝ) 1, (1 - (t : ℝ)) • a + (t : ℝ) • b ∈ Metric.ball x₀ (2 * ρ) ∩ D.U) →
      (∃ (r : ℝ) (ω : ArcSphere (k + 1)), 0 < r ∧ r < 2 * ρ ∧ ω ∈ Λ.U ∧ a = x₀ + r • ω.toSphere.1) →
      ∀ t : Set.Icc (0 : ℝ) 1, ∃ (r : ℝ) (ω : ArcSphere (k + 1)), 0 < r ∧ r < 2 * ρ ∧ ω ∈ Λ.U ∧
        (1 - (t : ℝ)) • a + (t : ℝ) • b = x₀ + r • ω.toSphere.1) :
    ∃ (p : PathCompletion D) (e : Metric.ball p (ρ / 2) ≃ ConePt (PathCompletion Λ) (ρ / 2)),
      p ∈ PathCompletion.bdry D ∧
      PathCompletion.proj D p = x₀ ∧
      e ⟨p, Metric.mem_ball_self (half_pos hρ)⟩ = none ∧
      (∀ (r : Set.Ioo (0 : ℝ) (ρ / 2)) (ω : PathMetric Λ),
        let y : PathMetric D := ⟨x₀ + r.1 • ω.val.toSphere.1, hC_sub r.1 r.2.1 (by linarith [r.2.2]) ω.val ω.mem⟩
        ∃ hy : PathCompletion.ofPt y ∈ Metric.ball p (ρ / 2),
          e ⟨PathCompletion.ofPt y, hy⟩ = some (r, PathCompletion.ofPt ω)) ∧
      (∀ a b : Metric.ball p (ρ / 2), dist a.1 b.1 = euclideanConeDist (e a) (e b)) ∧
      (∀ a : Metric.ball p (ρ / 2), a.1 ∈ PathCompletion.bdry D ↔
        e a = none ∨ ∃ (r : Set.Ioo (0 : ℝ) (ρ / 2)) (ω : PathCompletion Λ),
          e a = some (r, ω) ∧ ω ∈ PathCompletion.bdry Λ) := by
  obtain ⟨ω₀, hω₀⟩ := hΛ_ne
  let ω₀m : PathMetric Λ := ⟨ω₀, hω₀⟩
  let seq : ℕ → PathCompletion D := fun n =>
    let rn : ℝ := ρ / (4 * ((n : ℝ) + 1))
    have hrn0 : 0 < rn := by positivity
    have hrn_lt : rn < 2 * ρ := by
      have h1 : (4 : ℝ) * ((n : ℝ) + 1) ≥ 4 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have h2 : rn ≤ ρ / 4 := div_le_div_of_nonneg_left hρ.le (by norm_num) h1
      linarith
    PathCompletion.ofPt ⟨x₀ + rn • ω₀.toSphere.1, hC_sub rn hrn0 hrn_lt ω₀ hω₀⟩
  have hseq_cauchy : CauchySeq seq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (ρ / (2 * ε))
    refine ⟨N, fun m hm n hn => ?_⟩
    have hm_lt : ρ / (4 * ((m : ℝ) + 1)) < ρ / 2 := by
      have : (4 : ℝ) * ((m : ℝ) + 1) > 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      exact div_lt_div_of_pos_left hρ (by norm_num) this
    have hn_lt : ρ / (4 * ((n : ℝ) + 1)) < ρ / 2 := by
      have : (4 : ℝ) * ((n : ℝ) + 1) > 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact div_lt_div_of_pos_left hρ (by norm_num) this
    have hdist := euclid_cone_dist_eq D x₀ hρ hρ_le Λ hC_sub hC_clopen
      ⟨ρ / (4 * ((m : ℝ) + 1)), by positivity, hm_lt⟩
      ⟨ρ / (4 * ((n : ℝ) + 1)), by positivity, hn_lt⟩ ω₀m ω₀m
    change dist (PathCompletion.ofPt _) (PathCompletion.ofPt _) < ε
    rw [(PathCompletion.isometry_ofPt D).dist_eq, hdist, dist_self]
    unfold euclideanConeDistFormula
    rw [min_eq_left Real.pi_pos.le, Real.cos_zero, mul_one]
    have hsq : (ρ / (4 * ((m : ℝ) + 1))) ^ 2 + (ρ / (4 * ((n : ℝ) + 1))) ^ 2 -
        2 * (ρ / (4 * ((m : ℝ) + 1))) * (ρ / (4 * ((n : ℝ) + 1))) =
        (ρ / (4 * ((m : ℝ) + 1)) - ρ / (4 * ((n : ℝ) + 1))) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq_eq_abs]
    have hm_bound : ρ / (4 * ((m : ℝ) + 1)) < ε / 2 := by
      have hden : 0 < 4 * ((m : ℝ) + 1) := by positivity
      rw [div_lt_iff₀ hden]
      have h1 := (div_lt_iff₀ (by positivity : 0 < 2 * ε)).mp hN
      have h2 : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      nlinarith
    have hn_bound : ρ / (4 * ((n : ℝ) + 1)) < ε / 2 := by
      have hden : 0 < 4 * ((n : ℝ) + 1) := by positivity
      rw [div_lt_iff₀ hden]
      have h1 := (div_lt_iff₀ (by positivity : 0 < 2 * ε)).mp hN
      have h2 : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    rw [abs_lt]; constructor <;> linarith [div_pos hρ (by positivity : 0 < 4 * ((m : ℝ) + 1)),
      div_pos hρ (by positivity : 0 < 4 * ((n : ℝ) + 1))]
  obtain ⟨p, hp_tend⟩ := cauchySeq_tendsto_of_complete hseq_cauchy
  have hp_proj : PathCompletion.proj D p = x₀ := by
    have hproj_tend : Tendsto (fun n => PathCompletion.proj D (seq n)) atTop (𝓝 (PathCompletion.proj D p)) :=
      ((PathCompletion.continuous_proj D).tendsto p).comp hp_tend
    have hproj_x₀ : Tendsto (fun n => PathCompletion.proj D (seq n)) atTop (𝓝 x₀) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (ρ / (4 * ε))
      refine ⟨N, fun n hn => ?_⟩
      simp only [seq, PathCompletion.proj_ofPt, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (div_pos hρ (by positivity : 0 < 4 * ((n : ℝ) + 1))).le, ω₀.norm_vec, mul_one]
      have hden : 0 < 4 * ((n : ℝ) + 1) := by positivity
      rw [div_lt_iff₀ hden]
      have h1 := (div_lt_iff₀ (by positivity : 0 < 4 * ε)).mp hN
      have h2 : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    exact tendsto_nhds_unique hproj_tend hproj_x₀
  have hp_bdry : p ∈ PathCompletion.bdry D := by
    intro hmem
    have : PathCompletion.proj D p ∈ D.U := (PathCompletion.range_ofPt_eq_preimage D).subset hmem
    rw [hp_proj] at this; exact hx₀_notU this
  have hrad_pt : ∀ (r : Set.Ioo (0 : ℝ) (ρ / 2)) (ω : PathMetric Λ),
      dist (PathCompletion.ofPt (⟨x₀ + r.1 • ω.val.toSphere.1, hC_sub r.1 r.2.1 (by linarith [r.2.2]) ω.val ω.mem⟩ : PathMetric D)) p = r.1 := by
    intro r ω
    let y : PathMetric D := ⟨x₀ + r.1 • ω.val.toSphere.1, hC_sub r.1 r.2.1 (by linarith [r.2.2]) ω.val ω.mem⟩
    have ht1 : Tendsto (fun n => dist (PathCompletion.ofPt y) (seq n)) atTop (𝓝 (dist (PathCompletion.ofPt y) p)) :=
      tendsto_const_nhds.dist hp_tend
    have ht2 : Tendsto (fun n => dist (PathCompletion.ofPt y) (seq n)) atTop (𝓝 r.1) := by
      have heq : (fun n : ℕ => dist (PathCompletion.ofPt y) (seq n)) =
          fun n : ℕ => euclideanConeDistFormula r.1 (ρ / (4 * ((n : ℝ) + 1))) (dist ω ω₀m) := by
        funext n
        have hn_lt : ρ / (4 * ((n : ℝ) + 1)) < ρ / 2 := by
          have : (4 : ℝ) * ((n : ℝ) + 1) > 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          exact div_lt_div_of_pos_left hρ (by norm_num) this
        rw [(PathCompletion.isometry_ofPt D).dist_eq]
        exact euclid_cone_dist_eq D x₀ hρ hρ_le Λ hC_sub hC_clopen r
          ⟨ρ / (4 * ((n : ℝ) + 1)), by positivity, hn_lt⟩ ω ω₀m
      rw [heq]
      have h0 : Tendsto (fun n : ℕ => ρ / (4 * ((n : ℝ) + 1))) atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]; intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_gt (ρ / (4 * ε))
        refine ⟨N, fun n hn => ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos hρ (by positivity))]
        have h1 := (div_lt_iff₀ (by positivity : 0 < 4 * ε)).mp hN
        have h2 : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        rw [div_lt_iff₀ (by positivity : 0 < 4 * ((n : ℝ) + 1))]; nlinarith
      have hcont : Continuous (fun t : ℝ => euclideanConeDistFormula r.1 t (dist ω ω₀m)) := by
        unfold euclideanConeDistFormula
        exact Real.continuous_sqrt.comp ((continuous_const.add (continuous_pow 2)).sub
          ((continuous_const.mul continuous_id).mul continuous_const))
      have hval0 : euclideanConeDistFormula r.1 0 (dist ω ω₀m) = r.1 := by
        simp [euclideanConeDistFormula, Real.sqrt_sq r.2.1.le]
      conv_rhs => rw [← hval0]
      exact (hcont.tendsto 0).comp h0
    exact tendsto_nhds_unique ht1 ht2
  -- Apply `PathCompletion.completeConeEquiv`!
  let U_Y : Set (PathCompletion D) := Set.range PathCompletion.ofPt
  let U_Λ : Set (PathCompletion Λ) := Set.range PathCompletion.ofPt
  let ι : Set.Ioo (0 : ℝ) (ρ / 2) → { ζ : PathCompletion Λ // ζ ∈ U_Λ } → PathCompletion D :=
    fun r ζ =>
      let ω : PathMetric Λ := Classical.choose ζ.2
      PathCompletion.ofPt ⟨x₀ + r.1 • ω.val.toSphere.1, hC_sub r.1 r.2.1 (by linarith [r.2.2]) ω.val ω.mem⟩
  have hι_ofPt : ∀ r (ω : PathMetric Λ),
      ι r ⟨PathCompletion.ofPt ω, ⟨ω, rfl⟩⟩ =
        PathCompletion.ofPt ⟨x₀ + r.1 • ω.val.toSphere.1, hC_sub r.1 r.2.1 (by linarith [r.2.2]) ω.val ω.mem⟩ := by
    intro r ω
    have hch : Classical.choose (⟨ω, rfl⟩ : PathCompletion.ofPt ω ∈ U_Λ) = ω :=
      (PathCompletion.isometry_ofPt Λ).injective (Classical.choose_spec (⟨ω, rfl⟩ : PathCompletion.ofPt ω ∈ U_Λ))
    simp only [ι, hch]
  have hι_range : ∀ y ∈ Metric.ball p (ρ / 2), y ∈ U_Y → ∃ r ζ, ι r ζ = y := by
    rintro _ hy ⟨z, rfl⟩
    have hz_dist_x₀ : dist z.val x₀ < ρ / 2 := by
      calc dist z.val x₀ = dist (PathCompletion.proj D (PathCompletion.ofPt z)) (PathCompletion.proj D p) := by
            rw [PathCompletion.proj_ofPt, hp_proj]
        _ ≤ dist (PathCompletion.ofPt z) p := PathCompletion.dist_proj_le _ _
        _ < ρ / 2 := Metric.mem_ball.mp hy
    have hzC : ∃ (r : ℝ) (ω : ArcSphere (k + 1)), 0 < r ∧ r < 2 * ρ ∧ ω ∈ Λ.U ∧ z.val = x₀ + r • ω.toSphere.1 := by
      by_contra hnotC
      -- Every `seq n` lies in `C ∩ B(x₀, ρ / 2)`, so `dist (seq n) (ofPt z) ≥ ρ`, contradicting `dist (ofPt z) p < ρ / 2`!
      have hge_all : ∀ n : ℕ, ρ ≤ dist (seq n) (PathCompletion.ofPt z) := fun n => by
        rw [(PathCompletion.isometry_ofPt D).dist_eq]
        have hrn_lt : ρ / (4 * ((n : ℝ) + 1)) < ρ / 2 := by
          have : (4 : ℝ) * ((n : ℝ) + 1) > 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          exact div_lt_div_of_pos_left hρ (by norm_num) this
        exact euclid_cone_sep D x₀ hρ Λ hC_sub hC_clopen
          (by simpa [dist_eq_norm, norm_smul, Real.norm_of_nonneg (div_pos hρ (by positivity : 0 < 4 * ((n : ℝ) + 1))).le,
            ω₀.norm_vec] using hrn_lt)
          hz_dist_x₀
          ⟨ρ / (4 * ((n : ℝ) + 1)), ω₀, by positivity, by linarith, hω₀, rfl⟩ hnotC
      have hlim : ρ ≤ dist p (PathCompletion.ofPt z) :=
        ge_of_tendsto (hp_tend.dist tendsto_const_nhds) (Eventually.of_forall hge_all)
      rw [dist_comm] at hlim
      linarith [Metric.mem_ball.mp hy]
    obtain ⟨r, ω, hr0, _, hωU, hz_eq⟩ := hzC
    have hr_lt : r < ρ / 2 := by
      have : dist z.val x₀ = r := by
        rw [hz_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr0.le, ω.norm_vec, mul_one]
      rwa [← this]
    refine ⟨⟨r, hr0, hr_lt⟩, ⟨PathCompletion.ofPt ⟨ω, hωU⟩, ⟨⟨ω, hωU⟩, rfl⟩⟩, ?_⟩
    rw [hι_ofPt]
    congr 1; exact PathMetric.ext hz_eq.symm
  obtain ⟨e, he_apex, he_ι, he_isom, he_bdry⟩ := PathCompletion.completeConeEquiv
    (PathCompletion.denseRange_ofPt D) (PathCompletion.denseRange_ofPt Λ) (half_pos hρ)
    euclideanConeDist
    (fun r ω => rfl)
    (fun c => by
      cases c with
      | none => rfl
      | some rω =>
        simp only [euclideanConeDist, dist_self, euclideanConeDistFormula, min_eq_left Real.pi_pos.le,
          Real.cos_zero, mul_one]
        have : rω.1.1 ^ 2 + rω.1.1 ^ 2 - 2 * rω.1.1 * rω.1.1 = 0 := by ring
        rw [this, Real.sqrt_zero])
    (fun c₁ c₂ => by
      cases c₁ <;> cases c₂ <;> simp [euclideanConeDist, euclideanConeDistFormula, dist_comm] <;> ring_nf)
    (fun c₁ c₂ h0 => by
      cases c₁ with
      | none =>
        cases c₂ with
        | none => rfl
        | some rω => change rω.1.1 = 0 at h0; linarith [rω.1.2.1]
      | some rω₁ =>
        cases c₂ with
        | none => change rω₁.1.1 = 0 at h0; linarith [rω₁.1.2.1]
        | some rω₂ =>
          change Real.sqrt (rω₁.1.1 ^ 2 + rω₂.1.1 ^ 2 - 2 * rω₁.1.1 * rω₂.1.1 * Real.cos (min (dist rω₁.2 rω₂.2) Real.pi)) = 0 at h0
          have hnn : 0 ≤ rω₁.1.1 ^ 2 + rω₂.1.1 ^ 2 - 2 * rω₁.1.1 * rω₂.1.1 * Real.cos (min (dist rω₁.2 rω₂.2) Real.pi) := by
            have hcos : Real.cos (min (dist rω₁.2 rω₂.2) Real.pi) ≤ 1 := Real.cos_le_one _
            nlinarith [sq_nonneg (rω₁.1.1 - rω₂.1.1), mul_nonneg rω₁.1.2.1.le rω₂.1.2.1.le]
          have hsq0 : rω₁.1.1 ^ 2 + rω₂.1.1 ^ 2 - 2 * rω₁.1.1 * rω₂.1.1 * Real.cos (min (dist rω₁.2 rω₂.2) Real.pi) = 0 :=
            (Real.sqrt_eq_zero hnn).mp h0
          have hcos1 : Real.cos (min (dist rω₁.2 rω₂.2) Real.pi) = 1 := by
            have hle1 := Real.cos_le_one (min (dist rω₁.2 rω₂.2) Real.pi)
            have hpos := mul_pos rω₁.1.2.1 rω₂.1.2.1
            nlinarith [sq_nonneg (rω₁.1.1 - rω₂.1.1)]
          have hr_eq : rω₁.1 = rω₂.1 := Subtype.ext (by rw [hcos1] at hsq0; nlinarith [sq_nonneg (rω₁.1.1 - rω₂.1.1)])
          have hmin0 : min (dist rω₁.2 rω₂.2) Real.pi = 0 :=
            Real.injOn_cos ⟨le_min dist_nonneg Real.pi_pos.le, min_le_right _ _⟩ ⟨le_rfl, Real.pi_pos.le⟩ (by simpa using hcos1)
          have hd0 : dist rω₁.2 rω₂.2 = 0 := by
            rcases min_cases (dist rω₁.2 rω₂.2) Real.pi with ⟨h1, _⟩ | ⟨h1, _⟩
            · linarith
            · linarith [Real.pi_pos]
          congr 1; exact Prod.ext hr_eq (eq_of_dist_eq_zero hd0))
    (fun r₁ r₂ => (continuous_euclideanConeDistFormula_angle r₁.1 r₂.1).comp (continuous_fst.dist continuous_snd))
    (by
      unfold euclideanConeDist euclideanConeDistFormula
      refine Real.continuous_sqrt.comp ?_
      have hr1 : Continuous (fun q : (Set.Ioo (0 : ℝ) (ρ / 2) × PathCompletion Λ) × (Set.Ioo (0 : ℝ) (ρ / 2) × PathCompletion Λ) => q.1.1.1) :=
        continuous_subtypeVal.comp (continuous_fst.comp continuous_fst)
      have hr2 : Continuous (fun q : (Set.Ioo (0 : ℝ) (ρ / 2) × PathCompletion Λ) × (Set.Ioo (0 : ℝ) (ρ / 2) × PathCompletion Λ) => q.2.1.1) :=
        continuous_subtypeVal.comp (continuous_fst.comp continuous_snd)
      have hd : Continuous (fun q : (Set.Ioo (0 : ℝ) (ρ / 2) × PathCompletion Λ) × (Set.Ioo (0 : ℝ) (ρ / 2) × PathCompletion Λ) => dist q.1.2 q.2.2) :=
        (continuous_snd.comp continuous_fst).dist (continuous_snd.comp continuous_snd)
      exact ((hr1.pow 2).add (hr2.pow 2)).sub (((continuous_const.mul hr1).mul hr2).mul
        (Real.continuous_cos.comp (hd.min continuous_const))))
    ι (fun r ζ => ⟨_, rfl⟩)
    (fun r ζ => hrad_pt r (Classical.choose ζ.2))
    (fun r₁ ζ₁ r₂ ζ₂ => by
      change dist (PathCompletion.ofPt _) (PathCompletion.ofPt _) =
        euclideanConeDistFormula r₁.1 r₂.1 (dist ζ₁.1 ζ₂.1)
      rw [(PathCompletion.isometry_ofPt D).dist_eq,
        euclid_cone_dist_eq D x₀ hρ hρ_le Λ hC_sub hC_clopen r₁ r₂ (Classical.choose ζ₁.2) (Classical.choose ζ₂.2),
        ← (PathCompletion.isometry_ofPt Λ).dist_eq,
        Classical.choose_spec ζ₁.2, Classical.choose_spec ζ₂.2])
    hι_range
  refine ⟨p, e, hp_bdry, hp_proj, he_apex, fun r ω => ?_, he_isom, he_bdry⟩
  refine ⟨by rw [Metric.mem_ball, hrad_pt r ω]; exact r.2.2, ?_⟩
  have h1 := he_ι r ⟨PathCompletion.ofPt ω, ⟨ω, rfl⟩⟩
  simpa only [hι_ofPt] using h1

end EuclidLocalCone

/-! ## Section 3: Exact Spherical Local Cone Metric & Completion Cone Chart -/

section SphereLocalCone

variable {k : ℕ}

/-- **Spherical cone sector separation:**
    On `ArcSphere (k + 1)`, if `C = { sphConePt x₀ e_x r ω | 0 < r < 2 ρ, ω ∈ Λ.U }` (`0 < ρ < π / 4`)
    is relatively clopen in `B(x₀, 2 ρ) ∩ D.U`, then any `z₁ ∈ C ∩ B(x₀, ρ / 2)` and any
    `z₂ ∈ (D.U \ C) ∩ B(x₀, ρ / 2)` have intrinsic distance `d_D(z₁, z₂) ≥ ρ`. -/
theorem sphere_cone_sep (D : OpenDomain (sphereAmbient (k + 1)))
    (x₀ : ArcSphere (k + 1)) (e_x : EuclideanVec (k + 1) ≃ₗᵢ[ℝ] (ℝ ∙ x₀.toSphere.1)ᗮ)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ_lt : ρ < Real.pi / 4)
    (Λ : OpenDomain (sphereAmbient k))
    (hC_sub : ∀ r : ℝ, 0 < r → r < 2 * ρ → ∀ ω : ArcSphere k, ω ∈ Λ.U →
      sphConePt x₀ e_x r ω ∈ D.U)
    (hC_clopen : ∀ (a b : ArcSphere (k + 1)), dist a b < Real.pi / 2 →
      (∀ t : Set.Icc (0 : ℝ) 1, ArcSphere.sphSeg a b t ∈ Metric.ball x₀ (2 * ρ) ∩ D.U) →
      (∃ (r : ℝ) (ω : ArcSphere k), 0 < r ∧ r < 2 * ρ ∧ ω ∈ Λ.U ∧ a = sphConePt x₀ e_x r ω) →
      ∀ t : Set.Icc (0 : ℝ) 1, ∃ (r : ℝ) (ω : ArcSphere k), 0 < r ∧ r < 2 * ρ ∧ ω ∈ Λ.U ∧
        ArcSphere.sphSeg a b t = sphConePt x₀ e_x r ω)
    {z₁ z₂ : PathMetric D}
    (hz₁_rad : dist z₁.val x₀ < ρ / 2) (hz₂_rad : dist z₂.val x₀ < ρ / 2)
    (hz₁C : ∃ (r : ℝ) (ω : ArcSphere k), 0 < r ∧ r < 2 * ρ ∧ ω ∈ Λ.U ∧ z₁.val = sphConePt x₀ e_x r ω)
    (hz₂notC : ¬ ∃ (r : ℝ) (ω : ArcSphere k), 0 < r ∧ r < 2 * ρ ∧ ω ∈ Λ.U ∧ z₂.val = sphConePt x₀ e_x r ω) :
    ρ ≤ dist z₁ z₂ := by
  refine le_csInf (PathMetric.pdist_nonempty z₁ z₂) ?_
  rintro _ ⟨c, rfl⟩
  have hexit : ∃ (i : Fin c.n) (t : Set.Icc (0 : ℝ) 1),
      2 * ρ ≤ dist (ArcSphere.sphSeg (c.pt i.castSucc) (c.pt i.succ) t) x₀ := by
    by_contra hall
    push Not at hall
    have hstay : ∀ (j : ℕ) (hj : j ≤ c.n),
        ∃ (r : ℝ) (ω : ArcSphere k), 0 < r ∧ r < 2 * ρ ∧ ω ∈ Λ.U ∧
          c.pt ⟨j, Nat.lt_succ_of_le hj⟩ = sphConePt x₀ e_x r ω := by
      intro j; induction j with
      | zero => intro _; simpa [c.start_eq] using hz₁C
      | succ j ih =>
        intro hj
        let idx : Fin c.n := ⟨j, hj⟩
        have hstep := hC_clopen (c.pt idx.castSucc) (c.pt idx.succ) (c.step_lt idx)
          (fun t => ⟨Metric.mem_ball.mpr (hall idx t), c.step_mem idx t⟩) (ih (Nat.le_of_succ_le hj)) 1
        rwa [ArcSphere.sphSeg_one (lt_trans (c.step_lt idx) (half_lt_self Real.pi_pos))] at hstep
    have hlast := hstay c.n le_rfl
    rw [show (⟨c.n, Nat.lt_succ_self c.n⟩ : Fin (c.n + 1)) = Fin.last c.n from rfl, c.end_eq] at hlast
    exact hz₂notC hlast
  obtain ⟨i₀, t₀, hge⟩ := hexit
  set q := ArcSphere.sphSeg (c.pt i₀.castSucc) (c.pt i₀.succ) t₀
  have h1 : dist z₁.val (c.pt i₀.castSucc) ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin c.n => i.val < i₀.val), dist (c.pt i.castSucc) (c.pt i.succ) := by
    let c_pre : GeoChain (sphereAmbient (k + 1)) D.U z₁.val (c.pt i₀.castSucc) :=
      { n := i₀.val, pt := fun j => c.pt ⟨j.val, by omega⟩, start_eq := c.start_eq, end_eq := rfl,
        step_lt := fun j => c.step_lt ⟨j.val, by omega⟩, step_mem := fun j t => c.step_mem ⟨j.val, by omega⟩ t }
    refine c_pre.dist_le_len.trans (le_of_eq ?_)
    unfold GeoChain.len
    refine Finset.sum_nbij (fun j : Fin i₀.val => (⟨j.val, by omega⟩ : Fin c.n))
      (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
      (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin c.n → ℕ) h))
      (fun j hj => ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
  have h2 : dist (c.pt i₀.succ) z₂.val ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin c.n => i₀.val < i.val), dist (c.pt i.castSucc) (c.pt i.succ) := by
    let m' := c.n - (i₀.val + 1)
    let c_suf : GeoChain (sphereAmbient (k + 1)) D.U (c.pt i₀.succ) z₂.val :=
      { n := m', pt := fun j => c.pt ⟨i₀.val + 1 + j.val, by omega⟩,
        start_eq := by congr 1
        end_eq := by
          have hl : (⟨i₀.val + 1 + (Fin.last m').val, by dsimp only [m']; omega⟩ : Fin (c.n + 1)) =
              Fin.last c.n := Fin.ext (by dsimp only [Fin.val_last, m']; omega)
          exact (congrArg c.pt hl).trans c.end_eq
        step_lt := fun j => by
          have h1 : (⟨i₀.val + 1 + j.castSucc.val, by omega⟩ : Fin (c.n + 1)) =
              (⟨i₀.val + 1 + j.val, by omega⟩ : Fin c.n).castSucc := Fin.ext (by simp)
          have h2 : (⟨i₀.val + 1 + j.succ.val, by omega⟩ : Fin (c.n + 1)) =
              (⟨i₀.val + 1 + j.val, by omega⟩ : Fin c.n).succ := Fin.ext (by simp; omega)
          rw [h1, h2]; exact c.step_lt ⟨i₀.val + 1 + j.val, by omega⟩
        step_mem := fun j t => by
          have h1 : (⟨i₀.val + 1 + j.castSucc.val, by omega⟩ : Fin (c.n + 1)) =
              (⟨i₀.val + 1 + j.val, by omega⟩ : Fin c.n).castSucc := Fin.ext (by simp)
          have h2 : (⟨i₀.val + 1 + j.succ.val, by omega⟩ : Fin (c.n + 1)) =
              (⟨i₀.val + 1 + j.val, by omega⟩ : Fin c.n).succ := Fin.ext (by simp; omega)
          rw [h1, h2]; exact c.step_mem ⟨i₀.val + 1 + j.val, by omega⟩ t }
    refine c_suf.dist_le_len.trans (le_of_eq ?_)
    unfold GeoChain.len
    refine Finset.sum_nbij (fun j : Fin m' => (⟨i₀.val + 1 + j.val, by omega⟩ : Fin c.n))
      (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩)
      (fun _ _ _ _ h => Fin.ext (by have := congrArg (Fin.val : Fin c.n → ℕ) h; dsimp only at this; omega))
      (fun j hj => ⟨⟨j.val - (i₀.val + 1), by have := (Finset.mem_filter.mp hj).2; dsimp only [c_suf, m']; omega⟩,
        Finset.mem_univ _, Fin.ext (by have := (Finset.mem_filter.mp hj).2; dsimp only; omega)⟩)
      (fun j _ => by
        have hjlt : j.val < m' := j.isLt
        dsimp only [c_suf]
        have h1 : (⟨i₀.val + 1 + j.castSucc.val, by simp only [Fin.val_castSucc]; dsimp only [m'] at hjlt; omega⟩ : Fin (c.n + 1)) =
            (⟨i₀.val + 1 + j.val, by dsimp only [m'] at hjlt; omega⟩ : Fin c.n).castSucc := Fin.ext (by simp)
        have h2 : (⟨i₀.val + 1 + j.succ.val, by simp only [Fin.val_succ]; dsimp only [m'] at hjlt; omega⟩ : Fin (c.n + 1)) =
            (⟨i₀.val + 1 + j.val, by dsimp only [m'] at hjlt; omega⟩ : Fin c.n).succ := Fin.ext (by simp; omega)
        rw [h1, h2])
  have hmid : dist (c.pt i₀.castSucc) q + dist q (c.pt i₀.succ) = dist (c.pt i₀.castSucc) (c.pt i₀.succ) := by
    simpa [q, sphereAmbient, dist_self] using
      (sphereAmbient (k + 1)).seg_add_dist (c.pt i₀.castSucc) (c.pt i₀.succ) (c.step_lt i₀) t₀ t₀ le_rfl
  have hsum_split : c.len =
      (∑ i ∈ Finset.univ.filter (fun i : Fin c.n => i.val < i₀.val), dist (c.pt i.castSucc) (c.pt i.succ)) +
      dist (c.pt i₀.castSucc) (c.pt i₀.succ) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin c.n => i₀.val < i.val), dist (c.pt i.castSucc) (c.pt i.succ)) := by
    unfold GeoChain.len
    have huniv : (Finset.univ : Finset (Fin c.n)) =
        (Finset.univ.filter (fun i : Fin c.n => i.val < i₀.val)) ∪
        ({i₀} ∪ Finset.univ.filter (fun i : Fin c.n => i₀.val < i.val)) := by
      ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
        true_and, true_iff, Fin.ext_iff]; omega
    conv_lhs => rw [huniv]
    rw [Finset.sum_union, Finset.sum_union, Finset.sum_singleton]
    · ring
    · rw [Finset.disjoint_left]; intro i hi1 hi2
      rw [Finset.mem_singleton] at hi1; subst hi1; exact lt_irrefl _ (Finset.mem_filter.mp hi2).2
    · rw [Finset.disjoint_left]; intro i hi1 hi2
      have h1' := (Finset.mem_filter.mp hi1).2
      rcases Finset.mem_union.mp hi2 with h2' | h2'
      · rw [Finset.mem_singleton] at h2'; subst h2'; exact lt_irrefl _ h1'
      · exact lt_asymm h1' (Finset.mem_filter.mp h2').2
  have htri1 := dist_triangle z₁.val (c.pt i₀.castSucc) q
  have htri2 := dist_triangle q (c.pt i₀.succ) z₂.val
  have hq1 := dist_triangle q z₁.val x₀
  have hq2 := dist_triangle q z₂.val x₀
  rw [dist_comm q z₁.val] at hq1
  linarith

set_option maxHeartbeats 800000 in
/-- **Exact Spherical local cone metric:**
    For `0 < ρ < π / 4`, `r₁, r₂ ∈ (0, ρ / 2)`, `ω₁, ω₂ : PathMetric Λ`,
    `dist (sphConePt x₀ e_x r₁ ω₁) (sphConePt x₀ e_x r₂ ω₂) = sphericalConeDistFormula r₁ r₂ (dist ω₁ ω₂)`! -/
theorem sphere_cone_dist_eq (D : OpenDomain (sphereAmbient (k + 1)))
    (x₀ : ArcSphere (k + 1)) (e_x : EuclideanVec (k + 1) ≃ₗᵢ[ℝ] (ℝ ∙ x₀.toSphere.1)ᗮ)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ_lt : ρ < Real.pi / 4)
    (Λ : OpenDomain (sphereAmbient k))
    (hC_sub : ∀ r : ℝ, 0 < r → r < 2 * ρ → ∀ ω : ArcSphere k, ω ∈ Λ.U →
      sphConePt x₀ e_x r ω ∈ D.U)
    (hC_clopen : ∀ (a b : ArcSphere (k + 1)), dist a b < Real.pi / 2 →
      (∀ t : Set.Icc (0 : ℝ) 1, ArcSphere.sphSeg a b t ∈ Metric.ball x₀ (2 * ρ) ∩ D.U) →
      (∃ (r : ℝ) (ω : ArcSphere k), 0 < r ∧ r < 2 * ρ ∧ ω ∈ Λ.U ∧ a = sphConePt x₀ e_x r ω) →
      ∀ t : Set.Icc (0 : ℝ) 1, ∃ (r : ℝ) (ω : ArcSphere k), 0 < r ∧ r < 2 * ρ ∧ ω ∈ Λ.U ∧
        ArcSphere.sphSeg a b t = sphConePt x₀ e_x r ω)
    (r₁ r₂ : Set.Ioo (0 : ℝ) (ρ / 2)) (ω₁ ω₂ : PathMetric Λ) :
    let p₁ : PathMetric D := ⟨sphConePt x₀ e_x r₁.1 ω₁.val, hC_sub r₁.1 r₁.2.1 (by linarith [r₁.2.2]) ω₁.val ω₁.mem⟩
    let p₂ : PathMetric D := ⟨sphConePt x₀ e_x r₂.1 ω₂.val, hC_sub r₂.1 r₂.2.1 (by linarith [r₂.2.2]) ω₂.val ω₂.mem⟩
    dist p₁ p₂ = sphericalConeDistFormula r₁.1 r₂.1 (dist ω₁ ω₂) := by
  intro p₁ p₂
  have hx1 : ⟪x₀.toSphere.1, x₀.toSphere.1⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, x₀.norm_vec]; norm_num
  have horth_e : ∀ v : EuclideanVec (k + 1), ⟪x₀.toSphere.1, (e_x v).1⟫_ℝ = 0 := fun v =>
    (Submodule.mem_orthogonal_singleton_iff_inner_right).mp (e_x v).2
  have hr₁lt : r₁.1 < Real.pi / 2 := by linarith [r₁.2.2]
  have hr₂lt : r₂.1 < Real.pi / 2 := by linarith [r₂.2.2]
  apply le_antisymm
  · -- Direction 1 (`≤`): unfold any chain `c` in `Λ.U` into `S² ⊂ ℝ³`!
    have hstep_in_C : ∀ {a b : ℝ}, 0 < a → a < ρ / 2 → 0 < b → b < ρ / 2 →
        ∀ {η₁ η₂ : ArcSphere k}, dist η₁ η₂ < Real.pi / 2 →
        (∀ u : Set.Icc (0 : ℝ) 1, ArcSphere.sphSeg η₁ η₂ u ∈ Λ.U) →
        dist (sphConePt x₀ e_x a η₁) (sphConePt x₀ e_x b η₂) < Real.pi / 2 ∧
        ∀ t : Set.Icc (0 : ℝ) 1,
          ArcSphere.sphSeg (sphConePt x₀ e_x a η₁) (sphConePt x₀ e_x b η₂) t ∈ D.U := by
      intro a b ha0 ha hb0 hb η₁ η₂ hlt hseg
      have hdist_lt : dist (sphConePt x₀ e_x a η₁) (sphConePt x₀ e_x b η₂) < Real.pi / 2 := by
        calc dist (sphConePt x₀ e_x a η₁) (sphConePt x₀ e_x b η₂)
            ≤ dist (sphConePt x₀ e_x a η₁) x₀ + dist x₀ (sphConePt x₀ e_x b η₂) := dist_triangle _ _ _
          _ = a + b := by
              rw [dist_comm x₀, dist_sphConePt_apex x₀ e_x ha0.le (by linarith),
                dist_sphConePt_apex x₀ e_x hb0.le (by linarith)]
          _ < Real.pi / 2 := by linarith
      refine ⟨hdist_lt, fun t => ?_⟩
      have hpi : dist (sphConePt x₀ e_x a η₁) (sphConePt x₀ e_x b η₂) < Real.pi :=
        lt_trans hdist_lt (half_lt_self Real.pi_pos)
      have hsin_a : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha0 (by linarith)
      have hsin_b : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi hb0 (by linarith)
      have hcos_a : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
      have hcos_b : 0 < Real.cos b := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
      set Z := (1 - (t : ℝ)) • (sphConePt x₀ e_x a η₁).toSphere.1 + (t : ℝ) • (sphConePt x₀ e_x b η₂).toSphere.1
      have hZ_ne : Z ≠ 0 := ArcSphere.linComb_ne_zero_of_dist_lt_pi hpi t
      have hZ_pos : 0 < ‖Z‖ := norm_pos_iff.mpr hZ_ne
      set αc := (1 - (t : ℝ)) * Real.cos a + (t : ℝ) * Real.cos b
      have hαc_pos : 0 < αc := by
        dsimp only [αc]
        rcases eq_or_lt_of_le t.2.1 with ht0 | ht_pos
        · rw [← ht0]; linarith
        · rcases eq_or_lt_of_le t.2.2 with ht1 | ht_lt
          · rw [ht1]; linarith
          · nlinarith
      set D0 := (1 - (t : ℝ)) * Real.sin a + (t : ℝ) * Real.sin b
      have hD0_pos : 0 < D0 := by
        dsimp only [D0]
        rcases eq_or_lt_of_le t.2.1 with ht0 | ht_pos
        · rw [← ht0]; linarith
        · rcases eq_or_lt_of_le t.2.2 with ht1 | ht_lt
          · rw [ht1]; linarith
          · nlinarith
      set u_val := ((t : ℝ) * Real.sin b) / D0
      have hu0 : 0 ≤ u_val := div_nonneg (mul_nonneg t.2.1 hsin_b.le) hD0_pos.le
      have hu1 : u_val ≤ 1 := (div_le_one hD0_pos).mpr (by dsimp only [D0]; linarith [mul_nonneg (sub_nonneg.mpr t.2.2) hsin_a.le])
      let u : Set.Icc (0 : ℝ) 1 := ⟨u_val, hu0, hu1⟩
      have h1u : 1 - u_val = ((1 - (t : ℝ)) * Real.sin a) / D0 := by
        dsimp only [u_val]
        rw [sub_eq_iff_eq_add, ← add_div, eq_div_iff hD0_pos.ne']
        dsimp only [D0]; ring
      set W := (1 - u_val) • η₁.toSphere.1 + u_val • η₂.toSphere.1
      have hW_ne : W ≠ 0 := ArcSphere.linComb_ne_zero_of_dist_lt_pi (lt_trans hlt (half_lt_self Real.pi_pos)) u
      have hW_pos : 0 < ‖W‖ := norm_pos_iff.mpr hW_ne
      have hZ_decomp : Z = αc • x₀.toSphere.1 + (D0 * ‖W‖) • (e_x (ArcSphere.sphSeg η₁ η₂ u).toSphere.1).1 := by
        rw [ArcSphere.sphSeg_val (lt_trans hlt (half_lt_self Real.pi_pos)) u]
        have he_smul : (e_x (‖W‖⁻¹ • W)).1 = ‖W‖⁻¹ • (e_x W).1 := by rw [map_smul]; rfl
        rw [he_smul, smul_smul, mul_assoc, mul_inv_cancel₀ hW_pos.ne', mul_one]
        have heW : (e_x W).1 = (1 - u_val) • (e_x η₁.toSphere.1).1 + u_val • (e_x η₂.toSphere.1).1 := by
          simp only [W, map_add, map_smul]; rfl
        rw [heW, h1u, smul_add, smul_smul, smul_smul]
        simp only [Z, sphConePt, αc, smul_add, smul_smul, add_smul, u_val]
        have h1 : D0 * (((1 - (t : ℝ)) * Real.sin a) / D0) = (1 - (t : ℝ)) * Real.sin a := mul_div_cancel₀ _ hD0_pos.ne'
        have h2 : D0 * (((t : ℝ) * Real.sin b) / D0) = (t : ℝ) * Real.sin b := mul_div_cancel₀ _ hD0_pos.ne'
        rw [h1, h2]; module
      have hZ_sq : ‖Z‖ ^ 2 = αc ^ 2 + (D0 * ‖W‖) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, hZ_decomp]
        have he1 : ‖(e_x (ArcSphere.sphSeg η₁ η₂ u).toSphere.1).1‖ = 1 := by
          change ‖e_x (ArcSphere.sphSeg η₁ η₂ u).toSphere.1‖ = 1
          rw [e_x.norm_map, (ArcSphere.sphSeg η₁ η₂ u).norm_vec]
        have ho1 := horth_e (ArcSphere.sphSeg η₁ η₂ u).toSphere.1
        have ho2 : ⟪(e_x (ArcSphere.sphSeg η₁ η₂ u).toSphere.1).1, x₀.toSphere.1⟫_ℝ = 0 := by rw [real_inner_comm]; exact ho1
        simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real, real_inner_self_eq_norm_sq, x₀.norm_vec, he1, ho1, ho2]; ring
      set r_t := Real.arccos (αc / ‖Z‖)
      have hαc_lt : αc / ‖Z‖ < 1 := by
        rw [div_lt_one hZ_pos]
        have hsq : αc ^ 2 < ‖Z‖ ^ 2 := by rw [hZ_sq]; nlinarith [mul_pos hD0_pos hW_pos]
        nlinarith [hαc_pos, hZ_pos]
      have hrt_pos : 0 < r_t := by
        rw [← Real.arccos_one]
        exact Real.strictAntiOn_arccos ⟨by linarith [div_pos hαc_pos hZ_pos], hαc_lt.le⟩ ⟨by norm_num, le_rfl⟩ hαc_lt
      have hrt_lt : r_t < 2 * ρ := by
        have hball := ArcSphere.ball_convex_of_le_pi_div_four x₀ (half_pos hρ) (by linarith)
          (by rw [Metric.mem_ball, dist_sphConePt_apex x₀ e_x ha0.le (by linarith) η₁]; exact ha)
          (by rw [Metric.mem_ball, dist_sphConePt_apex x₀ e_x hb0.le (by linarith) η₂]; exact hb) t
        have hinner : ⟪(ArcSphere.sphSeg (sphConePt x₀ e_x a η₁) (sphConePt x₀ e_x b η₂) t).toSphere.1, x₀.toSphere.1⟫_ℝ = αc / ‖Z‖ := by
          rw [ArcSphere.sphSeg_val hpi t]
          change ⟪‖Z‖⁻¹ • Z, x₀.toSphere.1⟫_ℝ = αc / ‖Z‖
          rw [hZ_decomp, inner_smul_left, inner_add_left, inner_smul_left, inner_smul_left,
            RCLike.conj_to_real, RCLike.conj_to_real, RCLike.conj_to_real, hx1,
            show ⟪(e_x (ArcSphere.sphSeg η₁ η₂ u).toSphere.1).1, x₀.toSphere.1⟫_ℝ = 0 by
              rw [real_inner_comm]; exact horth_e _]
          ring
        have hdist_eq : dist (ArcSphere.sphSeg (sphConePt x₀ e_x a η₁) (sphConePt x₀ e_x b η₂) t) x₀ = r_t := by
          change Real.arccos ⟪_, x₀.toSphere.1⟫_ℝ = r_t; rw [hinner]
        have hlt_half := Metric.mem_ball.mp hball
        linarith
      have hseg_eq : ArcSphere.sphSeg (sphConePt x₀ e_x a η₁) (sphConePt x₀ e_x b η₂) t =
          sphConePt x₀ e_x r_t (ArcSphere.sphSeg η₁ η₂ u) := by
        apply ArcSphere.ext; apply Subtype.ext
        rw [ArcSphere.sphSeg_val hpi t]
        change ‖Z‖⁻¹ • Z = Real.cos r_t • x₀.toSphere.1 + Real.sin r_t • (e_x (ArcSphere.sphSeg η₁ η₂ u).toSphere.1).1
        rw [hZ_decomp, smul_add, smul_smul, smul_smul]
        have hcos_rt : Real.cos r_t = αc / ‖Z‖ := Real.cos_arccos (by linarith [div_pos hαc_pos hZ_pos]) hαc_lt.le
        have hsin_rt : Real.sin r_t = (D0 * ‖W‖) / ‖Z‖ := by
          rw [Real.sin_arccos]
          have h1 : 1 - (αc / ‖Z‖) ^ 2 = ((D0 * ‖W‖) / ‖Z‖) ^ 2 := by
            rw [div_pow, div_pow, one_sub_div (pow_ne_zero 2 hZ_pos.ne'), hZ_sq]
            congr 1; ring
          rw [h1, Real.sqrt_sq (div_nonneg (mul_nonneg hD0_pos.le hW_pos.le) hZ_pos.le)]
        rw [hcos_rt, hsin_rt, div_eq_inv_mul, div_eq_inv_mul, ← hZ_decomp]
      rw [hseg_eq]
      exact hC_sub r_t hrt_pos hrt_lt (ArcSphere.sphSeg η₁ η₂ u) (hseg u)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hcont := (continuous_sphericalConeDistFormula_angle r₁.1 r₂.1).continuousAt (x := dist ω₁ ω₂)
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousAt_iff.mp hcont ε hε
    obtain ⟨c, hc⟩ := PathMetric.exists_chain_lt (x := ω₁) (y := ω₂) hδ
    have hcd_le : sphericalConeDistFormula r₁.1 r₂.1 c.len ≤
        sphericalConeDistFormula r₁.1 r₂.1 (dist ω₁ ω₂) + ε := by
      have hle_ω : dist ω₁ ω₂ ≤ c.len := PathMetric.pdist_le_len c
      have hc' : c.len < dist ω₁ ω₂ + δ := hc
      have hres := hδ_lt (x := c.len) (by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle_ω)]; linarith)
      rw [Real.dist_eq] at hres; linarith [(abs_lt.mp hres).2]
    refine le_trans ?_ hcd_le
    rcases lt_or_ge c.len Real.pi with hL_pi | hL_ge
    · by_cases hL0 : c.len = 0
      · have hωeq : ω₁.val = ω₂.val :=
          eq_of_dist_eq_zero (le_antisymm (hL0 ▸ c.dist_le_len) dist_nonneg)
        have hstep := hstep_in_C r₁.2.1 r₁.2.2 r₂.2.1 r₂.2.2 (η₁ := ω₁.val) (η₂ := ω₂.val)
          (by rw [hωeq, dist_self]; positivity)
          (fun u => by rw [hωeq, sphSeg_self]; exact ω₂.mem)
        have hle : dist p₁ p₂ ≤ (GeoChain.single (G := sphereAmbient (k + 1)) (U := D.U) hstep.1 hstep.2).len :=
          PathMetric.pdist_le_len (x := p₁) (y := p₂) (GeoChain.single hstep.1 hstep.2)
        have hls := geoChain_len_single (G := sphereAmbient (k + 1)) (U := D.U) hstep.1 hstep.2
        rw [hls] at hle
        refine hle.trans (le_of_eq ?_)
        rw [dist_sphConePt x₀ e_x r₁.1 r₂.1 ω₁.val ω₂.val, hL0]
        congr 1; rw [hωeq, dist_self]
      · have hL_pos : 0 < c.len := lt_of_le_of_ne c.len_nonneg (Ne.symm hL0)
        -- Unfold `c` along the short great-circle arc in `S² ⊂ ℝ³` from `A3 = (sin r₁, 0, cos r₁)` to `B3 = (sin r₂ cos L, sin r₂ sin L, cos r₂)`!
        let Φ : Fin (c.n + 1) → ℝ := fun j =>
          ∑ i ∈ Finset.univ.filter (fun i : Fin c.n => i.val < j.val), dist (c.pt i.castSucc) (c.pt i.succ)
        have hΦ0 : Φ 0 = 0 := by simp [Φ]
        have hΦlast : Φ (Fin.last c.n) = c.len := by unfold Φ GeoChain.len; congr 1; ext i; simp [i.isLt]
        have hΦ_mono : Monotone Φ := fun a b hab => Finset.sum_le_sum_of_subset_of_nonneg
          (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hab⟩)
          (fun _ _ _ => dist_nonneg)
        have hΦ_step : ∀ i : Fin c.n, Φ i.succ - Φ i.castSucc = dist (c.pt i.castSucc) (c.pt i.succ) := by
          intro i
          have hfil : Finset.univ.filter (fun j : Fin c.n => j.val < i.val + 1) =
              insert i (Finset.univ.filter (fun j : Fin c.n => j.val < i.val)) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
          dsimp only [Φ]; rw [Fin.val_succ, Fin.val_castSucc, hfil, Finset.sum_insert (by simp)]; ring
        have hsinL : 0 < Real.sin c.len := Real.sin_pos_of_pos_of_lt_pi hL_pos hL_pi
        have hsr₁ : 0 < Real.sin r₁.1 := Real.sin_pos_of_pos_of_lt_pi r₁.2.1 (by linarith [hr₁lt, Real.pi_pos])
        have hsr₂ : 0 < Real.sin r₂.1 := Real.sin_pos_of_pos_of_lt_pi r₂.2.1 (by linarith [hr₂lt, Real.pi_pos])
        have hcr₁ : 0 < Real.cos r₁.1 := Real.cos_pos_of_mem_Ioo ⟨by linarith [r₁.2.1, Real.pi_pos], hr₁lt⟩
        have hcr₂ : 0 < Real.cos r₂.1 := Real.cos_pos_of_mem_Ioo ⟨by linarith [r₂.2.1, Real.pi_pos], hr₂lt⟩
        have hΦ_le : ∀ j, Φ j ≤ c.len := fun j => hΦlast ▸ hΦ_mono (Fin.le_last j)
        have hΦ_nn : ∀ j, 0 ≤ Φ j := fun j => hΦ0 ▸ hΦ_mono (Fin.zero_le j)
        let Den : Fin (c.n + 1) → ℝ := fun j => Real.sin r₁.1 * Real.sin (Φ j) + Real.sin r₂.1 * Real.sin (c.len - Φ j)
        have hDen_pos : ∀ j, 0 < Den j := by
          intro j
          rcases eq_or_lt_of_le (hΦ_nn j) with h0 | hpos
          · dsimp only [Den]; rw [← h0, Real.sin_zero, sub_zero, mul_zero, zero_add]; exact mul_pos hsr₂ hsinL
          · rcases eq_or_lt_of_le (hΦ_le j) with hL | hlt
            · dsimp only [Den]; rw [hL, sub_self, Real.sin_zero, mul_zero, add_zero]; exact mul_pos hsr₁ hsinL
            · have hs1 : 0 < Real.sin (Φ j) := Real.sin_pos_of_pos_of_lt_pi hpos (lt_trans hlt hL_pi)
              have hs2 : 0 < Real.sin (c.len - Φ j) := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hlt) (by linarith)
              dsimp only [Den]; positivity
        let s : Fin (c.n + 1) → ℝ := fun j => (Real.sin r₁.1 * Real.sin (Φ j)) / Den j
        have h1s : ∀ j, 1 - s j = (Real.sin r₂.1 * Real.sin (c.len - Φ j)) / Den j := fun j => by
          dsimp only [s]
          rw [sub_eq_iff_eq_add, ← add_div, eq_div_iff (hDen_pos j).ne']
          dsimp only [Den]; ring
        have hs0 : ∀ j, 0 ≤ s j := fun j => div_nonneg (mul_nonneg hsr₁.le (Real.sin_nonneg_of_nonneg_of_le_pi (hΦ_nn j) ((hΦ_le j).trans hL_pi.le))) (hDen_pos j).le
        have hs1 : ∀ j, s j ≤ 1 := fun j => by
          rw [sub_nonneg.symm, h1s j]
          exact div_nonneg (mul_nonneg hsr₂.le (Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr (hΦ_le j)) (by linarith [hΦ_nn j]))) (hDen_pos j).le
        have hs_mono : ∀ i : Fin c.n, s i.castSucc ≤ s i.succ := by
          intro i; rw [← sub_nonneg]; dsimp only [s]
          have hdiff : Real.sin r₁.1 * Real.sin (Φ i.succ) / Den i.succ -
              Real.sin r₁.1 * Real.sin (Φ i.castSucc) / Den i.castSucc =
              Real.sin r₁.1 * Real.sin r₂.1 * Real.sin (Φ i.succ - Φ i.castSucc) * Real.sin c.len /
                (Den i.succ * Den i.castSucc) := by
            have hid := sin_sub_sin_id (Φ i.succ) (Φ i.castSucc) c.len
            rw [div_sub_div _ _ (hDen_pos i.succ).ne' (hDen_pos i.castSucc).ne']
            congr 1; dsimp only [Den]; linear_combination Real.sin r₁.1 * Real.sin r₂.1 * hid
          rw [hdiff]
          have hsin_α : 0 ≤ Real.sin (Φ i.succ - Φ i.castSucc) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (by rw [hΦ_step i]; exact dist_nonneg)
              (by rw [hΦ_step i]; exact hd_sphericalArcDist_le_pi _ _)
          have hd1 := hDen_pos i.succ; have hd2 := hDen_pos i.castSucc; positivity
        let mkS3 : ℝ → ℝ → ArcSphere 2 := fun r φ =>
          ⟨⟨WithLp.toLp 2 ![Real.sin r * Real.cos φ, Real.sin r * Real.sin φ, Real.cos r], by
            rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
            have h1 := Real.sin_sq_add_cos_sq r; have h2 := Real.sin_sq_add_cos_sq φ
            rw [show (Real.sin r * Real.cos φ) ^ 2 + (Real.sin r * Real.sin φ) ^ 2 + Real.cos r ^ 2 = 1 by nlinarith,
              Real.sqrt_one]⟩⟩
        let A3 := mkS3 r₁.1 0
        let B3 := mkS3 r₂.1 c.len
        have hAB3_dist : dist A3 B3 = sphericalConeDistFormula r₁.1 r₂.1 c.len := by
          unfold sphericalConeDistFormula
          rw [min_eq_left hL_pi.le]
          change Real.arccos ⟪A3.toSphere.1, B3.toSphere.1⟫_ℝ = _
          congr 1
          rw [PiLp.inner_apply, Fin.sum_univ_three]
          simp only [A3, B3, mkS3, RCLike.inner_apply, RCLike.conj_to_real,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons, Real.cos_zero, Real.sin_zero, mul_one, mul_zero]; ring
        have hAB3_lt_pi : dist A3 B3 < Real.pi := by
          rw [hAB3_dist]
          have h1 := sphericalConeDistFormula_mono r₁.2.1.le hr₁lt.le r₂.2.1.le hr₂lt.le c.len_nonneg hL_pi.le
          have hpi_val : sphericalConeDistFormula r₁.1 r₂.1 Real.pi = r₁.1 + r₂.1 := by
            unfold sphericalConeDistFormula
            rw [min_self, Real.cos_pi, mul_neg_one, ← sub_eq_add_neg, ← Real.cos_add,
              Real.arccos_cos (add_nonneg r₁.2.1.le r₂.2.1.le) (by linarith)]
          linarith
        let Z3 : Fin (c.n + 1) → EuclideanVec 3 := fun j => (1 - s j) • A3.toSphere.1 + s j • B3.toSphere.1
        have hZ3_ne : ∀ j, Z3 j ≠ 0 := fun j =>
          ArcSphere.linComb_ne_zero_of_dist_lt_pi hAB3_lt_pi ⟨s j, hs0 j, hs1 j⟩
        have hZ3_pos : ∀ j, 0 < ‖Z3 j‖ := fun j => norm_pos_iff.mpr (hZ3_ne j)
        have hZ3_le : ∀ j, ‖Z3 j‖ ≤ 1 := fun j => by
          calc ‖Z3 j‖ ≤ ‖(1 - s j) • A3.toSphere.1‖ + ‖s j • B3.toSphere.1‖ := norm_add_le _ _
            _ = (1 - s j) + s j := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (hs1 j)),
                  Real.norm_of_nonneg (hs0 j), A3.norm_vec, B3.norm_vec, mul_one, mul_one]
            _ = 1 := by ring
        let M3 : Fin (c.n + 1) → ArcSphere 2 := fun j => ArcSphere.sphSeg A3 B3 ⟨s j, hs0 j, hs1 j⟩
        let rad : Fin (c.n + 1) → ℝ := fun j => Real.arccos ((Z3 j) 2 / ‖Z3 j‖)
        have hZ3_xy : ∀ j, (Z3 j) 0 = ((Real.sin r₁.1 * Real.sin r₂.1 * Real.sin c.len) / Den j) * Real.cos (Φ j) ∧
            (Z3 j) 1 = ((Real.sin r₁.1 * Real.sin r₂.1 * Real.sin c.len) / Den j) * Real.sin (Φ j) := by
          intro j; constructor
          · change (1 - s j) * (Real.sin r₁.1 * Real.cos 0) + s j * (Real.sin r₂.1 * Real.cos c.len) = _
            rw [Real.cos_zero, mul_one, h1s j]; dsimp only [s]
            have htrig : Real.sin (c.len - Φ j) + Real.sin (Φ j) * Real.cos c.len = Real.sin c.len * Real.cos (Φ j) := by
              rw [Real.sin_sub]; ring
            field_simp [(hDen_pos j).ne']; nlinarith
          · change (1 - s j) * (Real.sin r₁.1 * Real.sin 0) + s j * (Real.sin r₂.1 * Real.sin c.len) = _
            rw [Real.sin_zero, mul_zero, mul_zero, zero_add]; dsimp only [s]; ring
        have hZ3_z_gt : ∀ j, Real.cos (ρ / 2) < (Z3 j) 2 := by
          intro j
          change Real.cos (ρ / 2) < (1 - s j) * Real.cos r₁.1 + s j * Real.cos r₂.1
          have hc1 : Real.cos (ρ / 2) < Real.cos r₁.1 :=
            Real.strictAntiOn_cos ⟨r₁.2.1.le, by linarith⟩ ⟨(half_pos hρ).le, by linarith⟩ r₁.2.2
          have hc2 : Real.cos (ρ / 2) < Real.cos r₂.1 :=
            Real.strictAntiOn_cos ⟨r₂.2.1.le, by linarith⟩ ⟨(half_pos hρ).le, by linarith⟩ r₂.2.2
          rcases eq_or_lt_of_le (hs0 j) with h0 | hpos
          · rw [← h0]; linarith
          · rcases eq_or_lt_of_le (hs1 j) with h1 | hlt
            · rw [h1]; linarith
            · nlinarith
        have hZ3_z_pos : ∀ j, 0 < (Z3 j) 2 := fun j =>
          lt_trans (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩) (hZ3_z_gt j)
        have hZ3_sq : ∀ j, ‖Z3 j‖ ^ 2 = ((Real.sin r₁.1 * Real.sin r₂.1 * Real.sin c.len) / Den j) ^ 2 + ((Z3 j) 2) ^ 2 := by
          intro j
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, (hZ3_xy j).1, (hZ3_xy j).2]
          simp only [Real.norm_eq_abs, sq_abs]
          have hsc := Real.sin_sq_add_cos_sq (Φ j)
          nlinarith
        have hrad_pos : ∀ j, 0 < rad j := by
          intro j
          have hlt1 : (Z3 j) 2 / ‖Z3 j‖ < 1 := by
            rw [div_lt_one (hZ3_pos j)]
            have hsq : ((Z3 j) 2) ^ 2 < ‖Z3 j‖ ^ 2 := by
              rw [hZ3_sq j]
              have hxy_pos : 0 < (Real.sin r₁.1 * Real.sin r₂.1 * Real.sin c.len) / Den j :=
                div_pos (by positivity) (hDen_pos j)
              nlinarith
            nlinarith [hZ3_z_pos j, hZ3_pos j]
          rw [← Real.arccos_one]
          exact Real.strictAntiOn_arccos ⟨by linarith [div_pos (hZ3_z_pos j) (hZ3_pos j)], hlt1.le⟩ ⟨by norm_num, le_rfl⟩ hlt1
        have hrad_lt : ∀ j, rad j < ρ / 2 := by
          intro j
          have hgt : Real.cos (ρ / 2) < (Z3 j) 2 / ‖Z3 j‖ := by
            calc Real.cos (ρ / 2) < (Z3 j) 2 := hZ3_z_gt j
              _ = (Z3 j) 2 / 1 := (div_one _).symm
              _ ≤ (Z3 j) 2 / ‖Z3 j‖ := div_le_div_of_nonneg_left (hZ3_z_pos j).le (hZ3_pos j) (hZ3_le j)
          have hle1 : (Z3 j) 2 / ‖Z3 j‖ ≤ 1 := by
            rw [div_le_one (hZ3_pos j)]; exact (le_abs_self _).trans (PiLp.norm_apply_le (Z3 j) 2)
          rw [← Real.arccos_cos (half_pos hρ).le (by linarith)]
          exact Real.strictAntiOn_arccos ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
            ⟨by linarith [div_pos (hZ3_z_pos j) (hZ3_pos j)], hle1⟩ hgt
        have hM3_eq : ∀ j, M3 j = mkS3 (rad j) (Φ j) := by
          intro j; apply ArcSphere.ext; apply Subtype.ext
          rw [ArcSphere.sphSeg_val hAB3_lt_pi ⟨s j, hs0 j, hs1 j⟩]
          have hle1 : (Z3 j) 2 / ‖Z3 j‖ ≤ 1 := by
            rw [div_le_one (hZ3_pos j)]; exact (le_abs_self _).trans (PiLp.norm_apply_le (Z3 j) 2)
          have hcos_r : Real.cos (rad j) = (Z3 j) 2 / ‖Z3 j‖ :=
            Real.cos_arccos (by linarith [div_pos (hZ3_z_pos j) (hZ3_pos j)]) hle1
          have hsin_r : Real.sin (rad j) = ((Real.sin r₁.1 * Real.sin r₂.1 * Real.sin c.len) / Den j) / ‖Z3 j‖ := by
            rw [Real.sin_arccos]
            have h1 : 1 - ((Z3 j) 2 / ‖Z3 j‖) ^ 2 = (((Real.sin r₁.1 * Real.sin r₂.1 * Real.sin c.len) / Den j) / ‖Z3 j‖) ^ 2 := by
              rw [div_pow, div_pow, sub_eq_iff_eq_add, ← add_div, eq_div_iff (pow_ne_zero 2 (hZ3_pos j).ne')]
              rw [hZ3_sq j]; ring
            rw [h1, Real.sqrt_sq (div_nonneg (div_nonneg (by positivity) (hDen_pos j).le) (hZ3_pos j).le)]
          ext idx; fin_cases idx
          · change ‖Z3 j‖⁻¹ * (Z3 j) 0 = Real.sin (rad j) * Real.cos (Φ j)
            rw [(hZ3_xy j).1, hsin_r]; ring
          · change ‖Z3 j‖⁻¹ * (Z3 j) 1 = Real.sin (rad j) * Real.sin (Φ j)
            rw [(hZ3_xy j).2, hsin_r]; ring
          · change ‖Z3 j‖⁻¹ * (Z3 j) 2 = Real.cos (rad j)
            rw [hcos_r]; ring
        have hrad0 : rad 0 = r₁.1 := by
          have hs0' : s 0 = 0 := by simp [s, hΦ0]
          have hZ0 : Z3 0 = A3.toSphere.1 := by simp [Z3, hs0']
          dsimp only [rad]; rw [hZ0, A3.norm_vec, div_one]
          exact Real.arccos_cos r₁.2.1.le (by linarith)
        have hradN : rad (Fin.last c.n) = r₂.1 := by
          have hsN' : s (Fin.last c.n) = 1 := by
            dsimp only [s, Den]; rw [hΦlast, sub_self, Real.sin_zero, mul_zero, add_zero]
            exact div_self (mul_pos hsr₁ hsinL).ne'
          have hZN : Z3 (Fin.last c.n) = B3.toSphere.1 := by simp [Z3, hsN']
          dsimp only [rad]; rw [hZN, B3.norm_vec, div_one]
          exact Real.arccos_cos r₂.2.1.le (by linarith)
        let c_lift : GeoChain (sphereAmbient (k + 1)) D.U p₁.val p₂.val :=
          { n := c.n
            pt := fun j => sphConePt x₀ e_x (rad j) (c.pt j)
            start_eq := by simp [p₁, hrad0, c.start_eq]
            end_eq := by simp [p₂, hradN, c.end_eq]
            step_lt := fun i => (hstep_in_C (hrad_pos i.castSucc) (hrad_lt i.castSucc)
              (hrad_pos i.succ) (hrad_lt i.succ) (c.step_lt i) (c.step_mem i)).1
            step_mem := fun i => (hstep_in_C (hrad_pos i.castSucc) (hrad_lt i.castSucc)
              (hrad_pos i.succ) (hrad_lt i.succ) (c.step_lt i) (c.step_mem i)).2 }
        have hstep_eq : ∀ i : Fin c.n,
            dist (c_lift.pt i.castSucc) (c_lift.pt i.succ) = dist (M3 i.castSucc) (M3 i.succ) := by
          intro i
          change dist (sphConePt x₀ e_x (rad i.castSucc) (c.pt i.castSucc))
            (sphConePt x₀ e_x (rad i.succ) (c.pt i.succ)) = _
          rw [dist_sphConePt, hM3_eq i.castSucc, hM3_eq i.succ]
          unfold sphericalConeDistFormula
          have hle_pi : dist (c.pt i.castSucc) (c.pt i.succ) ≤ Real.pi := hd_sphericalArcDist_le_pi _ _
          rw [min_eq_left hle_pi, ← hΦ_step i]
          change Real.arccos _ = Real.arccos ⟪(mkS3 (rad i.castSucc) (Φ i.castSucc)).toSphere.1,
            (mkS3 (rad i.succ) (Φ i.succ)).toSphere.1⟫_ℝ
          congr 1
          rw [PiLp.inner_apply, Fin.sum_univ_three]
          simp only [mkS3, RCLike.inner_apply, RCLike.conj_to_real,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons]
          rw [Real.cos_sub]; ring
        have hM3_sum : ∑ i : Fin c.n, dist (M3 i.castSucc) (M3 i.succ) = dist A3 B3 := by
          have htele : ∀ i : Fin c.n,
              dist (M3 i.castSucc) (M3 i.succ) = dist A3 (M3 i.succ) - dist A3 (M3 i.castSucc) := by
            intro i
            have hadd := ArcSphere.sphSeg_add_dist hAB3_lt_pi
              ⟨s i.castSucc, hs0 i.castSucc, hs1 i.castSucc⟩ ⟨s i.succ, hs0 i.succ, hs1 i.succ⟩ (hs_mono i)
            have hadd2 := ArcSphere.sphSeg_add_dist hAB3_lt_pi
              ⟨s i.succ, hs0 i.succ, hs1 i.succ⟩ 1 (hs1 i.succ)
            rw [ArcSphere.sphSeg_one hAB3_lt_pi, dist_self, add_zero] at hadd2
            linarith
          simp_rw [htele]
          have hsum_t : ∀ (m : ℕ) (f : Fin (m + 1) → ℝ),
              ∑ i : Fin m, (f i.succ - f i.castSucc) = f (Fin.last m) - f 0 := by
            intro m f; induction m with
            | zero => simp
            | succ m ih =>
              rw [Fin.sum_univ_castSucc]
              have hsc : ∀ i : Fin m, f i.castSucc.succ - f i.castSucc.castSucc =
                  f i.succ.castSucc - f i.castSucc.castSucc := fun i => by rw [Fin.succ_castSucc]
              simp_rw [hsc]
              rw [ih (fun j => f j.castSucc)]
              change (f (Fin.last m).castSucc - f 0) + (f (Fin.last (m + 1)) - f (Fin.last m).castSucc) = _
              ring
          rw [hsum_t c.n (fun j => dist A3 (M3 j))]
          have hM0 : M3 0 = A3 := by
            have h0 : (⟨s 0, hs0 0, hs1 0⟩ : Set.Icc (0 : ℝ) 1) = 0 := Subtype.ext (by simp [s, hΦ0])
            dsimp only [M3]; rw [h0, ArcSphere.sphSeg_zero hAB3_lt_pi]
          have hMN : M3 (Fin.last c.n) = B3 := by
            have h1 : (⟨s (Fin.last c.n), hs0 (Fin.last c.n), hs1 (Fin.last c.n)⟩ : Set.Icc (0 : ℝ) 1) = 1 :=
              Subtype.ext (by
                dsimp only [s, Den]; rw [hΦlast, sub_self, Real.sin_zero, mul_zero, add_zero]
                exact div_self (mul_pos hsr₁ hsinL).ne')
            dsimp only [M3]; rw [h1, ArcSphere.sphSeg_one hAB3_lt_pi]
          rw [hM0, hMN, dist_self, sub_zero]
        have hlen_eq : c_lift.len = sphericalConeDistFormula r₁.1 r₂.1 c.len := by
          change ∑ i : Fin c.n, dist (c_lift.pt i.castSucc) (c_lift.pt i.succ) = _
          simp_rw [hstep_eq]; rw [hM3_sum, hAB3_dist]
        exact hlen_eq ▸ PathMetric.pdist_le_len (x := p₁) (y := p₂) c_lift
    · -- `π ≤ c.len`: `sphericalConeDistFormula r₁ r₂ c.len = r₁ + r₂`!
      have hval : sphericalConeDistFormula r₁.1 r₂.1 c.len = r₁.1 + r₂.1 := by
        unfold sphericalConeDistFormula
        rw [min_eq_right hL_ge, Real.cos_pi, mul_neg_one, ← sub_eq_add_neg, ← Real.cos_add,
          Real.arccos_cos (add_nonneg r₁.2.1.le r₂.2.1.le) (by linarith [hr₁lt, hr₂lt])]
      rw [hval]
      refine le_of_forall_pos_le_add fun η hη => ?_
      set δ := min (min (r₁.1 / 2) (r₂.1 / 2)) (η / (Real.pi * (c.len + 1)))
      have hδ0 : 0 < δ := lt_min (lt_min (half_pos r₁.2.1) (half_pos r₂.2.1))
        (div_pos hη (mul_pos Real.pi_pos (by linarith [c.len_nonneg])))
      have hδ_lt : δ < ρ / 2 := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _))
        (lt_trans (half_lt_self r₁.2.1) r₁.2.2)
      have hstep1 := hstep_in_C r₁.2.1 r₁.2.2 hδ0 hδ_lt (η₁ := ω₁.val) (η₂ := ω₁.val)
        (by rw [dist_self]; positivity)
        (fun u => by rw [sphSeg_self]; exact ω₁.mem)
      have hstep2 := hstep_in_C hδ0 hδ_lt r₂.2.1 r₂.2.2 (η₁ := ω₂.val) (η₂ := ω₂.val)
        (by rw [dist_self]; positivity)
        (fun u => by rw [sphSeg_self]; exact ω₂.mem)
      let c_mid : GeoChain (sphereAmbient (k + 1)) D.U (sphConePt x₀ e_x δ ω₁.val) (sphConePt x₀ e_x δ ω₂.val) :=
        { n := c.n
          pt := fun j => sphConePt x₀ e_x δ (c.pt j)
          start_eq := by simp [c.start_eq]
          end_eq := by simp [c.end_eq]
          step_lt := fun i => (hstep_in_C hδ0 hδ_lt hδ0 hδ_lt (c.step_lt i) (c.step_mem i)).1
          step_mem := fun i => (hstep_in_C hδ0 hδ_lt hδ0 hδ_lt (c.step_lt i) (c.step_mem i)).2 }
      have hc_mid_len : c_mid.len ≤ (Real.pi / 2) * (δ * c.len) := by
        unfold GeoChain.len
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 := hd_sphericalArcDist_le_pi_div_two_mul_dist
          (sphConePt x₀ e_x δ (c.pt i.castSucc)).toSphere (sphConePt x₀ e_x δ (c.pt i.succ)).toSphere
        have h2 : dist (sphConePt x₀ e_x δ (c.pt i.castSucc)).toSphere (sphConePt x₀ e_x δ (c.pt i.succ)).toSphere ≤
            δ * dist (c.pt i.castSucc) (c.pt i.succ) := by
          change ‖(sphConePt x₀ e_x δ (c.pt i.castSucc)).toSphere.1 -
            (sphConePt x₀ e_x δ (c.pt i.succ)).toSphere.1‖ ≤ _
          have hsub : (sphConePt x₀ e_x δ (c.pt i.castSucc)).toSphere.1 -
              (sphConePt x₀ e_x δ (c.pt i.succ)).toSphere.1 =
              Real.sin δ • (e_x ((c.pt i.castSucc).toSphere.1 - (c.pt i.succ).toSphere.1)).1 := by
            simp only [sphConePt, map_sub]; change _ = Real.sin δ • ((e_x _).1 - (e_x _).1); module
          rw [hsub, norm_smul, Real.norm_of_nonneg (Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith)).le]
          change Real.sin δ * ‖e_x ((c.pt i.castSucc).toSphere.1 - (c.pt i.succ).toSphere.1)‖ ≤ _
          rw [e_x.norm_map]
          have hsin_le : Real.sin δ ≤ δ := Real.sin_le hδ0.le
          have hnorm_le : ‖(c.pt i.castSucc).toSphere.1 - (c.pt i.succ).toSphere.1‖ ≤
              dist (c.pt i.castSucc) (c.pt i.succ) :=
            hd_euclidean_norm_le_sphericalArcDist _ _
          exact mul_le_mul hsin_le hnorm_le (norm_nonneg _) hδ0.le
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      let c_tot := ((GeoChain.single (G := sphereAmbient (k + 1)) (U := D.U) hstep1.1 hstep1.2).append c_mid).append
        (GeoChain.single (G := sphereAmbient (k + 1)) (U := D.U) hstep2.1 hstep2.2)
      have hle : dist p₁ p₂ ≤ c_tot.len := PathMetric.pdist_le_len (x := p₁) (y := p₂) c_tot
      dsimp only [c_tot] at hle
      have hls1 := geoChain_len_single (G := sphereAmbient (k + 1)) (U := D.U) hstep1.1 hstep1.2
      have hls2 := geoChain_len_single (G := sphereAmbient (k + 1)) (U := D.U) hstep2.1 hstep2.2
      rw [GeoChain.len_append, GeoChain.len_append, hls1, hls2] at hle
      have hd1 : dist p₁.val (sphConePt x₀ e_x δ ω₁.val) = r₁.1 - δ := by
        change dist (sphConePt x₀ e_x r₁.1 ω₁.val) (sphConePt x₀ e_x δ ω₁.val) = r₁.1 - δ
        have hδr1 : δ ≤ r₁.1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
        rw [dist_sphConePt, dist_self]; unfold sphericalConeDistFormula
        rw [min_eq_left Real.pi_pos.le, Real.cos_zero, mul_one, ← Real.cos_sub,
          Real.arccos_cos (by linarith) (by linarith)]
      have hd2 : dist (sphConePt x₀ e_x δ ω₂.val) p₂.val = r₂.1 - δ := by
        change dist (sphConePt x₀ e_x δ ω₂.val) (sphConePt x₀ e_x r₂.1 ω₂.val) = r₂.1 - δ
        have hδr2 : δ ≤ r₂.1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
        rw [dist_comm, dist_sphConePt, dist_self]; unfold sphericalConeDistFormula
        rw [min_eq_left Real.pi_pos.le, Real.cos_zero, mul_one, ← Real.cos_sub,
          Real.arccos_cos (by linarith) (by linarith)]
      have hδc : (Real.pi / 2) * (δ * c.len) ≤ η := by
        have h1 : δ ≤ η / (Real.pi * (c.len + 1)) := min_le_right _ _
        have hpos : 0 < Real.pi * (c.len + 1) := mul_pos Real.pi_pos (by linarith [c.len_nonneg])
        have hc1_ne : c.len + 1 ≠ 0 := by linarith [c.len_nonneg]
        have h2 : δ * c.len ≤ η / Real.pi := by
          calc δ * c.len ≤ (η / (Real.pi * (c.len + 1))) * c.len := mul_le_mul_of_nonneg_right h1 c.len_nonneg
            _ ≤ (η / (Real.pi * (c.len + 1))) * (c.len + 1) := mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hη.le hpos.le)
            _ = η / Real.pi := by rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hc1_ne]
        calc (Real.pi / 2) * (δ * c.len) ≤ (Real.pi / 2) * (η / Real.pi) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = η / 2 := by field_simp [Real.pi_pos.ne']
          _ ≤ η := by linarith
      linarith
  · -- Direction 2 (`≥`): any chain `c` in `D.U` from `p₁` to `p₂` either exits `B(x₀, ρ)` (length `> r₁ + r₂`),
    -- or stays in `C ∩ B(x₀, ρ)` and projects radially to a `GeoChain` in `Λ.U`!
    refine le_csInf (PathMetric.pdist_nonempty p₁ p₂) ?_
    rintro _ ⟨c, rfl⟩
    by_cases hexit : ∃ (i : Fin c.n) (t : Set.Icc (0 : ℝ) 1),
        ρ ≤ dist (ArcSphere.sphSeg (c.pt i.castSucc) (c.pt i.succ) t) x₀
    · obtain ⟨i₀, t₀, hge⟩ := hexit
      set q := ArcSphere.sphSeg (c.pt i₀.castSucc) (c.pt i₀.succ) t₀
      have h1 : dist p₁.val (c.pt i₀.castSucc) ≤
          ∑ i ∈ Finset.univ.filter (fun i : Fin c.n => i.val < i₀.val), dist (c.pt i.castSucc) (c.pt i.succ) := by
        let c_pre : GeoChain (sphereAmbient (k + 1)) D.U p₁.val (c.pt i₀.castSucc) :=
          { n := i₀.val, pt := fun j => c.pt ⟨j.val, by omega⟩, start_eq := c.start_eq, end_eq := rfl,
            step_lt := fun j => c.step_lt ⟨j.val, by omega⟩, step_mem := fun j t => c.step_mem ⟨j.val, by omega⟩ t }
        refine c_pre.dist_le_len.trans (le_of_eq ?_)
        unfold GeoChain.len
        refine Finset.sum_nbij (fun j : Fin i₀.val => (⟨j.val, by omega⟩ : Fin c.n))
          (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
          (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin c.n → ℕ) h))
          (fun j hj => ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
      have h2 : dist (c.pt i₀.succ) p₂.val ≤
          ∑ i ∈ Finset.univ.filter (fun i : Fin c.n => i₀.val < i.val), dist (c.pt i.castSucc) (c.pt i.succ) := by
        let m' := c.n - (i₀.val + 1)
        let c_suf : GeoChain (sphereAmbient (k + 1)) D.U (c.pt i₀.succ) p₂.val :=
          { n := m', pt := fun j => c.pt ⟨i₀.val + 1 + j.val, by omega⟩,
            start_eq := by congr 1
            end_eq := by
              have hl : (⟨i₀.val + 1 + (Fin.last m').val, by dsimp only [m']; omega⟩ : Fin (c.n + 1)) =
                  Fin.last c.n := Fin.ext (by dsimp only [Fin.val_last, m']; omega)
              exact (congrArg c.pt hl).trans c.end_eq
            step_lt := fun j => by
              have h1 : (⟨i₀.val + 1 + j.castSucc.val, by omega⟩ : Fin (c.n + 1)) =
                  (⟨i₀.val + 1 + j.val, by omega⟩ : Fin c.n).castSucc := Fin.ext (by simp)
              have h2 : (⟨i₀.val + 1 + j.succ.val, by omega⟩ : Fin (c.n + 1)) =
                  (⟨i₀.val + 1 + j.val, by omega⟩ : Fin c.n).succ := Fin.ext (by simp; omega)
              rw [h1, h2]; exact c.step_lt ⟨i₀.val + 1 + j.val, by omega⟩
            step_mem := fun j t => by
              have h1 : (⟨i₀.val + 1 + j.castSucc.val, by omega⟩ : Fin (c.n + 1)) =
                  (⟨i₀.val + 1 + j.val, by omega⟩ : Fin c.n).castSucc := Fin.ext (by simp)
              have h2 : (⟨i₀.val + 1 + j.succ.val, by omega⟩ : Fin (c.n + 1)) =
                  (⟨i₀.val + 1 + j.val, by omega⟩ : Fin c.n).succ := Fin.ext (by simp; omega)
              rw [h1, h2]; exact c.step_mem ⟨i₀.val + 1 + j.val, by omega⟩ t }
        refine c_suf.dist_le_len.trans (le_of_eq ?_)
        unfold GeoChain.len
        refine Finset.sum_nbij (fun j : Fin m' => (⟨i₀.val + 1 + j.val, by omega⟩ : Fin c.n))
          (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩)
          (fun _ _ _ _ h => Fin.ext (by have := congrArg (Fin.val : Fin c.n → ℕ) h; dsimp only at this; omega))
          (fun j hj => ⟨⟨j.val - (i₀.val + 1), by have := (Finset.mem_filter.mp hj).2; dsimp only [c_suf, m']; omega⟩,
            Finset.mem_univ _, Fin.ext (by have := (Finset.mem_filter.mp hj).2; dsimp only; omega)⟩)
          (fun j _ => by
            have hjlt : j.val < m' := j.isLt
            dsimp only [c_suf]
            have h1 : (⟨i₀.val + 1 + j.castSucc.val, by simp only [Fin.val_castSucc]; dsimp only [m'] at hjlt; omega⟩ : Fin (c.n + 1)) =
                (⟨i₀.val + 1 + j.val, by dsimp only [m'] at hjlt; omega⟩ : Fin c.n).castSucc := Fin.ext (by simp)
            have h2 : (⟨i₀.val + 1 + j.succ.val, by simp only [Fin.val_succ]; dsimp only [m'] at hjlt; omega⟩ : Fin (c.n + 1)) =
                (⟨i₀.val + 1 + j.val, by dsimp only [m'] at hjlt; omega⟩ : Fin c.n).succ := Fin.ext (by simp; omega)
            rw [h1, h2])
      have hmid : dist (c.pt i₀.castSucc) q + dist q (c.pt i₀.succ) = dist (c.pt i₀.castSucc) (c.pt i₀.succ) := by
        simpa [q, sphereAmbient, dist_self] using
          (sphereAmbient (k + 1)).seg_add_dist (c.pt i₀.castSucc) (c.pt i₀.succ) (c.step_lt i₀) t₀ t₀ le_rfl
      have hsum_split : c.len =
          (∑ i ∈ Finset.univ.filter (fun i : Fin c.n => i.val < i₀.val), dist (c.pt i.castSucc) (c.pt i.succ)) +
          dist (c.pt i₀.castSucc) (c.pt i₀.succ) +
          (∑ i ∈ Finset.univ.filter (fun i : Fin c.n => i₀.val < i.val), dist (c.pt i.castSucc) (c.pt i.succ)) := by
        unfold GeoChain.len
        have huniv : (Finset.univ : Finset (Fin c.n)) =
            (Finset.univ.filter (fun i : Fin c.n => i.val < i₀.val)) ∪
            ({i₀} ∪ Finset.univ.filter (fun i : Fin c.n => i₀.val < i.val)) := by
          ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
            true_and, true_iff, Fin.ext_iff]; omega
        conv_lhs => rw [huniv]
        rw [Finset.sum_union, Finset.sum_union, Finset.sum_singleton]
        · ring
        · rw [Finset.disjoint_left]; intro i hi1 hi2
          rw [Finset.mem_singleton] at hi1; subst hi1; exact lt_irrefl _ (Finset.mem_filter.mp hi2).2
        · rw [Finset.disjoint_left]; intro i hi1 hi2
          have h1' := (Finset.mem_filter.mp hi1).2
          rcases Finset.mem_union.mp hi2 with h2' | h2'
          · rw [Finset.mem_singleton] at h2'; subst h2'; exact lt_irrefl _ h1'
          · exact lt_asymm h1' (Finset.mem_filter.mp h2').2
      have hp1x : dist p₁.val x₀ = r₁.1 := dist_sphConePt_apex x₀ e_x r₁.2.1.le (by linarith) ω₁.val
      have hp2x : dist p₂.val x₀ = r₂.1 := dist_sphConePt_apex x₀ e_x r₂.2.1.le (by linarith) ω₂.val
      have htri1 := dist_triangle p₁.val (c.pt i₀.castSucc) q
      have htri2 := dist_triangle q (c.pt i₀.succ) p₂.val
      have hq1 := dist_triangle q p₁.val x₀
      have hq2 := dist_triangle q p₂.val x₀
      rw [dist_comm q p₁.val] at hq1
      have hle_max := sphericalConeDistFormula_mono r₁.2.1.le hr₁lt.le r₂.2.1.le hr₂lt.le dist_nonneg
        (le_max_left (dist ω₁ ω₂) Real.pi)
      have hmax : sphericalConeDistFormula r₁.1 r₂.1 (max (dist ω₁ ω₂) Real.pi) = r₁.1 + r₂.1 := by
        unfold sphericalConeDistFormula
        rw [min_eq_right (le_max_right _ _), Real.cos_pi, mul_neg_one, ← sub_eq_add_neg,
          ← Real.cos_add, Real.arccos_cos (add_nonneg r₁.2.1.le r₂.2.1.le) (by linarith)]
      linarith [r₁.2.2, r₂.2.2]
    · push Not at hexit
      have hstay_pt : ∀ (j : ℕ) (hj : j ≤ c.n),
          ∃ (r : ℝ) (ω : ArcSphere k), 0 < r ∧ r < 2 * ρ ∧ ω ∈ Λ.U ∧
            c.pt ⟨j, Nat.lt_succ_of_le hj⟩ = sphConePt x₀ e_x r ω := by
        intro j; induction j with
        | zero => intro _; exact ⟨r₁.1, ω₁.val, r₁.2.1, by linarith [r₁.2.2], ω₁.mem, c.start_eq⟩
        | succ j ih =>
          intro hj
          let idx : Fin c.n := ⟨j, hj⟩
          have hstep := hC_clopen (c.pt idx.castSucc) (c.pt idx.succ) (c.step_lt idx)
            (fun t => ⟨Metric.mem_ball.mpr (lt_trans (hexit idx t) (by linarith)), c.step_mem idx t⟩)
            (ih (Nat.le_of_succ_le hj)) 1
          rwa [ArcSphere.sphSeg_one (lt_trans (c.step_lt idx) (half_lt_self Real.pi_pos))] at hstep
      -- For each step `a → b` staying inside `C`, project radially to a `GeoChain` in `Λ.U`!
      have hstep_proj : ∀ (a b : ArcSphere (k + 1)), dist a b < Real.pi / 2 →
          (∀ t : Set.Icc (0 : ℝ) 1, ∃ (r : ℝ) (ω : ArcSphere k), 0 < r ∧ r < 2 * ρ ∧ ω ∈ Λ.U ∧
            ArcSphere.sphSeg a b t = sphConePt x₀ e_x r ω) →
          ∀ (ra rb : ℝ) (ωa ωb : ArcSphere k),
            0 < ra → ra < 2 * ρ → 0 < rb → rb < 2 * ρ →
            a = sphConePt x₀ e_x ra ωa → b = sphConePt x₀ e_x rb ωb →
            ∃ c_ω : GeoChain (sphereAmbient k) Λ.U ωa ωb,
              sphericalConeDistFormula ra rb c_ω.len ≤ dist a b := by
        intro a b hab_lt hseg ra rb ωa ωb hra hra_lt hrb hrb_lt ha hb
        have hab_pi : dist a b < Real.pi := lt_trans hab_lt (half_lt_self Real.pi_pos)
        let segPt : Set.Icc (0 : ℝ) 1 → ArcSphere (k + 1) := ArcSphere.sphSeg a b
        let tailProj : ArcSphere (k + 1) → EuclideanVec (k + 1) := fun y =>
          e_x.symm ⟨y.toSphere.1 - ⟪x₀.toSphere.1, y.toSphere.1⟫_ℝ • x₀.toSphere.1, by
            rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right, hx1]; ring⟩
        have htail_cone : ∀ (r : ℝ) (ω : ArcSphere k), tailProj (sphConePt x₀ e_x r ω) = Real.sin r • ω.toSphere.1 := by
          intro r ω
          have hin : ⟪x₀.toSphere.1, (sphConePt x₀ e_x r ω).toSphere.1⟫_ℝ = Real.cos r := by
            simp [sphConePt, inner_add_right, inner_smul_right, hx1, horth_e]
          have hsub : (⟨(sphConePt x₀ e_x r ω).toSphere.1 - ⟪x₀.toSphere.1, (sphConePt x₀ e_x r ω).toSphere.1⟫_ℝ • x₀.toSphere.1,
              by rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right, hx1]; ring⟩ :
              (ℝ ∙ x₀.toSphere.1)ᗮ) = e_x (Real.sin r • ω.toSphere.1) := by
            apply Subtype.ext; rw [map_smul]; change _ = Real.sin r • (e_x ω.toSphere.1).1
            dsimp only; rw [hin]; simp only [sphConePt]; abel
          simp only [tailProj, hsub, e_x.symm_apply_apply]
        have htail_ne : ∀ t : Set.Icc (0 : ℝ) 1, tailProj (segPt t) ≠ 0 := fun t => by
          obtain ⟨r, ω, hr0, hr2, _, heq⟩ := hseg t
          dsimp only [segPt]; rw [heq, htail_cone]
          exact smul_ne_zero (Real.sin_pos_of_pos_of_lt_pi hr0 (by linarith)).ne'
            (fun h0 => by have := ω.norm_vec; rw [h0, norm_zero] at this; norm_num at this)
        let dirSeg : Set.Icc (0 : ℝ) 1 → ArcSphere k := fun t =>
          ⟨⟨‖tailProj (segPt t)‖⁻¹ • tailProj (segPt t), by
            have hp : 0 < ‖tailProj (segPt t)‖ := norm_pos_iff.mpr (htail_ne t)
            rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
              inv_mul_cancel₀ hp.ne']⟩⟩
        have hdir_mem : ∀ t, dirSeg t ∈ Λ.U := fun t => by
          obtain ⟨r, ω, hr0, hr2, hω, heq⟩ := hseg t
          have hsin_pos : 0 < Real.sin r := Real.sin_pos_of_pos_of_lt_pi hr0 (by linarith)
          have hdir_eq : dirSeg t = ω := by
            apply ArcSphere.ext; apply Subtype.ext
            change ‖tailProj (segPt t)‖⁻¹ • tailProj (segPt t) = ω.toSphere.1
            dsimp only [segPt]; rw [heq, htail_cone, norm_smul, Real.norm_of_nonneg hsin_pos.le, ω.norm_vec,
              mul_one, smul_smul, inv_mul_cancel₀ hsin_pos.ne', one_smul]
          rwa [hdir_eq]
        have htail_cont : Continuous (fun t : Set.Icc (0 : ℝ) 1 => tailProj (segPt t)) := by
          have hsc := (ArcSphere.toSphereHomeo (k + 1)).continuous.comp (ArcSphere.sphSeg_continuous hab_pi)
          have hv : Continuous (fun t : Set.Icc (0 : ℝ) 1 => (segPt t).toSphere.1) := continuous_subtypeVal.comp hsc
          exact e_x.symm.continuous.comp (Continuous.subtype_mk
            (hv.sub (((innerSL ℝ x₀.toSphere.1).continuous.comp hv).smul continuous_const)) _)
        have hdir_cont : Continuous dirSeg := by
          rw [← (ArcSphere.toSphereHomeo k).comp_continuous_iff]
          refine Continuous.subtype_mk ?_ _
          exact ((continuous_norm.comp htail_cont).inv₀ fun t => norm_ne_zero_iff.mpr (htail_ne t)).smul htail_cont
        have huc := isCompact_univ.uniformContinuousOn_of_continuous hdir_cont.continuousOn
        rw [Metric.uniformContinuousOn_iff] at huc
        obtain ⟨δ, hδ, hδ_lt⟩ := huc (Real.pi / 2) (by positivity)
        obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hδ
        let N := N₀ + 1
        have hN : 0 < N := Nat.succ_pos N₀
        have h1N : (1 : ℝ) / (N : ℝ) < δ := by simpa [N, Nat.cast_add, Nat.cast_one] using hN₀
        let grid : Fin (N + 1) → Set.Icc (0 : ℝ) 1 := fun j =>
          ⟨(j.val : ℝ) / (N : ℝ), by positivity, (div_le_one (Nat.cast_pos.mpr hN)).mpr (by exact_mod_cast Nat.le_of_lt_succ j.isLt)⟩
        have hgrid0 : dirSeg (grid 0) = ωa := by
          apply ArcSphere.ext; apply Subtype.ext
          have h0 : segPt (grid 0) = sphConePt x₀ e_x ra ωa := by
            have hg0 : grid 0 = 0 := Subtype.ext (by simp [grid])
            rw [hg0]; change ArcSphere.sphSeg a b 0 = _; rw [ArcSphere.sphSeg_zero hab_pi, ha]
          have hsin_a : 0 < Real.sin ra := Real.sin_pos_of_pos_of_lt_pi hra (by linarith)
          simp [dirSeg, h0, htail_cone, norm_smul, Real.norm_of_nonneg hsin_a.le, ωa.norm_vec,
            smul_smul, inv_mul_cancel₀ hsin_a.ne']
        have hgridN : dirSeg (grid (Fin.last N)) = ωb := by
          apply ArcSphere.ext; apply Subtype.ext
          have h1 : segPt (grid (Fin.last N)) = sphConePt x₀ e_x rb ωb := by
            have hg1 : grid (Fin.last N) = 1 := Subtype.ext (by simp [grid, div_self ((Nat.cast_ne_zero (R := ℝ)).mpr hN.ne')])
            rw [hg1]; change ArcSphere.sphSeg a b 1 = _; rw [ArcSphere.sphSeg_one hab_pi, hb]
          have hsin_b : 0 < Real.sin rb := Real.sin_pos_of_pos_of_lt_pi hrb (by linarith)
          simp [dirSeg, h1, htail_cone, norm_smul, Real.norm_of_nonneg hsin_b.le, ωb.norm_vec,
            smul_smul, inv_mul_cancel₀ hsin_b.ne']
        have hstep_ang : ∀ i : Fin N, dist (dirSeg (grid i.castSucc)) (dirSeg (grid i.succ)) < Real.pi / 2 := by
          intro i
          apply hδ_lt (grid i.castSucc) (Set.mem_univ _) (grid i.succ) (Set.mem_univ _)
          rw [Subtype.dist_eq, Real.dist_eq]
          change |((i.val : ℝ) / (N : ℝ)) - (((i.val + 1 : ℕ) : ℝ) / (N : ℝ))| < δ
          rw [show ((i.val : ℝ) / (N : ℝ)) - (((i.val + 1 : ℕ) : ℝ) / (N : ℝ)) = -(1 / (N : ℝ)) by push_cast; ring,
            abs_neg, abs_of_pos (by positivity)]
          exact h1N
        have hstep_seg : ∀ i : Fin N, ∀ u : Set.Icc (0 : ℝ) 1,
            ArcSphere.sphSeg (dirSeg (grid i.castSucc)) (dirSeg (grid i.succ)) u ∈ Λ.U := by
          intro i u
          -- Use `sphereAmbient_segSubseg`: find `v ∈ [0, 1]` so `tailProj (sphSeg (segPt (grid i)) (segPt (grid (i+1))) v)`
          -- points in direction `sphSeg (dirSeg (grid i)) (dirSeg (grid (i+1))) u`!
          set s_i := ‖tailProj (segPt (grid i.castSucc))‖
          set s_i1 := ‖tailProj (segPt (grid i.succ))‖
          have hs_i : 0 < s_i := norm_pos_iff.mpr (htail_ne (grid i.castSucc))
          have hs_i1 : 0 < s_i1 := norm_pos_iff.mpr (htail_ne (grid i.succ))
          set D0 := (1 - (u : ℝ)) * s_i1 + (u : ℝ) * s_i
          have hD0 : 0 < D0 := by
            dsimp only [D0]
            rcases eq_or_lt_of_le u.2.1 with hu0 | hu_pos
            · rw [← hu0]; linarith
            · rcases eq_or_lt_of_le u.2.2 with hu1 | hu_lt
              · rw [hu1]; linarith
              · nlinarith
          set v_val := ((u : ℝ) * s_i) / D0
          have hv0 : 0 ≤ v_val := div_nonneg (mul_nonneg u.2.1 hs_i.le) hD0.le
          have hv1 : v_val ≤ 1 := (div_le_one hD0).mpr (by dsimp only [D0]; linarith [mul_nonneg (sub_nonneg.mpr u.2.2) hs_i1.le])
          have h1v : 1 - v_val = ((1 - (u : ℝ)) * s_i1) / D0 := by
            dsimp only [v_val]; rw [sub_eq_iff_eq_add, ← add_div, eq_div_iff hD0.ne']; dsimp only [D0]; ring
          have hgi_le : grid i.castSucc ≤ grid i.succ := by
            change ((i.val : ℝ) / (N : ℝ)) ≤ (((i.val + 1 : ℕ) : ℝ) / (N : ℝ))
            exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i.val) (Nat.cast_nonneg N)
          obtain ⟨w, _, _, hw_eq⟩ := sphereAmbient_segSubseg (k + 1) a b hab_lt
            (grid i.castSucc) (grid i.succ) hgi_le ⟨v_val, hv0, hv1⟩
          have hstep_lt_pi : dist (segPt (grid i.castSucc)) (segPt (grid i.succ)) < Real.pi := by
            have hadd := ArcSphere.sphSeg_add_dist hab_pi (grid i.castSucc) (grid i.succ) hgi_le
            linarith [dist_nonneg (x := a) (y := segPt (grid i.castSucc)),
              dist_nonneg (x := segPt (grid i.succ)) (y := b)]
          set Zw := (1 - v_val) • (segPt (grid i.castSucc)).toSphere.1 + v_val • (segPt (grid i.succ)).toSphere.1
          have hZw_pos : 0 < ‖Zw‖ := norm_pos_iff.mpr
            (ArcSphere.linComb_ne_zero_of_dist_lt_pi hstep_lt_pi ⟨v_val, hv0, hv1⟩)
          have htail_lin : tailProj (segPt w) =
              (‖Zw‖⁻¹ * (s_i * s_i1 / D0)) •
                ((1 - (u : ℝ)) • (dirSeg (grid i.castSucc)).toSphere.1 +
                  (u : ℝ) • (dirSeg (grid i.succ)).toSphere.1) := by
            have hseg_w : (segPt w).toSphere.1 = ‖Zw‖⁻¹ • Zw := by
              have hw' : segPt w = ArcSphere.sphSeg (segPt (grid i.castSucc)) (segPt (grid i.succ)) ⟨v_val, hv0, hv1⟩ :=
                hw_eq.symm
              rw [hw', ArcSphere.sphSeg_val hstep_lt_pi ⟨v_val, hv0, hv1⟩]
            apply e_x.injective; apply Subtype.ext
            have he_tp : ∀ y : ArcSphere (k + 1), (e_x (tailProj y)).1 =
                y.toSphere.1 - ⟪x₀.toSphere.1, y.toSphere.1⟫_ℝ • x₀.toSphere.1 := fun y => by
              simp only [tailProj, e_x.apply_symm_apply]
            have he_rhs : (e_x ((‖Zw‖⁻¹ * (s_i * s_i1 / D0)) •
                ((1 - (u : ℝ)) • (dirSeg (grid i.castSucc)).toSphere.1 +
                  (u : ℝ) • (dirSeg (grid i.succ)).toSphere.1))).1 =
                (‖Zw‖⁻¹ * (s_i * s_i1 / D0)) •
                  ((1 - (u : ℝ)) • (e_x (dirSeg (grid i.castSucc)).toSphere.1).1 +
                    (u : ℝ) • (e_x (dirSeg (grid i.succ)).toSphere.1).1) := by
              simp only [map_smul, map_add, Submodule.coe_smul, Submodule.coe_add]
            rw [he_tp, hseg_w, he_rhs]
            have he_dir1 : (e_x (dirSeg (grid i.castSucc)).toSphere.1).1 =
                s_i⁻¹ • ((segPt (grid i.castSucc)).toSphere.1 - ⟪x₀.toSphere.1, (segPt (grid i.castSucc)).toSphere.1⟫_ℝ • x₀.toSphere.1) := by
              change (e_x (s_i⁻¹ • tailProj (segPt (grid i.castSucc)))).1 = _
              rw [map_smul]; change s_i⁻¹ • (e_x (tailProj (segPt (grid i.castSucc)))).1 = _; rw [he_tp]
            have he_dir2 : (e_x (dirSeg (grid i.succ)).toSphere.1).1 =
                s_i1⁻¹ • ((segPt (grid i.succ)).toSphere.1 - ⟪x₀.toSphere.1, (segPt (grid i.succ)).toSphere.1⟫_ℝ • x₀.toSphere.1) := by
              change (e_x (s_i1⁻¹ • tailProj (segPt (grid i.succ)))).1 = _
              rw [map_smul]; change s_i1⁻¹ • (e_x (tailProj (segPt (grid i.succ)))).1 = _; rw [he_tp]
            rw [he_dir1, he_dir2]
            have hc1 : (s_i * s_i1 / D0) * ((1 - (u : ℝ)) * s_i⁻¹) = (1 - (u : ℝ)) * s_i1 / D0 := by
              field_simp [hD0.ne', hs_i.ne', hs_i1.ne']
            have hc2 : (s_i * s_i1 / D0) * ((u : ℝ) * s_i1⁻¹) = (u : ℝ) * s_i / D0 := by
              field_simp [hD0.ne', hs_i.ne', hs_i1.ne']
            set v1 := (segPt (grid i.castSucc)).toSphere.1
            set v2 := (segPt (grid i.succ)).toSphere.1
            have hZw_eq : Zw = ((1 - (u : ℝ)) * s_i1 / D0) • v1 + ((u : ℝ) * s_i / D0) • v2 := by
              dsimp only [Zw, v1, v2]; rw [h1v]
            have hnorm_rhs : ‖Zw‖⁻¹ • Zw - ⟪x₀.toSphere.1, ‖Zw‖⁻¹ • Zw⟫_ℝ • x₀.toSphere.1 =
                (‖Zw‖⁻¹ * ((1 - (u : ℝ)) * s_i1 / D0)) • (v1 - ⟪x₀.toSphere.1, v1⟫_ℝ • x₀.toSphere.1) +
                (‖Zw‖⁻¹ * ((u : ℝ) * s_i / D0)) • (v2 - ⟪x₀.toSphere.1, v2⟫_ℝ • x₀.toSphere.1) := by
              have hZw_s : ‖Zw‖⁻¹ • Zw = ‖Zw‖⁻¹ • (((1 - (u : ℝ)) * s_i1 / D0) • v1 + ((u : ℝ) * s_i / D0) • v2) :=
                congrArg (‖Zw‖⁻¹ • ·) hZw_eq
              rw [hZw_s]
              simp only [inner_smul_right, inner_add_right, smul_add, smul_sub, smul_smul]
              module
            rw [hnorm_rhs]
            simp only [smul_add, smul_smul, mul_assoc, hc1, hc2]
          have hdir_w : dirSeg w = ArcSphere.sphSeg (dirSeg (grid i.castSucc)) (dirSeg (grid i.succ)) u := by
            apply ArcSphere.ext; apply Subtype.ext
            rw [ArcSphere.sphSeg_val (lt_trans (hstep_ang i) (half_lt_self Real.pi_pos)) u]
            change ‖tailProj (segPt w)‖⁻¹ • tailProj (segPt w) = _
            have hcoef_pos : 0 < ‖Zw‖⁻¹ * (s_i * s_i1 / D0) :=
              mul_pos (inv_pos.mpr hZw_pos) (div_pos (mul_pos hs_i hs_i1) hD0)
            rw [htail_lin, norm_smul, Real.norm_of_nonneg hcoef_pos.le, mul_inv, smul_smul]
            congr 1; rw [mul_comm (‖Zw‖⁻¹ * (s_i * s_i1 / D0))⁻¹, mul_assoc,
              inv_mul_cancel₀ hcoef_pos.ne', mul_one]
          rw [← hdir_w]; exact hdir_mem w
        let c_ω : GeoChain (sphereAmbient k) Λ.U ωa ωb :=
          { n := N, pt := fun j => dirSeg (grid j), start_eq := hgrid0, end_eq := hgridN,
            step_lt := hstep_ang, step_mem := hstep_seg }
        refine ⟨c_ω, ?_⟩
        let rad_g : Fin (N + 1) → ℝ := fun j => dist (segPt (grid j)) x₀
        have hrad_g_spec : ∀ j : Fin (N + 1), 0 < rad_g j ∧ rad_g j < Real.pi / 2 ∧
            segPt (grid j) = sphConePt x₀ e_x (rad_g j) (dirSeg (grid j)) := by
          intro j
          obtain ⟨r, ω, hr0, hr2, _, heq⟩ := hseg (grid j)
          have hr_eq : rad_g j = r := by
            dsimp only [rad_g, segPt]; rw [heq, dist_sphConePt_apex x₀ e_x hr0.le (by linarith)]
          have hdir_eq : dirSeg (grid j) = ω := by
            have hsin_pos : 0 < Real.sin r := Real.sin_pos_of_pos_of_lt_pi hr0 (by linarith)
            apply ArcSphere.ext; apply Subtype.ext
            change ‖tailProj (segPt (grid j))‖⁻¹ • tailProj (segPt (grid j)) = ω.toSphere.1
            dsimp only [segPt]; rw [heq, htail_cone, norm_smul, Real.norm_of_nonneg hsin_pos.le, ω.norm_vec,
              mul_one, smul_smul, inv_mul_cancel₀ hsin_pos.ne', one_smul]
          exact ⟨hr_eq ▸ hr0, by linarith, by rw [hr_eq, hdir_eq]; exact heq⟩
        have hrad_g0 : rad_g 0 = ra := by
          have hg0 : grid 0 = 0 := Subtype.ext (by simp [grid])
          dsimp only [rad_g]; rw [hg0]; change dist (ArcSphere.sphSeg a b 0) x₀ = ra
          rw [ArcSphere.sphSeg_zero hab_pi, ha, dist_sphConePt_apex x₀ e_x hra.le (by linarith)]
        have hrad_gN : rad_g (Fin.last N) = rb := by
          have hg1 : grid (Fin.last N) = 1 := Subtype.ext (by simp [grid, div_self ((Nat.cast_ne_zero (R := ℝ)).mpr hN.ne')])
          dsimp only [rad_g]; rw [hg1]; change dist (ArcSphere.sphSeg a b 1) x₀ = rb
          rw [ArcSphere.sphSeg_one hab_pi, hb, dist_sphConePt_apex x₀ e_x hrb.le (by linarith)]
        have hchain := sphericalConeDistFormula_chain_le rad_g
          (fun j => (hrad_g_spec j).1) (fun j => (hrad_g_spec j).2.1)
          (fun i => dist (dirSeg (grid i.castSucc)) (dirSeg (grid i.succ))) (fun _ => dist_nonneg)
        rw [hrad_g0, hrad_gN] at hchain
        refine hchain.trans (le_of_eq ?_)
        have hterm : ∀ i : Fin N,
            sphericalConeDistFormula (rad_g i.castSucc) (rad_g i.succ)
              (dist (dirSeg (grid i.castSucc)) (dirSeg (grid i.succ))) =
            dist (segPt (grid i.castSucc)) (segPt (grid i.succ)) := fun i => by
          rw [← dist_sphConePt x₀ e_x, ← (hrad_g_spec i.castSucc).2.2, ← (hrad_g_spec i.succ).2.2]
        simp_rw [hterm]
        have htele : ∀ i : Fin N,
            dist (segPt (grid i.castSucc)) (segPt (grid i.succ)) =
            dist a (segPt (grid i.succ)) - dist a (segPt (grid i.castSucc)) := fun i => by
          have hgi_le : grid i.castSucc ≤ grid i.succ := by
            change ((i.val : ℝ) / (N : ℝ)) ≤ (((i.val + 1 : ℕ) : ℝ) / (N : ℝ))
            exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i.val) (Nat.cast_nonneg N)
          have hadd := ArcSphere.sphSeg_add_dist hab_pi (grid i.castSucc) (grid i.succ) hgi_le
          have hadd2 := ArcSphere.sphSeg_add_dist hab_pi (grid i.succ) 1 (grid i.succ).2.2
          rw [ArcSphere.sphSeg_one hab_pi, dist_self, add_zero] at hadd2
          linarith
        simp_rw [htele]
        have hsum_t : ∀ (m : ℕ) (f : Fin (m + 1) → ℝ),
            ∑ i : Fin m, (f i.succ - f i.castSucc) = f (Fin.last m) - f 0 := by
          intro m f; induction m with
          | zero => simp
          | succ m ih =>
            rw [Fin.sum_univ_castSucc]
            have hsc : ∀ i : Fin m, f i.castSucc.succ - f i.castSucc.castSucc =
                f i.succ.castSucc - f i.castSucc.castSucc := fun i => by rw [Fin.succ_castSucc]
            simp_rw [hsc]
            rw [ih (fun j => f j.castSucc)]
            change (f (Fin.last m).castSucc - f 0) + (f (Fin.last (m + 1)) - f (Fin.last m).castSucc) = _
            ring
        rw [hsum_t N (fun j => dist a (segPt (grid j)))]
        have hg0 : grid 0 = 0 := Subtype.ext (by simp [grid])
        have hg1 : grid (Fin.last N) = 1 := Subtype.ext (by simp [grid, div_self ((Nat.cast_ne_zero (R := ℝ)).mpr hN.ne')])
        rw [hg0, hg1]; change dist a (ArcSphere.sphSeg a b 1) - dist a (ArcSphere.sphSeg a b 0) = dist a b
        rw [ArcSphere.sphSeg_one hab_pi, ArcSphere.sphSeg_zero hab_pi, dist_self, sub_zero]
      -- Assemble all steps of `c`!
      have hex_step_all : ∀ j : Fin (c.n + 1), ∃ (r : ℝ) (ω : ArcSphere k),
          0 < r ∧ r < 2 * ρ ∧ ω ∈ Λ.U ∧ c.pt j = sphConePt x₀ e_x r ω := fun j =>
        hstay_pt j.val (Nat.le_of_lt_succ j.isLt)
      choose r_pt ω_pt hr_pt hr_pt_lt hω_pt hpt_eq using hex_step_all
      have hω0 : ω_pt 0 = ω₁.val ∧ r_pt 0 = r₁.1 := by
        have h := (hpt_eq 0).symm.trans c.start_eq
        have hr_eq : r_pt 0 = r₁.1 := by
          have hd1 := congrArg (fun y => dist y x₀) h
          rw [dist_sphConePt_apex x₀ e_x (hr_pt 0).le (by linarith [hr_pt_lt 0]),
            dist_sphConePt_apex x₀ e_x r₁.2.1.le (by linarith)] at hd1
          exact hd1
        have hsin_pos : 0 < Real.sin r₁.1 := Real.sin_pos_of_pos_of_lt_pi r₁.2.1 (by linarith)
        have hval := congrArg (fun y : ArcSphere (k + 1) => y.toSphere.1) h
        simp only [sphConePt, hr_eq] at hval
        have he_eq : (e_x (ω_pt 0).toSphere.1).1 = (e_x ω₁.val.toSphere.1).1 :=
          smul_right_injective _ hsin_pos.ne' (add_left_cancel hval)
        exact ⟨ArcSphere.ext (Subtype.ext (e_x.injective (Subtype.ext he_eq))), hr_eq⟩
      have hωN : ω_pt (Fin.last c.n) = ω₂.val ∧ r_pt (Fin.last c.n) = r₂.1 := by
        have h := (hpt_eq (Fin.last c.n)).symm.trans c.end_eq
        have hr_eq : r_pt (Fin.last c.n) = r₂.1 := by
          have hd1 := congrArg (fun y => dist y x₀) h
          rw [dist_sphConePt_apex x₀ e_x (hr_pt (Fin.last c.n)).le (by linarith [hr_pt_lt (Fin.last c.n)]),
            dist_sphConePt_apex x₀ e_x r₂.2.1.le (by linarith)] at hd1
          exact hd1
        have hsin_pos : 0 < Real.sin r₂.1 := Real.sin_pos_of_pos_of_lt_pi r₂.2.1 (by linarith)
        have hval := congrArg (fun y : ArcSphere (k + 1) => y.toSphere.1) h
        simp only [sphConePt, hr_eq] at hval
        have he_eq : (e_x (ω_pt (Fin.last c.n)).toSphere.1).1 = (e_x ω₂.val.toSphere.1).1 :=
          smul_right_injective _ hsin_pos.ne' (add_left_cancel hval)
        exact ⟨ArcSphere.ext (Subtype.ext (e_x.injective (Subtype.ext he_eq))), hr_eq⟩
      have hstep_chains : ∀ i : Fin c.n, ∃ c_i : GeoChain (sphereAmbient k) Λ.U (ω_pt i.castSucc) (ω_pt i.succ),
          sphericalConeDistFormula (r_pt i.castSucc) (r_pt i.succ) c_i.len ≤
            dist (c.pt i.castSucc) (c.pt i.succ) := fun i =>
        hstep_proj (c.pt i.castSucc) (c.pt i.succ) (c.step_lt i)
          (hC_clopen (c.pt i.castSucc) (c.pt i.succ) (c.step_lt i)
            (fun t => ⟨Metric.mem_ball.mpr (lt_trans (hexit i t) (by linarith)), c.step_mem i t⟩)
            (hstay_pt i.val (le_of_lt i.isLt)))
          (r_pt i.castSucc) (r_pt i.succ) (ω_pt i.castSucc) (ω_pt i.succ)
          (hr_pt i.castSucc) (hr_pt_lt i.castSucc) (hr_pt i.succ) (hr_pt_lt i.succ)
          (hpt_eq i.castSucc) (hpt_eq i.succ)
      choose c_step hc_step using hstep_chains
      have hdist_le_sum : dist ω₁ ω₂ ≤ ∑ i : Fin c.n, (c_step i).len := by
        have htri : ∀ (j : ℕ) (hj : j ≤ c.n),
            dist (⟨ω_pt 0, hω_pt 0⟩ : PathMetric Λ) ⟨ω_pt ⟨j, Nat.lt_succ_of_le hj⟩, hω_pt _⟩ ≤
              ∑ i ∈ Finset.univ.filter (fun i : Fin c.n => i.val < j), (c_step i).len := by
          intro j; induction j with
          | zero => intro _; simp
          | succ j ih =>
            intro hj
            let idx : Fin c.n := ⟨j, hj⟩
            have hfil : Finset.univ.filter (fun i : Fin c.n => i.val < j + 1) =
                insert idx (Finset.univ.filter (fun i : Fin c.n => i.val < j)) := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, idx]; omega
            rw [hfil, Finset.sum_insert (by simp [idx])]
            have h1 := dist_triangle (⟨ω_pt 0, hω_pt 0⟩ : PathMetric Λ)
              ⟨ω_pt idx.castSucc, hω_pt idx.castSucc⟩ ⟨ω_pt idx.succ, hω_pt idx.succ⟩
            have h2 : dist (⟨ω_pt idx.castSucc, hω_pt idx.castSucc⟩ : PathMetric Λ)
                ⟨ω_pt idx.succ, hω_pt idx.succ⟩ ≤ (c_step idx).len :=
              PathMetric.pdist_le_len (x := ⟨ω_pt idx.castSucc, hω_pt idx.castSucc⟩)
                (y := ⟨ω_pt idx.succ, hω_pt idx.succ⟩) (c_step idx)
            have hih : dist (⟨ω_pt 0, hω_pt 0⟩ : PathMetric Λ) ⟨ω_pt idx.castSucc, hω_pt idx.castSucc⟩ ≤
                ∑ i ∈ Finset.univ.filter (fun i : Fin c.n => i.val < j), (c_step i).len :=
              ih (Nat.le_of_succ_le hj)
            change dist (⟨ω_pt 0, hω_pt 0⟩ : PathMetric Λ) ⟨ω_pt idx.succ, hω_pt idx.succ⟩ ≤ _
            linarith
        have hall := htri c.n le_rfl
        have hfil : Finset.univ.filter (fun i : Fin c.n => i.val < c.n) = Finset.univ := by ext i; simp [i.isLt]
        rw [hfil] at hall
        have h0eq : (⟨ω_pt 0, hω_pt 0⟩ : PathMetric Λ) = ω₁ := PathMetric.ext hω0.1
        have hNeq : (⟨ω_pt ⟨c.n, Nat.lt_succ_self c.n⟩, hω_pt _⟩ : PathMetric Λ) = ω₂ := PathMetric.ext hωN.1
        rwa [h0eq, hNeq] at hall
      calc sphericalConeDistFormula r₁.1 r₂.1 (dist ω₁ ω₂)
          ≤ sphericalConeDistFormula r₁.1 r₂.1 (∑ i : Fin c.n, (c_step i).len) :=
            sphericalConeDistFormula_mono r₁.2.1.le hr₁lt.le r₂.2.1.le hr₂lt.le dist_nonneg hdist_le_sum
        _ = sphericalConeDistFormula (r_pt 0) (r_pt (Fin.last c.n)) (∑ i : Fin c.n, (c_step i).len) := by
            rw [hω0.2, hωN.2]
        _ ≤ ∑ i : Fin c.n, sphericalConeDistFormula (r_pt i.castSucc) (r_pt i.succ) (c_step i).len :=
            sphericalConeDistFormula_chain_le r_pt hr_pt (fun j => lt_trans (hr_pt_lt j) (by linarith))
              (fun i => (c_step i).len) (fun i => (c_step i).len_nonneg)
        _ ≤ ∑ i : Fin c.n, dist (c.pt i.castSucc) (c.pt i.succ) := Finset.sum_le_sum fun i _ => hc_step i

set_option maxHeartbeats 800000 in
/-- **Spherical Completion Cone Chart:**
    Under the hypotheses of `sphere_cone_dist_eq`, assuming `CompactSpace (PathCompletion Λ)` and
    `x₀ ∉ D.U`, produces the apex `p ∈ bdry D` with `proj D p = x₀` and bijective isometry
    `e : Metric.ball p (ρ / 2) ≃ ConePt (PathCompletion Λ) (ρ / 2)` with `sphericalConeDist`! -/
theorem sphere_completion_cone_chart (D : OpenDomain (sphereAmbient (k + 1)))
    (x₀ : ArcSphere (k + 1)) (hx₀_notU : x₀ ∉ D.U)
    (e_x : EuclideanVec (k + 1) ≃ₗᵢ[ℝ] (ℝ ∙ x₀.toSphere.1)ᗮ)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ_lt : ρ < Real.pi / 4)
    (Λ : OpenDomain (sphereAmbient k)) [CompactSpace (PathCompletion Λ)]
    (hΛ_ne : Λ.U.Nonempty)
    (hC_sub : ∀ r : ℝ, 0 < r → r < 2 * ρ → ∀ ω : ArcSphere k, ω ∈ Λ.U →
      sphConePt x₀ e_x r ω ∈ D.U)
    (hC_clopen : ∀ (a b : ArcSphere (k + 1)), dist a b < Real.pi / 2 →
      (∀ t : Set.Icc (0 : ℝ) 1, ArcSphere.sphSeg a b t ∈ Metric.ball x₀ (2 * ρ) ∩ D.U) →
      (∃ (r : ℝ) (ω : ArcSphere k), 0 < r ∧ r < 2 * ρ ∧ ω ∈ Λ.U ∧ a = sphConePt x₀ e_x r ω) →
      ∀ t : Set.Icc (0 : ℝ) 1, ∃ (r : ℝ) (ω : ArcSphere k), 0 < r ∧ r < 2 * ρ ∧ ω ∈ Λ.U ∧
        ArcSphere.sphSeg a b t = sphConePt x₀ e_x r ω) :
    ∃ (p : PathCompletion D) (e : Metric.ball p (ρ / 2) ≃ ConePt (PathCompletion Λ) (ρ / 2)),
      p ∈ PathCompletion.bdry D ∧
      PathCompletion.proj D p = x₀ ∧
      e ⟨p, Metric.mem_ball_self (half_pos hρ)⟩ = none ∧
      (∀ (r : Set.Ioo (0 : ℝ) (ρ / 2)) (ω : PathMetric Λ),
        let y : PathMetric D := ⟨sphConePt x₀ e_x r.1 ω.val, hC_sub r.1 r.2.1 (by linarith [r.2.2]) ω.val ω.mem⟩
        ∃ hy : PathCompletion.ofPt y ∈ Metric.ball p (ρ / 2),
          e ⟨PathCompletion.ofPt y, hy⟩ = some (r, PathCompletion.ofPt ω)) ∧
      (∀ a b : Metric.ball p (ρ / 2), dist a.1 b.1 = sphericalConeDist (e a) (e b)) ∧
      (∀ a : Metric.ball p (ρ / 2), a.1 ∈ PathCompletion.bdry D ↔
        e a = none ∨ ∃ (r : Set.Ioo (0 : ℝ) (ρ / 2)) (ω : PathCompletion Λ),
          e a = some (r, ω) ∧ ω ∈ PathCompletion.bdry Λ) := by
  obtain ⟨ω₀, hω₀⟩ := hΛ_ne
  let ω₀m : PathMetric Λ := ⟨ω₀, hω₀⟩
  let seq : ℕ → PathCompletion D := fun n =>
    let rn : ℝ := ρ / (4 * ((n : ℝ) + 1))
    have hrn0 : 0 < rn := by positivity
    have hrn_lt : rn < 2 * ρ := by
      have h1 : (4 : ℝ) * ((n : ℝ) + 1) ≥ 4 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have h2 : rn ≤ ρ / 4 := div_le_div_of_nonneg_left hρ.le (by norm_num) h1
      linarith
    PathCompletion.ofPt ⟨sphConePt x₀ e_x rn ω₀, hC_sub rn hrn0 hrn_lt ω₀ hω₀⟩
  have hseq_cauchy : CauchySeq seq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (ρ / (2 * ε))
    refine ⟨N, fun m hm n hn => ?_⟩
    have hm_lt : ρ / (4 * ((m : ℝ) + 1)) < ρ / 2 := by
      have : (4 : ℝ) * ((m : ℝ) + 1) > 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      exact div_lt_div_of_pos_left hρ (by norm_num) this
    have hn_lt : ρ / (4 * ((n : ℝ) + 1)) < ρ / 2 := by
      have : (4 : ℝ) * ((n : ℝ) + 1) > 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact div_lt_div_of_pos_left hρ (by norm_num) this
    have hdist := sphere_cone_dist_eq D x₀ e_x hρ hρ_lt Λ hC_sub hC_clopen
      ⟨ρ / (4 * ((m : ℝ) + 1)), by positivity, hm_lt⟩
      ⟨ρ / (4 * ((n : ℝ) + 1)), by positivity, hn_lt⟩ ω₀m ω₀m
    change dist (PathCompletion.ofPt _) (PathCompletion.ofPt _) < ε
    rw [(PathCompletion.isometry_ofPt D).dist_eq, hdist, dist_self]
    unfold sphericalConeDistFormula
    rw [min_eq_left Real.pi_pos.le, Real.cos_zero, mul_one, ← Real.cos_sub]
    have hdiff_abs : |ρ / (4 * ((m : ℝ) + 1)) - ρ / (4 * ((n : ℝ) + 1))| < ε := by
      have hm_b : ρ / (4 * ((m : ℝ) + 1)) < ε / 2 := by
        rw [div_lt_iff₀ (by positivity : 0 < 4 * ((m : ℝ) + 1))]
        have h1 := (div_lt_iff₀ (by positivity : 0 < 2 * ε)).mp hN
        have h2 : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        nlinarith
      have hn_b : ρ / (4 * ((n : ℝ) + 1)) < ε / 2 := by
        rw [div_lt_iff₀ (by positivity : 0 < 4 * ((n : ℝ) + 1))]
        have h1 := (div_lt_iff₀ (by positivity : 0 < 2 * ε)).mp hN
        have h2 : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith
      rw [abs_lt]; constructor <;> linarith [div_pos hρ (by positivity : 0 < 4 * ((m : ℝ) + 1)),
        div_pos hρ (by positivity : 0 < 4 * ((n : ℝ) + 1))]
    have hcos_abs : Real.cos (ρ / (4 * ((m : ℝ) + 1)) - ρ / (4 * ((n : ℝ) + 1))) =
        Real.cos |ρ / (4 * ((m : ℝ) + 1)) - ρ / (4 * ((n : ℝ) + 1))| := (Real.cos_abs _).symm
    rw [hcos_abs, Real.arccos_cos (abs_nonneg _) (by
      rw [abs_le]; constructor <;> linarith [div_pos hρ (by positivity : 0 < 4 * ((m : ℝ) + 1)),
        div_pos hρ (by positivity : 0 < 4 * ((n : ℝ) + 1))])]
    exact hdiff_abs
  obtain ⟨p, hp_tend⟩ := cauchySeq_tendsto_of_complete hseq_cauchy
  have hp_proj : PathCompletion.proj D p = x₀ := by
    have hproj_tend : Tendsto (fun n => PathCompletion.proj D (seq n)) atTop (𝓝 (PathCompletion.proj D p)) :=
      ((PathCompletion.continuous_proj D).tendsto p).comp hp_tend
    have hproj_x₀ : Tendsto (fun n => PathCompletion.proj D (seq n)) atTop (𝓝 x₀) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (ρ / (4 * ε))
      refine ⟨N, fun n hn => ?_⟩
      simp only [seq, PathCompletion.proj_ofPt]
      have hrn_lt : ρ / (4 * ((n : ℝ) + 1)) < ρ / 2 := by
        have : (4 : ℝ) * ((n : ℝ) + 1) > 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        exact div_lt_div_of_pos_left hρ (by norm_num) this
      rw [dist_sphConePt_apex x₀ e_x (div_pos hρ (by positivity)).le (by linarith)]
      rw [div_lt_iff₀ (by positivity : 0 < 4 * ((n : ℝ) + 1))]
      have h1 := (div_lt_iff₀ (by positivity : 0 < 4 * ε)).mp hN
      have h2 : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    exact tendsto_nhds_unique hproj_tend hproj_x₀
  have hp_bdry : p ∈ PathCompletion.bdry D := by
    intro hmem
    have : PathCompletion.proj D p ∈ D.U := (PathCompletion.range_ofPt_eq_preimage D).subset hmem
    rw [hp_proj] at this; exact hx₀_notU this
  have hrad_pt : ∀ (r : Set.Ioo (0 : ℝ) (ρ / 2)) (ω : PathMetric Λ),
      dist (PathCompletion.ofPt (⟨sphConePt x₀ e_x r.1 ω.val, hC_sub r.1 r.2.1 (by linarith [r.2.2]) ω.val ω.mem⟩ : PathMetric D)) p = r.1 := by
    intro r ω
    let y : PathMetric D := ⟨sphConePt x₀ e_x r.1 ω.val, hC_sub r.1 r.2.1 (by linarith [r.2.2]) ω.val ω.mem⟩
    have ht1 : Tendsto (fun n => dist (PathCompletion.ofPt y) (seq n)) atTop (𝓝 (dist (PathCompletion.ofPt y) p)) :=
      tendsto_const_nhds.dist hp_tend
    have ht2 : Tendsto (fun n => dist (PathCompletion.ofPt y) (seq n)) atTop (𝓝 r.1) := by
      have heq : (fun n : ℕ => dist (PathCompletion.ofPt y) (seq n)) =
          fun n : ℕ => sphericalConeDistFormula r.1 (ρ / (4 * ((n : ℝ) + 1))) (dist ω ω₀m) := by
        funext n
        have hn_lt : ρ / (4 * ((n : ℝ) + 1)) < ρ / 2 := by
          have : (4 : ℝ) * ((n : ℝ) + 1) > 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          exact div_lt_div_of_pos_left hρ (by norm_num) this
        rw [(PathCompletion.isometry_ofPt D).dist_eq]
        exact sphere_cone_dist_eq D x₀ e_x hρ hρ_lt Λ hC_sub hC_clopen r
          ⟨ρ / (4 * ((n : ℝ) + 1)), by positivity, hn_lt⟩ ω ω₀m
      rw [heq]
      have h0 : Tendsto (fun n : ℕ => ρ / (4 * ((n : ℝ) + 1))) atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]; intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_gt (ρ / (4 * ε))
        refine ⟨N, fun n hn => ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos hρ (by positivity))]
        have h1 := (div_lt_iff₀ (by positivity : 0 < 4 * ε)).mp hN
        have h2 : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        rw [div_lt_iff₀ (by positivity : 0 < 4 * ((n : ℝ) + 1))]; nlinarith
      have hcont : Continuous (fun t : ℝ => sphericalConeDistFormula r.1 t (dist ω ω₀m)) := by
        unfold sphericalConeDistFormula
        exact Real.continuous_arccos.comp
          ((continuous_const.mul Real.continuous_cos).add
            ((continuous_const.mul Real.continuous_sin).mul continuous_const))
      have hval0 : sphericalConeDistFormula r.1 0 (dist ω ω₀m) = r.1 := by
        simp [sphericalConeDistFormula, Real.arccos_cos r.2.1.le (by linarith [r.2.2])]
      conv_rhs => rw [← hval0]
      exact (hcont.tendsto 0).comp h0
    exact tendsto_nhds_unique ht1 ht2
  let U_Y : Set (PathCompletion D) := Set.range PathCompletion.ofPt
  let U_Λ : Set (PathCompletion Λ) := Set.range PathCompletion.ofPt
  let ι : Set.Ioo (0 : ℝ) (ρ / 2) → { ζ : PathCompletion Λ // ζ ∈ U_Λ } → PathCompletion D :=
    fun r ζ =>
      let ω : PathMetric Λ := Classical.choose ζ.2
      PathCompletion.ofPt ⟨sphConePt x₀ e_x r.1 ω.val, hC_sub r.1 r.2.1 (by linarith [r.2.2]) ω.val ω.mem⟩
  have hι_ofPt : ∀ r (ω : PathMetric Λ),
      ι r ⟨PathCompletion.ofPt ω, ⟨ω, rfl⟩⟩ =
        PathCompletion.ofPt ⟨sphConePt x₀ e_x r.1 ω.val, hC_sub r.1 r.2.1 (by linarith [r.2.2]) ω.val ω.mem⟩ := by
    intro r ω
    have hch : Classical.choose (⟨ω, rfl⟩ : PathCompletion.ofPt ω ∈ U_Λ) = ω :=
      (PathCompletion.isometry_ofPt Λ).injective (Classical.choose_spec (⟨ω, rfl⟩ : PathCompletion.ofPt ω ∈ U_Λ))
    simp only [ι, hch]
  have hι_range : ∀ y ∈ Metric.ball p (ρ / 2), y ∈ U_Y → ∃ r ζ, ι r ζ = y := by
    rintro _ hy ⟨z, rfl⟩
    have hz_dist_x₀ : dist z.val x₀ < ρ / 2 := by
      calc dist z.val x₀ = dist (PathCompletion.proj D (PathCompletion.ofPt z)) (PathCompletion.proj D p) := by
            rw [PathCompletion.proj_ofPt, hp_proj]
        _ ≤ dist (PathCompletion.ofPt z) p := PathCompletion.dist_proj_le _ _
        _ < ρ / 2 := Metric.mem_ball.mp hy
    have hzC : ∃ (r : ℝ) (ω : ArcSphere k), 0 < r ∧ r < 2 * ρ ∧ ω ∈ Λ.U ∧ z.val = sphConePt x₀ e_x r ω := by
      by_contra hnotC
      have hge_all : ∀ n : ℕ, ρ ≤ dist (seq n) (PathCompletion.ofPt z) := fun n => by
        rw [(PathCompletion.isometry_ofPt D).dist_eq]
        have hrn_lt : ρ / (4 * ((n : ℝ) + 1)) < ρ / 2 := by
          have : (4 : ℝ) * ((n : ℝ) + 1) > 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          exact div_lt_div_of_pos_left hρ (by norm_num) this
        exact sphere_cone_sep D x₀ e_x hρ hρ_lt Λ hC_sub hC_clopen
          (by rw [dist_sphConePt_apex x₀ e_x (div_pos hρ (by positivity)).le (by linarith)]; exact hrn_lt)
          hz_dist_x₀
          ⟨ρ / (4 * ((n : ℝ) + 1)), ω₀, by positivity, by linarith, hω₀, rfl⟩ hnotC
      have hlim : ρ ≤ dist p (PathCompletion.ofPt z) :=
        ge_of_tendsto (hp_tend.dist tendsto_const_nhds) (Eventually.of_forall hge_all)
      rw [dist_comm] at hlim
      linarith [Metric.mem_ball.mp hy]
    obtain ⟨r, ω, hr0, _, hωU, hz_eq⟩ := hzC
    have hr_lt : r < ρ / 2 := by
      have : dist z.val x₀ = r := by rw [hz_eq, dist_sphConePt_apex x₀ e_x hr0.le (by linarith)]
      rwa [← this]
    refine ⟨⟨r, hr0, hr_lt⟩, ⟨PathCompletion.ofPt ⟨ω, hωU⟩, ⟨⟨ω, hωU⟩, rfl⟩⟩, ?_⟩
    rw [hι_ofPt]; congr 1; exact PathMetric.ext hz_eq.symm
  obtain ⟨e, he_apex, he_ι, he_isom, he_bdry⟩ := PathCompletion.completeConeEquiv
    (PathCompletion.denseRange_ofPt D) (PathCompletion.denseRange_ofPt Λ) (half_pos hρ)
    sphericalConeDist
    (fun r ω => rfl)
    (fun c => by
      cases c with
      | none => rfl
      | some rω =>
        simp only [sphericalConeDist, dist_self, sphericalConeDistFormula, min_eq_left Real.pi_pos.le,
          Real.cos_zero, mul_one]
        have hsc := Real.sin_sq_add_cos_sq rω.1.1
        have h1 : Real.cos rω.1.1 * Real.cos rω.1.1 + Real.sin rω.1.1 * Real.sin rω.1.1 = 1 := by nlinarith
        rw [h1, Real.arccos_one])
    (fun c₁ c₂ => by
      cases c₁ <;> cases c₂ <;> simp [sphericalConeDist, sphericalConeDistFormula, dist_comm] <;> ring_nf)
    (fun c₁ c₂ h0 => by
      cases c₁ with
      | none =>
        cases c₂ with
        | none => rfl
        | some rω => change rω.1.1 = 0 at h0; linarith [rω.1.2.1]
      | some rω₁ =>
        cases c₂ with
        | none => change rω₁.1.1 = 0 at h0; linarith [rω₁.1.2.1]
        | some rω₂ =>
          change Real.arccos (Real.cos rω₁.1.1 * Real.cos rω₂.1.1 +
            Real.sin rω₁.1.1 * Real.sin rω₂.1.1 * Real.cos (min (dist rω₁.2 rω₂.2) Real.pi)) = 0 at h0
          have hsr₁ : 0 < Real.sin rω₁.1.1 := Real.sin_pos_of_pos_of_lt_pi rω₁.1.2.1 (by linarith [rω₁.1.2.2])
          have hsr₂ : 0 < Real.sin rω₂.1.1 := Real.sin_pos_of_pos_of_lt_pi rω₂.1.2.1 (by linarith [rω₂.1.2.2])
          have harg_le : Real.cos rω₁.1.1 * Real.cos rω₂.1.1 +
              Real.sin rω₁.1.1 * Real.sin rω₂.1.1 * Real.cos (min (dist rω₁.2 rω₂.2) Real.pi) ≤ 1 := by
            have h1 := Real.cos_le_one (min (dist rω₁.2 rω₂.2) Real.pi)
            have h2 := Real.cos_sub rω₁.1.1 rω₂.1.1
            have h3 := Real.cos_le_one (rω₁.1.1 - rω₂.1.1)
            nlinarith [mul_pos hsr₁ hsr₂]
          have harg_ge : -1 ≤ Real.cos rω₁.1.1 * Real.cos rω₂.1.1 +
              Real.sin rω₁.1.1 * Real.sin rω₂.1.1 * Real.cos (min (dist rω₁.2 rω₂.2) Real.pi) := by
            have h1 := Real.neg_one_le_cos (min (dist rω₁.2 rω₂.2) Real.pi)
            have h2 := Real.cos_add rω₁.1.1 rω₂.1.1
            have h3 := Real.neg_one_le_cos (rω₁.1.1 + rω₂.1.1)
            nlinarith [mul_pos hsr₁ hsr₂]
          have harg1 : Real.cos rω₁.1.1 * Real.cos rω₂.1.1 +
              Real.sin rω₁.1.1 * Real.sin rω₂.1.1 * Real.cos (min (dist rω₁.2 rω₂.2) Real.pi) = 1 := by
            have hc := congrArg Real.cos h0
            rwa [Real.cos_zero, Real.cos_arccos harg_ge harg_le] at hc
          have hcos1 : Real.cos (min (dist rω₁.2 rω₂.2) Real.pi) = 1 := by
            have h1 := Real.cos_le_one (min (dist rω₁.2 rω₂.2) Real.pi)
            have h2 := Real.cos_sub rω₁.1.1 rω₂.1.1
            have h3 := Real.cos_le_one (rω₁.1.1 - rω₂.1.1)
            nlinarith [mul_pos hsr₁ hsr₂]
          have hcos_sub1 : Real.cos (rω₁.1.1 - rω₂.1.1) = 1 := by
            rw [Real.cos_sub]; rw [hcos1, mul_one] at harg1; exact harg1
          have hr_eq : rω₁.1 = rω₂.1 := Subtype.ext (by
            have habs : |rω₁.1.1 - rω₂.1.1| = 0 :=
              Real.injOn_cos ⟨abs_nonneg _, by rw [abs_le]; constructor <;> linarith [rω₁.1.2.1, rω₁.1.2.2, rω₂.1.2.1, rω₂.1.2.2]⟩
                ⟨le_rfl, Real.pi_pos.le⟩ (by rw [Real.cos_abs, hcos_sub1, Real.cos_zero])
            linarith [abs_eq_zero.mp habs])
          have hmin0 : min (dist rω₁.2 rω₂.2) Real.pi = 0 :=
            Real.injOn_cos ⟨le_min dist_nonneg Real.pi_pos.le, min_le_right _ _⟩ ⟨le_rfl, Real.pi_pos.le⟩ (by simpa using hcos1)
          have hd0 : dist rω₁.2 rω₂.2 = 0 := by
            rcases min_cases (dist rω₁.2 rω₂.2) Real.pi with ⟨h1, _⟩ | ⟨h1, _⟩
            · linarith
            · linarith [Real.pi_pos]
          congr 1; exact Prod.ext hr_eq (eq_of_dist_eq_zero hd0))
    (fun r₁ r₂ => (continuous_sphericalConeDistFormula_angle r₁.1 r₂.1).comp (continuous_fst.dist continuous_snd))
    (by
      unfold sphericalConeDist sphericalConeDistFormula
      refine Real.continuous_arccos.comp ?_
      have hr1 : Continuous (fun q : (Set.Ioo (0 : ℝ) (ρ / 2) × PathCompletion Λ) × (Set.Ioo (0 : ℝ) (ρ / 2) × PathCompletion Λ) => q.1.1.1) :=
        continuous_subtypeVal.comp (continuous_fst.comp continuous_fst)
      have hr2 : Continuous (fun q : (Set.Ioo (0 : ℝ) (ρ / 2) × PathCompletion Λ) × (Set.Ioo (0 : ℝ) (ρ / 2) × PathCompletion Λ) => q.2.1.1) :=
        continuous_subtypeVal.comp (continuous_fst.comp continuous_snd)
      have hd : Continuous (fun q : (Set.Ioo (0 : ℝ) (ρ / 2) × PathCompletion Λ) × (Set.Ioo (0 : ℝ) (ρ / 2) × PathCompletion Λ) => dist q.1.2 q.2.2) :=
        (continuous_snd.comp continuous_fst).dist (continuous_snd.comp continuous_snd)
      exact ((Real.continuous_cos.comp hr1).mul (Real.continuous_cos.comp hr2)).add
        (((Real.continuous_sin.comp hr1).mul (Real.continuous_sin.comp hr2)).mul
          (Real.continuous_cos.comp (hd.min continuous_const))))
    ι (fun r ζ => ⟨_, rfl⟩)
    (fun r ζ => hrad_pt r (Classical.choose ζ.2))
    (fun r₁ ζ₁ r₂ ζ₂ => by
      change dist (PathCompletion.ofPt _) (PathCompletion.ofPt _) =
        sphericalConeDistFormula r₁.1 r₂.1 (dist ζ₁.1 ζ₂.1)
      rw [(PathCompletion.isometry_ofPt D).dist_eq,
        sphere_cone_dist_eq D x₀ e_x hρ hρ_lt Λ hC_sub hC_clopen r₁ r₂ (Classical.choose ζ₁.2) (Classical.choose ζ₂.2),
        ← (PathCompletion.isometry_ofPt Λ).dist_eq,
        Classical.choose_spec ζ₁.2, Classical.choose_spec ζ₂.2])
    hι_range
  refine ⟨p, e, hp_bdry, hp_proj, he_apex, fun r ω => ?_, he_isom, he_bdry⟩
  refine ⟨by rw [Metric.mem_ball, hrad_pt r ω]; exact r.2.2, ?_⟩
  have h1 := he_ι r ⟨PathCompletion.ofPt ω, ⟨ω, rfl⟩⟩
  simpa only [hι_ofPt] using h1

end SphereLocalCone

end PolyhedralBilliards

end
