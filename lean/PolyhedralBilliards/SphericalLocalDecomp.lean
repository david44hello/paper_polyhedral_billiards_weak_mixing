-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.Defs
public import PolyhedralBilliards.ConeMetric
public import PolyhedralBilliards.HeronDouble
public import PolyhedralBilliards.PathMetricCompletion
public import PolyhedralBilliards.ConeCompletion
public import PolyhedralBilliards.ArrangementCells

/-!
# Spherical Local Conical Decomposition & Intrinsic Regular Boundary Characterization

Provides:
1. `sphere_local_conical_decomp`: for `D : ProperSphericalDomain (k + 2)` and `x ∈ frontier D.U`,
   exact splitting of `B(x, 2 ρ) ∩ D.U` into finitely many disjoint spherical cones over
   `ProperSphericalDomain (k + 1)` links, plus the `hC_clopen` condition for `sphere_completion_cone_chart`.
2. `IsSphRegBdryPt` and `IsEuclidRegBdryPt`: intrinsic regular boundary predicates (existence of a
   local spherical or Euclidean half-ball chart agreeing with `proj` on `U`).
3. Openness of the regular boundary (`isClosed_sphSing`, `isClosed_euclidSing`), regular length-space
   property away from singular points (`isRegularLengthSpace_diff_sphReg`,
   `isRegularLengthSpace_diff_euclidReg`), and exact cone-chart compatibility:
   `IsSphRegBdryPt D q ↔ IsSphRegBdryPt Λ ζ` and `IsEuclidRegBdryPt D q ↔ IsSphRegBdryPt Λ ζ`!
-/

@[expose] public section

namespace PolyhedralBilliards

open scoped BigOperators InnerProductSpace ENNReal Topology Classical Pointwise
open Set Metric Filter MeasureTheory

/-! ## Section 1: Spherical Local Conical Decomposition (`S^{k+2}`) -/

section SphereLocalDecomp

/-- On `ArcSphere (k + 1)`, every `x` has an orthonormal frame `e_x : ℝ^{k+1} ≃ₗᵢ (ℝ ∙ x)ᗮ`. -/
noncomputable def orthFrameAt {k : ℕ} (x : ArcSphere (k + 1)) :
    EuclideanVec (k + 1) ≃ₗᵢ[ℝ] (ℝ ∙ x.toSphere.1)ᗮ := by
  have hfin : Module.finrank ℝ (ℝ ∙ x.toSphere.1)ᗮ = k + 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ x.toSphere.1)
    rw [finrank_euclideanSpace_fin,
      finrank_span_singleton (fun h0 => by have := x.norm_vec; rw [h0, norm_zero] at this; norm_num at this)] at hsum
    omega
  exact (((stdOrthonormalBasis ℝ (ℝ ∙ x.toSphere.1)ᗮ).reindex (finCongr hfin)).repr).symm

/-- Inverse polar coordinates on `Metric.ball x₀ (π / 2) \ {x₀}` in `ArcSphere (k + 1)`:
    every `y ≠ x₀` with `dist y x₀ < π / 2` has a unique `(r, ω)` (`0 < r < π / 2`, `ω : ArcSphere k`)
    such that `y = sphConePt x₀ e_x r ω`. -/
lemma exists_sphConePt_of_mem_ball {k : ℕ} (x₀ : ArcSphere (k + 1))
    (e_x : EuclideanVec (k + 1) ≃ₗᵢ[ℝ] (ℝ ∙ x₀.toSphere.1)ᗮ)
    {y : ArcSphere (k + 1)} (hy_ne : y ≠ x₀) (hy_lt : dist y x₀ < Real.pi / 2) :
    ∃ (r : ℝ) (ω : ArcSphere k), 0 < r ∧ r < Real.pi / 2 ∧ r = dist y x₀ ∧
      y = sphConePt x₀ e_x r ω := by
  set r := dist y x₀
  have hr0 : 0 < r := dist_pos.mpr hy_ne
  have hsin_pos : 0 < Real.sin r := Real.sin_pos_of_pos_of_lt_pi hr0 (lt_trans hy_lt (half_lt_self Real.pi_pos))
  have hx1 : ⟪x₀.toSphere.1, x₀.toSphere.1⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, x₀.norm_vec]; norm_num
  have hcos : ⟪x₀.toSphere.1, y.toSphere.1⟫_ℝ = Real.cos r := by
    rw [real_inner_comm]
    exact (Real.cos_arccos (hd_inner_mem_Icc_of_sphere y.toSphere x₀.toSphere).1
      (hd_inner_mem_Icc_of_sphere y.toSphere x₀.toSphere).2).symm
  let w : (ℝ ∙ x₀.toSphere.1)ᗮ :=
    ⟨y.toSphere.1 - Real.cos r • x₀.toSphere.1, by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right, hx1, hcos]; ring⟩
  have hw_norm : ‖w.1‖ = Real.sin r := by
    have hsq : ‖w.1‖ ^ 2 = Real.sin r ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      have hy1 : ⟪y.toSphere.1, y.toSphere.1⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq, y.norm_vec]; norm_num
      have hcos' : ⟪y.toSphere.1, x₀.toSphere.1⟫_ℝ = Real.cos r := by
        rw [real_inner_comm]; exact hcos
      simp only [w, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, hy1, hx1, hcos, hcos']
      nlinarith [Real.sin_sq_add_cos_sq r]
    nlinarith [norm_nonneg w.1, hsin_pos]
  let ω : ArcSphere k :=
    ⟨⟨(Real.sin r)⁻¹ • e_x.symm w, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsin_pos.le),
        e_x.symm.norm_map, show ‖w‖ = ‖w.1‖ from rfl, hw_norm, inv_mul_cancel₀ hsin_pos.ne']⟩⟩
  refine ⟨r, ω, hr0, hy_lt, rfl, ?_⟩
  apply ArcSphere.ext; apply Subtype.ext
  change y.toSphere.1 = Real.cos r • x₀.toSphere.1 + Real.sin r • (e_x ((Real.sin r)⁻¹ • e_x.symm w)).1
  rw [map_smul, e_x.apply_symm_apply]
  change y.toSphere.1 = Real.cos r • x₀.toSphere.1 + Real.sin r • ((Real.sin r)⁻¹ • w.1)
  rw [smul_smul, mul_inv_cancel₀ hsin_pos.ne', one_smul]
  simp only [w]; abel

private lemma exists_sphere_polar_homeo {k : ℕ} (x : ArcSphere (k + 2))
    (e_x : EuclideanVec (k + 2) ≃ₗᵢ[ℝ] (ℝ ∙ x.toSphere.1)ᗮ)
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_lt : ρ < Real.pi / 4) :
    ∃ Ψ_homeo : Set.Ioo (0 : ℝ) (2 * ρ) × ArcSphere (k + 1) ≃ₜ
        ({ y : ArcSphere (k + 2) // y ∈ Metric.ball x (2 * ρ) \ {x} }),
      ∀ rω, (Ψ_homeo rω).1 = sphConePt x e_x rω.1.1 rω.2 := by
  have hx1 : ⟪x.toSphere.1, x.toSphere.1⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, x.norm_vec]; norm_num
  have horth_e : ∀ v : EuclideanVec (k + 2), ⟪x.toSphere.1, (e_x v).1⟫_ℝ = 0 := fun v =>
    (Submodule.mem_orthogonal_singleton_iff_inner_right).mp (e_x v).2
  let Ψ : Set.Ioo (0 : ℝ) (2 * ρ) × ArcSphere (k + 1) → ArcSphere (k + 2) :=
    fun rω => sphConePt x e_x rω.1.1 rω.2
  have hΨ_cont : Continuous Ψ := by
    rw [← (ArcSphere.toSphereHomeo (k + 2)).comp_continuous_iff]
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous (fun rω : Set.Ioo (0 : ℝ) (2 * ρ) × ArcSphere (k + 1) =>
        Real.cos rω.1.1 • x.toSphere.1) :=
      (Real.continuous_cos.comp (continuous_subtypeVal.comp continuous_fst)).smul continuous_const
    have h2 : Continuous (fun rω : Set.Ioo (0 : ℝ) (2 * ρ) × ArcSphere (k + 1) =>
        Real.sin rω.1.1 • (e_x rω.2.toSphere.1).1) :=
      (Real.continuous_sin.comp (continuous_subtypeVal.comp continuous_fst)).smul
        (continuous_subtypeVal.comp (e_x.continuous.comp
          (continuous_subtypeVal.comp ((ArcSphere.toSphereHomeo (k + 1)).continuous.comp continuous_snd))))
    exact h1.add h2
  let U_punct : Set (ArcSphere (k + 2)) := Metric.ball x (2 * ρ) \ {x}
  have hΨ_mem : ∀ rω, Ψ rω ∈ U_punct := fun ⟨r, ω⟩ => by
    have hd : dist (sphConePt x e_x r.1 ω) x = r.1 :=
      dist_sphConePt_apex x e_x r.2.1.le (by linarith [r.2.2]) ω
    exact ⟨Metric.mem_ball.mpr (hd ▸ r.2.2), fun h => by
      have : dist (sphConePt x e_x r.1 ω) x = 0 := by rw [show sphConePt x e_x r.1 ω = x from h, dist_self]
      linarith [r.2.1]⟩
  let Ψ_inv : U_punct → Set.Ioo (0 : ℝ) (2 * ρ) × ArcSphere (k + 1) := fun y =>
    let r := dist y.1 x
    have hr0 : 0 < r := dist_pos.mpr y.2.2
    have hr2ρ : r < 2 * ρ := Metric.mem_ball.mp y.2.1
    have hsin_pos : 0 < Real.sin r := Real.sin_pos_of_pos_of_lt_pi hr0 (by linarith)
    let w : (ℝ ∙ x.toSphere.1)ᗮ :=
      ⟨y.1.toSphere.1 - ⟪x.toSphere.1, y.1.toSphere.1⟫_ℝ • x.toSphere.1, by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right, hx1]; ring⟩
    have hw_norm : ‖w.1‖ = Real.sin r := by
      have hcos : ⟪x.toSphere.1, y.1.toSphere.1⟫_ℝ = Real.cos r := by
        rw [real_inner_comm]
        exact (Real.cos_arccos (hd_inner_mem_Icc_of_sphere y.1.toSphere x.toSphere).1
          (hd_inner_mem_Icc_of_sphere y.1.toSphere x.toSphere).2).symm
      have hsq : ‖w.1‖ ^ 2 = Real.sin r ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        have hy1 : ⟪y.1.toSphere.1, y.1.toSphere.1⟫_ℝ = 1 := by
          rw [real_inner_self_eq_norm_sq, y.1.norm_vec]; norm_num
        have hcos' : ⟪y.1.toSphere.1, x.toSphere.1⟫_ℝ = Real.cos r := by
          rw [real_inner_comm]; exact hcos
        simp only [w, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real, hy1, hx1, hcos, hcos']
        nlinarith [Real.sin_sq_add_cos_sq r]
      nlinarith [norm_nonneg w.1, hsin_pos]
    (⟨r, hr0, hr2ρ⟩,
     ⟨⟨(Real.sin r)⁻¹ • e_x.symm w, by
       rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsin_pos.le),
         e_x.symm.norm_map, show ‖w‖ = ‖w.1‖ from rfl, hw_norm, inv_mul_cancel₀ hsin_pos.ne']⟩⟩)
  have hΨ_inv_cont : Continuous Ψ_inv := by
    refine Continuous.prodMk ?_ ?_
    · exact (continuous_subtypeVal.dist continuous_const).subtype_mk _
    · rw [← (ArcSphere.toSphereHomeo (k + 1)).comp_continuous_iff]
      refine Continuous.subtype_mk ?_ _
      have hr_c : Continuous (fun y : U_punct => dist y.1 x) := continuous_subtypeVal.dist continuous_const
      have hv_c : Continuous (fun y : U_punct => y.1.toSphere.1) :=
        continuous_subtypeVal.comp ((ArcSphere.toSphereHomeo (k + 2)).continuous.comp continuous_subtypeVal)
      have hw_c : Continuous (fun y : U_punct => (⟨y.1.toSphere.1 - ⟪x.toSphere.1, y.1.toSphere.1⟫_ℝ • x.toSphere.1,
          by rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right, hx1]; ring⟩ :
          (ℝ ∙ x.toSphere.1)ᗮ)) :=
        (hv_c.sub (((innerSL ℝ x.toSphere.1).continuous.comp hv_c).smul continuous_const)).subtype_mk _
      exact ((Real.continuous_sin.comp hr_c).inv₀ fun y =>
        (Real.sin_pos_of_pos_of_lt_pi (dist_pos.mpr y.2.2) (by linarith [Metric.mem_ball.mp y.2.1])).ne').smul
        (e_x.symm.continuous.comp hw_c)
  have hΨ_left : ∀ rω, Ψ_inv ⟨Ψ rω, hΨ_mem rω⟩ = rω := by
    rintro ⟨r, ω⟩
    have hd : dist (sphConePt x e_x r.1 ω) x = r.1 :=
      dist_sphConePt_apex x e_x r.2.1.le (by linarith [r.2.2]) ω
    have hsin_pos : 0 < Real.sin r.1 := Real.sin_pos_of_pos_of_lt_pi r.2.1 (by linarith [r.2.2])
    apply Prod.ext
    · exact Subtype.ext hd
    · apply ArcSphere.ext; apply Subtype.ext
      change (Real.sin (dist (sphConePt x e_x r.1 ω) x))⁻¹ • e_x.symm _ = ω.toSphere.1
      rw [hd]
      have hin : ⟪x.toSphere.1, (sphConePt x e_x r.1 ω).toSphere.1⟫_ℝ = Real.cos r.1 := by
        simp [sphConePt, inner_add_right, inner_smul_right, horth_e]
      have hw_eq : (⟨(sphConePt x e_x r.1 ω).toSphere.1 -
          ⟪x.toSphere.1, (sphConePt x e_x r.1 ω).toSphere.1⟫_ℝ • x.toSphere.1,
          by rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right, hx1]; ring⟩ :
          (ℝ ∙ x.toSphere.1)ᗮ) = e_x (Real.sin r.1 • ω.toSphere.1) := by
        apply Subtype.ext; rw [map_smul]; change _ = Real.sin r.1 • (e_x ω.toSphere.1).1
        dsimp only; rw [hin]; simp only [sphConePt]; abel
      rw [hw_eq, e_x.symm_apply_apply, smul_smul, inv_mul_cancel₀ hsin_pos.ne', one_smul]
  have hΨ_right : ∀ y : U_punct, Ψ (Ψ_inv y) = y.1 := by
    intro y
    have hr0 : 0 < dist y.1 x := dist_pos.mpr y.2.2
    have hsin_pos : 0 < Real.sin (dist y.1 x) :=
      Real.sin_pos_of_pos_of_lt_pi hr0 (by linarith [Metric.mem_ball.mp y.2.1])
    have hcos : ⟪x.toSphere.1, y.1.toSphere.1⟫_ℝ = Real.cos (dist y.1 x) := by
      rw [real_inner_comm]
      exact (Real.cos_arccos (hd_inner_mem_Icc_of_sphere y.1.toSphere x.toSphere).1
        (hd_inner_mem_Icc_of_sphere y.1.toSphere x.toSphere).2).symm
    apply ArcSphere.ext; apply Subtype.ext
    change Real.cos (dist y.1 x) • x.toSphere.1 +
      Real.sin (dist y.1 x) • (e_x ((Real.sin (dist y.1 x))⁻¹ • e_x.symm _)).1 = y.1.toSphere.1
    rw [map_smul, e_x.apply_symm_apply]
    change Real.cos (dist y.1 x) • x.toSphere.1 +
      Real.sin (dist y.1 x) • ((Real.sin (dist y.1 x))⁻¹ •
        (y.1.toSphere.1 - ⟪x.toSphere.1, y.1.toSphere.1⟫_ℝ • x.toSphere.1)) = y.1.toSphere.1
    rw [smul_smul, mul_inv_cancel₀ hsin_pos.ne', one_smul, hcos]; abel
  exact ⟨{ toFun := fun rω => ⟨Ψ rω, hΨ_mem rω⟩
           invFun := Ψ_inv
           left_inv := hΨ_left
           right_inv := fun y => Subtype.ext (hΨ_right y)
           continuous_toFun := hΨ_cont.subtype_mk _
           continuous_invFun := hΨ_inv_cont }, fun _ => rfl⟩

set_option maxHeartbeats 800000 in
/-- **Spherical Local Conical Decomposition (`S^{k+2}`):**
    For any `D : ProperSphericalDomain (k + 2)` and `x ∈ frontier D.U`, produces `e_x`,
    `ρ ∈ (0, π / 4)`, and finitely many disjoint `ProperSphericalDomain (k + 1)` links
    `Λ : Fin s → ProperSphericalDomain (k + 1)` (`0 < s`) such that:
    1. `sphConePt x e_x r ω ∈ D.U ↔ ∃ a, ω ∈ (Λ a).U` for all `0 < r < 2 * ρ`;
    2. Each sector `C_a = { sphConePt x e_x r ω | 0 < r < 2 ρ, ω ∈ (Λ a).U }` satisfies `hC_clopen`! -/
theorem sphere_local_conical_decomp {k : ℕ} (D : ProperSphericalDomain (k + 2))
    {x : ArcSphere (k + 2)} (hx : x ∈ frontier D.U) :
    ∃ (e_x : EuclideanVec (k + 2) ≃ₗᵢ[ℝ] (ℝ ∙ x.toSphere.1)ᗮ)
      (ρ : ℝ) (_ : 0 < ρ) (_ : ρ < Real.pi / 4)
      (s : ℕ) (_ : 0 < s) (Λ : Fin s → ProperSphericalDomain (k + 1)),
      (∀ a b : Fin s, a ≠ b → Disjoint (Λ a).U (Λ b).U) ∧
      (∀ (r : ℝ), 0 < r → r < 2 * ρ → ∀ ω : ArcSphere (k + 1),
        sphConePt x e_x r ω ∈ D.U ↔ ∃ a : Fin s, ω ∈ (Λ a).U) ∧
      (∀ (idx : Fin s) (a b : ArcSphere (k + 2)), dist a b < Real.pi / 2 →
        (∀ t : Set.Icc (0 : ℝ) 1, ArcSphere.sphSeg a b t ∈ Metric.ball x (2 * ρ) ∩ D.U) →
        (∃ (r : ℝ) (ω : ArcSphere (k + 1)), 0 < r ∧ r < 2 * ρ ∧ ω ∈ (Λ idx).U ∧
          a = sphConePt x e_x r ω) →
        ∀ t : Set.Icc (0 : ℝ) 1, ∃ (r : ℝ) (ω : ArcSphere (k + 1)), 0 < r ∧ r < 2 * ρ ∧
          ω ∈ (Λ idx).U ∧ ArcSphere.sphSeg a b t = sphConePt x e_x r ω) := by
  let e_x := orthFrameAt x
  -- Choose `ρ ∈ (0, π / 4)` with `2 * ρ < |⟪D.hyp i, x⟫|` whenever `⟪D.hyp i, x⟫ ≠ 0`.
  let offSet : Finset (Fin D.m) := Finset.univ.filter (fun i => ⟪D.hyp i, x.toSphere.1⟫_ℝ ≠ 0)
  have hex_ρ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < Real.pi / 4 ∧
      ∀ i : Fin D.m, ⟪D.hyp i, x.toSphere.1⟫_ℝ ≠ 0 → 2 * ρ < |⟪D.hyp i, x.toSphere.1⟫_ℝ| := by
    by_cases hemp : offSet = ∅
    · refine ⟨Real.pi / 8, by positivity, by linarith [Real.pi_pos], fun i hi => ?_⟩
      exfalso
      have : i ∈ offSet := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      rw [hemp] at this; exact Finset.notMem_empty i this
    · have hne : offSet.Nonempty := Finset.ne_empty_iff_nonempty.mp hemp
      set d_min := offSet.inf' hne (fun i => |⟪D.hyp i, x.toSphere.1⟫_ℝ|)
      have hd_pos : 0 < d_min := by
        rw [Finset.lt_inf'_iff]; intro i hi
        exact abs_pos.mpr (Finset.mem_filter.mp hi).2
      refine ⟨min (Real.pi / 8) (d_min / 4), lt_min (by positivity) (by positivity),
        lt_of_le_of_lt (min_le_left _ _) (by linarith [Real.pi_pos]), fun i hi => ?_⟩
      have hle : d_min ≤ |⟪D.hyp i, x.toSphere.1⟫_ℝ| :=
        Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
      have hρ_le : min (Real.pi / 8) (d_min / 4) ≤ d_min / 4 := min_le_right _ _
      linarith
  obtain ⟨ρ, hρ_pos, hρ_lt, hρ_sep⟩ := hex_ρ
  -- Sign stability for `i ∉ I_x` inside `B(x, 2 ρ)`:
  have hoff_sign : ∀ (i : Fin D.m), ⟪D.hyp i, x.toSphere.1⟫_ℝ ≠ 0 → ∀ y ∈ Metric.ball x (2 * ρ),
      (⟪D.hyp i, y.toSphere.1⟫_ℝ < 0 ↔ ⟪D.hyp i, x.toSphere.1⟫_ℝ < 0) ∧
      (0 < ⟪D.hyp i, y.toSphere.1⟫_ℝ ↔ 0 < ⟪D.hyp i, x.toSphere.1⟫_ℝ) := by
    intro i hi y hy
    have hdiff : |⟪D.hyp i, y.toSphere.1 - x.toSphere.1⟫_ℝ| < |⟪D.hyp i, x.toSphere.1⟫_ℝ| := by
      have hcs := abs_real_inner_le_norm (D.hyp i) (y.toSphere.1 - x.toSphere.1)
      rw [D.hyp_unit i, one_mul] at hcs
      have hnorm_le : ‖y.toSphere.1 - x.toSphere.1‖ ≤ dist y x :=
        hd_euclidean_norm_le_sphericalArcDist y.toSphere x.toSphere
      exact lt_of_le_of_lt (hcs.trans hnorm_le) (lt_trans (Metric.mem_ball.mp hy) (hρ_sep i hi))
    rw [inner_sub_right] at hdiff
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · rw [abs_of_neg hlt] at hdiff
      have := (abs_lt.mp hdiff).2
      constructor <;> constructor <;> intro _ <;> linarith
    · rw [abs_of_pos hgt] at hdiff
      have := (abs_lt.mp hdiff).1
      constructor <;> constructor <;> intro _ <;> linarith
  -- Opaque polar homeomorphism `Ψ_homeo : Ioo 0 (2 ρ) × ArcSphere (k + 1) ≃ₜ U_punct`:
  let U_punct : Set (ArcSphere (k + 2)) := Metric.ball x (2 * ρ) \ {x}
  have hU_punct_open : IsOpen U_punct := Metric.isOpen_ball.sdiff isClosed_singleton
  obtain ⟨Ψ_homeo, hΨ_val⟩ := exists_sphere_polar_homeo x e_x hρ_pos hρ_lt
  have hpre_int_sub : ∀ S : Set (ArcSphere (k + 2)),
      (Subtype.val : U_punct → ArcSphere (k + 2)) ⁻¹' interior S = interior (Subtype.val ⁻¹' S) := fun S => by
    apply Set.Subset.antisymm
    · exact interior_maximal (Set.preimage_mono interior_subset) (isOpen_interior.preimage continuous_subtypeVal)
    · intro z hz
      have him : z.1 ∈ Subtype.val '' interior (Subtype.val ⁻¹' S) := ⟨z, hz, rfl⟩
      have hsub : Subtype.val '' interior (Subtype.val ⁻¹' S) ⊆ interior S :=
        interior_maximal (Set.image_subset_iff.mpr interior_subset)
          (hU_punct_open.isOpenMap_subtypeVal _ isOpen_interior)
      exact hsub him
  have hΨ_mem : ∀ rω : Set.Ioo (0 : ℝ) (2 * ρ) × ArcSphere (k + 1), sphConePt x e_x rω.1.1 rω.2 ∈ U_punct := fun rω =>
    hΨ_val rω ▸ (Ψ_homeo rω).2
  -- Radial scaling invariance: `sphConePt x e_x r₁ ω ∈ D.U ↔ sphConePt x e_x r₂ ω ∈ D.U`!
  have hrad_inv : ∀ (r₁ r₂ : Set.Ioo (0 : ℝ) (2 * ρ)) (ω : ArcSphere (k + 1)),
      sphConePt x e_x r₁.1 ω ∈ D.U ↔ sphConePt x e_x r₂.1 ω ∈ D.U := by
    let U_cells : Set (ArcSphere (k + 2)) :=
      ⋃ (σ : Fin D.m → Bool)
        (_ : { u : ArcSphere (k + 2) | ∀ i, if σ i then ⟪D.hyp i, u.toSphere.1⟫_ℝ < 0 else 0 < ⟪D.hyp i, u.toSphere.1⟫_ℝ } ⊆ D.U),
        { u : ArcSphere (k + 2) | ∀ i, if σ i then ⟪D.hyp i, u.toSphere.1⟫_ℝ < 0 else 0 < ⟪D.hyp i, u.toSphere.1⟫_ℝ }
    have hU_sub : U_cells ⊆ D.U := Set.iUnion₂_subset fun _ hsub => hsub
    have hU_dense : closure U_cells = closure D.U := by
      apply Set.Subset.antisymm (closure_mono hU_sub)
      refine closure_minimal (fun z hzU => ?_) isClosed_closure
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp D.isOpen_U z hzU
      set r := min r₀ ε
      have hr : 0 < r := lt_min hr₀ hε
      obtain ⟨w, hw_ball, hw_avoid⟩ := exists_mem_open_avoid_great_spheres Metric.isOpen_ball
        (Metric.nonempty_ball.mpr hr : (Metric.ball z r).Nonempty) D.hyp D.hyp_unit
      let σ : Fin D.m → Bool := fun i => decide (⟪D.hyp i, w.toSphere.1⟫_ℝ < 0)
      have hw_cell : w ∈ { u : ArcSphere (k + 2) |
          ∀ i, if σ i then ⟪D.hyp i, u.toSphere.1⟫_ℝ < 0 else 0 < ⟪D.hyp i, u.toSphere.1⟫_ℝ } := fun i => by
        by_cases hlt : ⟪D.hyp i, w.toSphere.1⟫_ℝ < 0
        · simp [σ, hlt]
        · simp only [σ, hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm (hw_avoid i))
      have hwU : w ∈ D.U := hball (Metric.ball_subset_ball (min_le_left _ _) hw_ball)
      have hcell_sub : { u : ArcSphere (k + 2) |
          ∀ i, if σ i then ⟪D.hyp i, u.toSphere.1⟫_ℝ < 0 else 0 < ⟪D.hyp i, u.toSphere.1⟫_ℝ } ⊆ D.U := by
        rcases D.cell_compat σ with hsub | hdisj
        · exact hsub
        · exfalso; exact Set.disjoint_left.mp hdisj hw_cell hwU
      refine ⟨w, Set.mem_iUnion₂.mpr ⟨σ, hcell_sub, hw_cell⟩, ?_⟩
      rw [dist_comm]; exact lt_of_lt_of_le (Metric.mem_ball.mp hw_ball) (min_le_right _ _)
    have hrad_cells : ∀ (r₁ r₂ : Set.Ioo (0 : ℝ) (2 * ρ)) (ω : ArcSphere (k + 1)),
        sphConePt x e_x r₁.1 ω ∈ U_cells ↔ sphConePt x e_x r₂.1 ω ∈ U_cells := by
      intro r₁ r₂ ω
      have hsin1 : 0 < Real.sin r₁.1 := Real.sin_pos_of_pos_of_lt_pi r₁.2.1 (by linarith [r₁.2.2])
      have hsin2 : 0 < Real.sin r₂.1 := Real.sin_pos_of_pos_of_lt_pi r₂.2.1 (by linarith [r₂.2.2])
      have hsign : ∀ i : Fin D.m,
          (⟪D.hyp i, (sphConePt x e_x r₁.1 ω).toSphere.1⟫_ℝ < 0 ↔
           ⟪D.hyp i, (sphConePt x e_x r₂.1 ω).toSphere.1⟫_ℝ < 0) ∧
          (0 < ⟪D.hyp i, (sphConePt x e_x r₁.1 ω).toSphere.1⟫_ℝ ↔
           0 < ⟪D.hyp i, (sphConePt x e_x r₂.1 ω).toSphere.1⟫_ℝ) := by
        intro i
        by_cases hi : ⟪D.hyp i, x.toSphere.1⟫_ℝ = 0
        · have hc1 : ⟪D.hyp i, (sphConePt x e_x r₁.1 ω).toSphere.1⟫_ℝ = Real.sin r₁.1 * ⟪D.hyp i, (e_x ω.toSphere.1).1⟫_ℝ := by
            simp [sphConePt, inner_add_right, inner_smul_right, hi]
          have hc2 : ⟪D.hyp i, (sphConePt x e_x r₂.1 ω).toSphere.1⟫_ℝ = Real.sin r₂.1 * ⟪D.hyp i, (e_x ω.toSphere.1).1⟫_ℝ := by
            simp [sphConePt, inner_add_right, inner_smul_right, hi]
          rw [hc1, hc2]
          constructor
          · constructor <;> intro h' <;> nlinarith
          · constructor <;> intro h' <;> nlinarith
        · have h1 := hoff_sign i hi (sphConePt x e_x r₁.1 ω) (hΨ_mem (r₁, ω)).1
          have h2 := hoff_sign i hi (sphConePt x e_x r₂.1 ω) (hΨ_mem (r₂, ω)).1
          exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩
      simp only [U_cells, Set.mem_iUnion, Set.mem_ofPred_eq]
      refine exists_congr fun σ => exists_congr fun _ => forall_congr' fun i => ?_
      cases σ i
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact (hsign i).2
      · simp only [↓reduceIte]; exact (hsign i).1
    let W_cells : Set (ArcSphere (k + 1)) := { ω | sphConePt x e_x ρ ω ∈ U_cells }
    have hpre_cells : Ψ_homeo ⁻¹' (Subtype.val ⁻¹' U_cells) = (Set.univ : Set (Set.Ioo (0 : ℝ) (2 * ρ))) ×ˢ W_cells := by
      ext ⟨r, ω⟩
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and, W_cells, Set.mem_ofPred_eq, hΨ_val]
      exact hrad_cells r ⟨ρ, hρ_pos, by linarith⟩ ω
    have hpre_cl : Ψ_homeo ⁻¹' (Subtype.val ⁻¹' closure U_cells) =
        (Set.univ : Set (Set.Ioo (0 : ℝ) (2 * ρ))) ×ˢ closure W_cells := by
      have h1 : (Subtype.val : U_punct → ArcSphere (k + 2)) ⁻¹' closure U_cells =
          closure (Subtype.val ⁻¹' U_cells) :=
        hU_punct_open.isOpenMap_subtypeVal.preimage_closure_eq_closure_preimage continuous_subtypeVal U_cells
      rw [h1, Ψ_homeo.preimage_closure, hpre_cells, closure_prod_eq, closure_univ]
    have hpre_int : Ψ_homeo ⁻¹' (Subtype.val ⁻¹' D.U) =
        (Set.univ : Set (Set.Ioo (0 : ℝ) (2 * ρ))) ×ˢ interior (closure W_cells) := by
      rw [← D.regular_open, ← hU_dense, hpre_int_sub, Ψ_homeo.preimage_interior, hpre_cl, interior_prod_eq, interior_univ]
    intro r₁ r₂ ω
    have hm1 : (r₁, ω) ∈ Ψ_homeo ⁻¹' (Subtype.val ⁻¹' D.U) ↔ ω ∈ interior (closure W_cells) := by
      rw [hpre_int]; simp
    have hm2 : (r₂, ω) ∈ Ψ_homeo ⁻¹' (Subtype.val ⁻¹' D.U) ↔ ω ∈ interior (closure W_cells) := by
      rw [hpre_int]; simp
    simpa only [Set.mem_preimage, hΨ_val] using hm1.trans hm2.symm
  -- Define `W := { ω | sphConePt x e_x ρ ω ∈ D.U }`.
  let W : Set (ArcSphere (k + 1)) := { ω | sphConePt x e_x ρ ω ∈ D.U }
  have hW_iff : ∀ (r : ℝ), 0 < r → r < 2 * ρ → ∀ ω : ArcSphere (k + 1),
      sphConePt x e_x r ω ∈ D.U ↔ ω ∈ W := fun r hr0 hr ω =>
    hrad_inv ⟨r, hr0, hr⟩ ⟨ρ, hρ_pos, by linarith⟩ ω
  have hpre_D : Ψ_homeo ⁻¹' (Subtype.val ⁻¹' D.U) = (Set.univ : Set (Set.Ioo (0 : ℝ) (2 * ρ))) ×ˢ W := by
    ext ⟨r, ω⟩; simp [W, hΨ_val, hW_iff r.1 r.2.1 r.2.2 ω]
  have hW_open : IsOpen W := by
    have hcont : Continuous (fun ω : ArcSphere (k + 1) => sphConePt x e_x ρ ω) := by
      have h1 := (continuous_subtypeVal.comp Ψ_homeo.continuous).comp
        ((continuous_const (y := (⟨ρ, hρ_pos, by linarith⟩ : Set.Ioo (0 : ℝ) (2 * ρ)))).prodMk continuous_id)
      convert h1 using 1; funext ω; exact (hΨ_val (⟨ρ, hρ_pos, by linarith⟩, ω)).symm
    exact D.isOpen_U.preimage hcont
  have hW_ne : W.Nonempty := by
    have hx_cl : x ∈ closure D.U := hx.1
    obtain ⟨y, hyU, hyx⟩ := Metric.mem_closure_iff.mp hx_cl (2 * ρ) (by positivity)
    have hyne : y ≠ x := fun h => by subst h; exact hx.2 (by rw [D.isOpen_U.interior_eq]; exact hyU)
    have hy_lt : dist y x < 2 * ρ := by rwa [dist_comm] at hyx
    obtain ⟨r, ω, hr0, _, hr_eq, hy_eq⟩ := exists_sphConePt_of_mem_ball x e_x hyne (by linarith)
    exact ⟨ω, (hW_iff r hr0 (hr_eq ▸ hy_lt) ω).mp (hy_eq ▸ hyU)⟩
  have hW_ne_univ : W ≠ Set.univ := by
    intro huniv
    have hball_cl : Metric.ball x (2 * ρ) ⊆ closure D.U := by
      intro y hy
      by_cases hyx : y = x
      · subst hyx; exact hx.1
      · obtain ⟨r, ω, hr0, _, hr_eq, hy_eq⟩ :=
          exists_sphConePt_of_mem_ball x e_x hyx (by linarith [Metric.mem_ball.mp hy])
        exact subset_closure (hy_eq ▸ (hW_iff r hr0 (hr_eq ▸ Metric.mem_ball.mp hy) ω).mpr (huniv ▸ Set.mem_univ ω))
    have hxU : x ∈ D.U := by
      rw [← D.regular_open, mem_interior_iff_mem_nhds]
      exact Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity))) hball_cl
    exact hx.2 (by rw [D.isOpen_U.interior_eq]; exact hxU)
  have hW_reg : interior (closure W) = W := by
    have h1 : Ψ_homeo ⁻¹' (Subtype.val ⁻¹' closure D.U) = (Set.univ : Set (Set.Ioo (0 : ℝ) (2 * ρ))) ×ˢ closure W := by
      rw [hU_punct_open.isOpenMap_subtypeVal.preimage_closure_eq_closure_preimage continuous_subtypeVal D.U,
        Ψ_homeo.preimage_closure, hpre_D, closure_prod_eq, closure_univ]
    have h2 : Ψ_homeo ⁻¹' (Subtype.val ⁻¹' interior (closure D.U)) =
        (Set.univ : Set (Set.Ioo (0 : ℝ) (2 * ρ))) ×ˢ interior (closure W) := by
      rw [hpre_int_sub, Ψ_homeo.preimage_interior, h1, interior_prod_eq, interior_univ]
    rw [D.regular_open, hpre_D] at h2
    ext ω
    have := Set.ext_iff.mp h2 (⟨ρ, hρ_pos, by linarith⟩, ω)
    simpa using this.symm
  -- Arrangement on `ArcSphere (k + 1)` from hyperplanes through `x`:
  let I_x : Finset (Fin D.m) := Finset.univ.filter (fun i => ⟪D.hyp i, x.toSphere.1⟫_ℝ = 0)
  let e_I : Fin I_x.card ≃ { i : Fin D.m // i ∈ I_x } := (Fintype.equivFinOfCardEq (Fintype.card_coe I_x)).symm
  let a : Fin I_x.card → EuclideanVec (k + 2) := fun j =>
    e_x.symm ⟨D.hyp (e_I j).1, by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm]
      exact (Finset.mem_filter.mp (e_I j).2).2⟩
  have ha_unit : ∀ j, ‖a j‖ = 1 := fun j => by
    change ‖e_x.symm _‖ = 1
    rw [e_x.symm.norm_map]
    exact D.hyp_unit (e_I j).1
  have ha_inner : ∀ (j : Fin I_x.card) (ω : ArcSphere (k + 1)),
      ⟪a j, ω.toSphere.1⟫_ℝ = ⟪D.hyp (e_I j).1, (e_x ω.toSphere.1).1⟫_ℝ := fun j ω => by
    rw [← e_x.inner_map_map]; simp only [a, e_x.apply_symm_apply]; rfl
  have hW_compat : ∀ σ : Fin I_x.card → Bool,
      let C : Set (ArcSphere (k + 1)) :=
        { u | ∀ j, if σ j then ⟪a j, u.toSphere.1⟫_ℝ < 0 else 0 < ⟪a j, u.toSphere.1⟫_ℝ }
      C ⊆ W ∨ Disjoint C W := by
    intro σ C
    let σ_full : Fin D.m → Bool := fun i =>
      if hi : i ∈ I_x then σ (e_I.symm ⟨i, hi⟩) else decide (⟪D.hyp i, x.toSphere.1⟫_ℝ < 0)
    have hmap_sub : (fun ω : ArcSphere (k + 1) => sphConePt x e_x ρ ω) '' C ⊆
        { u : ArcSphere (k + 2) | ∀ i, if σ_full i then ⟪D.hyp i, u.toSphere.1⟫_ℝ < 0 else 0 < ⟪D.hyp i, u.toSphere.1⟫_ℝ } := by
      rintro _ ⟨ω, hωC, rfl⟩ i
      by_cases hi : i ∈ I_x
      · have hix : ⟪D.hyp i, x.toSphere.1⟫_ℝ = 0 := (Finset.mem_filter.mp hi).2
        have hsin : 0 < Real.sin ρ := Real.sin_pos_of_pos_of_lt_pi hρ_pos (by linarith)
        have hcalc : ⟪D.hyp i, (sphConePt x e_x ρ ω).toSphere.1⟫_ℝ =
            Real.sin ρ * ⟪a (e_I.symm ⟨i, hi⟩), ω.toSphere.1⟫_ℝ := by
          rw [ha_inner, Equiv.apply_symm_apply]
          simp [sphConePt, inner_add_right, inner_smul_right, hix]
        have hj := hωC (e_I.symm ⟨i, hi⟩)
        simp only [σ_full, hi, ↓reduceDIte, hcalc]
        cases hb : σ (e_I.symm ⟨i, hi⟩)
        · rw [hb] at hj; simp only [Bool.false_eq_true, ↓reduceIte] at hj ⊢; positivity
        · rw [hb] at hj; simp only [↓reduceIte] at hj ⊢; exact mul_neg_of_pos_of_neg hsin hj
      · have hix_ne : ⟪D.hyp i, x.toSphere.1⟫_ℝ ≠ 0 := fun h' => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h'⟩)
        have hball : sphConePt x e_x ρ ω ∈ Metric.ball x (2 * ρ) :=
          (hΨ_mem (⟨ρ, hρ_pos, by linarith⟩, ω)).1
        have hs := hoff_sign i hix_ne (sphConePt x e_x ρ ω) hball
        simp only [σ_full, hi, ↓reduceDIte]
        by_cases hlt : ⟪D.hyp i, x.toSphere.1⟫_ℝ < 0
        · simp only [hlt, decide_true, ↓reduceIte]; exact hs.1.mpr hlt
        · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact hs.2.mpr (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hix_ne))
    rcases D.cell_compat σ_full with hsub | hdisj
    · left; intro ω hω; exact hsub (hmap_sub ⟨ω, hω, rfl⟩)
    · right; rw [Set.disjoint_left]; intro ω hωC hωW
      exact Set.disjoint_left.mp hdisj (hmap_sub ⟨ω, hωC, rfl⟩) hωW
  -- Enumerate the finitely many connected components of `W`:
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
  refine ⟨e_x, ρ, hρ_pos, hρ_lt, s, hs_pos, Λ, ?_, ?_, ?_⟩
  · intro idx₁ idx₂ hne
    rw [Set.disjoint_left]
    intro ω hω1 hω2
    apply hne; apply e_C.injective; apply Subtype.ext
    obtain ⟨u₁, _, hu₁⟩ := (e_C idx₁).2
    obtain ⟨u₂, _, hu₂⟩ := (e_C idx₂).2
    change (e_C idx₁).1 = (e_C idx₂).1
    rw [hu₁, hu₂]
    have h1 : ω ∈ connectedComponentIn W u₁ := by rw [← hu₁]; exact hω1
    have h2 : ω ∈ connectedComponentIn W u₂ := by rw [← hu₂]; exact hω2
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
  · -- `hC_clopen`: continuous curve `t ↦ (Ψ_inv (sphSeg a b t)).2` in `W` stays in connected component `(Λ idx).U`!
    intro idx a_pt b_pt hab hseg ⟨ra, ωa, hra0, hra, hωa, ha_eq⟩ t
    have hnotx : ∀ u : Set.Icc (0 : ℝ) 1, ArcSphere.sphSeg a_pt b_pt u ≠ x := fun u heq =>
      hx.2 (by rw [D.isOpen_U.interior_eq]; exact heq ▸ (hseg u).2)
    let γ_U : Set.Icc (0 : ℝ) 1 → U_punct := fun u =>
      ⟨ArcSphere.sphSeg a_pt b_pt u, (hseg u).1, hnotx u⟩
    have hγ_cont : Continuous γ_U :=
      (ArcSphere.sphSeg_continuous (lt_trans hab (half_lt_self Real.pi_pos))).subtype_mk _
    let dir : Set.Icc (0 : ℝ) 1 → ArcSphere (k + 1) := fun u => (Ψ_homeo.symm (γ_U u)).2
    have hdir_cont : Continuous dir := continuous_snd.comp (Ψ_homeo.continuous_invFun.comp hγ_cont)
    have hdir_W : ∀ u, dir u ∈ W := fun u => by
      have hr_mem := (Ψ_homeo.symm (γ_U u)).1.2
      have hrec : sphConePt x e_x (Ψ_homeo.symm (γ_U u)).1.1 (dir u) = ArcSphere.sphSeg a_pt b_pt u := by
        rw [← hΨ_val]; exact congrArg Subtype.val (Ψ_homeo.apply_symm_apply (γ_U u))
      exact (hW_iff _ hr_mem.1 hr_mem.2 (dir u)).mp (hrec.symm ▸ (hseg u).2)
    have hdir0 : dir 0 = ωa := by
      have h0 : γ_U 0 = Ψ_homeo (⟨ra, hra0, hra⟩, ωa) := by
        apply Subtype.ext; rw [hΨ_val]
        change ArcSphere.sphSeg a_pt b_pt 0 = sphConePt x e_x ra ωa
        rw [ArcSphere.sphSeg_zero (lt_trans hab (half_lt_self Real.pi_pos)), ha_eq]
      change (Ψ_homeo.symm (γ_U 0)).2 = ωa
      rw [h0, Ψ_homeo.symm_apply_apply]
    have hdir_sub : Set.range dir ⊆ (Λ idx).U := by
      obtain ⟨u₀, _, hu₀⟩ := (e_C idx).2
      have hΛ_eq : (Λ idx).U = connectedComponentIn W u₀ := hu₀
      rw [hΛ_eq, connectedComponentIn_eq (hΛ_eq ▸ hωa), ← Set.image_univ]
      exact (isConnected_univ.image dir hdir_cont.continuousOn).isPreconnected.subset_connectedComponentIn
        ⟨0, Set.mem_univ _, hdir0⟩ (by rintro _ ⟨u, _, rfl⟩; exact hdir_W u)
    refine ⟨(Ψ_homeo.symm (γ_U t)).1.1, dir t, (Ψ_homeo.symm (γ_U t)).1.2.1, (Ψ_homeo.symm (γ_U t)).1.2.2,
      hdir_sub ⟨t, rfl⟩, ?_⟩
    rw [← hΨ_val]; exact (congrArg Subtype.val (Ψ_homeo.apply_symm_apply (γ_U t))).symm

end SphereLocalDecomp

/-! ## Section 2: Intrinsic Regular Boundary (`IsSphRegBdryPt` & `IsEuclidRegBdryPt`) -/

section RegBdryDefs

/-- Intrinsic spherical regular boundary point predicate for `D : ProperSphericalDomain (k + 1)`:
    - For `k = 0` (`S^1`): every intrinsic boundary point is regular.
    - For `k = m + 1` (`S^{m+2}`): `p ∈ bdry D` admits a local spherical half-ball isometry
      `B(p, ρ) ≃ { u ∈ B(proj p, ρ) | ⟪n, u⟫ ≤ 0 }` agreeing with `proj` on `U` and mapping
      `bdry D` to `{ ⟪n, u⟫ = 0 }`. -/
def IsSphRegBdryPt : {k : ℕ} → (D : ProperSphericalDomain (k + 1)) → PathCompletion D.toOpenDomain → Prop
  | 0, D, p => p ∈ PathCompletion.bdry D.toOpenDomain
  | m + 1, D, p =>
      p ∈ PathCompletion.bdry D.toOpenDomain ∧
      ∃ (ρ : ℝ) (hρ : 0 < ρ) (_ : ρ < Real.pi / 4)
        (n : EuclideanVec (m + 3)) (_ : ‖n‖ = 1)
        (_ : ⟪n, (PathCompletion.proj D.toOpenDomain p).toSphere.1⟫_ℝ = 0)
        (e : Metric.ball p ρ ≃
          { u : Metric.sphere (0 : EuclideanVec (m + 3)) 1 //
              sphericalArcDist u (PathCompletion.proj D.toOpenDomain p).toSphere < ρ ∧
              ⟪n, u.1⟫_ℝ ≤ 0 }),
        (e ⟨p, Metric.mem_ball_self hρ⟩).1 = (PathCompletion.proj D.toOpenDomain p).toSphere ∧
        (∀ a b : Metric.ball p ρ, dist a.1 b.1 = sphericalArcDist (e a).1 (e b).1) ∧
        (∀ a : Metric.ball p ρ, a.1 ∈ PathCompletion.bdry D.toOpenDomain ↔ ⟪n, (e a).1.1⟫_ℝ = 0) ∧
        (∀ (x : PathMetric D.toOpenDomain) (hx : PathCompletion.ofPt x ∈ Metric.ball p ρ),
          (e ⟨PathCompletion.ofPt x, hx⟩).1 = x.val.toSphere)

/-- Intrinsic Euclidean regular boundary point predicate for `D : OpenDomain (euclidAmbient (k + 2))`:
    `p ∈ bdry D` admits a local Euclidean half-ball isometry
    `B(p, ρ) ≃ { y ∈ B(proj p, ρ) | ⟪n, y - proj p⟫ ≤ 0 }` agreeing with `proj` on `U` and mapping
    `bdry D` to `{ ⟪n, y - proj p⟫ = 0 }`. -/
def IsEuclidRegBdryPt {k : ℕ} (D : OpenDomain (euclidAmbient (k + 2)))
    (p : PathCompletion D) : Prop :=
  p ∈ PathCompletion.bdry D ∧
  ∃ (ρ : ℝ) (hρ : 0 < ρ)
    (n : EuclideanVec (k + 2)) (_ : ‖n‖ = 1)
    (e : Metric.ball p ρ ≃
      { y : EuclideanVec (k + 2) //
          dist y (PathCompletion.proj D p) < ρ ∧
          ⟪n, y - PathCompletion.proj D p⟫_ℝ ≤ 0 }),
    (e ⟨p, Metric.mem_ball_self hρ⟩).1 = PathCompletion.proj D p ∧
    (∀ a b : Metric.ball p ρ, dist a.1 b.1 = dist (e a).1 (e b).1) ∧
    (∀ a : Metric.ball p ρ, a.1 ∈ PathCompletion.bdry D ↔ ⟪n, (e a).1 - PathCompletion.proj D p⟫_ℝ = 0) ∧
    (∀ (x : PathMetric D) (hx : PathCompletion.ofPt x ∈ Metric.ball p ρ),
      (e ⟨PathCompletion.ofPt x, hx⟩).1 = x.val)

/-- On a spherical half-ball chart, `(e a).1 = (proj a).toSphere` for ALL `a ∈ ball p ρ` (by density of `ofPt`). -/
lemma sphHalfBall_eq_proj {m : ℕ} {D : ProperSphericalDomain (m + 2)}
    {p : PathCompletion D.toOpenDomain} {ρ : ℝ} {n : EuclideanVec (m + 3)}
    (e : Metric.ball p ρ ≃
      { u : Metric.sphere (0 : EuclideanVec (m + 3)) 1 //
          sphericalArcDist u (PathCompletion.proj D.toOpenDomain p).toSphere < ρ ∧ ⟪n, u.1⟫_ℝ ≤ 0 })
    (he_isom : ∀ a b : Metric.ball p ρ, dist a.1 b.1 = sphericalArcDist (e a).1 (e b).1)
    (he_ofPt : ∀ (x : PathMetric D.toOpenDomain) (hx : PathCompletion.ofPt x ∈ Metric.ball p ρ),
      (e ⟨PathCompletion.ofPt x, hx⟩).1 = x.val.toSphere)
    (a : Metric.ball p ρ) :
    (e a).1 = (PathCompletion.proj D.toOpenDomain a.1).toSphere := by
  -- Use `Metric.eq_of_dist_eq_zero` on `ArcSphere (m + 2)`!
  have h0 : dist (⟨(e a).1⟩ : ArcSphere (m + 2)) (PathCompletion.proj D.toOpenDomain a.1) = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) dist_nonneg
    rw [zero_add]
    set δ := min (ε / 2) (ρ - dist a.1 p)
    have hδ : 0 < δ := lt_min (half_pos hε) (sub_pos.mpr (Metric.mem_ball.mp a.2))
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := Metric.mem_closure_iff.mp ((PathCompletion.denseRange_ofPt D.toOpenDomain) a.1) δ hδ
    have hx_ball : PathCompletion.ofPt x ∈ Metric.ball p ρ := by
      rw [Metric.mem_ball]
      have h1 : dist (PathCompletion.ofPt x) a.1 < δ := by rwa [dist_comm]
      linarith [dist_triangle (PathCompletion.ofPt x) a.1 p, min_le_right (ε / 2) (ρ - dist a.1 p)]
    have hd1 : dist (⟨(e a).1⟩ : ArcSphere (m + 2)) x.val = dist a.1 (PathCompletion.ofPt x) := by
      have := he_isom a ⟨PathCompletion.ofPt x, hx_ball⟩
      rw [he_ofPt x hx_ball] at this; exact this.symm
    have hd2 : dist x.val (PathCompletion.proj D.toOpenDomain a.1) ≤ dist (PathCompletion.ofPt x) a.1 := by
      have := PathCompletion.dist_proj_le (PathCompletion.ofPt x) a.1
      rwa [PathCompletion.proj_ofPt] at this
    calc dist (⟨(e a).1⟩ : ArcSphere (m + 2)) (PathCompletion.proj D.toOpenDomain a.1)
        ≤ dist (⟨(e a).1⟩ : ArcSphere (m + 2)) x.val + dist x.val (PathCompletion.proj D.toOpenDomain a.1) :=
          dist_triangle _ _ _
      _ ≤ dist a.1 (PathCompletion.ofPt x) + dist (PathCompletion.ofPt x) a.1 := add_le_add hd1.le hd2
      _ = 2 * dist a.1 (PathCompletion.ofPt x) := by rw [dist_comm (PathCompletion.ofPt x) a.1]; ring
      _ ≤ 2 * δ := by linarith
      _ ≤ ε := by linarith [min_le_left (ε / 2) (ρ - dist a.1 p)]
  exact congrArg ArcSphere.toSphere (eq_of_dist_eq_zero h0)

/-- On a Euclidean half-ball chart, `(e a).1 = proj a` for ALL `a ∈ ball p ρ` (by density of `ofPt`). -/
lemma euclidHalfBall_eq_proj {k : ℕ} {D : OpenDomain (euclidAmbient (k + 2))}
    {p : PathCompletion D} {ρ : ℝ} {n : EuclideanVec (k + 2)}
    (e : Metric.ball p ρ ≃
      { y : EuclideanVec (k + 2) // dist y (PathCompletion.proj D p) < ρ ∧ ⟪n, y - PathCompletion.proj D p⟫_ℝ ≤ 0 })
    (he_isom : ∀ a b : Metric.ball p ρ, dist a.1 b.1 = dist (e a).1 (e b).1)
    (he_ofPt : ∀ (x : PathMetric D) (hx : PathCompletion.ofPt x ∈ Metric.ball p ρ),
      (e ⟨PathCompletion.ofPt x, hx⟩).1 = x.val)
    (a : Metric.ball p ρ) :
    (e a).1 = PathCompletion.proj D a.1 := by
  apply eq_of_dist_eq_zero
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) dist_nonneg
  rw [zero_add]
  set δ := min (ε / 2) (ρ - dist a.1 p)
  have hδ : 0 < δ := lt_min (half_pos hε) (sub_pos.mpr (Metric.mem_ball.mp a.2))
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := Metric.mem_closure_iff.mp ((PathCompletion.denseRange_ofPt D) a.1) δ hδ
  have hx_ball : PathCompletion.ofPt x ∈ Metric.ball p ρ := by
    rw [Metric.mem_ball]
    have h1 : dist (PathCompletion.ofPt x) a.1 < δ := by rwa [dist_comm]
    linarith [dist_triangle (PathCompletion.ofPt x) a.1 p, min_le_right (ε / 2) (ρ - dist a.1 p)]
  have hd1 : dist (e a).1 x.val = dist a.1 (PathCompletion.ofPt x) := by
    have := he_isom a ⟨PathCompletion.ofPt x, hx_ball⟩
    rw [he_ofPt x hx_ball] at this; exact this.symm
  have hd2 : dist x.val (PathCompletion.proj D a.1) ≤ dist (PathCompletion.ofPt x) a.1 := by
    have := PathCompletion.dist_proj_le (PathCompletion.ofPt x) a.1
    rwa [PathCompletion.proj_ofPt] at this
  calc dist (e a).1 (PathCompletion.proj D a.1)
      ≤ dist (e a).1 x.val + dist x.val (PathCompletion.proj D a.1) := dist_triangle _ _ _
    _ ≤ dist a.1 (PathCompletion.ofPt x) + dist (PathCompletion.ofPt x) a.1 := add_le_add hd1.le hd2
    _ = 2 * dist a.1 (PathCompletion.ofPt x) := by rw [dist_comm (PathCompletion.ofPt x) a.1]; ring
    _ ≤ 2 * δ := by linarith
    _ ≤ ε := by linarith [min_le_left (ε / 2) (ρ - dist a.1 p)]

/-- The spherical singular locus `bdry D \ { p | IsSphRegBdryPt D p }` is closed in `PathCompletion D`! -/
lemma isClosed_sphSing : ∀ {k : ℕ} (D : ProperSphericalDomain (k + 1)),
    IsClosed (PathCompletion.bdry D.toOpenDomain \ { p | IsSphRegBdryPt D p })
  | 0, D => by
      have : PathCompletion.bdry D.toOpenDomain \ { p | IsSphRegBdryPt D p } = ∅ := by
        ext p; simp [IsSphRegBdryPt]
      rw [this]; exact isClosed_empty
  | m + 1, D => by
      rw [← isOpen_compl_iff]
      rw [Metric.isOpen_iff]
      intro p hp
      by_cases hpB : p ∈ PathCompletion.bdry D.toOpenDomain
      · have hpReg : IsSphRegBdryPt D p := by
          by_contra hnr; exact hp ⟨hpB, hnr⟩
        rcases hpReg with ⟨_, ρ, hρ, hρ_lt, n, hn, hnp, e, he_center, he_isom, he_B, he_ofPt⟩
        refine ⟨ρ / 2, half_pos hρ, fun q hq => ?_⟩
        by_cases hqB : q ∈ PathCompletion.bdry D.toOpenDomain
        · intro hmem; apply hmem.2
          have hq_ball : q ∈ Metric.ball p ρ := Metric.ball_subset_ball (half_le_self hρ.le) hq
          have hq_proj : (e ⟨q, hq_ball⟩).1 = (PathCompletion.proj D.toOpenDomain q).toSphere :=
            sphHalfBall_eq_proj e he_isom he_ofPt ⟨q, hq_ball⟩
          have hnq : ⟪n, (PathCompletion.proj D.toOpenDomain q).toSphere.1⟫_ℝ = 0 := by
            rw [← hq_proj]; exact (he_B ⟨q, hq_ball⟩).mp hqB
          have hsub_ball : Metric.ball q (ρ / 2) ⊆ Metric.ball p ρ := fun z hz => by
            rw [Metric.mem_ball] at hz hq ⊢; linarith [dist_triangle z q p]
          let e_q : Metric.ball q (ρ / 2) ≃
              { u : Metric.sphere (0 : EuclideanVec (m + 3)) 1 //
                  sphericalArcDist u (PathCompletion.proj D.toOpenDomain q).toSphere < ρ / 2 ∧
                  ⟪n, u.1⟫_ℝ ≤ 0 } :=
            { toFun := fun a =>
                let a' : Metric.ball p ρ := ⟨a.1, hsub_ball a.2⟩
                ⟨(e a').1, by
                  have h1 := he_isom a' ⟨q, hq_ball⟩
                  rw [hq_proj] at h1; rw [← h1]; exact Metric.mem_ball.mp a.2, (e a').2.2⟩
              invFun := fun u =>
                have hu_p : sphericalArcDist u.1 (PathCompletion.proj D.toOpenDomain p).toSphere < ρ := by
                  have h1 := hd_sphericalArcDist_triangle u.1 (PathCompletion.proj D.toOpenDomain q).toSphere
                    (PathCompletion.proj D.toOpenDomain p).toSphere
                  have hqp : sphericalArcDist (PathCompletion.proj D.toOpenDomain q).toSphere
                      (PathCompletion.proj D.toOpenDomain p).toSphere < ρ / 2 := by
                    have := he_isom ⟨q, hq_ball⟩ ⟨p, Metric.mem_ball_self hρ⟩
                    rw [hq_proj, he_center] at this; rw [← this]; exact Metric.mem_ball.mp hq
                  linarith [u.2.1]
                let a' := e.symm ⟨u.1, hu_p, u.2.2⟩
                ⟨a'.1, by
                  rw [Metric.mem_ball]
                  have h1 := he_isom a' ⟨q, hq_ball⟩
                  have ha_eq : (e a').1 = u.1 := congrArg Subtype.val (e.apply_symm_apply ⟨u.1, hu_p, u.2.2⟩)
                  rw [h1, ha_eq, hq_proj]; exact u.2.1⟩
              left_inv := fun a => by
                apply Subtype.ext; dsimp only
                exact congrArg Subtype.val ((e.symm_apply_eq).mpr (Subtype.ext rfl))
              right_inv := fun u => by
                apply Subtype.ext; dsimp only
                simp only [Subtype.coe_eta, Equiv.apply_symm_apply] }
          refine ⟨hqB, ρ / 2, half_pos hρ, lt_trans (half_lt_self hρ) hρ_lt, n, hn, hnq, e_q,
            hq_proj, fun a b => he_isom ⟨a.1, hsub_ball a.2⟩ ⟨b.1, hsub_ball b.2⟩,
            fun a => he_B ⟨a.1, hsub_ball a.2⟩,
            fun x hx => he_ofPt x (hsub_ball hx)⟩
        · exact fun hmem => hqB hmem.1
      · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (PathCompletion.isClosed_bdry D.toOpenDomain).isOpen_compl p hpB
        exact ⟨r, hr, fun q hq hmem => hball hq hmem.1⟩

/-- The Euclidean singular locus `bdry D \ { p | IsEuclidRegBdryPt D p }` is closed in `PathCompletion D`! -/
lemma isClosed_euclidSing {k : ℕ} (D : OpenDomain (euclidAmbient (k + 2))) :
    IsClosed (PathCompletion.bdry D \ { p | IsEuclidRegBdryPt D p }) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro p hp
  by_cases hpB : p ∈ PathCompletion.bdry D
  · have hpReg : IsEuclidRegBdryPt D p := by by_contra hnr; exact hp ⟨hpB, hnr⟩
    rcases hpReg with ⟨_, ρ, hρ, n, hn, e, he_center, he_isom, he_B, he_ofPt⟩
    refine ⟨ρ / 2, half_pos hρ, fun q hq => ?_⟩
    by_cases hqB : q ∈ PathCompletion.bdry D
    · intro hmem; apply hmem.2
      have hq_ball : q ∈ Metric.ball p ρ := Metric.ball_subset_ball (half_le_self hρ.le) hq
      have hq_proj : (e ⟨q, hq_ball⟩).1 = PathCompletion.proj D q :=
        euclidHalfBall_eq_proj e he_isom he_ofPt ⟨q, hq_ball⟩
      have hnq : ⟪n, PathCompletion.proj D q - PathCompletion.proj D p⟫_ℝ = 0 := by
        rw [← hq_proj]; exact (he_B ⟨q, hq_ball⟩).mp hqB
      have hshift : ∀ y : EuclideanVec (k + 2),
          ⟪n, y - PathCompletion.proj D q⟫_ℝ = ⟪n, y - PathCompletion.proj D p⟫_ℝ := fun y => by
        have hsub : y - PathCompletion.proj D p = (y - PathCompletion.proj D q) +
            (PathCompletion.proj D q - PathCompletion.proj D p) := by abel
        rw [hsub, inner_add_right, hnq, add_zero]
      have hsub_ball : Metric.ball q (ρ / 2) ⊆ Metric.ball p ρ := fun z hz => by
        rw [Metric.mem_ball] at hz hq ⊢; linarith [dist_triangle z q p]
      let e_q : Metric.ball q (ρ / 2) ≃
          { y : EuclideanVec (k + 2) //
              dist y (PathCompletion.proj D q) < ρ / 2 ∧
              ⟪n, y - PathCompletion.proj D q⟫_ℝ ≤ 0 } :=
        { toFun := fun a =>
            let a' : Metric.ball p ρ := ⟨a.1, hsub_ball a.2⟩
            ⟨(e a').1, by
              have h1 := he_isom a' ⟨q, hq_ball⟩
              rw [hq_proj] at h1; rw [← h1]; exact Metric.mem_ball.mp a.2,
              by rw [hshift]; exact (e a').2.2⟩
          invFun := fun y =>
            have hy_p : dist y.1 (PathCompletion.proj D p) < ρ := by
              have hqp : dist (PathCompletion.proj D q) (PathCompletion.proj D p) < ρ / 2 := by
                have := he_isom ⟨q, hq_ball⟩ ⟨p, Metric.mem_ball_self hρ⟩
                rw [hq_proj, he_center] at this; rw [← this]; exact Metric.mem_ball.mp hq
              linarith [dist_triangle y.1 (PathCompletion.proj D q) (PathCompletion.proj D p), y.2.1]
            let a' := e.symm ⟨y.1, hy_p, by rw [← hshift]; exact y.2.2⟩
            ⟨a'.1, by
              rw [Metric.mem_ball]
              have h1 := he_isom a' ⟨q, hq_ball⟩
              have ha_eq : (e a').1 = y.1 := congrArg Subtype.val (e.apply_symm_apply _)
              rw [h1, ha_eq, hq_proj]; exact y.2.1⟩
          left_inv := fun a => by
            apply Subtype.ext; dsimp only
            exact congrArg Subtype.val ((e.symm_apply_eq).mpr (Subtype.ext rfl))
          right_inv := fun y => by
            apply Subtype.ext; dsimp only
            simp only [Subtype.coe_eta, Equiv.apply_symm_apply] }
      refine ⟨hqB, ρ / 2, half_pos hρ, n, hn, e_q, hq_proj,
        fun a b => he_isom ⟨a.1, hsub_ball a.2⟩ ⟨b.1, hsub_ball b.2⟩,
        fun a => by rw [hshift]; exact he_B ⟨a.1, hsub_ball a.2⟩,
        fun x hx => he_ofPt x (hsub_ball hx)⟩
    · exact fun hmem => hqB hmem.1
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (PathCompletion.isClosed_bdry D).isOpen_compl p hpB
    exact ⟨r, hr, fun q hq hmem => hball hq hmem.1⟩

/-- Every `IsSphRegBdryPt` (`k ≥ 2`) can be approached from `U` by a short curve inside `U ∪ {p}`,
    yielding `IsRegularLengthSpace (PathCompletion D) (bdry D \ B_reg)`! -/
theorem isRegularLengthSpace_diff_sphReg {m : ℕ} (D : ProperSphericalDomain (m + 2)) :
    IsRegularLengthSpace (PathCompletion D.toOpenDomain)
      (PathCompletion.bdry D.toOpenDomain \ { p | IsSphRegBdryPt D p }) := by
  refine PathCompletion.isRegularLengthSpace_diff_reg D.toOpenDomain fun p hp ε hε => ?_
  rcases hp with ⟨hpB, ρ, hρ, hρ_lt, n, hn, hnp, e, he_center, he_isom, he_B, _⟩
  set δ := min (ρ / 2) (ε / 2)
  have hδ : 0 < δ := lt_min (half_pos hρ) (half_pos hε)
  have hδ_lt_ρ : δ < ρ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hρ)
  have hδ_lt_ε : δ < ε := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε)
  let x₀ := (PathCompletion.proj D.toOpenDomain p).toSphere
  have hx₀1 : ⟪x₀.1, x₀.1⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp x₀.2]; norm_num
  have hn1 : ⟪n, n⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
  have hnx₀ : ⟪n, x₀.1⟫_ℝ = 0 := hnp
  have hx₀n : ⟪x₀.1, n⟫_ℝ = 0 := by rw [real_inner_comm]; exact hnx₀
  -- Radial geodesic arc `t ↦ cos(t δ) • x₀ - sin(t δ) • n` in the half-ball!
  let arc : Set.Icc (0 : ℝ) 1 →
      { u : Metric.sphere (0 : EuclideanVec (m + 3)) 1 // sphericalArcDist u x₀ < ρ ∧ ⟪n, u.1⟫_ℝ ≤ 0 } :=
    fun t =>
      have htδ0 : 0 ≤ (t : ℝ) * δ := mul_nonneg t.2.1 hδ.le
      have htδ_le : (t : ℝ) * δ ≤ δ := mul_le_of_le_one_left hδ.le t.2.2
      have hsin_nn : 0 ≤ Real.sin ((t : ℝ) * δ) :=
        Real.sin_nonneg_of_nonneg_of_le_pi htδ0 (by linarith [hδ_lt_ρ, hρ_lt])
      let u : Metric.sphere (0 : EuclideanVec (m + 3)) 1 :=
        ⟨Real.cos ((t : ℝ) * δ) • x₀.1 - Real.sin ((t : ℝ) * δ) • n, by
          rw [mem_sphere_zero_iff_norm]
          have hsq : ‖Real.cos ((t : ℝ) * δ) • x₀.1 - Real.sin ((t : ℝ) * δ) • n‖ ^ 2 = 1 := by
            rw [← real_inner_self_eq_norm_sq]
            simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
              RCLike.conj_to_real, hx₀1, hn1, hnx₀, hx₀n]
            nlinarith [Real.sin_sq_add_cos_sq ((t : ℝ) * δ)]
          nlinarith [norm_nonneg (Real.cos ((t : ℝ) * δ) • x₀.1 - Real.sin ((t : ℝ) * δ) • n)]⟩
      have hd_u : sphericalArcDist u x₀ = (t : ℝ) * δ := by
        unfold sphericalArcDist
        have hin : ⟪u.1, x₀.1⟫_ℝ = Real.cos ((t : ℝ) * δ) := by
          simp [u, inner_sub_left, inner_smul_left, hnx₀]
        rw [hin, Real.arccos_cos htδ0 (by linarith [hδ_lt_ρ, hρ_lt])]
      have hnu : ⟪n, u.1⟫_ℝ = -Real.sin ((t : ℝ) * δ) := by
        simp [u, inner_sub_right, inner_smul_right, hnx₀, hn]
      ⟨u, hd_u ▸ lt_of_le_of_lt htδ_le hδ_lt_ρ, by linarith⟩
  have harc_dist : ∀ s t : Set.Icc (0 : ℝ) 1,
      sphericalArcDist (arc s).1 (arc t).1 = |(s : ℝ) - (t : ℝ)| * δ := fun s t => by
    unfold sphericalArcDist
    have hin : ⟪(arc s).1.1, (arc t).1.1⟫_ℝ = Real.cos (((s : ℝ) - (t : ℝ)) * δ) := by
      simp only [arc, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, hx₀1, hn1, hnx₀, hx₀n, sub_mul, Real.cos_sub]; ring
    rw [hin, ← Real.cos_abs, abs_mul, abs_of_pos hδ]
    exact Real.arccos_cos (mul_nonneg (abs_nonneg _) hδ.le) (by
      have habs : |(s : ℝ) - (t : ℝ)| ≤ 1 := by rw [abs_le]; constructor <;> linarith [s.2.1, s.2.2, t.2.1, t.2.2]
      nlinarith [hδ_lt_ρ, hρ_lt, Real.pi_pos])
  -- Endpoint `arc 1` is NOT in `bdry D` (since `⟪n, (arc 1).1⟫ = -sin δ < 0`), so it is `ofPt x`!
  have h1_notB : (e.symm (arc 1)).1 ∉ PathCompletion.bdry D.toOpenDomain := by
    intro hB
    have h0 := (he_B (e.symm (arc 1))).mp hB
    rw [e.apply_symm_apply] at h0
    have hsin_pos : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith [hδ_lt_ρ, hρ_lt])
    have hnu : ⟪n, (arc 1).1.1⟫_ℝ = -Real.sin δ := by simp [arc, inner_sub_right, inner_smul_right, hnx₀, hn]
    linarith
  obtain ⟨x, hx_eq⟩ : (e.symm (arc 1)).1 ∈ Set.range (PathCompletion.ofPt : PathMetric D.toOpenDomain → _) := by
    simpa [PathCompletion.bdry] using h1_notB
  have harc_notSig : ∀ t : Set.Icc (0 : ℝ) 1,
      (e.symm (arc t)).1 ∉ PathCompletion.bdry D.toOpenDomain \ { q | IsSphRegBdryPt D q } := by
    intro t ⟨hB, hnr⟩
    by_cases ht0 : (t : ℝ) = 0
    · have ht_eq : t = 0 := Subtype.ext ht0
      have h0_eq : (e.symm (arc 0)).1 = p := by
        have ha0 : arc 0 = e ⟨p, Metric.mem_ball_self hρ⟩ := Subtype.ext (by
          apply Subtype.ext; simp [arc, x₀, he_center])
        rw [ha0, e.symm_apply_apply]
      rw [ht_eq, h0_eq] at hnr
      exact hnr ⟨hpB, ρ, hρ, hρ_lt, n, hn, hnp, e, he_center, he_isom, he_B, ‹_›⟩
    · have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
      have h0 := (he_B (e.symm (arc t))).mp hB
      rw [e.apply_symm_apply] at h0
      have hsin_pos : 0 < Real.sin ((t : ℝ) * δ) :=
        Real.sin_pos_of_pos_of_lt_pi (mul_pos ht_pos hδ) (by nlinarith [t.2.2, hδ_lt_ρ, hρ_lt])
      have hnu : ⟪n, (arc t).1.1⟫_ℝ = -Real.sin ((t : ℝ) * δ) := by
        simp [arc, inner_sub_right, inner_smul_right, hnx₀, hn]
      linarith
  have hdist_arc : ∀ s t : Set.Icc (0 : ℝ) 1,
      dist (e.symm (arc s)).1 (e.symm (arc t)).1 = |(s : ℝ) - (t : ℝ)| * δ := fun s t => by
    rw [he_isom, e.apply_symm_apply, e.apply_symm_apply]; exact harc_dist s t
  have hcont_arc : Continuous (fun t : Set.Icc (0 : ℝ) 1 => (e.symm (arc t)).1) := by
    rw [Metric.continuous_iff]
    intro s η hη
    refine ⟨η / δ, div_pos hη hδ, fun t ht => ?_⟩
    rw [hdist_arc]
    rw [Subtype.dist_eq, Real.dist_eq] at ht
    calc |(t : ℝ) - (s : ℝ)| * δ < (η / δ) * δ := mul_lt_mul_of_pos_right ht hδ
      _ = η := div_mul_cancel₀ η hδ.ne'
  let γ : Path (⟨p, fun h => h.2 ⟨hpB, ρ, hρ, hρ_lt, n, hn, hnp, e, he_center, he_isom, he_B, ‹_›⟩⟩ :
        { z : PathCompletion D.toOpenDomain // z ∉ PathCompletion.bdry D.toOpenDomain \ { q | IsSphRegBdryPt D q } })
      ⟨PathCompletion.ofPt x, fun h => h.1 ⟨x, rfl⟩⟩ :=
    { toFun := fun t => ⟨(e.symm (arc t)).1, harc_notSig t⟩
      continuous_toFun := hcont_arc.subtype_mk _
      source' := Subtype.ext (by
        have ha0 : arc 0 = e ⟨p, Metric.mem_ball_self hρ⟩ := Subtype.ext (by apply Subtype.ext; simp [arc, x₀, he_center])
        change (e.symm (arc 0)).1 = p; rw [ha0, e.symm_apply_apply])
      target' := Subtype.ext hx_eq.symm }
  refine ⟨x, γ, ?_, ?_⟩
  · have hvar : eVariationOn (fun t : ℝ => (γ.extend t).1) (Icc 0 1) ≤ ENNReal.ofReal δ := by
      rw [eVariationOn]
      refine iSup_le fun ⟨N, u, hu_mono, hu_mem⟩ => ?_
      have hterm : ∀ i ∈ Finset.range N,
          edist (γ.extend (u (i + 1))).1 (γ.extend (u i)).1 = ENNReal.ofReal ((u (i + 1) - u i) * δ) := by
        intro i _
        rw [γ.extend_extends' ⟨u (i + 1), hu_mem (i + 1)⟩, γ.extend_extends' ⟨u i, hu_mem i⟩,
          edist_dist]
        change ENNReal.ofReal (dist (e.symm (arc ⟨u (i + 1), hu_mem (i + 1)⟩)).1
          (e.symm (arc ⟨u i, hu_mem i⟩)).1) = _
        rw [hdist_arc, abs_of_nonneg (sub_nonneg.mpr (hu_mono (Nat.le_succ i)))]
      rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg (fun i _ =>
        mul_nonneg (sub_nonneg.mpr (hu_mono (Nat.le_succ i))) hδ.le)]
      apply ENNReal.ofReal_le_ofReal
      rw [← Finset.sum_mul, Finset.sum_range_sub u N]
      have h1 : u N - u 0 ≤ 1 := by linarith [(hu_mem N).2, (hu_mem 0).1]
      nlinarith
    exact lt_of_le_of_lt hvar ((ENNReal.ofReal_lt_ofReal_iff hε).mpr hδ_lt_ε)
  · have ha0 : (e.symm (arc 0)).1 = p := by
      have : arc 0 = e ⟨p, Metric.mem_ball_self hρ⟩ := Subtype.ext (by apply Subtype.ext; simp [arc, x₀, he_center])
      rw [this, e.symm_apply_apply]
    calc dist p (PathCompletion.ofPt x)
        = dist (e.symm (arc 0)).1 (e.symm (arc 1)).1 := by rw [ha0, hx_eq]
      _ < ε := by rw [hdist_arc]; simp [hδ_lt_ε]

/-- Euclidean analogue: `IsRegularLengthSpace (PathCompletion D) (bdry D \ { p | IsEuclidRegBdryPt D p })`! -/
theorem isRegularLengthSpace_diff_euclidReg {k : ℕ} (D : OpenDomain (euclidAmbient (k + 2))) :
    IsRegularLengthSpace (PathCompletion D) (PathCompletion.bdry D \ { p | IsEuclidRegBdryPt D p }) := by
  refine PathCompletion.isRegularLengthSpace_diff_reg D fun p hp ε hε => ?_
  rcases hp with ⟨hpB, ρ, hρ, n, hn, e, he_center, he_isom, he_B, he_ofPt⟩
  set δ := min (ρ / 2) (ε / 2)
  have hδ : 0 < δ := lt_min (half_pos hρ) (half_pos hε)
  have hδ_lt_ρ : δ < ρ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hρ)
  have hδ_lt_ε : δ < ε := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε)
  let x₀ := PathCompletion.proj D p
  have hn1 : ⟪n, n⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
  let seg : Set.Icc (0 : ℝ) 1 →
      { y : EuclideanVec (k + 2) // dist y x₀ < ρ ∧ ⟪n, y - x₀⟫_ℝ ≤ 0 } := fun t =>
    ⟨x₀ - ((t : ℝ) * δ) • n, by
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg (mul_nonneg t.2.1 hδ.le), hn, mul_one]
      exact lt_of_le_of_lt (mul_le_of_le_one_left hδ.le t.2.2) hδ_lt_ρ, by
      rw [sub_sub_cancel_left, inner_neg_right, inner_smul_right, hn1, mul_one]
      linarith [mul_nonneg t.2.1 hδ.le]⟩
  have hseg_dist : ∀ s t : Set.Icc (0 : ℝ) 1, dist (seg s).1 (seg t).1 = |(s : ℝ) - (t : ℝ)| * δ := fun s t => by
    rw [dist_eq_norm]
    have hsub : (seg s).1 - (seg t).1 = (-(((s : ℝ) - (t : ℝ)) * δ)) • n := by
      simp only [seg]; module
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos hδ, hn, mul_one]
  have h1_notB : (e.symm (seg 1)).1 ∉ PathCompletion.bdry D := by
    intro hB
    have h0 := (he_B (e.symm (seg 1))).mp hB
    rw [e.apply_symm_apply] at h0
    simp only [seg, x₀, Set.Icc.coe_one, one_mul, sub_sub_cancel_left, inner_neg_right, inner_smul_right,
      hn1, mul_one] at h0
    linarith
  obtain ⟨x, hx_eq⟩ : (e.symm (seg 1)).1 ∈ Set.range (PathCompletion.ofPt : PathMetric D → _) := by
    simpa [PathCompletion.bdry] using h1_notB
  have hseg_notSig : ∀ t : Set.Icc (0 : ℝ) 1,
      (e.symm (seg t)).1 ∉ PathCompletion.bdry D \ { q | IsEuclidRegBdryPt D q } := by
    intro t ⟨hB, hnr⟩
    by_cases ht0 : (t : ℝ) = 0
    · have ht_eq : t = 0 := Subtype.ext ht0
      have h0_eq : (e.symm (seg 0)).1 = p := by
        have hs0 : seg 0 = e ⟨p, Metric.mem_ball_self hρ⟩ := Subtype.ext (by simp [seg, x₀, he_center])
        rw [hs0, e.symm_apply_apply]
      rw [ht_eq, h0_eq] at hnr
      exact hnr ⟨hpB, ρ, hρ, n, hn, e, he_center, he_isom, he_B, he_ofPt⟩
    · have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
      have h0 := (he_B (e.symm (seg t))).mp hB
      rw [e.apply_symm_apply] at h0
      simp only [seg, x₀, sub_sub_cancel_left, inner_neg_right, inner_smul_right, hn1, mul_one] at h0
      nlinarith
  have hdist_seg : ∀ s t : Set.Icc (0 : ℝ) 1,
      dist (e.symm (seg s)).1 (e.symm (seg t)).1 = |(s : ℝ) - (t : ℝ)| * δ := fun s t => by
    rw [he_isom, e.apply_symm_apply, e.apply_symm_apply]; exact hseg_dist s t
  have hcont_seg : Continuous (fun t : Set.Icc (0 : ℝ) 1 => (e.symm (seg t)).1) := by
    rw [Metric.continuous_iff]
    intro s η hη
    refine ⟨η / δ, div_pos hη hδ, fun t ht => ?_⟩
    rw [hdist_seg]
    rw [Subtype.dist_eq, Real.dist_eq] at ht
    calc |(t : ℝ) - (s : ℝ)| * δ < (η / δ) * δ := mul_lt_mul_of_pos_right ht hδ
      _ = η := div_mul_cancel₀ η hδ.ne'
  let γ : Path (⟨p, fun h => h.2 ⟨hpB, ρ, hρ, n, hn, e, he_center, he_isom, he_B, he_ofPt⟩⟩ :
        { z : PathCompletion D // z ∉ PathCompletion.bdry D \ { q | IsEuclidRegBdryPt D q } })
      ⟨PathCompletion.ofPt x, fun h => h.1 ⟨x, rfl⟩⟩ :=
    { toFun := fun t => ⟨(e.symm (seg t)).1, hseg_notSig t⟩
      continuous_toFun := hcont_seg.subtype_mk _
      source' := Subtype.ext (by
        have hs0 : seg 0 = e ⟨p, Metric.mem_ball_self hρ⟩ := Subtype.ext (by simp [seg, x₀, he_center])
        change (e.symm (seg 0)).1 = p; rw [hs0, e.symm_apply_apply])
      target' := Subtype.ext hx_eq.symm }
  refine ⟨x, γ, ?_, ?_⟩
  · have hvar : eVariationOn (fun t : ℝ => (γ.extend t).1) (Icc 0 1) ≤ ENNReal.ofReal δ := by
      rw [eVariationOn]
      refine iSup_le fun ⟨N, u, hu_mono, hu_mem⟩ => ?_
      have hterm : ∀ i ∈ Finset.range N,
          edist (γ.extend (u (i + 1))).1 (γ.extend (u i)).1 = ENNReal.ofReal ((u (i + 1) - u i) * δ) := by
        intro i _
        rw [γ.extend_extends' ⟨u (i + 1), hu_mem (i + 1)⟩, γ.extend_extends' ⟨u i, hu_mem i⟩, edist_dist]
        change ENNReal.ofReal (dist (e.symm (seg ⟨u (i + 1), hu_mem (i + 1)⟩)).1
          (e.symm (seg ⟨u i, hu_mem i⟩)).1) = _
        rw [hdist_seg, abs_of_nonneg (sub_nonneg.mpr (hu_mono (Nat.le_succ i)))]
      rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg (fun i _ =>
        mul_nonneg (sub_nonneg.mpr (hu_mono (Nat.le_succ i))) hδ.le)]
      apply ENNReal.ofReal_le_ofReal
      rw [← Finset.sum_mul, Finset.sum_range_sub u N]
      have h1 : u N - u 0 ≤ 1 := by linarith [(hu_mem N).2, (hu_mem 0).1]
      nlinarith
    exact lt_of_le_of_lt hvar ((ENNReal.ofReal_lt_ofReal_iff hε).mpr hδ_lt_ε)
  · have ha0 : (e.symm (seg 0)).1 = p := by
      have : seg 0 = e ⟨p, Metric.mem_ball_self hρ⟩ := Subtype.ext (by simp [seg, x₀, he_center])
      rw [this, e.symm_apply_apply]
    calc dist p (PathCompletion.ofPt x)
        = dist (e.symm (seg 0)).1 (e.symm (seg 1)).1 := by rw [ha0, hx_eq]
      _ < ε := by rw [hdist_seg]; simp [hδ_lt_ε]

end RegBdryDefs

/-! ## Section 3: Half-Ball Extraction from Local Open-Halfspace Geometry & Cone Compatibility -/

section ConeRegCompatibility

/-- **Helper (Spherical half-ball completion isometry):**
    If `p ∈ bdry D` (`D : ProperSphericalDomain (m + 2)`), `x₀ = proj p`, `‖n‖ = 1`, `⟪n, x₀⟫ = 0`,
    and `r₀ ∈ (0, π / 4)` satisfies that inside `Metric.ball p r₀`, `proj` maps
    `range ofPt ∩ ball p r₀` BIJECTIVELY onto `{ u ∈ S^{m+2} | dist u x₀ < r₀ ∧ ⟪n, u⟫ < 0 }`
    with `dist (ofPt x) (ofPt y) = dist x.val y.val` (from spherical convexity of the open half-ball!),
    then `IsSphRegBdryPt D p` holds with radius `r₀` and normal `n`! -/
lemma isSphRegBdryPt_of_local_halfBall {m : ℕ} (D : ProperSphericalDomain (m + 2))
    {p : PathCompletion D.toOpenDomain} (hpB : p ∈ PathCompletion.bdry D.toOpenDomain)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀_lt : r₀ < Real.pi / 4)
    {n : EuclideanVec (m + 3)} (hn : ‖n‖ = 1)
    (hnx₀ : ⟪n, (PathCompletion.proj D.toOpenDomain p).toSphere.1⟫_ℝ = 0)
    (hmem_open : ∀ u : ArcSphere (m + 2),
      dist u (PathCompletion.proj D.toOpenDomain p) < r₀ → ⟪n, u.toSphere.1⟫_ℝ < 0 →
      ∃ x : PathMetric D.toOpenDomain, x.val = u ∧ PathCompletion.ofPt x ∈ Metric.ball p r₀)
    (hsub_half : ∀ x : PathMetric D.toOpenDomain, PathCompletion.ofPt x ∈ Metric.ball p r₀ →
      ⟪n, x.val.toSphere.1⟫_ℝ < 0)
    (hisom_U : ∀ x y : PathMetric D.toOpenDomain,
      PathCompletion.ofPt x ∈ Metric.ball p r₀ → PathCompletion.ofPt y ∈ Metric.ball p r₀ →
      dist x y = dist x.val y.val) :
    IsSphRegBdryPt D p := by
  let x₀ := PathCompletion.proj D.toOpenDomain p
  let H : Set (ArcSphere (m + 2)) := { u | dist u x₀ < r₀ ∧ ⟪n, u.toSphere.1⟫_ℝ ≤ 0 }
  let H_open : Set (ArcSphere (m + 2)) := { u | dist u x₀ < r₀ ∧ ⟪n, u.toSphere.1⟫_ℝ < 0 }
  -- Every `a ∈ ball p r₀` has `proj a ∈ H` and `dist a b = dist (proj a) (proj b)`!
  have hproj_H : ∀ a : Metric.ball p r₀, PathCompletion.proj D.toOpenDomain a.1 ∈ H := by
    intro a
    refine ⟨?_, ?_⟩
    · exact lt_of_le_of_lt (PathCompletion.dist_proj_le a.1 p) (Metric.mem_ball.mp a.2)
    · -- Limit of `ofPt x_k → a.1` with `⟪n, x_k⟫ < 0`:
      by_contra hgt; push Not at hgt
      set δ := min (r₀ - dist a.1 p) (⟪n, (PathCompletion.proj D.toOpenDomain a.1).toSphere.1⟫_ℝ / 2)
      have hδ : 0 < δ := lt_min (sub_pos.mpr (Metric.mem_ball.mp a.2)) (half_pos hgt)
      obtain ⟨_, ⟨x, rfl⟩, hx⟩ := Metric.mem_closure_iff.mp ((PathCompletion.denseRange_ofPt D.toOpenDomain) a.1) δ hδ
      have hx_ball : PathCompletion.ofPt x ∈ Metric.ball p r₀ := by
        rw [Metric.mem_ball]; rw [dist_comm] at hx
        linarith [dist_triangle (PathCompletion.ofPt x) a.1 p, show δ ≤ r₀ - dist a.1 p from min_le_left _ _]
      have hneg := hsub_half x hx_ball
      have hdiff : |⟪n, x.val.toSphere.1 - (PathCompletion.proj D.toOpenDomain a.1).toSphere.1⟫_ℝ| < δ := by
        have hcs := abs_real_inner_le_norm n (x.val.toSphere.1 - (PathCompletion.proj D.toOpenDomain a.1).toSphere.1)
        rw [hn, one_mul] at hcs
        have h1 : ‖x.val.toSphere.1 - (PathCompletion.proj D.toOpenDomain a.1).toSphere.1‖ ≤
            dist x.val (PathCompletion.proj D.toOpenDomain a.1) := hd_euclidean_norm_le_sphericalArcDist _ _
        have h2 : dist x.val (PathCompletion.proj D.toOpenDomain a.1) ≤ dist (PathCompletion.ofPt x) a.1 := by
          simpa [PathCompletion.proj_ofPt] using PathCompletion.dist_proj_le (PathCompletion.ofPt x) a.1
        rw [dist_comm] at hx
        exact lt_of_le_of_lt ((hcs.trans h1).trans h2) hx
      rw [inner_sub_right] at hdiff
      linarith [(abs_lt.mp hdiff).1, min_le_right (r₀ - dist a.1 p) (⟪n, (PathCompletion.proj D.toOpenDomain a.1).toSphere.1⟫_ℝ / 2)]
  have hisom_all : ∀ a b : Metric.ball p r₀,
      dist a.1 b.1 = dist (PathCompletion.proj D.toOpenDomain a.1) (PathCompletion.proj D.toOpenDomain b.1) := by
    intro a b
    apply le_antisymm _ (PathCompletion.dist_proj_le a.1 b.1)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set δ := min (min (ε / 4) (r₀ - dist a.1 p)) (r₀ - dist b.1 p)
    have hδ : 0 < δ := lt_min (lt_min (by positivity) (sub_pos.mpr (Metric.mem_ball.mp a.2)))
      (sub_pos.mpr (Metric.mem_ball.mp b.2))
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := Metric.mem_closure_iff.mp ((PathCompletion.denseRange_ofPt D.toOpenDomain) a.1) δ hδ
    obtain ⟨_, ⟨y, rfl⟩, hy⟩ := Metric.mem_closure_iff.mp ((PathCompletion.denseRange_ofPt D.toOpenDomain) b.1) δ hδ
    have hx_ball : PathCompletion.ofPt x ∈ Metric.ball p r₀ := by
      rw [Metric.mem_ball]; have := dist_triangle (PathCompletion.ofPt x) a.1 p
      rw [dist_comm (PathCompletion.ofPt x) a.1] at this
      linarith [show δ ≤ r₀ - dist a.1 p from (min_le_left _ _).trans (min_le_right _ _)]
    have hy_ball : PathCompletion.ofPt y ∈ Metric.ball p r₀ := by
      rw [Metric.mem_ball]; have := dist_triangle (PathCompletion.ofPt y) b.1 p
      rw [dist_comm (PathCompletion.ofPt y) b.1] at this
      linarith [min_le_right (min (ε / 4) (r₀ - dist a.1 p)) (r₀ - dist b.1 p)]
    have hxy : dist (PathCompletion.ofPt x) (PathCompletion.ofPt y) = dist x.val y.val := by
      rw [(PathCompletion.isometry_ofPt D.toOpenDomain).dist_eq]; exact hisom_U x y hx_ball hy_ball
    have h1 := dist_triangle a.1 (PathCompletion.ofPt x) (PathCompletion.ofPt y)
    have h2 := dist_triangle a.1 (PathCompletion.ofPt y) b.1
    rw [dist_comm (PathCompletion.ofPt y) b.1] at h2
    have h3 : dist x.val y.val ≤ dist (PathCompletion.proj D.toOpenDomain a.1) (PathCompletion.proj D.toOpenDomain b.1) + 2 * δ := by
      have ha' := PathCompletion.dist_proj_le a.1 (PathCompletion.ofPt x)
      have hb' := PathCompletion.dist_proj_le b.1 (PathCompletion.ofPt y)
      rw [PathCompletion.proj_ofPt] at ha' hb'
      have ht1 := dist_triangle x.val (PathCompletion.proj D.toOpenDomain a.1) (PathCompletion.proj D.toOpenDomain b.1)
      have ht2 := dist_triangle x.val (PathCompletion.proj D.toOpenDomain b.1) y.val
      rw [dist_comm x.val (PathCompletion.proj D.toOpenDomain a.1)] at ht1
      linarith
    have hδε : δ ≤ ε / 4 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  -- Surjectivity onto `H`: every `u ∈ H` is approached by a Cauchy sequence in `H_open`, lifting to `ball p r₀`!
  have hsurj : ∀ u ∈ H, ∃ a : Metric.ball p r₀, PathCompletion.proj D.toOpenDomain a.1 = u := by
    intro u ⟨hu_dist, hu_le⟩
    rcases eq_or_lt_of_le hu_le with hu0 | hu_lt
    · -- Approach `u` along `t ↦ cos t • u - sin t • n` inside `H_open`!
      have hn1 : ⟪n, n⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
      have hu1 : ⟪u.toSphere.1, u.toSphere.1⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, u.norm_vec]; norm_num
      have hnu : ⟪n, u.toSphere.1⟫_ℝ = 0 := hu0
      have hun : ⟪u.toSphere.1, n⟫_ℝ = 0 := by rw [real_inner_comm]; exact hnu
      set gap := r₀ - dist u x₀
      have hgap : 0 < gap := sub_pos.mpr hu_dist
      let mkPt : ℕ → ArcSphere (m + 2) := fun k =>
        let tk := min (gap / 2) (1 / ((k : ℝ) + 2))
        ⟨⟨Real.cos tk • u.toSphere.1 - Real.sin tk • n, by
          rw [mem_sphere_zero_iff_norm]
          have hsq : ‖Real.cos tk • u.toSphere.1 - Real.sin tk • n‖ ^ 2 = 1 := by
            rw [← real_inner_self_eq_norm_sq]
            simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
              RCLike.conj_to_real, hu1, hn1, hnu, hun]
            nlinarith [Real.sin_sq_add_cos_sq tk]
          nlinarith [norm_nonneg (Real.cos tk • u.toSphere.1 - Real.sin tk • n)]⟩⟩
      have hmk_spec : ∀ k : ℕ, dist (mkPt k) u = min (gap / 2) (1 / ((k : ℝ) + 2)) ∧
          dist (mkPt k) x₀ < r₀ ∧ ⟪n, (mkPt k).toSphere.1⟫_ℝ < 0 := fun k => by
        set tk := min (gap / 2) (1 / ((k : ℝ) + 2))
        have htk0 : 0 < tk := lt_min (half_pos hgap) (by positivity)
        have htk_le : tk ≤ gap / 2 := min_le_left _ _
        have htk_pi : tk < Real.pi := by linarith [hr₀_lt, dist_nonneg (x := u) (y := x₀)]
        have hd_u : dist (mkPt k) u = tk := by
          change Real.arccos ⟪Real.cos tk • u.toSphere.1 - Real.sin tk • n, u.toSphere.1⟫_ℝ = tk
          simp only [inner_sub_left, inner_smul_left, RCLike.conj_to_real, hu1, hnu, mul_one, mul_zero, sub_zero]
          exact Real.arccos_cos htk0.le htk_pi.le
        have hd_x₀ : dist (mkPt k) x₀ < r₀ := by linarith [dist_triangle (mkPt k) u x₀]
        have hneg : ⟪n, (mkPt k).toSphere.1⟫_ℝ < 0 := by
          simp only [mkPt, inner_sub_right, inner_smul_right, hnu, hn1, mul_zero, zero_sub, mul_one]
          linarith [Real.sin_pos_of_pos_of_lt_pi htk0 htk_pi]
        exact ⟨hd_u, hd_x₀, hneg⟩
      have hex_lift : ∀ k : ℕ, ∃ x : PathMetric D.toOpenDomain,
          x.val = mkPt k ∧ PathCompletion.ofPt x ∈ Metric.ball p r₀ :=
        fun k => hmem_open (mkPt k) (hmk_spec k).2.1 (hmk_spec k).2.2
      choose seq hseq_val hseq_ball using hex_lift
      have hcauchy : CauchySeq (fun k => PathCompletion.ofPt (seq k)) := by
        rw [Metric.cauchySeq_iff]; intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
        refine ⟨N, fun i hi j hj => ?_⟩
        rw [(PathCompletion.isometry_ofPt D.toOpenDomain).dist_eq, hisom_U _ _ (hseq_ball i) (hseq_ball j),
          hseq_val i, hseq_val j]
        have htri := dist_triangle (mkPt i) u (mkPt j)
        rw [dist_comm u (mkPt j), (hmk_spec i).1, (hmk_spec j).1] at htri
        have hi1 : min (gap / 2) (1 / ((i : ℝ) + 2)) < ε / 2 := by
          refine lt_of_le_of_lt (min_le_right _ _) ?_
          rw [div_lt_iff₀ (by positivity : 0 < (i : ℝ) + 2)]
          have h1 := (div_lt_iff₀ hε).mp hN
          have h2 : (N : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
          nlinarith
        have hj1 : min (gap / 2) (1 / ((j : ℝ) + 2)) < ε / 2 := by
          refine lt_of_le_of_lt (min_le_right _ _) ?_
          rw [div_lt_iff₀ (by positivity : 0 < (j : ℝ) + 2)]
          have h1 := (div_lt_iff₀ hε).mp hN
          have h2 : (N : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
          nlinarith
        linarith
      obtain ⟨q, hq_tend⟩ := CompleteSpace.complete hcauchy
      have hq_proj : PathCompletion.proj D.toOpenDomain q = u := by
        have ht1 := ((PathCompletion.continuous_proj D.toOpenDomain).tendsto q).comp hq_tend
        have ht2 : Tendsto (fun k => PathCompletion.proj D.toOpenDomain (PathCompletion.ofPt (seq k))) atTop (𝓝 u) := by
          rw [Metric.tendsto_atTop]; intro ε hε
          obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
          refine ⟨N, fun k hk => ?_⟩
          rw [PathCompletion.proj_ofPt, hseq_val k, (hmk_spec k).1]
          refine lt_of_le_of_lt (min_le_right _ _) ?_
          rw [div_lt_iff₀ (by positivity : 0 < (k : ℝ) + 2)]
          have h1 := (div_lt_iff₀ hε).mp hN
          have h2 : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          nlinarith
        exact tendsto_nhds_unique ht1 ht2
      have hq_ball : q ∈ Metric.ball p r₀ := by
        rw [Metric.mem_ball]
        have hlim : Tendsto (fun k => dist (PathCompletion.ofPt (seq k)) p) atTop (𝓝 (dist q p)) :=
          ((continuous_id.dist continuous_const).tendsto q).comp hq_tend
        have hle_all : ∀ k, dist (PathCompletion.ofPt (seq k)) p ≤ dist u x₀ + gap / 2 := fun k => by
          rw [hisom_all ⟨PathCompletion.ofPt (seq k), hseq_ball k⟩ ⟨p, Metric.mem_ball_self hr₀⟩,
            PathCompletion.proj_ofPt, hseq_val k]
          have := dist_triangle (mkPt k) u x₀
          rw [(hmk_spec k).1] at this
          linarith [min_le_left (gap / 2) (1 / ((k : ℝ) + 2))]
        have hq_le := le_of_tendsto hlim (Eventually.of_forall hle_all)
        linarith
      exact ⟨⟨q, hq_ball⟩, hq_proj⟩
    · obtain ⟨x, hx_val, hx_ball⟩ := hmem_open u hu_dist hu_lt
      exact ⟨⟨PathCompletion.ofPt x, hx_ball⟩, by rw [PathCompletion.proj_ofPt, hx_val]⟩
  -- Build the bijective isometry `e : Metric.ball p r₀ ≃ { u // sphericalArcDist u x₀ < r₀ ∧ ⟪n, u⟫ ≤ 0 }`!
  let F : Metric.ball p r₀ →
      { u : Metric.sphere (0 : EuclideanVec (m + 3)) 1 // sphericalArcDist u x₀.toSphere < r₀ ∧ ⟪n, u.1⟫_ℝ ≤ 0 } :=
    fun a => ⟨(PathCompletion.proj D.toOpenDomain a.1).toSphere, (hproj_H a).1, (hproj_H a).2⟩
  have hF_bij : Function.Bijective F := by
    constructor
    · intro a b hab
      apply Subtype.ext
      apply eq_of_dist_eq_zero
      rw [hisom_all a b]
      have hval : (PathCompletion.proj D.toOpenDomain a.1).toSphere = (PathCompletion.proj D.toOpenDomain b.1).toSphere :=
        congrArg Subtype.val hab
      rw [ArcSphere.ext hval, dist_self]
    · rintro ⟨u, hu1, hu2⟩
      obtain ⟨a, ha⟩ := hsurj ⟨u⟩ ⟨hu1, hu2⟩
      exact ⟨a, Subtype.ext (by simp [F, ha])⟩
  let e := Equiv.ofBijective F hF_bij
  refine ⟨hpB, r₀, hr₀, hr₀_lt, n, hn, hnx₀, e, rfl,
    fun a b => hisom_all a b,
    fun a => ?_,
    fun x hx => by simp [e, F]⟩
  constructor
  · intro haB
    by_contra hne
    have hlt : ⟪n, (PathCompletion.proj D.toOpenDomain a.1).toSphere.1⟫_ℝ < 0 :=
      lt_of_le_of_ne (hproj_H a).2 hne
    obtain ⟨x, hx_val, hx_ball⟩ := hmem_open (PathCompletion.proj D.toOpenDomain a.1) (hproj_H a).1 hlt
    have heq : a.1 = PathCompletion.ofPt x := by
      apply eq_of_dist_eq_zero
      rw [hisom_all a ⟨PathCompletion.ofPt x, hx_ball⟩, PathCompletion.proj_ofPt, hx_val, dist_self]
    exact haB ⟨x, heq.symm⟩
  · intro h0 hnotB
    obtain ⟨x, hx_eq⟩ : a.1 ∈ Set.range (PathCompletion.ofPt : PathMetric D.toOpenDomain → _) := by
      simpa [PathCompletion.bdry] using hnotB
    have hx_ball : PathCompletion.ofPt x ∈ Metric.ball p r₀ := hx_eq ▸ a.2
    have hlt := hsub_half x hx_ball
    have hval : (e a).1 = x.val.toSphere := by simp [e, F, ← hx_eq]
    rw [hval] at h0; linarith

/-- **Helper (Euclidean half-ball completion isometry):**
    Exact Euclidean analogue of `isSphRegBdryPt_of_local_halfBall`. -/
lemma isEuclidRegBdryPt_of_local_halfBall {k : ℕ} (D : OpenDomain (euclidAmbient (k + 2)))
    {p : PathCompletion D} (hpB : p ∈ PathCompletion.bdry D)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    {n : EuclideanVec (k + 2)} (hn : ‖n‖ = 1)
    (hmem_open : ∀ y : EuclideanVec (k + 2),
      dist y (PathCompletion.proj D p) < r₀ → ⟪n, y - PathCompletion.proj D p⟫_ℝ < 0 →
      ∃ x : PathMetric D, x.val = y ∧ PathCompletion.ofPt x ∈ Metric.ball p r₀)
    (hsub_half : ∀ x : PathMetric D, PathCompletion.ofPt x ∈ Metric.ball p r₀ →
      ⟪n, x.val - PathCompletion.proj D p⟫_ℝ < 0)
    (hisom_U : ∀ x y : PathMetric D,
      PathCompletion.ofPt x ∈ Metric.ball p r₀ → PathCompletion.ofPt y ∈ Metric.ball p r₀ →
      dist x y = dist x.val y.val) :
    IsEuclidRegBdryPt D p := by
  let x₀ := PathCompletion.proj D p
  let H : Set (EuclideanVec (k + 2)) := { y | dist y x₀ < r₀ ∧ ⟪n, y - x₀⟫_ℝ ≤ 0 }
  have hproj_H : ∀ a : Metric.ball p r₀, PathCompletion.proj D a.1 ∈ H := by
    intro a
    refine ⟨lt_of_le_of_lt (PathCompletion.dist_proj_le a.1 p) (Metric.mem_ball.mp a.2), ?_⟩
    by_contra hgt; push Not at hgt
    set δ := min (r₀ - dist a.1 p) (⟪n, PathCompletion.proj D a.1 - x₀⟫_ℝ / 2)
    have hδ : 0 < δ := lt_min (sub_pos.mpr (Metric.mem_ball.mp a.2)) (half_pos hgt)
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := Metric.mem_closure_iff.mp ((PathCompletion.denseRange_ofPt D) a.1) δ hδ
    have hx_ball : PathCompletion.ofPt x ∈ Metric.ball p r₀ := by
      rw [Metric.mem_ball]; rw [dist_comm] at hx
      linarith [dist_triangle (PathCompletion.ofPt x) a.1 p, show δ ≤ r₀ - dist a.1 p from min_le_left _ _]
    have hneg := hsub_half x hx_ball
    have hdiff : |⟪n, x.val - PathCompletion.proj D a.1⟫_ℝ| < δ := by
      have hcs := abs_real_inner_le_norm n (x.val - PathCompletion.proj D a.1)
      rw [hn, one_mul, ← dist_eq_norm] at hcs
      have h2 : dist x.val (PathCompletion.proj D a.1) ≤ dist (PathCompletion.ofPt x) a.1 := by
        simpa [PathCompletion.proj_ofPt] using PathCompletion.dist_proj_le (PathCompletion.ofPt x) a.1
      rw [dist_comm] at hx
      exact lt_of_le_of_lt (hcs.trans h2) hx
    have hsub : ⟪n, x.val - PathCompletion.proj D a.1⟫_ℝ =
        ⟪n, x.val - x₀⟫_ℝ - ⟪n, PathCompletion.proj D a.1 - x₀⟫_ℝ := by
      rw [← inner_sub_right]; congr 1; abel
    rw [hsub] at hdiff
    linarith [(abs_lt.mp hdiff).1, min_le_right (r₀ - dist a.1 p) (⟪n, PathCompletion.proj D a.1 - x₀⟫_ℝ / 2)]
  have hisom_all : ∀ a b : Metric.ball p r₀,
      dist a.1 b.1 = dist (PathCompletion.proj D a.1) (PathCompletion.proj D b.1) := by
    intro a b
    apply le_antisymm _ (PathCompletion.dist_proj_le a.1 b.1)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set δ := min (min (ε / 4) (r₀ - dist a.1 p)) (r₀ - dist b.1 p)
    have hδ : 0 < δ := lt_min (lt_min (by positivity) (sub_pos.mpr (Metric.mem_ball.mp a.2)))
      (sub_pos.mpr (Metric.mem_ball.mp b.2))
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := Metric.mem_closure_iff.mp ((PathCompletion.denseRange_ofPt D) a.1) δ hδ
    obtain ⟨_, ⟨y, rfl⟩, hy⟩ := Metric.mem_closure_iff.mp ((PathCompletion.denseRange_ofPt D) b.1) δ hδ
    have hx_ball : PathCompletion.ofPt x ∈ Metric.ball p r₀ := by
      rw [Metric.mem_ball]; have := dist_triangle (PathCompletion.ofPt x) a.1 p
      rw [dist_comm (PathCompletion.ofPt x) a.1] at this
      linarith [show δ ≤ r₀ - dist a.1 p from (min_le_left _ _).trans (min_le_right _ _)]
    have hy_ball : PathCompletion.ofPt y ∈ Metric.ball p r₀ := by
      rw [Metric.mem_ball]; have := dist_triangle (PathCompletion.ofPt y) b.1 p
      rw [dist_comm (PathCompletion.ofPt y) b.1] at this
      linarith [min_le_right (min (ε / 4) (r₀ - dist a.1 p)) (r₀ - dist b.1 p)]
    have hxy : dist (PathCompletion.ofPt x) (PathCompletion.ofPt y) = dist x.val y.val := by
      rw [(PathCompletion.isometry_ofPt D).dist_eq]; exact hisom_U x y hx_ball hy_ball
    have h1 := dist_triangle a.1 (PathCompletion.ofPt x) (PathCompletion.ofPt y)
    have h2 := dist_triangle a.1 (PathCompletion.ofPt y) b.1
    rw [dist_comm (PathCompletion.ofPt y) b.1] at h2
    have h3 : dist x.val y.val ≤ dist (PathCompletion.proj D a.1) (PathCompletion.proj D b.1) + 2 * δ := by
      have ha' := PathCompletion.dist_proj_le a.1 (PathCompletion.ofPt x)
      have hb' := PathCompletion.dist_proj_le b.1 (PathCompletion.ofPt y)
      rw [PathCompletion.proj_ofPt] at ha' hb'
      have ht1 := dist_triangle x.val (PathCompletion.proj D a.1) (PathCompletion.proj D b.1)
      have ht2 := dist_triangle x.val (PathCompletion.proj D b.1) y.val
      rw [dist_comm x.val (PathCompletion.proj D a.1)] at ht1
      linarith
    have hδε : δ ≤ ε / 4 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hsurj : ∀ y ∈ H, ∃ a : Metric.ball p r₀, PathCompletion.proj D a.1 = y := by
    intro y ⟨hy_dist, hy_le⟩
    rcases eq_or_lt_of_le hy_le with hy0 | hy_lt
    · have hn1 : ⟪n, n⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
      set gap := r₀ - dist y x₀
      have hgap : 0 < gap := sub_pos.mpr hy_dist
      let mkPt : ℕ → EuclideanVec (k + 2) := fun m =>
        y - (min (gap / 2) (1 / ((m : ℝ) + 2))) • n
      have hmk_spec : ∀ m : ℕ, dist (mkPt m) y = min (gap / 2) (1 / ((m : ℝ) + 2)) ∧
          dist (mkPt m) x₀ < r₀ ∧ ⟪n, mkPt m - x₀⟫_ℝ < 0 := fun m => by
        set tm := min (gap / 2) (1 / ((m : ℝ) + 2))
        have htm0 : 0 < tm := lt_min (half_pos hgap) (by positivity)
        have hd_y : dist (mkPt m) y = tm := by
          rw [dist_eq_norm]; simp only [mkPt, sub_sub_cancel_left, norm_neg, norm_smul, hn, mul_one]
          exact Real.norm_of_nonneg htm0.le
        have hd_x₀ : dist (mkPt m) x₀ < r₀ := by
          linarith [dist_triangle (mkPt m) y x₀, min_le_left (gap / 2) (1 / ((m : ℝ) + 2))]
        have hneg : ⟪n, mkPt m - x₀⟫_ℝ < 0 := by
          have hsub : mkPt m - x₀ = (y - x₀) - tm • n := by simp only [mkPt]; abel
          rw [hsub, inner_sub_right, inner_smul_right, hy0, hn1]; linarith
        exact ⟨hd_y, hd_x₀, hneg⟩
      choose seq hseq_val hseq_ball using fun m => hmem_open (mkPt m) (hmk_spec m).2.1 (hmk_spec m).2.2
      have hcauchy : CauchySeq (fun m => PathCompletion.ofPt (seq m)) := by
        rw [Metric.cauchySeq_iff]; intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
        refine ⟨N, fun i hi j hj => ?_⟩
        rw [(PathCompletion.isometry_ofPt D).dist_eq, hisom_U _ _ (hseq_ball i) (hseq_ball j),
          hseq_val i, hseq_val j]
        have htri := dist_triangle (mkPt i) y (mkPt j)
        rw [dist_comm y (mkPt j), (hmk_spec i).1, (hmk_spec j).1] at htri
        have hi1 : min (gap / 2) (1 / ((i : ℝ) + 2)) < ε / 2 := by
          refine lt_of_le_of_lt (min_le_right _ _) ?_
          rw [div_lt_iff₀ (by positivity : 0 < (i : ℝ) + 2)]
          have h1 := (div_lt_iff₀ hε).mp hN
          have h2 : (N : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
          nlinarith
        have hj1 : min (gap / 2) (1 / ((j : ℝ) + 2)) < ε / 2 := by
          refine lt_of_le_of_lt (min_le_right _ _) ?_
          rw [div_lt_iff₀ (by positivity : 0 < (j : ℝ) + 2)]
          have h1 := (div_lt_iff₀ hε).mp hN
          have h2 : (N : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
          nlinarith
        linarith
      obtain ⟨q, hq_tend⟩ := CompleteSpace.complete hcauchy
      have hq_proj : PathCompletion.proj D q = y := by
        have ht1 := ((PathCompletion.continuous_proj D).tendsto q).comp hq_tend
        have ht2 : Tendsto (fun m => PathCompletion.proj D (PathCompletion.ofPt (seq m))) atTop (𝓝 y) := by
          rw [Metric.tendsto_atTop]; intro ε hε
          obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
          refine ⟨N, fun m hm => ?_⟩
          rw [PathCompletion.proj_ofPt, hseq_val m, (hmk_spec m).1]
          refine lt_of_le_of_lt (min_le_right _ _) ?_
          rw [div_lt_iff₀ (by positivity : 0 < (m : ℝ) + 2)]
          have h1 := (div_lt_iff₀ hε).mp hN
          have h2 : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          nlinarith
        exact tendsto_nhds_unique ht1 ht2
      have hq_ball : q ∈ Metric.ball p r₀ := by
        rw [Metric.mem_ball]
        have hlim : Tendsto (fun m => dist (PathCompletion.ofPt (seq m)) p) atTop (𝓝 (dist q p)) :=
          ((continuous_id.dist continuous_const).tendsto q).comp hq_tend
        have hle_all : ∀ m, dist (PathCompletion.ofPt (seq m)) p ≤ dist y x₀ + gap / 2 := fun m => by
          rw [hisom_all ⟨PathCompletion.ofPt (seq m), hseq_ball m⟩ ⟨p, Metric.mem_ball_self hr₀⟩,
            PathCompletion.proj_ofPt, hseq_val m]
          have := dist_triangle (mkPt m) y x₀
          rw [(hmk_spec m).1] at this
          linarith [min_le_left (gap / 2) (1 / ((m : ℝ) + 2))]
        linarith [le_of_tendsto hlim (Eventually.of_forall hle_all)]
      exact ⟨⟨q, hq_ball⟩, hq_proj⟩
    · obtain ⟨x, hx_val, hx_ball⟩ := hmem_open y hy_dist hy_lt
      exact ⟨⟨PathCompletion.ofPt x, hx_ball⟩, by rw [PathCompletion.proj_ofPt, hx_val]⟩
  let F : Metric.ball p r₀ → { y : EuclideanVec (k + 2) // dist y x₀ < r₀ ∧ ⟪n, y - x₀⟫_ℝ ≤ 0 } :=
    fun a => ⟨PathCompletion.proj D a.1, (hproj_H a).1, (hproj_H a).2⟩
  have hF_bij : Function.Bijective F := by
    constructor
    · intro a b hab
      apply Subtype.ext; apply eq_of_dist_eq_zero
      have hab' : PathCompletion.proj D a.1 = PathCompletion.proj D b.1 := congrArg Subtype.val hab
      rw [hisom_all a b, hab', dist_self]
    · rintro ⟨y, hy1, hy2⟩
      obtain ⟨a, ha⟩ := hsurj y ⟨hy1, hy2⟩
      exact ⟨a, Subtype.ext ha⟩
  let e := Equiv.ofBijective F hF_bij
  refine ⟨hpB, r₀, hr₀, n, hn, e, rfl, fun a b => hisom_all a b, fun a => ?_, fun x hx => by simp [e, F]⟩
  constructor
  · intro haB
    by_contra hne
    have hlt : ⟪n, PathCompletion.proj D a.1 - x₀⟫_ℝ < 0 := lt_of_le_of_ne (hproj_H a).2 hne
    obtain ⟨x, hx_val, hx_ball⟩ := hmem_open (PathCompletion.proj D a.1) (hproj_H a).1 hlt
    have heq : a.1 = PathCompletion.ofPt x := by
      apply eq_of_dist_eq_zero
      rw [hisom_all a ⟨PathCompletion.ofPt x, hx_ball⟩, PathCompletion.proj_ofPt, hx_val, dist_self]
    exact haB ⟨x, heq.symm⟩
  · intro h0 hnotB
    obtain ⟨x, hx_eq⟩ : a.1 ∈ Set.range (PathCompletion.ofPt : PathMetric D → _) := by
      simpa [PathCompletion.bdry] using hnotB
    have hx_ball : PathCompletion.ofPt x ∈ Metric.ball p r₀ := hx_eq ▸ a.2
    have hlt := hsub_half x hx_ball
    have hval : (e a).1 = x.val := by simp [e, F, ← hx_eq]
    rw [hval] at h0; linarith

/-- **Projection along a spherical cone chart:** `proj (e.symm (some (r, ζ))) = sphConePt x₀ e_x r (proj ζ)`. -/
lemma proj_sphCone_symm {k : ℕ} {D : ProperSphericalDomain (k + 2)}
    {Λ : ProperSphericalDomain (k + 1)}
    {x₀ : ArcSphere (k + 2)} {e_x : EuclideanVec (k + 2) ≃ₗᵢ[ℝ] (ℝ ∙ x₀.toSphere.1)ᗮ}
    {ρ : ℝ} (hρ : 0 < ρ)
    (hC_sub : ∀ r : ℝ, 0 < r → r < 2 * ρ → ∀ ω : ArcSphere (k + 1), ω ∈ Λ.U → sphConePt x₀ e_x r ω ∈ D.U)
    {p : PathCompletion D.toOpenDomain}
    (e : Metric.ball p (ρ / 2) ≃ ConePt (PathCompletion Λ.toOpenDomain) (ρ / 2))
    (he_ofPt : ∀ (r : Set.Ioo (0 : ℝ) (ρ / 2)) (ω : PathMetric Λ.toOpenDomain),
      ∃ hx : PathCompletion.ofPt (⟨sphConePt x₀ e_x r.1 ω.val, hC_sub r.1 r.2.1 (by linarith [r.2.2]) ω.val ω.mem⟩ :
          PathMetric D.toOpenDomain) ∈ Metric.ball p (ρ / 2),
        e ⟨_, hx⟩ = some (r, PathCompletion.ofPt ω))
    (he_isom : ∀ a b : Metric.ball p (ρ / 2), dist a.1 b.1 = sphericalConeDist (e a) (e b))
    (r : Set.Ioo (0 : ℝ) (ρ / 2)) (ζ : PathCompletion Λ.toOpenDomain) :
    PathCompletion.proj D.toOpenDomain (e.symm (some (r, ζ))).1 =
      sphConePt x₀ e_x r.1 (PathCompletion.proj Λ.toOpenDomain ζ) := by
  -- Both sides are continuous in `ζ` and agree on the dense subset `range ofPt`!
  have hcont_l : Continuous (fun ζ : PathCompletion Λ.toOpenDomain =>
      PathCompletion.proj D.toOpenDomain (e.symm (some (r, ζ))).1) := by
    refine (PathCompletion.continuous_proj D.toOpenDomain).comp ?_
    rw [Metric.continuous_iff]
    intro ζ₀ ε hε
    have hcont_f := (continuous_sphericalConeDistFormula_angle r.1 r.1).continuousAt (x := 0)
    have h0 : sphericalConeDistFormula r.1 r.1 0 = 0 := by
      unfold sphericalConeDistFormula
      rw [min_eq_left Real.pi_pos.le, Real.cos_zero, mul_one]
      have hsc := Real.sin_sq_add_cos_sq r.1
      rw [show Real.cos r.1 * Real.cos r.1 + Real.sin r.1 * Real.sin r.1 = 1 by nlinarith, Real.arccos_one]
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousAt_iff.mp hcont_f ε hε
    refine ⟨δ, hδ, fun ζ hζ => ?_⟩
    rw [he_isom, e.apply_symm_apply, e.apply_symm_apply]
    change sphericalConeDistFormula r.1 r.1 (dist ζ ζ₀) < ε
    have hres := hδ_lt (by rw [Real.dist_eq, sub_zero, abs_of_nonneg (dist_nonneg (x := ζ) (y := ζ₀))]; exact hζ)
    rw [h0, Real.dist_eq, sub_zero, abs_of_nonneg (by unfold sphericalConeDistFormula; exact Real.arccos_nonneg _)] at hres
    exact hres
  have hcont_r : Continuous (fun ζ : PathCompletion Λ.toOpenDomain =>
      sphConePt x₀ e_x r.1 (PathCompletion.proj Λ.toOpenDomain ζ)) := by
    rw [← (ArcSphere.toSphereHomeo (k + 2)).comp_continuous_iff]
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous (fun ζ : PathCompletion Λ.toOpenDomain =>
        (e_x (PathCompletion.proj Λ.toOpenDomain ζ).toSphere.1).1) :=
      continuous_subtypeVal.comp (e_x.continuous.comp
        (continuous_subtypeVal.comp ((ArcSphere.toSphereHomeo (k + 1)).continuous.comp
          (PathCompletion.continuous_proj Λ.toOpenDomain))))
    exact continuous_const.add (h1.const_smul (Real.sin r.1))
  have hclosed : IsClosed { ζ : PathCompletion Λ.toOpenDomain |
      PathCompletion.proj D.toOpenDomain (e.symm (some (r, ζ))).1 =
        sphConePt x₀ e_x r.1 (PathCompletion.proj Λ.toOpenDomain ζ) } :=
    isClosed_eq hcont_l hcont_r
  have hsub : Set.range (PathCompletion.ofPt : PathMetric Λ.toOpenDomain → _) ⊆
      { ζ | PathCompletion.proj D.toOpenDomain (e.symm (some (r, ζ))).1 =
          sphConePt x₀ e_x r.1 (PathCompletion.proj Λ.toOpenDomain ζ) } := by
    rintro _ ⟨ω, rfl⟩
    obtain ⟨hx, heq⟩ := he_ofPt r ω
    have hsym : (e.symm (some (r, PathCompletion.ofPt ω))).1 =
        PathCompletion.ofPt (⟨sphConePt x₀ e_x r.1 ω.val, hC_sub r.1 r.2.1 (by linarith [r.2.2]) ω.val ω.mem⟩ :
          PathMetric D.toOpenDomain) := by
      have := congrArg (fun a => (e.symm a).1) heq.symm
      simpa using this
    simp only [Set.mem_ofPred_eq, hsym, PathCompletion.proj_ofPt]
  have huniv : Set.univ ⊆ { ζ | PathCompletion.proj D.toOpenDomain (e.symm (some (r, ζ))).1 =
      sphConePt x₀ e_x r.1 (PathCompletion.proj Λ.toOpenDomain ζ) } := by
    rw [← (PathCompletion.denseRange_ofPt Λ.toOpenDomain).closure_eq]
    exact closure_minimal hsub hclosed
  exact huniv (Set.mem_univ ζ)

/-- **Projection along a Euclidean cone chart:** `proj (e.symm (some (r, ζ))) = x₀ + r • (proj ζ)`. -/
lemma proj_euclidCone_symm {k : ℕ} {D : OpenDomain (euclidAmbient (k + 2))}
    {Λ : ProperSphericalDomain (k + 1)}
    {x₀ : EuclideanVec (k + 2)} {ρ : ℝ} (hρ : 0 < ρ)
    (hC_sub : ∀ r : ℝ, 0 < r → r < 2 * ρ → ∀ ω : ArcSphere (k + 1), ω ∈ Λ.U → x₀ + r • ω.toSphere.1 ∈ D.U)
    {p : PathCompletion D}
    (e : Metric.ball p (ρ / 2) ≃ ConePt (PathCompletion Λ.toOpenDomain) (ρ / 2))
    (he_ofPt : ∀ (r : Set.Ioo (0 : ℝ) (ρ / 2)) (ω : PathMetric Λ.toOpenDomain),
      ∃ hx : PathCompletion.ofPt (⟨x₀ + r.1 • ω.val.toSphere.1, hC_sub r.1 r.2.1 (by linarith [r.2.2]) ω.val ω.mem⟩ :
          PathMetric D) ∈ Metric.ball p (ρ / 2),
        e ⟨_, hx⟩ = some (r, PathCompletion.ofPt ω))
    (he_isom : ∀ a b : Metric.ball p (ρ / 2), dist a.1 b.1 = euclideanConeDist (e a) (e b))
    (r : Set.Ioo (0 : ℝ) (ρ / 2)) (ζ : PathCompletion Λ.toOpenDomain) :
    PathCompletion.proj D (e.symm (some (r, ζ))).1 =
      x₀ + r.1 • (PathCompletion.proj Λ.toOpenDomain ζ).toSphere.1 := by
  have hcont_l : Continuous (fun ζ : PathCompletion Λ.toOpenDomain =>
      PathCompletion.proj D (e.symm (some (r, ζ))).1) := by
    refine (PathCompletion.continuous_proj D).comp ?_
    rw [Metric.continuous_iff]
    intro ζ₀ ε hε
    have hcont_f := (continuous_euclideanConeDistFormula_angle r.1 r.1).continuousAt (x := 0)
    have h0 : euclideanConeDistFormula r.1 r.1 0 = 0 := by
      unfold euclideanConeDistFormula
      rw [min_eq_left Real.pi_pos.le, Real.cos_zero, mul_one,
        show r.1 ^ 2 + r.1 ^ 2 - 2 * r.1 * r.1 = 0 by ring, Real.sqrt_zero]
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousAt_iff.mp hcont_f ε hε
    refine ⟨δ, hδ, fun ζ hζ => ?_⟩
    rw [he_isom, e.apply_symm_apply, e.apply_symm_apply]
    change euclideanConeDistFormula r.1 r.1 (dist ζ ζ₀) < ε
    have hres := hδ_lt (by rw [Real.dist_eq, sub_zero, abs_of_nonneg (dist_nonneg (x := ζ) (y := ζ₀))]; exact hζ)
    rw [h0, Real.dist_eq, sub_zero, abs_of_nonneg (by unfold euclideanConeDistFormula; exact Real.sqrt_nonneg _)] at hres
    exact hres
  have hcont_r : Continuous (fun ζ : PathCompletion Λ.toOpenDomain =>
      x₀ + r.1 • (PathCompletion.proj Λ.toOpenDomain ζ).toSphere.1) := by
    have h1 : Continuous (fun ζ : PathCompletion Λ.toOpenDomain =>
        (PathCompletion.proj Λ.toOpenDomain ζ).toSphere.1) :=
      continuous_subtypeVal.comp ((ArcSphere.toSphereHomeo (k + 1)).continuous.comp
        (PathCompletion.continuous_proj Λ.toOpenDomain))
    exact continuous_const.add (h1.const_smul r.1)
  have hclosed : IsClosed { ζ : PathCompletion Λ.toOpenDomain |
      PathCompletion.proj D (e.symm (some (r, ζ))).1 =
        x₀ + r.1 • (PathCompletion.proj Λ.toOpenDomain ζ).toSphere.1 } :=
    isClosed_eq hcont_l hcont_r
  have hsub : Set.range (PathCompletion.ofPt : PathMetric Λ.toOpenDomain → _) ⊆
      { ζ | PathCompletion.proj D (e.symm (some (r, ζ))).1 =
          x₀ + r.1 • (PathCompletion.proj Λ.toOpenDomain ζ).toSphere.1 } := by
    rintro _ ⟨ω, rfl⟩
    obtain ⟨hx, heq⟩ := he_ofPt r ω
    have hsym : (e.symm (some (r, PathCompletion.ofPt ω))).1 =
        PathCompletion.ofPt (⟨x₀ + r.1 • ω.val.toSphere.1, hC_sub r.1 r.2.1 (by linarith [r.2.2]) ω.val ω.mem⟩ :
          PathMetric D) := by
      have := congrArg (fun a => (e.symm a).1) heq.symm
      simpa using this
    simp only [Set.mem_ofPred_eq, hsym, PathCompletion.proj_ofPt]
  have huniv : Set.univ ⊆ { ζ | PathCompletion.proj D (e.symm (some (r, ζ))).1 =
      x₀ + r.1 • (PathCompletion.proj Λ.toOpenDomain ζ).toSphere.1 } := by
    rw [← (PathCompletion.denseRange_ofPt Λ.toOpenDomain).closure_eq]
    exact closure_minimal hsub hclosed
  exact huniv (Set.mem_univ ζ)

set_option maxHeartbeats 800000 in
/-- **1D Completion Classification (`S^1`):**
    For any `Λ : ProperSphericalDomain 1`, `PathCompletion Λ` is globally isometric to a closed
    interval `[a, b]` of length `0 < b - a < 2π`, with `proj p = cos(Φ p) e₁ + sin(Φ p) e₂`
    and `bdry Λ = { p | Φ p = a ∨ Φ p = b }`! -/
theorem dim1_completion_equiv_Icc (Λ : ProperSphericalDomain 1) :
    ∃ (a b : ℝ) (_ : a < b) (_ : b - a < 2 * Real.pi)
      (e₁ e₂ : EuclideanVec 2) (_ : ‖e₁‖ = 1) (_ : ‖e₂‖ = 1) (_ : ⟪e₁, e₂⟫_ℝ = 0)
      (Φ : PathCompletion Λ.toOpenDomain ≃ Set.Icc a b),
      Isometry Φ ∧
      (∀ p : PathCompletion Λ.toOpenDomain,
        (PathCompletion.proj Λ.toOpenDomain p).toSphere.1 =
          Real.cos (Φ p).1 • e₁ + Real.sin (Φ p).1 • e₂) ∧
      (∀ p : PathCompletion Λ.toOpenDomain,
        p ∈ PathCompletion.bdry Λ.toOpenDomain ↔ (Φ p).1 = a ∨ (Φ p).1 = b) := by
  -- Use `u₀ ∉ Λ.U` and angle parametrization `rot : (0, 2π) ≃ₜ S^1 \ {u₀}`!
  have hne_univ : (Λ.Uᶜ).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hemp; exact Λ.ne_univ hemp
  obtain ⟨u₀, hu₀⟩ := hne_univ
  let e₁ : EuclideanVec 2 := u₀.toSphere.1
  have he₁1 : ‖e₁‖ = 1 := u₀.norm_vec
  have he₁_inner : ⟪e₁, e₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₁1]; norm_num
  -- Rotate `e₁` by 90° in `ℝ²`: `e₂ = (-e₁ 1, e₁ 0)`.
  let e₂ : EuclideanVec 2 := WithLp.toLp 2 ![-(e₁ 1), e₁ 0]
  have he₂1 : ‖e₂‖ = 1 := by
    have hsq1 : e₁ 0 ^ 2 + e₁ 1 ^ 2 = 1 := by
      have := congrArg (· ^ 2) he₁1
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Fin.sum_univ_two] at this
      simpa [Real.norm_eq_abs, sq_abs] using this
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [e₂, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, neg_sq]
    rw [show e₁ 1 ^ 2 + e₁ 0 ^ 2 = 1 by linarith, Real.sqrt_one]
  have he₁₂ : ⟪e₁, e₂⟫_ℝ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [e₂, RCLike.inner_apply, RCLike.conj_to_real, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have he₂₁ : ⟪e₂, e₁⟫_ℝ = 0 := by rw [real_inner_comm]; exact he₁₂
  let rot : ℝ → ArcSphere 1 := fun θ =>
    ⟨⟨Real.cos θ • e₁ + Real.sin θ • e₂, by
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖Real.cos θ • e₁ + Real.sin θ • e₂‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real, real_inner_self_eq_norm_sq, he₁1, he₂1, he₁₂, he₂₁]
        nlinarith [Real.sin_sq_add_cos_sq θ]
      nlinarith [norm_nonneg (Real.cos θ • e₁ + Real.sin θ • e₂)]⟩⟩
  have hrot_dist : ∀ s t : ℝ, |s - t| ≤ Real.pi → dist (rot s) (rot t) = |s - t| := fun s t hle => by
    change Real.arccos ⟪Real.cos s • e₁ + Real.sin s • e₂, Real.cos t • e₁ + Real.sin t • e₂⟫_ℝ = |s - t|
    have hin : ⟪Real.cos s • e₁ + Real.sin s • e₂, Real.cos t • e₁ + Real.sin t • e₂⟫_ℝ = Real.cos (s - t) := by
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq, he₁1, he₂1, he₁₂, he₂₁, Real.cos_sub]; ring
    rw [hin, ← Real.cos_abs, Real.arccos_cos (abs_nonneg _) hle]
  have hrot_cont : Continuous rot := by
    rw [← (ArcSphere.toSphereHomeo 1).comp_continuous_iff]
    refine Continuous.subtype_mk ?_ _
    exact (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
  have hrot_surj : ∀ u : ArcSphere 1, u ≠ u₀ → ∃! θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi), rot θ = u := by
    intro u hu
    set c := ⟪u.toSphere.1, e₁⟫_ℝ
    set s := ⟪u.toSphere.1, e₂⟫_ℝ
    have hdecomp : u.toSphere.1 = c • e₁ + s • e₂ := by
      have hsq1 : e₁ 0 ^ 2 + e₁ 1 ^ 2 = 1 := by
        have := congrArg (· ^ 2) he₁1
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Fin.sum_univ_two] at this
        simpa [Real.norm_eq_abs, sq_abs] using this
      ext i; fin_cases i
      · change u.toSphere.1 0 = c * e₁ 0 + s * (-(e₁ 1))
        dsimp only [c, s]; rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [e₂, RCLike.inner_apply, RCLike.conj_to_real, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination u.toSphere.1 0 * (-hsq1)
      · change u.toSphere.1 1 = c * e₁ 1 + s * e₁ 0
        dsimp only [c, s]; rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [e₂, RCLike.inner_apply, RCLike.conj_to_real, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination u.toSphere.1 1 * (-hsq1)
    have hcs1 : c ^ 2 + s ^ 2 = 1 := by
      have h1 : ⟪u.toSphere.1, u.toSphere.1⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, u.norm_vec]; norm_num
      rw [hdecomp] at h1
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq, he₁1, he₂1, he₁₂, he₂₁] at h1
      nlinarith
    have hc_lt1 : c < 1 := by
      have hle : c ≤ 1 := by nlinarith [sq_nonneg s]
      refine lt_of_le_of_ne hle fun hc1 => hu ?_
      have hs0 : s = 0 := by nlinarith
      apply ArcSphere.ext; apply Subtype.ext; rw [hdecomp, hc1, hs0, one_smul, zero_smul, add_zero]
    have hc_ge : -1 ≤ c := by nlinarith [sq_nonneg s]
    let θ₀ : ℝ := if 0 ≤ s then Real.arccos c else 2 * Real.pi - Real.arccos c
    have harc_pos : 0 < Real.arccos c := by
      rw [← Real.arccos_one]
      exact Real.strictAntiOn_arccos ⟨hc_ge, hc_lt1.le⟩ ⟨by norm_num, le_rfl⟩ hc_lt1
    have harc_le : Real.arccos c ≤ Real.pi := Real.arccos_le_pi c
    have hθ₀_mem : θ₀ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) := by
      dsimp only [θ₀]; split_ifs with hs
      · exact ⟨harc_pos, by linarith [Real.pi_pos]⟩
      · have harc_lt : Real.arccos c < Real.pi := by
          have hc_gt : -1 < c := lt_of_le_of_ne hc_ge fun hm1 => by
            have : s = 0 := by nlinarith
            linarith
          rw [← Real.arccos_neg_one]
          exact Real.strictAntiOn_arccos ⟨le_rfl, by norm_num⟩ ⟨hc_gt.le, hc_lt1.le⟩ hc_gt
        exact ⟨by linarith, by linarith⟩
    have hrot_θ₀ : rot θ₀ = u := by
      apply ArcSphere.ext; apply Subtype.ext; rw [hdecomp]
      dsimp only [rot, θ₀]
      have hcos_a : Real.cos (Real.arccos c) = c := Real.cos_arccos hc_ge hc_lt1.le
      have hsin_a : Real.sin (Real.arccos c) = |s| := by
        rw [Real.sin_arccos, show 1 - c ^ 2 = s ^ 2 by linarith, Real.sqrt_sq_eq_abs]
      split_ifs with hs
      · rw [hcos_a, hsin_a, abs_of_nonneg hs]
      · rw [Real.cos_two_pi_sub, Real.sin_two_pi_sub, hcos_a, hsin_a, abs_of_neg (not_le.mp hs), neg_neg]
    refine ⟨θ₀, ⟨hθ₀_mem, hrot_θ₀⟩, fun θ ⟨hθ_mem, hrot_θ⟩ => ?_⟩
    have hval := congrArg (fun v : ArcSphere 1 => v.toSphere.1) (hrot_θ.trans hrot_θ₀.symm)
    have hcos_eq : Real.cos θ = Real.cos θ₀ := by
      have := congrArg (fun v => ⟪v, e₁⟫_ℝ) hval
      simpa [rot, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, he₁1, he₂₁] using this
    have hsin_eq : Real.sin θ = Real.sin θ₀ := by
      have := congrArg (fun v => ⟪v, e₂⟫_ℝ) hval
      simpa [rot, inner_add_left, inner_smul_left, he₁₂, real_inner_self_eq_norm_sq, he₂1] using this
    have hcos_sub : Real.cos (θ - θ₀) = 1 := by
      rw [Real.cos_sub, hcos_eq, hsin_eq]; nlinarith [Real.sin_sq_add_cos_sq θ₀]
    have habs_lt : |θ - θ₀| < 2 * Real.pi := by
      rw [abs_lt]; constructor <;> linarith [hθ_mem.1, hθ_mem.2, hθ₀_mem.1, hθ₀_mem.2]
    rcases le_or_gt |θ - θ₀| Real.pi with hle | hgt
    · have : |θ - θ₀| = 0 := Real.injOn_cos ⟨abs_nonneg _, hle⟩ ⟨le_rfl, Real.pi_pos.le⟩
        (by rw [Real.cos_abs, hcos_sub, Real.cos_zero])
      linarith [abs_eq_zero.mp this]
    · have h2pi : 2 * Real.pi - |θ - θ₀| ∈ Set.Icc (0 : ℝ) Real.pi := ⟨by linarith, by linarith⟩
      have h2pi0 : 2 * Real.pi - |θ - θ₀| = 0 := Real.injOn_cos h2pi ⟨le_rfl, Real.pi_pos.le⟩
        (by rw [Real.cos_two_pi_sub, Real.cos_abs, hcos_sub, Real.cos_zero])
      linarith
  -- Pull back `Λ.U` to an open interval `Ioo a b ⊆ Ioo 0 (2 * π)` with `0 < b - a < 2 * π`!
  let I : Set ℝ := { θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) | rot θ ∈ Λ.U }
  have hI_open : IsOpen I := isOpen_Ioo.inter (Λ.isOpen_U.preimage hrot_cont)
  have hI_ne : I.Nonempty := by
    obtain ⟨u, hu⟩ := Λ.nonempty_U
    have hne : u ≠ u₀ := fun h => hu₀ (h ▸ hu)
    obtain ⟨θ, ⟨hθ, rfl⟩, _⟩ := hrot_surj u hne
    exact ⟨θ, hθ, hu⟩
  have hI_conn : IsConnected I := by
    -- Continuous inverse `ang : { u // u ≠ u₀ } → Ioo 0 (2π)` maps `Λ.U` onto `I`!
    let ang : ∀ u : ArcSphere 1, u ≠ u₀ → ℝ := fun u hu => Classical.choose (hrot_surj u hu)
    have hang_spec : ∀ (u : ArcSphere 1) (hu : u ≠ u₀),
        ang u hu ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) ∧ rot (ang u hu) = u :=
      fun u hu => (Classical.choose_spec (hrot_surj u hu)).1
    have hang_uniq : ∀ (u : ArcSphere 1) (hu : u ≠ u₀) (θ : ℝ),
        θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) → rot θ = u → θ = ang u hu :=
      fun u hu θ hθ hr => (Classical.choose_spec (hrot_surj u hu)).2 θ ⟨hθ, hr⟩
    have hang_cont : ContinuousOn (fun u : ArcSphere 1 => if hu : u ≠ u₀ then ang u hu else 0) Λ.U := by
      intro u hu
      have hne : u ≠ u₀ := fun h => hu₀ (h ▸ hu)
      rw [ContinuousWithinAt, Metric.tendsto_nhds]
      intro ε hε
      set θ := ang u hne
      have hθ := (hang_spec u hne).1
      set δ := min (min (ε / 2) (Real.pi / 2)) (min (θ / 2) ((2 * Real.pi - θ) / 2))
      have hδ : 0 < δ := lt_min (lt_min (half_pos hε) (by positivity))
        (lt_min (half_pos hθ.1) (half_pos (sub_pos.mpr hθ.2)))
      have hopen : IsOpen (Metric.ball u δ ∩ Λ.U) := Metric.isOpen_ball.inter Λ.isOpen_U
      filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)),
        self_mem_nhdsWithin] with v hv_ball hvU
      have hv_ne : v ≠ u₀ := fun h => hu₀ (h ▸ hvU)
      simp only [dif_pos hne, dif_pos hv_ne, Real.dist_eq]
      -- `v` lies in `rot '' (θ - δ, θ + δ)` because `rot '' (θ - δ, θ + δ)` equals `Metric.ball u δ`!
      -- Indeed `dist (rot t) u = |t - θ|` for `|t - θ| ≤ π`, so `rot (θ ± dist v u) = v`!
      have hvu_lt : dist v u < δ := Metric.mem_ball.mp hv_ball
      have hθ_sub : θ - dist v u ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) :=
        ⟨by linarith [show δ ≤ θ / 2 from (min_le_right _ _).trans (min_le_left _ _)],
         by linarith [dist_nonneg (x := v) (y := u), hθ.2]⟩
      have hθ_add : θ + dist v u ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) :=
        ⟨by linarith [dist_nonneg (x := v) (y := u), hθ.1],
         by linarith [show δ ≤ (2 * Real.pi - θ) / 2 from (min_le_right _ _).trans (min_le_right _ _)]⟩
      -- Show `v = rot (θ + dist v u)` OR `v = rot (θ - dist v u)` (since `⟪v, rot θ⟫ = cos(dist v u)` and `‖v‖ = 1` in `ℝ²`!)
      have hor_rot : v = rot (θ + dist v u) ∨ v = rot (θ - dist v u) := by
        set α := dist v u
        have hα_le : α ≤ Real.pi / 2 := le_trans hvu_lt.le ((min_le_left _ _).trans (min_le_right _ _))
        let f₁ := (rot θ).toSphere.1
        let f₂ := (-Real.sin θ) • e₁ + Real.cos θ • e₂
        have hf₁1 : ‖f₁‖ = 1 := (rot θ).norm_vec
        have hf₂1 : ‖f₂‖ = 1 := by
          have hsq : ‖f₂‖ ^ 2 = 1 := by
            rw [← real_inner_self_eq_norm_sq]
            simp only [f₂, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
              RCLike.conj_to_real, real_inner_self_eq_norm_sq, he₁1, he₂1, he₁₂, he₂₁]
            nlinarith [Real.sin_sq_add_cos_sq θ]
          nlinarith [norm_nonneg f₂]
        have hf₁₂ : ⟪f₁, f₂⟫_ℝ = 0 := by
          simp only [f₁, f₂, rot, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
            RCLike.conj_to_real, real_inner_self_eq_norm_sq, he₁1, he₂1, he₁₂, he₂₁]; ring
        have hcos_vf1 : ⟪v.toSphere.1, f₁⟫_ℝ = Real.cos α := by
          change ⟪v.toSphere.1, (rot θ).toSphere.1⟫_ℝ = _
          rw [(hang_spec u hne).2]
          exact (Real.cos_arccos (hd_inner_mem_Icc_of_sphere v.toSphere u.toSphere).1
            (hd_inner_mem_Icc_of_sphere v.toSphere u.toSphere).2).symm
        have hsin_vf2_sq : ⟪v.toSphere.1, f₂⟫_ℝ ^ 2 = Real.sin α ^ 2 := by
          have hv1 : ⟪v.toSphere.1, v.toSphere.1⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, v.norm_vec]; norm_num
          -- Decompose `v = c₁ e₁ + c₂ e₂` and expand `⟪v, f₁⟫² + ⟪v, f₂⟫² = c₁² + c₂² = 1`!
          have hv_dec : ⟪v.toSphere.1, e₁⟫_ℝ ^ 2 + ⟪v.toSphere.1, e₂⟫_ℝ ^ 2 = 1 := by
            have hsq1 : e₁ 0 ^ 2 + e₁ 1 ^ 2 = 1 := by
              have := congrArg (· ^ 2) he₁1
              rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Fin.sum_univ_two] at this
              simpa [Real.norm_eq_abs, sq_abs] using this
            have hv01 : v.toSphere.1 0 ^ 2 + v.toSphere.1 1 ^ 2 = 1 := by
              have := congrArg (· ^ 2) v.norm_vec
              rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Fin.sum_univ_two] at this
              simpa [Real.norm_eq_abs, sq_abs] using this
            rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
            simp only [e₂, RCLike.inner_apply, RCLike.conj_to_real, Matrix.cons_val_zero, Matrix.cons_val_one]
            nlinarith
          have hsum_f : ⟪v.toSphere.1, f₁⟫_ℝ ^ 2 + ⟪v.toSphere.1, f₂⟫_ℝ ^ 2 = 1 := by
            have h1 : ⟪v.toSphere.1, f₁⟫_ℝ = Real.cos θ * ⟪v.toSphere.1, e₁⟫_ℝ + Real.sin θ * ⟪v.toSphere.1, e₂⟫_ℝ := by
              simp [f₁, rot, inner_add_right, inner_smul_right]
            have h2 : ⟪v.toSphere.1, f₂⟫_ℝ = -Real.sin θ * ⟪v.toSphere.1, e₁⟫_ℝ + Real.cos θ * ⟪v.toSphere.1, e₂⟫_ℝ := by
              simp [f₂, inner_add_right, inner_smul_right]
            rw [h1, h2]; nlinarith [Real.sin_sq_add_cos_sq θ, hv_dec]
          rw [hcos_vf1] at hsum_f; linarith [Real.sin_sq_add_cos_sq α]
        have hdecomp_v : ∀ s_val : ℝ, ⟪v.toSphere.1, f₂⟫_ℝ = s_val →
            v.toSphere.1 = Real.cos α • f₁ + s_val • f₂ := by
          intro s_val hs_val
          have hdiff0 : ‖v.toSphere.1 - (Real.cos α • f₁ + s_val • f₂)‖ ^ 2 = 0 := by
            rw [← real_inner_self_eq_norm_sq]
            have hf₂₁ : ⟪f₂, f₁⟫_ℝ = 0 := by rw [real_inner_comm]; exact hf₁₂
            have hv1 : ⟪v.toSphere.1, v.toSphere.1⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, v.norm_vec]; norm_num
            have hf₁v : ⟪f₁, v.toSphere.1⟫_ℝ = Real.cos α := by rw [real_inner_comm]; exact hcos_vf1
            have hf₂v : ⟪f₂, v.toSphere.1⟫_ℝ = s_val := by rw [real_inner_comm]; exact hs_val
            simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
              inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
              hv1, hf₁1, hf₂1, hf₁₂, hf₂₁, hcos_vf1, hs_val, hf₁v, hf₂v]
            have hs2 : s_val ^ 2 = Real.sin α ^ 2 := by rw [← hs_val]; exact hsin_vf2_sq
            nlinarith [Real.sin_sq_add_cos_sq α]
          exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff0))
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsin_vf2_sq with hpos | hneg
        · left; apply ArcSphere.ext; apply Subtype.ext
          rw [hdecomp_v (Real.sin α) hpos]
          simp only [f₁, f₂, rot, Real.cos_add, Real.sin_add, smul_add, smul_smul]; module
        · right; apply ArcSphere.ext; apply Subtype.ext
          rw [hdecomp_v (-Real.sin α) hneg]
          simp only [f₁, f₂, rot, Real.cos_sub, Real.sin_sub, smul_add, smul_smul]; module
      rcases hor_rot with h1 | h1
      · have heq := hang_uniq v hv_ne (θ + dist v u) hθ_add h1.symm
        rw [← heq, add_sub_cancel_left, abs_of_nonneg dist_nonneg]
        exact lt_of_lt_of_le hvu_lt ((min_le_left _ _).trans (min_le_left _ _)) |>.trans (half_lt_self hε)
      · have heq := hang_uniq v hv_ne (θ - dist v u) hθ_sub h1.symm
        rw [← heq, sub_sub_cancel_left, abs_neg, abs_of_nonneg dist_nonneg]
        exact lt_of_lt_of_le hvu_lt ((min_le_left _ _).trans (min_le_left _ _)) |>.trans (half_lt_self hε)
    have him : (fun u : ArcSphere 1 => if hu : u ≠ u₀ then ang u hu else 0) '' Λ.U = I := by
      ext θ
      simp only [Set.mem_image, I, Set.mem_sep_iff]
      constructor
      · rintro ⟨u, huU, rfl⟩
        have hne : u ≠ u₀ := fun h => hu₀ (h ▸ huU)
        simp only [dif_pos hne]
        exact ⟨(hang_spec u hne).1, (hang_spec u hne).2.symm ▸ huU⟩
      · rintro ⟨hθ, hrot⟩
        have hne : rot θ ≠ u₀ := fun h => hu₀ (h ▸ hrot)
        refine ⟨rot θ, hrot, ?_⟩
        simp only [dif_pos hne]
        exact (hang_uniq (rot θ) hne θ hθ rfl).symm
    rw [← him]
    exact Λ.isConnected_U.image _ hang_cont
  -- Since `I ⊆ Ioo 0 (2π)` is open, nonempty, connected: `I = Ioo a b` with `0 ≤ a < b ≤ 2π` and `b - a < 2π`!
  set a := sInf I
  set b := sSup I
  have hI_bdd_below : BddBelow I := ⟨0, fun θ hθ => hθ.1.1.le⟩
  have hI_bdd_above : BddAbove I := ⟨2 * Real.pi, fun θ hθ => hθ.1.2.le⟩
  have hI_eq : I = Set.Ioo a b := by
    ext θ
    constructor
    · intro hθ
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hI_open θ hθ
      have h1 : θ - δ / 2 ∈ I := hball (by rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos (half_pos hδ)]; linarith)
      have h2 : θ + δ / 2 ∈ I := hball (by rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos (half_pos hδ)]; linarith)
      exact ⟨lt_of_le_of_lt (csInf_le hI_bdd_below h1) (by linarith),
        lt_of_lt_of_le (by linarith) (le_csSup hI_bdd_above h2)⟩
    · rintro ⟨ha, hb⟩
      obtain ⟨t₁, ht₁, ht₁_lt⟩ := exists_lt_of_csInf_lt hI_ne ha
      obtain ⟨t₂, ht₂, ht₂_gt⟩ := exists_lt_of_lt_csSup hI_ne hb
      exact hI_conn.isPreconnected.ordConnected.out ht₁ ht₂ ⟨ht₁_lt.le, ht₂_gt.le⟩
  have ha0 : 0 ≤ a := le_csInf hI_ne fun θ hθ => hθ.1.1.le
  have hb2pi : b ≤ 2 * Real.pi := csSup_le hI_ne fun θ hθ => hθ.1.2.le
  have hab : a < b := by obtain ⟨θ, hθ⟩ := hI_ne; rw [hI_eq] at hθ; linarith [hθ.1, hθ.2]
  have hlen_lt : b - a < 2 * Real.pi := by
    by_contra hge; push Not at hge
    have ha_eq : a = 0 := by linarith
    have hb_eq : b = 2 * Real.pi := by linarith
    -- Then `Λ.U = {u₀}ᶜ`, so `closure Λ.U = univ`, contradicting `Λ.regular_open` and `Λ.ne_univ`!
    have hcl : closure Λ.U = Set.univ := by
      apply Set.Subset.antisymm (Set.subset_univ _)
      intro u _
      by_cases hu : u = u₀
      · rw [hu, Metric.mem_closure_iff]; intro ε hε
        set t := min (ε / 2) (Real.pi / 2)
        have ht : 0 < t := lt_min (half_pos hε) (by positivity)
        have htI : t ∈ I := by rw [hI_eq, ha_eq, hb_eq]; exact ⟨ht, by linarith [min_le_right (ε / 2) (Real.pi / 2), Real.pi_pos]⟩
        refine ⟨rot t, htI.2, ?_⟩
        have hrot0 : rot 0 = u₀ := ArcSphere.ext (Subtype.ext (by simp [rot, e₁]))
        rw [← hrot0, hrot_dist 0 t (by simp [abs_of_pos ht]; linarith [min_le_right (ε / 2) (Real.pi / 2)])]
        simp [abs_of_pos ht]; linarith [min_le_left (ε / 2) (Real.pi / 2)]
      · obtain ⟨θ, ⟨hθ, rfl⟩, _⟩ := hrot_surj u hu
        have hθI : θ ∈ I := by rw [hI_eq, ha_eq, hb_eq]; exact hθ
        exact subset_closure hθI.2
    have huniv : Λ.U = Set.univ := by rw [← Λ.regular_open, hcl, interior_univ]
    exact Λ.ne_univ huniv
  have hI_mem : ∀ {t : ℝ}, t ∈ Set.Ioo a b → rot t ∈ Λ.U := fun {t} ht => by
    rw [← hI_eq] at ht; exact ht.2
  have hmem_Ioo : ∀ {t : ℝ}, t ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) → rot t ∈ Λ.U → t ∈ Set.Ioo a b :=
    fun {t} h1 h2 => by rw [← hI_eq]; exact ⟨h1, h2⟩
  -- `PathMetric Λ` is globally isometric to `Ioo a b` via `rot`!
  have hdist_rot : ∀ (t₁ t₂ : Set.Ioo a b),
      dist (⟨rot t₁.1, hI_mem t₁.2⟩ : PathMetric Λ.toOpenDomain) ⟨rot t₂.1, hI_mem t₂.2⟩ = |t₁.1 - t₂.1| := by
    intro t₁ t₂
    apply le_antisymm
    · -- Subdivide `[t₁, t₂]` into `N` equal pieces of length `< π / 2`!
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (|t₁.1 - t₂.1| / (Real.pi / 4))
      let N := N₀ + 1
      have hN : 0 < N := Nat.succ_pos N₀
      have hstep_lt : |t₁.1 - t₂.1| / (N : ℝ) < Real.pi / 2 := by
        have h1 := (div_lt_iff₀ (by positivity : 0 < Real.pi / 4)).mp hN₀
        have h2 : (N₀ : ℝ) < (N : ℝ) := by simp [N]
        rw [div_lt_iff₀ (Nat.cast_pos.mpr hN)]
        nlinarith [Real.pi_pos]
      let grid : Fin (N + 1) → ℝ := fun j =>
        (1 - (j.val : ℝ) / (N : ℝ)) * t₁.1 + ((j.val : ℝ) / (N : ℝ)) * t₂.1
      have hgrid_mem : ∀ j : Fin (N + 1), grid j ∈ Set.Ioo a b := fun j => by
        have h0 : 0 ≤ (j.val : ℝ) / (N : ℝ) := by positivity
        have h1 : (j.val : ℝ) / (N : ℝ) ≤ 1 := (div_le_one (Nat.cast_pos.mpr hN)).mpr (by exact_mod_cast Nat.le_of_lt_succ j.isLt)
        dsimp only [grid]
        constructor
        · rcases eq_or_lt_of_le h0 with h0' | h0'
          · rw [← h0']; linarith [t₁.2.1]
          · rcases eq_or_lt_of_le h1 with h1' | h1'
            · rw [h1']; linarith [t₂.2.1]
            · nlinarith [t₁.2.1, t₂.2.1]
        · rcases eq_or_lt_of_le h0 with h0' | h0'
          · rw [← h0']; linarith [t₁.2.2]
          · rcases eq_or_lt_of_le h1 with h1' | h1'
            · rw [h1']; linarith [t₂.2.2]
            · nlinarith [t₁.2.2, t₂.2.2]
      have hgrid_diff : ∀ i : Fin N, |grid i.castSucc - grid i.succ| = |t₁.1 - t₂.1| / (N : ℝ) := fun i => by
        have hsub : grid i.castSucc - grid i.succ = (t₁.1 - t₂.1) / (N : ℝ) := by
          dsimp only [grid]; simp only [Fin.val_castSucc, Fin.val_succ]; push_cast; ring
        rw [hsub, abs_div, abs_of_pos (a := (N : ℝ)) (Nat.cast_pos.mpr hN)]
      -- On an arc of length `< π / 2`, `sphSeg (rot α) (rot β) u` lies on `rot '' [min α β, max α β] ⊆ Λ.U`!
      have hseg_arc : ∀ α β : ℝ, α ∈ Set.Ioo a b → β ∈ Set.Ioo a b → |α - β| < Real.pi / 2 →
          ∀ u : Set.Icc (0 : ℝ) 1, ArcSphere.sphSeg (rot α) (rot β) u ∈ Λ.U := by
        intro α β hα hβ hlt u
        -- Since `dist (rot α) (rot β) = |α - β| < π/2`, `sphSeg (rot α) (rot β) u` is at distance
        -- `d₁ ≤ |α - β|` from `rot α` and `d₂ = |α - β| - d₁` from `rot β`!
        have hdist_αβ : dist (rot α) (rot β) = |α - β| := hrot_dist α β (by linarith [Real.pi_pos])
        have hadd := ArcSphere.sphSeg_add_dist (by rw [hdist_αβ]; linarith [Real.pi_pos]) u u le_rfl
        rw [dist_self, add_zero, hdist_αβ] at hadd
        set d₁ := dist (rot α) (ArcSphere.sphSeg (rot α) (rot β) u)
        have hd₁_le : d₁ ≤ |α - β| := by linarith [dist_nonneg (x := ArcSphere.sphSeg (rot α) (rot β) u) (y := rot β)]
        -- Let `γ_t := if α ≤ β then α + d₁ else α - d₁ ∈ [min α β, max α β] ⊆ Ioo a b`!
        -- Check `dist (rot γ_t) (rot α) = d₁` and `dist (rot γ_t) (rot β) = |α - β| - d₁`,
        -- and `sphSeg` has the EXACT same inner products with `rot α` and `rot β`, so `sphSeg = rot γ_t`!
        let γ_t : ℝ := if α ≤ β then α + d₁ else α - d₁
        have hγ_mem : γ_t ∈ Set.Ioo a b := by
          dsimp only [γ_t]; split_ifs with hle
          · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hd₁_le
            exact ⟨by linarith [hα.1, dist_nonneg (x := rot α) (y := ArcSphere.sphSeg (rot α) (rot β) u)],
              by linarith [hβ.2]⟩
          · rw [abs_of_pos (sub_pos.mpr (not_le.mp hle))] at hd₁_le
            exact ⟨by linarith [hβ.1], by linarith [hα.2, dist_nonneg (x := rot α) (y := ArcSphere.sphSeg (rot α) (rot β) u)]⟩
        have heq_pt : ArcSphere.sphSeg (rot α) (rot β) u = rot γ_t := by
          by_cases hαβ : α = β
          · subst hαβ
            have hd₁0 : d₁ = 0 := le_antisymm (by simpa using hd₁_le) dist_nonneg
            rw [sphSeg_self]; congr 1; simp [γ_t, hd₁0]
          · -- `rot α` and `rot β` are linearly independent in `ℝ²` (`0 < |α - β| < π / 2`),
            -- and `sphSeg` and `rot γ_t` have identical inner products with both `rot α` and `rot β`!
            have hd₁_nn : 0 ≤ d₁ := dist_nonneg
            have hd_γα : dist (rot α) (rot γ_t) = d₁ := by
              rw [hrot_dist α γ_t]
              · dsimp only [γ_t]; split_ifs <;> simp [abs_of_nonneg hd₁_nn]
              · dsimp only [γ_t]; split_ifs <;> simp [abs_of_nonneg hd₁_nn] <;> linarith [Real.pi_pos, hd₁_le, hlt]
            have hd_γβ : dist (rot γ_t) (rot β) = |α - β| - d₁ := by
              rw [hrot_dist γ_t β]
              · dsimp only [γ_t]; split_ifs with hle
                · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hd₁_le ⊢
                  rw [abs_of_nonpos (by linarith)]; ring
                · rw [abs_of_pos (sub_pos.mpr (not_le.mp hle))] at hd₁_le ⊢
                  rw [abs_of_nonneg (by linarith)]; ring
              · dsimp only [γ_t]; split_ifs with hle
                · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hd₁_le hlt
                  rw [abs_of_nonpos (by linarith)]; linarith [Real.pi_pos, dist_nonneg (x := rot α) (y := ArcSphere.sphSeg (rot α) (rot β) u)]
                · rw [abs_of_pos (sub_pos.mpr (not_le.mp hle))] at hd₁_le hlt
                  rw [abs_of_nonneg (by linarith)]; linarith [Real.pi_pos, dist_nonneg (x := rot α) (y := ArcSphere.sphSeg (rot α) (rot β) u)]
            have hin1 : ⟪(ArcSphere.sphSeg (rot α) (rot β) u).toSphere.1, (rot α).toSphere.1⟫_ℝ =
                ⟪(rot γ_t).toSphere.1, (rot α).toSphere.1⟫_ℝ := by
              have h1 : ⟪(rot α).toSphere.1, (ArcSphere.sphSeg (rot α) (rot β) u).toSphere.1⟫_ℝ = Real.cos d₁ :=
                (Real.cos_arccos (hd_inner_mem_Icc_of_sphere _ _).1 (hd_inner_mem_Icc_of_sphere _ _).2).symm
              have h2 : ⟪(rot α).toSphere.1, (rot γ_t).toSphere.1⟫_ℝ = Real.cos d₁ := by
                rw [← hd_γα]
                exact (Real.cos_arccos (hd_inner_mem_Icc_of_sphere _ _).1 (hd_inner_mem_Icc_of_sphere _ _).2).symm
              rw [← real_inner_comm (rot α).toSphere.1] at h1 h2
              rw [h1, h2]
            have hin2 : ⟪(ArcSphere.sphSeg (rot α) (rot β) u).toSphere.1, (rot β).toSphere.1⟫_ℝ =
                ⟪(rot γ_t).toSphere.1, (rot β).toSphere.1⟫_ℝ := by
              have h1 : ⟪(ArcSphere.sphSeg (rot α) (rot β) u).toSphere.1, (rot β).toSphere.1⟫_ℝ = Real.cos (|α - β| - d₁) := by
                have hd2 : dist (ArcSphere.sphSeg (rot α) (rot β) u) (rot β) = |α - β| - d₁ := by linarith
                rw [← hd2]
                exact (Real.cos_arccos (hd_inner_mem_Icc_of_sphere _ _).1 (hd_inner_mem_Icc_of_sphere _ _).2).symm
              have h2 : ⟪(rot γ_t).toSphere.1, (rot β).toSphere.1⟫_ℝ = Real.cos (|α - β| - d₁) := by
                rw [← hd_γβ]
                exact (Real.cos_arccos (hd_inner_mem_Icc_of_sphere _ _).1 (hd_inner_mem_Icc_of_sphere _ _).2).symm
              rw [h1, h2]
            -- Let `w := sphSeg.1 - (rot γ_t).1`; then `w ⊥ rot α` and `w ⊥ rot β`, and `sin (β - α) ≠ 0`, so `w = 0`!
            set w := (ArcSphere.sphSeg (rot α) (rot β) u).toSphere.1 - (rot γ_t).toSphere.1
            have hwα : ⟪w, (rot α).toSphere.1⟫_ℝ = 0 := by simp [w, inner_sub_left, hin1]
            have hwβ : ⟪w, (rot β).toSphere.1⟫_ℝ = 0 := by simp [w, inner_sub_left, hin2]
            have hsin_ne : Real.sin (β - α) ≠ 0 := by
              rcases lt_or_gt_of_ne hαβ with h1 | h1
              · exact (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr h1) (by
                  rw [abs_of_neg (sub_neg.mpr h1)] at hlt; linarith [Real.pi_pos])).ne'
              · rw [← neg_sub α β, Real.sin_neg]
                exact neg_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr h1) (by
                  rw [abs_of_pos (sub_pos.mpr h1)] at hlt; linarith [Real.pi_pos])).ne'
            have hwe1 : ⟪w, e₁⟫_ℝ = 0 := by
              have h1 : Real.cos α * ⟪w, e₁⟫_ℝ + Real.sin α * ⟪w, e₂⟫_ℝ = 0 := by
                simpa [rot, inner_add_right, inner_smul_right] using hwα
              have h2 : Real.cos β * ⟪w, e₁⟫_ℝ + Real.sin β * ⟪w, e₂⟫_ℝ = 0 := by
                simpa [rot, inner_add_right, inner_smul_right] using hwβ
              have hdet : Real.sin (β - α) * ⟪w, e₁⟫_ℝ = 0 := by
                rw [Real.sin_sub]; linear_combination Real.sin β * h1 - Real.sin α * h2
              exact (mul_eq_zero.mp hdet).resolve_left hsin_ne
            have hwe2 : ⟪w, e₂⟫_ℝ = 0 := by
              have h1 : Real.cos α * ⟪w, e₁⟫_ℝ + Real.sin α * ⟪w, e₂⟫_ℝ = 0 := by
                simpa [rot, inner_add_right, inner_smul_right] using hwα
              have h2 : Real.cos β * ⟪w, e₁⟫_ℝ + Real.sin β * ⟪w, e₂⟫_ℝ = 0 := by
                simpa [rot, inner_add_right, inner_smul_right] using hwβ
              have hdet : Real.sin (β - α) * ⟪w, e₂⟫_ℝ = 0 := by
                rw [Real.sin_sub]; linear_combination -(Real.cos β) * h1 + Real.cos α * h2
              exact (mul_eq_zero.mp hdet).resolve_left hsin_ne
            have hw0 : w = 0 := by
              have hsq1 : e₁ 0 ^ 2 + e₁ 1 ^ 2 = 1 := by
                have := congrArg (· ^ 2) he₁1
                rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Fin.sum_univ_two] at this
                simpa [Real.norm_eq_abs, sq_abs] using this
              rw [PiLp.inner_apply, Fin.sum_univ_two] at hwe1 hwe2
              simp only [e₂, RCLike.inner_apply, RCLike.conj_to_real, Matrix.cons_val_zero, Matrix.cons_val_one] at hwe1 hwe2
              ext i; fin_cases i
              · change w 0 = 0; linear_combination e₁ 0 * hwe1 - e₁ 1 * hwe2 - w 0 * (hsq1 - 1)
              · change w 1 = 0; linear_combination e₁ 1 * hwe1 + e₁ 0 * hwe2 - w 1 * (hsq1 - 1)
            exact ArcSphere.ext (Subtype.ext (sub_eq_zero.mp hw0))
        rw [heq_pt]; exact hI_mem hγ_mem
      let c : GeoChain (sphereAmbient 1) Λ.U (rot t₁.1) (rot t₂.1) :=
        { n := N
          pt := fun j => rot (grid j)
          start_eq := by simp [grid]
          end_eq := by simp [grid]
          step_lt := fun i => by
            rw [hrot_dist _ _ (by rw [hgrid_diff i]; linarith [Real.pi_pos]), hgrid_diff i]; exact hstep_lt
          step_mem := fun i u => hseg_arc (grid i.castSucc) (grid i.succ)
            (hgrid_mem i.castSucc) (hgrid_mem i.succ) (by rw [hgrid_diff i]; exact hstep_lt) u }
      have hle : dist (⟨rot t₁.1, hI_mem t₁.2⟩ : PathMetric Λ.toOpenDomain)
          ⟨rot t₂.1, hI_mem t₂.2⟩ ≤ c.len := by
        change PathMetric.pdist _ _ ≤ c.len
        exact PathMetric.pdist_le_len (D := Λ.toOpenDomain) (x := ⟨rot t₁.1, hI_mem t₁.2⟩)
          (y := ⟨rot t₂.1, hI_mem t₂.2⟩) c
      refine hle.trans (le_of_eq ?_)
      unfold GeoChain.len
      have hterm : ∀ i : Fin N, dist (rot (grid i.castSucc)) (rot (grid i.succ)) = |t₁.1 - t₂.1| / (N : ℝ) := fun i => by
        rw [hrot_dist _ _ (by rw [hgrid_diff i]; linarith [Real.pi_pos]), hgrid_diff i]
      change ∑ i : Fin N, dist (rot (grid i.castSucc)) (rot (grid i.succ)) = _
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ _ ((Nat.cast_ne_zero (R := ℝ)).mpr hN.ne')]
    · -- Lower bound: every chain `c` in `Λ.U` lifts uniquely to angles in `Ioo a b`, with `|θ(i+1) - θ(i)| = dist(c.pt i, c.pt (i+1))`!
      refine le_csInf (PathMetric.pdist_nonempty _ _) ?_
      rintro _ ⟨c, rfl⟩
      have hpt_U : ∀ j : Fin (c.n + 1), c.pt j ∈ Λ.U := fun j => by
        cases h : c.n with
        | zero =>
          have hj0 : j = 0 := Fin.ext (by omega)
          rw [hj0, c.start_eq]; exact hI_mem t₁.2
        | succ m' =>
          by_cases hlast : j.val < c.n
          · let idx : Fin c.n := ⟨j.val, hlast⟩
            have hmem := c.step_mem idx 0
            change ArcSphere.sphSeg (c.pt idx.castSucc) (c.pt idx.succ) 0 ∈ Λ.U at hmem
            rw [ArcSphere.sphSeg_zero (lt_trans (c.step_lt idx) (half_lt_self Real.pi_pos))] at hmem
            exact hmem
          · have hjL : j = Fin.last c.n := Fin.ext (by have := j.isLt; simp only [Fin.val_last]; omega)
            rw [hjL, c.end_eq]; exact hI_mem t₂.2
      have hex_ang : ∀ j : Fin (c.n + 1), ∃ θ ∈ Set.Ioo a b, rot θ = c.pt j := fun j => by
        have hne : c.pt j ≠ u₀ := fun h => hu₀ (h ▸ hpt_U j)
        obtain ⟨θ, ⟨hθ, hrot⟩, _⟩ := hrot_surj (c.pt j) hne
        exact ⟨θ, hmem_Ioo hθ (hrot.symm ▸ hpt_U j), hrot⟩
      choose θ hθ_mem hθ_rot using hex_ang
      have hθ0 : θ 0 = t₁.1 := by
        have h1 : rot (θ 0) = rot t₁.1 := (hθ_rot 0).trans c.start_eq
        have hmem1 : θ 0 ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) := ⟨by linarith [(hθ_mem 0).1], by linarith [(hθ_mem 0).2]⟩
        have hmem2 : t₁.1 ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) := ⟨by linarith [t₁.2.1], by linarith [t₁.2.2]⟩
        exact (hrot_surj (rot t₁.1) (fun h => hu₀ (h ▸ hI_mem t₁.2))).unique ⟨hmem1, h1⟩ ⟨hmem2, rfl⟩
      have hθN : θ (Fin.last c.n) = t₂.1 := by
        have h1 : rot (θ (Fin.last c.n)) = rot t₂.1 := (hθ_rot (Fin.last c.n)).trans c.end_eq
        have hmem1 : θ (Fin.last c.n) ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) :=
          ⟨by linarith [(hθ_mem (Fin.last c.n)).1], by linarith [(hθ_mem (Fin.last c.n)).2]⟩
        have hmem2 : t₂.1 ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) := ⟨by linarith [t₂.2.1], by linarith [t₂.2.2]⟩
        exact (hrot_surj (rot t₂.1) (fun h => hu₀ (h ▸ hI_mem t₂.2))).unique ⟨hmem1, h1⟩ ⟨hmem2, rfl⟩
      -- Key: for each step `i : Fin c.n`, `|θ i.succ - θ i.castSucc| ≤ dist (c.pt i.castSucc) (c.pt i.succ)`!
      -- Why? Because `sphSeg (c.pt i) (c.pt (i+1))` stays in `Λ.U` (avoiding `u₀ = rot 0 = rot (2π)`!),
      -- so it cannot wrap around `0`/`2π`, forcing `|θ i.succ - θ i.castSucc| < π`!
      have hstep_le : ∀ i : Fin c.n, |θ i.succ - θ i.castSucc| ≤ dist (c.pt i.castSucc) (c.pt i.succ) := by
        intro i
        have hlt_pi2 : dist (rot (θ i.castSucc)) (rot (θ i.succ)) < Real.pi / 2 := by
          rw [hθ_rot, hθ_rot]; exact c.step_lt i
        -- If `|θ i.succ - θ i.castSucc| ≤ π`, then `dist = |θ i.succ - θ i.castSucc|` directly!
        -- If `|θ i.succ - θ i.castSucc| > π`, then the short arc `sphSeg` passes through `rot 0 = u₀`!
        rcases le_or_gt |θ i.succ - θ i.castSucc| Real.pi with hle | hgt
        · rw [← hθ_rot i.castSucc, ← hθ_rot i.succ, hrot_dist _ _ (by rwa [abs_sub_comm]), abs_sub_comm]
        · exfalso
          -- Since `|θ i.succ - θ i.castSucc| > π` and both lie in `(0, 2π)`, `2π - |θ i.succ - θ i.castSucc| < π/2`,
          -- so one is `< π/2` and the other is `> 3π/2`; their short great-circle segment crosses `e₁ = u₀`!
          have hcos_gt : 0 < ⟪(rot (θ i.castSucc)).toSphere.1, (rot (θ i.succ)).toSphere.1⟫_ℝ := by
            have := Real.cos_pos_of_mem_Ioo ⟨by linarith [dist_nonneg (x := rot (θ i.castSucc)) (y := rot (θ i.succ)), Real.pi_pos], hlt_pi2⟩
            change 0 < Real.cos (Real.arccos ⟪(rot (θ i.castSucc)).toSphere.1, (rot (θ i.succ)).toSphere.1⟫_ℝ) at this
            rwa [Real.cos_arccos (hd_inner_mem_Icc_of_sphere _ _).1 (hd_inner_mem_Icc_of_sphere _ _).2] at this
          have hs1 := (hθ_mem i.castSucc)
          have hs2 := (hθ_mem i.succ)
          have hsin_opp : Real.sin (θ i.castSucc) * Real.sin (θ i.succ) < 0 := by
            -- One is in `(0, π)` (`sin > 0`) and the other is in `(π, 2π)` (`sin < 0`)!
            have h1_lt : θ i.castSucc < Real.pi ∨ Real.pi < θ i.castSucc := by
              by_contra hnot; push Not at hnot
              have hpi : θ i.castSucc = Real.pi := le_antisymm hnot.2 hnot.1
              rw [hpi] at hgt
              rcases le_or_gt (θ i.succ) Real.pi with h | h
              · rw [abs_of_nonpos (by linarith)] at hgt; linarith [hs2.1]
              · rw [abs_of_pos (by linarith)] at hgt; linarith [hs2.2]
            rcases h1_lt with h1 | h1
            · have h2 : Real.pi < θ i.succ := by
                rcases le_or_gt (θ i.succ) Real.pi with h | h
                · exfalso; rcases le_or_gt (θ i.succ) (θ i.castSucc) with h' | h'
                  · rw [abs_of_nonpos (by linarith)] at hgt; linarith [hs2.1]
                  · rw [abs_of_pos (by linarith)] at hgt; linarith [hs1.1]
                · exact h
              have hsp1 : 0 < Real.sin (θ i.castSucc) := Real.sin_pos_of_pos_of_lt_pi (by linarith [hs1.1]) h1
              have hsp2 : Real.sin (θ i.succ) < 0 := by
                have := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr h2) (by linarith [hs2.2])
                rw [Real.sin_sub, Real.sin_pi, Real.cos_pi] at this; linarith
              nlinarith
            · have h2 : θ i.succ < Real.pi := by
                rcases lt_or_ge (θ i.succ) Real.pi with h | h
                · exact h
                · exfalso; rcases le_or_gt (θ i.succ) (θ i.castSucc) with h' | h'
                  · rw [abs_of_nonpos (by linarith)] at hgt; linarith [hs1.2]
                  · rw [abs_of_pos (by linarith)] at hgt; linarith [hs2.2]
              have hsp1 : Real.sin (θ i.castSucc) < 0 := by
                have := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr h1) (by linarith [hs1.2])
                rw [Real.sin_sub, Real.sin_pi, Real.cos_pi] at this; linarith
              have hsp2 : 0 < Real.sin (θ i.succ) := Real.sin_pos_of_pos_of_lt_pi (by linarith [hs2.1]) h2
              nlinarith
          set s1 := Real.sin (θ i.castSucc)
          set s2 := Real.sin (θ i.succ)
          have hden_ne : s1 - s2 ≠ 0 := fun h => by
            have : s1 = s2 := sub_eq_zero.mp h; rw [this] at hsin_opp; nlinarith [sq_nonneg s2]
          set t := s1 / (s1 - s2)
          have htI : t ∈ Set.Icc (0 : ℝ) 1 := by
            have hs1_ne : s1 ≠ 0 := fun h0 => by rw [h0, zero_mul] at hsin_opp; exact lt_irrefl 0 hsin_opp
            rcases lt_or_gt_of_ne hs1_ne with hs1n | hs1p
            · have hs2p : 0 < s2 := by nlinarith
              exact ⟨div_nonneg_of_nonpos hs1n.le (by linarith), (div_le_one_of_neg (by linarith)).mpr (by linarith)⟩
            · have hs2n : s2 < 0 := by nlinarith
              exact ⟨div_nonneg hs1p.le (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
          -- At parameter `t`, `(1 - t) • rot(θ i) + t • rot(θ (i+1))` is a positive multiple of `e₁`!
          have hZ_eq : (1 - t) • (rot (θ i.castSucc)).toSphere.1 + t • (rot (θ i.succ)).toSphere.1 =
              ((1 - t) * Real.cos (θ i.castSucc) + t * Real.cos (θ i.succ)) • e₁ := by
            have hcoef0 : (1 - t) * s1 + t * s2 = 0 := by dsimp only [t]; field_simp [hden_ne]; ring
            simp only [rot, smul_add, smul_smul]
            have : ((1 - t) * Real.cos (θ i.castSucc)) • e₁ + ((1 - t) * s1) • e₂ +
                ((t * Real.cos (θ i.succ)) • e₁ + (t * s2) • e₂) =
                ((1 - t) * Real.cos (θ i.castSucc) + t * Real.cos (θ i.succ)) • e₁ +
                ((1 - t) * s1 + t * s2) • e₂ := by module
            rw [this, hcoef0, zero_smul, add_zero]
          have hZ_pos_coef : 0 < (1 - t) * Real.cos (θ i.castSucc) + t * Real.cos (θ i.succ) := by
            -- Since `dist (rot θ₁) (rot θ₂) < π / 2` and `|θ₁ - θ₂| > π`, both `cos θ₁ > 0` and `cos θ₂ > 0`!
            have h2pi_lt : 2 * Real.pi - |θ i.succ - θ i.castSucc| < Real.pi / 2 := by
              have hcos_eq : Real.cos (2 * Real.pi - |θ i.succ - θ i.castSucc|) =
                  ⟪(rot (θ i.castSucc)).toSphere.1, (rot (θ i.succ)).toSphere.1⟫_ℝ := by
                rw [Real.cos_two_pi_sub, Real.cos_abs]
                simp only [rot, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
                  RCLike.conj_to_real, real_inner_self_eq_norm_sq, he₁1, he₂1, he₁₂, he₂₁, Real.cos_sub]; ring
              have hd_eq : dist (rot (θ i.castSucc)) (rot (θ i.succ)) = 2 * Real.pi - |θ i.succ - θ i.castSucc| := by
                change Real.arccos _ = _; rw [← hcos_eq]
                exact Real.arccos_cos (by
                  have : |θ i.succ - θ i.castSucc| < 2 * Real.pi := by
                    rw [abs_lt]; constructor <;> linarith [hs1.1, hs1.2, hs2.1, hs2.2]
                  linarith) (by linarith)
              linarith
            have hc1 : 0 < Real.cos (θ i.castSucc) := by
              rcases le_or_gt (θ i.succ) (θ i.castSucc) with hle' | hlt'
              · rw [abs_of_nonpos (by linarith)] at h2pi_lt
                have hgt3 : 3 * Real.pi / 2 < θ i.castSucc := by linarith [hs2.1]
                have := Real.cos_pos_of_mem_Ioo ⟨by linarith [hs1.2], (by linarith : 2 * Real.pi - θ i.castSucc < Real.pi / 2)⟩
                rwa [Real.cos_two_pi_sub] at this
              · rw [abs_of_pos (by linarith)] at h2pi_lt
                exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hs1.1, Real.pi_pos], by linarith [hs2.2]⟩
            have hc2 : 0 < Real.cos (θ i.succ) := by
              rcases le_or_gt (θ i.succ) (θ i.castSucc) with hle' | hlt'
              · rw [abs_of_nonpos (by linarith)] at h2pi_lt
                exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hs2.1, Real.pi_pos], by linarith [hs1.2]⟩
              · rw [abs_of_pos (by linarith)] at h2pi_lt
                have := Real.cos_pos_of_mem_Ioo ⟨by linarith [hs2.2], (by linarith [hs1.1, ha0] : 2 * Real.pi - θ i.succ < Real.pi / 2)⟩
                rwa [Real.cos_two_pi_sub] at this
            rcases eq_or_lt_of_le htI.1 with ht0 | htp
            · rw [← ht0]; linarith
            · rcases eq_or_lt_of_le htI.2 with ht1 | htt
              · rw [ht1]; linarith
              · nlinarith
          have hseg_u₀ : ArcSphere.sphSeg (c.pt i.castSucc) (c.pt i.succ) ⟨t, htI⟩ = u₀ := by
            apply ArcSphere.ext; apply Subtype.ext
            rw [ArcSphere.sphSeg_val (lt_trans (c.step_lt i) (half_lt_self Real.pi_pos)) ⟨t, htI⟩,
              ← hθ_rot i.castSucc, ← hθ_rot i.succ, hZ_eq, norm_smul,
              Real.norm_of_nonneg hZ_pos_coef.le, he₁1, mul_one, smul_smul,
              inv_mul_cancel₀ hZ_pos_coef.ne', one_smul]
          exact hu₀ (hseg_u₀ ▸ c.step_mem i ⟨t, htI⟩)
      -- Telescope `|t₁ - t₂| = |θ 0 - θ N| ≤ ∑ |θ (i+1) - θ i| ≤ c.len`!
      have htele : ∀ (m : ℕ) (f : Fin (m + 1) → ℝ), |f (Fin.last m) - f 0| ≤ ∑ i : Fin m, |f i.succ - f i.castSucc| := by
        intro m f; induction m with
        | zero => simp
        | succ m ih =>
          rw [Fin.sum_univ_castSucc]
          have h1 := ih (fun j => f j.castSucc)
          have hsc : ∀ i : Fin m, |f i.castSucc.succ - f i.castSucc.castSucc| =
              |f i.succ.castSucc - f i.castSucc.castSucc| := fun i => by rw [Fin.succ_castSucc]
          simp_rw [hsc]
          have htri := abs_sub_le (f (Fin.last (m + 1))) (f (Fin.last m).castSucc) (f 0)
          change |f (Fin.last (m + 1)) - f 0| ≤ _
          have h0 : (Fin.castSucc (0 : Fin (m + 1))) = 0 := rfl
          rw [h0] at h1
          have hlast : (Fin.last m).succ = Fin.last (m + 1) := rfl
          rw [hlast]; linarith
      calc |t₁.1 - t₂.1| = |θ (Fin.last c.n) - θ 0| := by rw [hθ0, hθN, abs_sub_comm]
        _ ≤ ∑ i : Fin c.n, |θ i.succ - θ i.castSucc| := htele c.n θ
        _ ≤ ∑ i : Fin c.n, dist (c.pt i.castSucc) (c.pt i.succ) := Finset.sum_le_sum fun i _ => hstep_le i
  -- Therefore `PathCompletion Λ` is globally isometric to `Icc a b`, and `ζ ∈ bdry Λ` corresponds to `a` or `b`!
  -- Construct `e_1 : PathCompletion Λ ≃ Icc a b` directly!
  let ι_ab : PathMetric Λ.toOpenDomain → Set.Icc a b := fun ω =>
    let hne : ω.val ≠ u₀ := fun h => hu₀ (h ▸ ω.mem)
    let θ := Classical.choose (hrot_surj ω.val hne)
    have hθ : θ ∈ Set.Ioo a b := hmem_Ioo (Classical.choose_spec (hrot_surj ω.val hne)).1.1
      ((Classical.choose_spec (hrot_surj ω.val hne)).1.2.symm ▸ ω.mem)
    ⟨θ, hθ.1.le, hθ.2.le⟩
  have hι_ab_isom : Isometry ι_ab := by
    rw [isometry_iff_dist_eq]
    intro ω₁ ω₂
    have h1 := Classical.choose_spec (hrot_surj ω₁.val (fun h => hu₀ (h ▸ ω₁.mem)))
    have h2 := Classical.choose_spec (hrot_surj ω₂.val (fun h => hu₀ (h ▸ ω₂.mem)))
    have hθ₁ : Classical.choose (hrot_surj ω₁.val (fun h => hu₀ (h ▸ ω₁.mem))) ∈ Set.Ioo a b :=
      hmem_Ioo h1.1.1 (h1.1.2.symm ▸ ω₁.mem)
    have hθ₂ : Classical.choose (hrot_surj ω₂.val (fun h => hu₀ (h ▸ ω₂.mem))) ∈ Set.Ioo a b :=
      hmem_Ioo h2.1.1 (h2.1.2.symm ▸ ω₂.mem)
    have hdist := hdist_rot ⟨_, hθ₁⟩ ⟨_, hθ₂⟩
    have hω₁_eq : (⟨rot (Classical.choose (hrot_surj ω₁.val (fun h => hu₀ (h ▸ ω₁.mem)))), hI_mem hθ₁⟩ :
        PathMetric Λ.toOpenDomain) = ω₁ := PathMetric.ext h1.1.2
    have hω₂_eq : (⟨rot (Classical.choose (hrot_surj ω₂.val (fun h => hu₀ (h ▸ ω₂.mem)))), hI_mem hθ₂⟩ :
        PathMetric Λ.toOpenDomain) = ω₂ := PathMetric.ext h2.1.2
    rw [hω₁_eq, hω₂_eq] at hdist
    exact hdist.symm
  have hι_ab_rot : ∀ t : Set.Ioo a b, ι_ab ⟨rot t.1, hI_mem t.2⟩ = ⟨t.1, t.2.1.le, t.2.2.le⟩ := fun t => by
    apply Subtype.ext
    have hne : rot t.1 ≠ u₀ := fun h => hu₀ (h ▸ hI_mem t.2)
    exact ((Classical.choose_spec (hrot_surj (rot t.1) hne)).2 t.1
      ⟨⟨by linarith [t.2.1], by linarith [t.2.2]⟩, rfl⟩).symm
  let Φ_ab : PathCompletion Λ.toOpenDomain → Set.Icc a b :=
    UniformSpace.Completion.extension ι_ab
  have hΦ_ab_isom : Isometry Φ_ab := by
    rw [isometry_iff_dist_eq]
    intro p₁ p₂
    have hcl : IsClosed { z : PathCompletion Λ.toOpenDomain × PathCompletion Λ.toOpenDomain |
        dist (Φ_ab z.1) (Φ_ab z.2) = dist z.1 z.2 } :=
      isClosed_eq ((UniformSpace.Completion.continuous_extension.comp continuous_fst).dist
        (UniformSpace.Completion.continuous_extension.comp continuous_snd)) (continuous_fst.dist continuous_snd)
    have hdense := (PathCompletion.denseRange_ofPt Λ.toOpenDomain).prodMap (PathCompletion.denseRange_ofPt Λ.toOpenDomain)
    have hsub : Set.range (fun z : PathMetric Λ.toOpenDomain × PathMetric Λ.toOpenDomain =>
        (PathCompletion.ofPt z.1, PathCompletion.ofPt z.2)) ⊆
        { z : PathCompletion Λ.toOpenDomain × PathCompletion Λ.toOpenDomain |
          dist (Φ_ab z.1) (Φ_ab z.2) = dist z.1 z.2 } := by
      rintro _ ⟨⟨x, y⟩, rfl⟩
      simp only [Set.mem_ofPred_eq, Φ_ab, PathCompletion.ofPt,
        UniformSpace.Completion.extension_coe hι_ab_isom.uniformContinuous, hι_ab_isom.dist_eq,
        UniformSpace.Completion.dist_eq]
    have huniv : Set.univ ⊆ { z : PathCompletion Λ.toOpenDomain × PathCompletion Λ.toOpenDomain |
        dist (Φ_ab z.1) (Φ_ab z.2) = dist z.1 z.2 } := by
      rw [← hdense.closure_eq]; exact closure_minimal hsub hcl
    exact huniv (Set.mem_univ (p₁, p₂))
  have hΦ_ab_surj : Function.Surjective Φ_ab := by
    have hcl : IsClosed (Set.range Φ_ab) := hΦ_ab_isom.isClosedEmbedding.isClosed_range
    have hIoo_sub : { t : Set.Icc a b | t.1 ∈ Set.Ioo a b } ⊆ Set.range Φ_ab := by
      rintro ⟨t, _, _⟩ ht
      refine ⟨PathCompletion.ofPt ⟨rot t, hI_mem ht⟩, ?_⟩
      change UniformSpace.Completion.extension ι_ab (PathCompletion.ofPt _) = _
      rw [PathCompletion.ofPt, UniformSpace.Completion.extension_coe hι_ab_isom.uniformContinuous]
      exact hι_ab_rot ⟨t, ht⟩
    have hdense : Dense { t : Set.Icc a b | t.1 ∈ Set.Ioo a b } := by
      intro ⟨t, hta, htb⟩
      rw [Metric.mem_closure_iff]; intro ε hε
      rcases eq_or_lt_of_le hta with rfl | hta'
      · set s := min (a + ε / 2) ((a + b) / 2)
        refine ⟨⟨s, le_min (by linarith) (by linarith),
          by linarith [min_le_right (a + ε / 2) ((a + b) / 2)]⟩,
          ⟨lt_min (by linarith) (by linarith), lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩, ?_⟩
        rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith [lt_min (by linarith : a < a + ε / 2) (by linarith : a < (a + b) / 2)])]
        linarith [min_le_left (a + ε / 2) ((a + b) / 2)]
      · rcases eq_or_lt_of_le htb with rfl | htb'
        · set s := max (b - ε / 2) ((a + b) / 2)
          refine ⟨⟨s, by linarith [le_max_right (b - ε / 2) ((a + b) / 2)],
            max_le (by linarith) (by linarith)⟩,
            ⟨lt_of_lt_of_le (by linarith) (le_max_right _ _), max_lt (by linarith) (by linarith)⟩, ?_⟩
          rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith [max_lt (by linarith : b - ε / 2 < b) (by linarith : (a + b) / 2 < b)])]
          linarith [le_max_left (b - ε / 2) ((a + b) / 2)]
        · exact ⟨⟨t, hta, htb⟩, ⟨hta', htb'⟩, by simpa using hε⟩
    have huniv : Set.univ ⊆ Set.range Φ_ab := by
      rw [← hdense.closure_eq]; exact closure_minimal hIoo_sub hcl
    intro t
    exact huniv (Set.mem_univ t)
  have hproj_rot : ∀ p : PathCompletion Λ.toOpenDomain, PathCompletion.proj Λ.toOpenDomain p = rot (Φ_ab p).1 := by
    have hcl : IsClosed { p : PathCompletion Λ.toOpenDomain | PathCompletion.proj Λ.toOpenDomain p = rot (Φ_ab p).1 } :=
      isClosed_eq (PathCompletion.continuous_proj _) (hrot_cont.comp (continuous_subtypeVal.comp hΦ_ab_isom.continuous))
    have hsub : Set.range (PathCompletion.ofPt : PathMetric Λ.toOpenDomain → _) ⊆
        { p : PathCompletion Λ.toOpenDomain | PathCompletion.proj Λ.toOpenDomain p = rot (Φ_ab p).1 } := by
      rintro _ ⟨ω, rfl⟩
      simp only [Set.mem_ofPred_eq]
      rw [PathCompletion.proj_ofPt]
      have hΦω : Φ_ab (PathCompletion.ofPt ω) = ι_ab ω :=
        UniformSpace.Completion.extension_coe hι_ab_isom.uniformContinuous ω
      rw [hΦω]
      exact (Classical.choose_spec (hrot_surj ω.val (fun h => hu₀ (h ▸ ω.mem)))).1.2.symm
    have huniv : Set.univ ⊆ { p : PathCompletion Λ.toOpenDomain | PathCompletion.proj Λ.toOpenDomain p = rot (Φ_ab p).1 } := by
      rw [← (PathCompletion.denseRange_ofPt Λ.toOpenDomain).closure_eq]; exact closure_minimal hsub hcl
    intro p
    exact huniv (Set.mem_univ p)
  let Φ_equiv := Equiv.ofBijective Φ_ab ⟨hΦ_ab_isom.injective, hΦ_ab_surj⟩
  refine ⟨a, b, hab, hlen_lt, e₁, e₂, he₁1, he₂1, he₁₂, Φ_equiv, hΦ_ab_isom, fun p => by rw [hproj_rot p]; rfl, fun p => ?_⟩
  constructor
  · intro hpB
    by_contra hnot; push Not at hnot
    have hIoo : (Φ_ab p).1 ∈ Set.Ioo a b :=
      ⟨lt_of_le_of_ne (Φ_ab p).2.1 (Ne.symm hnot.1), lt_of_le_of_ne (Φ_ab p).2.2 hnot.2⟩
    have hU : PathCompletion.proj Λ.toOpenDomain p ∈ Λ.U := by rw [hproj_rot]; exact hI_mem hIoo
    exact hpB ((PathCompletion.range_ofPt_eq_preimage Λ.toOpenDomain).symm ▸ hU)
  · intro hend ⟨ω, hω⟩
    have hΦ_eq : Φ_ab p = ι_ab ω := by
      rw [← hω]; exact UniformSpace.Completion.extension_coe hι_ab_isom.uniformContinuous ω
    have hθ_mem : (ι_ab ω).1 ∈ Set.Ioo a b :=
      hmem_Ioo (Classical.choose_spec (hrot_surj ω.val (fun h => hu₀ (h ▸ ω.mem)))).1.1
        ((Classical.choose_spec (hrot_surj ω.val (fun h => hu₀ (h ▸ ω.mem)))).1.2.symm ▸ ω.mem)
    change (Φ_ab p).1 = a ∨ (Φ_ab p).1 = b at hend
    rw [hΦ_eq] at hend
    rcases hend with ha' | hb'
    · linarith [hθ_mem.1]
    · linarith [hθ_mem.2]

set_option maxHeartbeats 600000 in
/-- **1D Regular Boundary Half-Ball Helper (`S^1`):**
    Any `ζ ∈ bdry Λ` for `Λ : ProperSphericalDomain 1` admits a 1D half-ball chart
    `B_{Λ̂}(ζ, r_ζ) ≃ { u ∈ S^1 | dist u (proj ζ) < r_ζ ∧ ⟪n_ζ, u⟫ ≤ 0 }` (`‖n_ζ‖ = 1`, `n_ζ ⊥ proj ζ`),
    agreeing with `proj` on `Λ.U`! -/
lemma dim1_halfBall_at_bdry (Λ : ProperSphericalDomain 1)
    {ζ : PathCompletion Λ.toOpenDomain} (hζB : ζ ∈ PathCompletion.bdry Λ.toOpenDomain) :
    ∃ (r_ζ : ℝ) (hr_ζ : 0 < r_ζ) (_ : r_ζ < Real.pi / 4)
      (n_ζ : EuclideanVec 2) (_ : ‖n_ζ‖ = 1)
      (_ : ⟪n_ζ, (PathCompletion.proj Λ.toOpenDomain ζ).toSphere.1⟫_ℝ = 0)
      (e_ζ : Metric.ball ζ r_ζ ≃
        { u : Metric.sphere (0 : EuclideanVec 2) 1 //
            sphericalArcDist u (PathCompletion.proj Λ.toOpenDomain ζ).toSphere < r_ζ ∧
            ⟪n_ζ, u.1⟫_ℝ ≤ 0 }),
      (e_ζ ⟨ζ, Metric.mem_ball_self hr_ζ⟩).1 = (PathCompletion.proj Λ.toOpenDomain ζ).toSphere ∧
      (∀ a b : Metric.ball ζ r_ζ, dist a.1 b.1 = sphericalArcDist (e_ζ a).1 (e_ζ b).1) ∧
      (∀ a : Metric.ball ζ r_ζ, a.1 ∈ PathCompletion.bdry Λ.toOpenDomain ↔ ⟪n_ζ, (e_ζ a).1.1⟫_ℝ = 0) ∧
      (∀ (ω : PathMetric Λ.toOpenDomain) (hω : PathCompletion.ofPt ω ∈ Metric.ball ζ r_ζ),
        (e_ζ ⟨PathCompletion.ofPt ω, hω⟩).1 = ω.val.toSphere) := by
  obtain ⟨a, b, hab, _, e₁, e₂, he₁1, he₂1, he₁₂, Φ_equiv, hΦ_isom, hproj_eq, hbdry_iff⟩ :=
    dim1_completion_equiv_Icc Λ
  have he₂₁ : ⟪e₂, e₁⟫_ℝ = 0 := by rw [real_inner_comm]; exact he₁₂
  let rot : ℝ → ArcSphere 1 := fun θ =>
    ⟨⟨Real.cos θ • e₁ + Real.sin θ • e₂, by
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖Real.cos θ • e₁ + Real.sin θ • e₂‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real, real_inner_self_eq_norm_sq, he₁1, he₂1, he₁₂, he₂₁]
        nlinarith [Real.sin_sq_add_cos_sq θ]
      nlinarith [norm_nonneg (Real.cos θ • e₁ + Real.sin θ • e₂)]⟩⟩
  have hrot_dist : ∀ s t : ℝ, |s - t| ≤ Real.pi → dist (rot s) (rot t) = |s - t| := fun s t hle => by
    change Real.arccos ⟪Real.cos s • e₁ + Real.sin s • e₂, Real.cos t • e₁ + Real.sin t • e₂⟫_ℝ = |s - t|
    have hin : ⟪Real.cos s • e₁ + Real.sin s • e₂, Real.cos t • e₁ + Real.sin t • e₂⟫_ℝ = Real.cos (s - t) := by
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq, he₁1, he₂1, he₁₂, he₂₁, Real.cos_sub]; ring
    rw [hin, ← Real.cos_abs, Real.arccos_cos (abs_nonneg _) hle]
  have hproj_rot : ∀ p : PathCompletion Λ.toOpenDomain, PathCompletion.proj Λ.toOpenDomain p = rot (Φ_equiv p).1 :=
    fun p => ArcSphere.ext (Subtype.ext (hproj_eq p))
  have hζ_end : (Φ_equiv ζ).1 = a ∨ (Φ_equiv ζ).1 = b := (hbdry_iff ζ).mp hζB
  set r_ζ := min (Real.pi / 8) ((b - a) / 2)
  have hr_ζ : 0 < r_ζ := lt_min (by positivity) (half_pos (sub_pos.mpr hab))
  have hr_ζ_lt : r_ζ < Real.pi / 4 := lt_of_le_of_lt (min_le_left _ _) (by linarith [Real.pi_pos])
  set θ_ζ := (Φ_equiv ζ).1
  let sgn : ℝ := if θ_ζ = a then -1 else 1
  let n_ζ : EuclideanVec 2 := sgn • ((-Real.sin θ_ζ) • e₁ + Real.cos θ_ζ • e₂)
  have hn_ζ_norm : ‖n_ζ‖ = 1 := by
    have htang : ‖(-Real.sin θ_ζ) • e₁ + Real.cos θ_ζ • e₂‖ = 1 := by
      have hsq : ‖(-Real.sin θ_ζ) • e₁ + Real.cos θ_ζ • e₂‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real, real_inner_self_eq_norm_sq, he₁1, he₂1, he₁₂, he₂₁]
        nlinarith [Real.sin_sq_add_cos_sq θ_ζ]
      nlinarith [norm_nonneg ((-Real.sin θ_ζ) • e₁ + Real.cos θ_ζ • e₂)]
    have hsgn : |sgn| = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
    rw [norm_smul, Real.norm_eq_abs, hsgn, htang, mul_one]
  have hn_ζ_orth : ⟪n_ζ, (PathCompletion.proj Λ.toOpenDomain ζ).toSphere.1⟫_ℝ = 0 := by
    rw [hproj_rot]
    simp only [n_ζ, rot, inner_smul_left, inner_add_left, inner_add_right, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, he₁1, he₂1, he₁₂, he₂₁]; ring
  have hinner_rot : ∀ t : ℝ, ⟪n_ζ, (rot t).toSphere.1⟫_ℝ = sgn * Real.sin (t - θ_ζ) := fun t => by
    simp only [n_ζ, rot, inner_smul_left, inner_add_left, inner_add_right, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, he₁1, he₂1, he₁₂, he₂₁, Real.sin_sub]; ring
  have hdist_θ : ∀ q : PathCompletion Λ.toOpenDomain, |(Φ_equiv q).1 - θ_ζ| = dist q ζ := fun q => by
    have h1 := hΦ_isom.dist_eq q ζ
    rw [Subtype.dist_eq, Real.dist_eq] at h1; exact h1
  have hball_mem : ∀ q : Metric.ball ζ r_ζ,
      sphericalArcDist (PathCompletion.proj Λ.toOpenDomain q.1).toSphere
        (PathCompletion.proj Λ.toOpenDomain ζ).toSphere < r_ζ ∧
      ⟪n_ζ, (PathCompletion.proj Λ.toOpenDomain q.1).toSphere.1⟫_ℝ ≤ 0 := by
    intro q
    have hdq : |(Φ_equiv q.1).1 - θ_ζ| < r_ζ := by rw [hdist_θ]; exact Metric.mem_ball.mp q.2
    refine ⟨?_, ?_⟩
    · rw [hproj_rot, hproj_rot]
      change dist (rot (Φ_equiv q.1).1) (rot θ_ζ) < r_ζ
      rw [hrot_dist _ _ (by linarith [hr_ζ_lt])]; exact hdq
    · rw [hproj_rot, hinner_rot]
      rcases hζ_end with ha_eq | hb_eq
      · have hsgn : sgn = -1 := by simp [sgn, θ_ζ, ha_eq]
        rw [hsgn]
        have hdiff_nn : 0 ≤ (Φ_equiv q.1).1 - θ_ζ := by linarith [(Φ_equiv q.1).2.1, ha_eq]
        have hsin_nn : 0 ≤ Real.sin ((Φ_equiv q.1).1 - θ_ζ) :=
          Real.sin_nonneg_of_nonneg_of_le_pi hdiff_nn (by linarith [abs_lt.mp hdq, hr_ζ_lt])
        linarith
      · have hne_a : θ_ζ ≠ a := by dsimp only [θ_ζ]; linarith
        have hsgn : sgn = 1 := by simp [sgn, hne_a]
        rw [hsgn, one_mul]
        have hdiff_np : (Φ_equiv q.1).1 - θ_ζ ≤ 0 := by linarith [(Φ_equiv q.1).2.2, hb_eq]
        have hsin_np : Real.sin ((Φ_equiv q.1).1 - θ_ζ) ≤ 0 := by
          have := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr (by linarith : (Φ_equiv q.1).1 ≤ θ_ζ))
            (by linarith [abs_lt.mp hdq, hr_ζ_lt])
          rw [show θ_ζ - (Φ_equiv q.1).1 = -((Φ_equiv q.1).1 - θ_ζ) by ring, Real.sin_neg] at this; linarith
        exact hsin_np
  let F : Metric.ball ζ r_ζ →
      { u : Metric.sphere (0 : EuclideanVec 2) 1 //
          sphericalArcDist u (PathCompletion.proj Λ.toOpenDomain ζ).toSphere < r_ζ ∧ ⟪n_ζ, u.1⟫_ℝ ≤ 0 } :=
    fun q => ⟨(PathCompletion.proj Λ.toOpenDomain q.1).toSphere, hball_mem q⟩
  have hF_isom : ∀ q₁ q₂ : Metric.ball ζ r_ζ, dist q₁.1 q₂.1 = sphericalArcDist (F q₁).1 (F q₂).1 := by
    intro q₁ q₂
    have h1 := hΦ_isom.dist_eq q₁.1 q₂.1
    have hd1 : |(Φ_equiv q₁.1).1 - θ_ζ| < r_ζ := by rw [hdist_θ]; exact Metric.mem_ball.mp q₁.2
    have hd2 : |(Φ_equiv q₂.1).1 - θ_ζ| < r_ζ := by rw [hdist_θ]; exact Metric.mem_ball.mp q₂.2
    have hdiff_le : |(Φ_equiv q₁.1).1 - (Φ_equiv q₂.1).1| ≤ Real.pi := by
      have := abs_sub_le (Φ_equiv q₁.1).1 θ_ζ (Φ_equiv q₂.1).1
      rw [abs_sub_comm θ_ζ] at this; linarith [hr_ζ_lt]
    change dist q₁.1 q₂.1 = dist (PathCompletion.proj Λ.toOpenDomain q₁.1) (PathCompletion.proj Λ.toOpenDomain q₂.1)
    rw [hproj_rot, hproj_rot, hrot_dist _ _ hdiff_le]
    simpa [Subtype.dist_eq, Real.dist_eq] using h1.symm
  have hF_bij : Function.Bijective F := by
    constructor
    · intro q₁ q₂ h
      apply Subtype.ext; apply eq_of_dist_eq_zero
      rw [hF_isom q₁ q₂, congrArg Subtype.val h, sphericalArcDist_self]
    · rintro ⟨u, hu_dist, hu_le⟩
      set α := sphericalArcDist u (PathCompletion.proj Λ.toOpenDomain ζ).toSphere
      have hα0 : 0 ≤ α := hd_sphericalArcDist_nonneg _ _
      have hα_lt : α < r_ζ := hu_dist
      let t_u : ℝ := θ_ζ - sgn * α
      have ht_mem : t_u ∈ Set.Icc a b := by
        dsimp only [t_u, sgn]
        rcases hζ_end with ha_eq | hb_eq
        · have : θ_ζ = a := ha_eq
          simp only [this, ↓reduceIte]
          exact ⟨by linarith, by linarith [min_le_right (Real.pi / 8) ((b - a) / 2)]⟩
        · have hne_a : θ_ζ ≠ a := by dsimp only [θ_ζ]; linarith
          simp only [hne_a, ↓reduceIte]
          exact ⟨by linarith [hb_eq, min_le_right (Real.pi / 8) ((b - a) / 2)], by linarith [hb_eq]⟩
      have hrot_tu : (rot t_u).toSphere = u := by
        have hcos_u : ⟪u.1, (rot θ_ζ).toSphere.1⟫_ℝ = Real.cos α := by
          have h1 := (Real.cos_arccos (hd_inner_mem_Icc_of_sphere u (PathCompletion.proj Λ.toOpenDomain ζ).toSphere).1
            (hd_inner_mem_Icc_of_sphere u (PathCompletion.proj Λ.toOpenDomain ζ).toSphere).2).symm
          change ⟪u.1, (PathCompletion.proj Λ.toOpenDomain ζ).toSphere.1⟫_ℝ = Real.cos α at h1
          rwa [hproj_rot] at h1
        have hsin_u : ⟪u.1, n_ζ⟫_ℝ = -Real.sin α := by
          have h1 : ⟪u.1, (rot θ_ζ).toSphere.1⟫_ℝ ^ 2 + ⟪u.1, n_ζ⟫_ℝ ^ 2 = 1 := by
            have hu_dec : ⟪u.1, e₁⟫_ℝ ^ 2 + ⟪u.1, e₂⟫_ℝ ^ 2 = 1 := by
              have hsq1 : e₁ 0 ^ 2 + e₁ 1 ^ 2 = 1 := by
                have := congrArg (· ^ 2) he₁1
                rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Fin.sum_univ_two] at this
                simpa [Real.norm_eq_abs, sq_abs] using this
              have hsq2 : e₂ 0 ^ 2 + e₂ 1 ^ 2 = 1 := by
                have := congrArg (· ^ 2) he₂1
                rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Fin.sum_univ_two] at this
                simpa [Real.norm_eq_abs, sq_abs] using this
              have h12 : e₁ 0 * e₂ 0 + e₁ 1 * e₂ 1 = 0 := by
                rw [PiLp.inner_apply, Fin.sum_univ_two] at he₁₂
                simpa [RCLike.inner_apply, RCLike.conj_to_real, mul_comm] using he₁₂
              have hdet2 : (e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0) ^ 2 = 1 := by
                have h := sq_nonneg (e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0)
                have hid : (e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0) ^ 2 + (e₁ 0 * e₂ 0 + e₁ 1 * e₂ 1) ^ 2 =
                    (e₁ 0 ^ 2 + e₁ 1 ^ 2) * (e₂ 0 ^ 2 + e₂ 1 ^ 2) := by ring
                rw [h12, hsq1, hsq2] at hid; linarith
              have hu01 : u.1 0 ^ 2 + u.1 1 ^ 2 = 1 := by
                have := congrArg (· ^ 2) (mem_sphere_zero_iff_norm.mp u.2)
                rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Fin.sum_univ_two] at this
                simpa [Real.norm_eq_abs, sq_abs] using this
              rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
              simp only [RCLike.inner_apply, RCLike.conj_to_real]
              rcases sq_eq_one_iff.mp hdet2 with hd1 | hdm1
              · have hsum0 : (e₂ 0 + e₁ 1) ^ 2 + (e₂ 1 - e₁ 0) ^ 2 = 0 := by
                  linear_combination hsq1 + hsq2 - 2 * hd1
                have he20 : e₂ 0 = -e₁ 1 := by nlinarith [sq_nonneg (e₂ 0 + e₁ 1), sq_nonneg (e₂ 1 - e₁ 0)]
                have he21 : e₂ 1 = e₁ 0 := by nlinarith [sq_nonneg (e₂ 0 + e₁ 1), sq_nonneg (e₂ 1 - e₁ 0)]
                rw [he20, he21]
                linear_combination (u.1 0 ^ 2 + u.1 1 ^ 2) * hsq1 + hu01
              · have hsum0 : (e₂ 0 - e₁ 1) ^ 2 + (e₂ 1 + e₁ 0) ^ 2 = 0 := by
                  linear_combination hsq1 + hsq2 + 2 * hdm1
                have he20 : e₂ 0 = e₁ 1 := by nlinarith [sq_nonneg (e₂ 0 - e₁ 1), sq_nonneg (e₂ 1 + e₁ 0)]
                have he21 : e₂ 1 = -e₁ 0 := by nlinarith [sq_nonneg (e₂ 0 - e₁ 1), sq_nonneg (e₂ 1 + e₁ 0)]
                rw [he20, he21]
                linear_combination (u.1 0 ^ 2 + u.1 1 ^ 2) * hsq1 + hu01
            have ha1 : ⟪u.1, (rot θ_ζ).toSphere.1⟫_ℝ = Real.cos θ_ζ * ⟪u.1, e₁⟫_ℝ + Real.sin θ_ζ * ⟪u.1, e₂⟫_ℝ := by
              simp [rot, inner_add_right, inner_smul_right]
            have ha2 : ⟪u.1, n_ζ⟫_ℝ = sgn * (-Real.sin θ_ζ * ⟪u.1, e₁⟫_ℝ + Real.cos θ_ζ * ⟪u.1, e₂⟫_ℝ) := by
              simp [n_ζ, inner_smul_right, inner_add_right]; ring
            have hs2 : sgn ^ 2 = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
            rw [ha1, ha2, mul_pow, hs2, one_mul]
            nlinarith [Real.sin_sq_add_cos_sq θ_ζ, hu_dec]
          rw [hcos_u] at h1
          have hsq : ⟪u.1, n_ζ⟫_ℝ ^ 2 = Real.sin α ^ 2 := by linarith [Real.sin_sq_add_cos_sq α]
          have hle0 : ⟪u.1, n_ζ⟫_ℝ ≤ 0 := by rwa [real_inner_comm]
          have hsin_nn : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα0 (by linarith [hα_lt, hr_ζ_lt])
          nlinarith
        have hcos_r : ⟪(rot t_u).toSphere.1, (rot θ_ζ).toSphere.1⟫_ℝ = Real.cos α := by
          have h1 : ⟪(rot t_u).toSphere.1, (rot θ_ζ).toSphere.1⟫_ℝ = Real.cos (t_u - θ_ζ) := by
            simp only [rot, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
              RCLike.conj_to_real, real_inner_self_eq_norm_sq, he₁1, he₂1, he₁₂, he₂₁, Real.cos_sub]; ring
          rw [h1]; dsimp only [t_u, sgn]; split_ifs <;> simp [Real.cos_neg]
        have hsin_r : ⟪(rot t_u).toSphere.1, n_ζ⟫_ℝ = -Real.sin α := by
          rw [real_inner_comm, hinner_rot]
          dsimp only [t_u, sgn]; split_ifs <;> simp [Real.sin_neg]
        have hdiff_sq : ‖(rot t_u).toSphere.1 - u.1‖ ^ 2 = 0 := by
          have heq_f : ∀ v : Metric.sphere (0 : EuclideanVec 2) 1,
              ⟪v.1, (rot θ_ζ).toSphere.1⟫_ℝ = Real.cos α → ⟪v.1, n_ζ⟫_ℝ = -Real.sin α →
              v.1 = Real.cos α • (rot θ_ζ).toSphere.1 - Real.sin α • n_ζ := by
            intro v hvc hvs
            have h0 : ‖v.1 - (Real.cos α • (rot θ_ζ).toSphere.1 - Real.sin α • n_ζ)‖ ^ 2 = 0 := by
              rw [← real_inner_self_eq_norm_sq]
              have hv1 : ⟪v.1, v.1⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp v.2]; norm_num
              have hrt1 : ⟪(rot θ_ζ).toSphere.1, (rot θ_ζ).toSphere.1⟫_ℝ = 1 := by
                rw [real_inner_self_eq_norm_sq, (rot θ_ζ).norm_vec]; norm_num
              have hn1 : ⟪n_ζ, n_ζ⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hn_ζ_norm]; norm_num
              have ho1 : ⟪n_ζ, (rot θ_ζ).toSphere.1⟫_ℝ = 0 := by rwa [hproj_rot] at hn_ζ_orth
              have ho2 : ⟪(rot θ_ζ).toSphere.1, n_ζ⟫_ℝ = 0 := by rw [real_inner_comm]; exact ho1
              have hrtv : ⟪(rot θ_ζ).toSphere.1, v.1⟫_ℝ = Real.cos α := by rw [real_inner_comm]; exact hvc
              have hnv : ⟪n_ζ, v.1⟫_ℝ = -Real.sin α := by rw [real_inner_comm]; exact hvs
              simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
                RCLike.conj_to_real, hv1, hrt1, hn1, ho1, ho2, hvc, hvs, hrtv, hnv]
              nlinarith [Real.sin_sq_add_cos_sq α]
            exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
          rw [heq_f (rot t_u).toSphere hcos_r hsin_r, heq_f u hcos_u hsin_u, sub_self, norm_zero, zero_pow two_ne_zero]
        exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq)))
      let q := Φ_equiv.symm ⟨t_u, ht_mem⟩
      have hq_ball : q ∈ Metric.ball ζ r_ζ := by
        rw [Metric.mem_ball, ← hdist_θ]
        have hΦq : (Φ_equiv q).1 = t_u := congrArg Subtype.val (Φ_equiv.apply_symm_apply ⟨t_u, ht_mem⟩)
        rw [hΦq]
        dsimp only [t_u, sgn]; split_ifs <;> simp [abs_of_nonneg hα0, hα_lt]
      refine ⟨⟨q, hq_ball⟩, Subtype.ext ?_⟩
      change (PathCompletion.proj Λ.toOpenDomain q).toSphere = u
      rw [hproj_rot]
      have hΦq : (Φ_equiv q).1 = t_u := congrArg Subtype.val (Φ_equiv.apply_symm_apply ⟨t_u, ht_mem⟩)
      rw [hΦq, hrot_tu]
  let e_ζ := Equiv.ofBijective F hF_bij
  refine ⟨r_ζ, hr_ζ, hr_ζ_lt, n_ζ, hn_ζ_norm, hn_ζ_orth, e_ζ, rfl, hF_isom, ?_, fun ω hω => by simp [e_ζ, F]⟩
  intro q
  change q.1 ∈ PathCompletion.bdry Λ.toOpenDomain ↔ ⟪n_ζ, (PathCompletion.proj Λ.toOpenDomain q.1).toSphere.1⟫_ℝ = 0
  rw [hproj_rot, hinner_rot]
  have hdq : |(Φ_equiv q.1).1 - θ_ζ| < r_ζ := by rw [hdist_θ]; exact Metric.mem_ball.mp q.2
  have hsgn_ne : sgn ≠ 0 := by dsimp only [sgn]; split_ifs <;> norm_num
  have hsin_zero_iff : Real.sin ((Φ_equiv q.1).1 - θ_ζ) = 0 ↔ (Φ_equiv q.1).1 = θ_ζ := by
    constructor
    · intro h0
      have habs : |(Φ_equiv q.1).1 - θ_ζ| < Real.pi := lt_trans hdq (by linarith [hr_ζ_lt])
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hpos := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hlt) (by rw [abs_of_neg (sub_neg.mpr hlt)] at habs; linarith)
        rw [show θ_ζ - (Φ_equiv q.1).1 = -((Φ_equiv q.1).1 - θ_ζ) by ring, Real.sin_neg] at hpos; linarith
      · have hpos := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hgt) (by rw [abs_of_pos (sub_pos.mpr hgt)] at habs; exact habs)
        linarith
    · intro heq; rw [heq, sub_self, Real.sin_zero]
  rw [mul_eq_zero, or_iff_right hsgn_ne, hsin_zero_iff, hbdry_iff]
  constructor
  · rintro (ha_q | hb_q)
    · rcases hζ_end with ha_ζ | hb_ζ
      · exact ha_q.trans ha_ζ.symm
      · exfalso; linarith [abs_lt.mp hdq, min_le_right (Real.pi / 8) ((b - a) / 2)]
    · rcases hζ_end with ha_ζ | hb_ζ
      · exfalso; linarith [abs_lt.mp hdq, min_le_right (Real.pi / 8) ((b - a) / 2)]
      · exact hb_q.trans hb_ζ.symm
  · intro heq; rw [heq]; exact hζ_end

/-- Unified extractor: for ANY `k : ℕ` and `Λ : ProperSphericalDomain (k + 1)`, every
    `ζ` with `IsSphRegBdryPt Λ ζ` has a spherical half-ball chart! -/
lemma isSphRegBdryPt_to_halfBall : ∀ {k : ℕ} (Λ : ProperSphericalDomain (k + 1))
    {ζ : PathCompletion Λ.toOpenDomain}, IsSphRegBdryPt Λ ζ →
    ∃ (r_ζ : ℝ) (hr_ζ : 0 < r_ζ) (_ : r_ζ < Real.pi / 4)
      (n_ζ : EuclideanVec (k + 2)) (_ : ‖n_ζ‖ = 1)
      (_ : ⟪n_ζ, (PathCompletion.proj Λ.toOpenDomain ζ).toSphere.1⟫_ℝ = 0)
      (e_ζ : Metric.ball ζ r_ζ ≃
        { u : Metric.sphere (0 : EuclideanVec (k + 2)) 1 //
            sphericalArcDist u (PathCompletion.proj Λ.toOpenDomain ζ).toSphere < r_ζ ∧
            ⟪n_ζ, u.1⟫_ℝ ≤ 0 }),
      (e_ζ ⟨ζ, Metric.mem_ball_self hr_ζ⟩).1 = (PathCompletion.proj Λ.toOpenDomain ζ).toSphere ∧
      (∀ a b : Metric.ball ζ r_ζ, dist a.1 b.1 = sphericalArcDist (e_ζ a).1 (e_ζ b).1) ∧
      (∀ a : Metric.ball ζ r_ζ, a.1 ∈ PathCompletion.bdry Λ.toOpenDomain ↔ ⟪n_ζ, (e_ζ a).1.1⟫_ℝ = 0) ∧
      (∀ (ω : PathMetric Λ.toOpenDomain) (hω : PathCompletion.ofPt ω ∈ Metric.ball ζ r_ζ),
        (e_ζ ⟨PathCompletion.ofPt ω, hω⟩).1 = ω.val.toSphere)
  | 0, Λ, _, hζ => dim1_halfBall_at_bdry Λ hζ
  | _ + 1, _, _, hζ => hζ.2

/-- Strict injectivity of `θ ↦ sphericalConeDistFormula r r θ` when the first angle is `< π`. -/
lemma sphericalConeDistFormula_self_eq_iff {r θ₁ θ₂ : ℝ} (hr0 : 0 < r) (hrpi : r < Real.pi / 2)
    (hθ₁ : 0 ≤ θ₁) (hθ₁_lt : θ₁ < Real.pi) (hθ₂ : 0 ≤ θ₂)
    (heq : sphericalConeDistFormula r r θ₁ = sphericalConeDistFormula r r θ₂) :
    θ₁ = θ₂ := by
  have hsr : 0 < Real.sin r := Real.sin_pos_of_pos_of_lt_pi hr0 (lt_trans hrpi (half_lt_self Real.pi_pos))
  have hsc := Real.sin_sq_add_cos_sq r
  have harg : ∀ θ : ℝ, Real.cos r * Real.cos r + Real.sin r * Real.sin r * Real.cos (min θ Real.pi) ∈
      Set.Icc (-1 : ℝ) 1 := fun θ => by
    have h1 := Real.neg_one_le_cos (min θ Real.pi)
    have h2 := Real.cos_le_one (min θ Real.pi)
    constructor <;> nlinarith [sq_nonneg (Real.sin r), sq_nonneg (Real.cos r)]
  have hcos := congrArg Real.cos heq
  unfold sphericalConeDistFormula at hcos
  rw [Real.cos_arccos (harg θ₁).1 (harg θ₁).2, Real.cos_arccos (harg θ₂).1 (harg θ₂).2] at hcos
  have hcos_eq : Real.cos (min θ₁ Real.pi) = Real.cos (min θ₂ Real.pi) := by
    have hmul : (Real.sin r * Real.sin r) * (Real.cos (min θ₁ Real.pi) - Real.cos (min θ₂ Real.pi)) = 0 := by linarith
    linarith [(mul_eq_zero.mp hmul).resolve_left (mul_pos hsr hsr).ne']
  have hmin_eq : min θ₁ Real.pi = min θ₂ Real.pi :=
    Real.injOn_cos ⟨le_min hθ₁ Real.pi_pos.le, min_le_right _ _⟩
      ⟨le_min hθ₂ Real.pi_pos.le, min_le_right _ _⟩ hcos_eq
  rw [min_eq_left hθ₁_lt.le] at hmin_eq
  have hθ₂_lt : θ₂ < Real.pi := by
    by_contra hge; push Not at hge
    rw [min_eq_right hge] at hmin_eq; linarith
  rw [min_eq_left hθ₂_lt.le] at hmin_eq
  exact hmin_eq

/-- Strict injectivity of `θ ↦ euclideanConeDistFormula r r θ` when `r > 0` and `θ₁ < π`. -/
lemma euclideanConeDistFormula_self_eq_iff {r θ₁ θ₂ : ℝ} (hr0 : 0 < r)
    (hθ₁ : 0 ≤ θ₁) (hθ₁_lt : θ₁ < Real.pi) (hθ₂ : 0 ≤ θ₂)
    (heq : euclideanConeDistFormula r r θ₁ = euclideanConeDistFormula r r θ₂) :
    θ₁ = θ₂ := by
  have hnn : ∀ θ : ℝ, 0 ≤ r ^ 2 + r ^ 2 - 2 * r * r * Real.cos (min θ Real.pi) := fun θ => by
    have := Real.cos_le_one (min θ Real.pi); nlinarith [sq_nonneg r]
  have hsq := congrArg (· ^ 2) heq
  unfold euclideanConeDistFormula at hsq
  rw [Real.sq_sqrt (hnn θ₁), Real.sq_sqrt (hnn θ₂)] at hsq
  have hcos_eq : Real.cos (min θ₁ Real.pi) = Real.cos (min θ₂ Real.pi) := by
    have hmul : (2 * r * r) * (Real.cos (min θ₁ Real.pi) - Real.cos (min θ₂ Real.pi)) = 0 := by linarith
    linarith [(mul_eq_zero.mp hmul).resolve_left (by positivity : 2 * r * r ≠ 0)]
  have hmin_eq : min θ₁ Real.pi = min θ₂ Real.pi :=
    Real.injOn_cos ⟨le_min hθ₁ Real.pi_pos.le, min_le_right _ _⟩
      ⟨le_min hθ₂ Real.pi_pos.le, min_le_right _ _⟩ hcos_eq
  rw [min_eq_left hθ₁_lt.le] at hmin_eq
  have hθ₂_lt : θ₂ < Real.pi := by
    by_contra hge; push Not at hge
    rw [min_eq_right hge] at hmin_eq; linarith
  rw [min_eq_left hθ₂_lt.le] at hmin_eq
  exact hmin_eq

/-- Angle bound from spherical cone distance: if `r_min ≤ r₁, r₂ < π / 2` (`0 < r_min`), `0 ≤ θ`,
    and `sphericalConeDistFormula r₁ r₂ θ < δ` with `0 < δ < r_ζ * sin r_min / (2 * π)` (`r_ζ < π`),
    then `θ < r_ζ`! -/
lemma angle_lt_of_sphericalConeDistFormula_lt {r_min r₁ r₂ θ δ r_ζ : ℝ}
    (hr_min : 0 < r_min) (hr₁_ge : r_min ≤ r₁) (hr₁_lt : r₁ < Real.pi / 2)
    (hr₂_ge : r_min ≤ r₂) (hr₂_lt : r₂ < Real.pi / 2)
    (hθ0 : 0 ≤ θ) (hδ0 : 0 < δ) (hr_ζ_lt : r_ζ < Real.pi)
    (hδ_bound : δ < r_ζ * Real.sin r_min / (2 * Real.pi))
    (hlt : sphericalConeDistFormula r₁ r₂ θ < δ) :
    θ < r_ζ := by
  have hsin_min : 0 < Real.sin r_min := Real.sin_pos_of_pos_of_lt_pi hr_min (by linarith [Real.pi_pos])
  have hsin1 : Real.sin r_min ≤ Real.sin r₁ :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hr₁_lt.le hr₁_ge
  have hsin2 : Real.sin r_min ≤ Real.sin r₂ :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hr₂_lt.le hr₂_ge
  have hδ_lt_pi : δ < Real.pi := by
    have hsin_le1 : Real.sin r_min ≤ 1 := Real.sin_le_one _
    have h5 : δ * (2 * Real.pi) < r_ζ * Real.sin r_min := (lt_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hδ_bound
    have hr_ζ0 : 0 < r_ζ := by nlinarith [Real.pi_pos]
    have : r_ζ * Real.sin r_min / (2 * Real.pi) < Real.pi := by
      rw [div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)]
      have : r_ζ * Real.sin r_min ≤ r_ζ := mul_le_of_le_one_right hr_ζ0.le hsin_le1
      nlinarith [Real.pi_pos, Real.two_le_pi]
    linarith
  have hcos_lt : Real.cos δ < Real.cos r₁ * Real.cos r₂ + Real.sin r₁ * Real.sin r₂ * Real.cos (min θ Real.pi) := by
    have harg : Real.cos r₁ * Real.cos r₂ + Real.sin r₁ * Real.sin r₂ * Real.cos (min θ Real.pi) ∈ Set.Icc (-1 : ℝ) 1 := by
      have h1 := Real.neg_one_le_cos (min θ Real.pi); have h2 := Real.cos_le_one (min θ Real.pi)
      have hc1 := Real.cos_sub r₁ r₂; have hc2 := Real.cos_add r₁ r₂
      have h3 := Real.cos_le_one (r₁ - r₂); have h4 := Real.neg_one_le_cos (r₁ + r₂)
      constructor <;> nlinarith [mul_pos (lt_of_lt_of_le hsin_min hsin1) (lt_of_lt_of_le hsin_min hsin2)]
    have hst := Real.strictAntiOn_cos ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ ⟨hδ0.le, hδ_lt_pi.le⟩ hlt
    rwa [Real.cos_arccos harg.1 harg.2] at hst
  have hcos_diff : Real.sin r_min ^ 2 * (1 - Real.cos (min θ Real.pi)) < 1 - Real.cos δ := by
    have h1 := Real.cos_sub r₁ r₂
    have h2 := Real.cos_le_one (r₁ - r₂)
    have h3 : Real.sin r_min ^ 2 ≤ Real.sin r₁ * Real.sin r₂ := by nlinarith
    have h4 : 0 ≤ 1 - Real.cos (min θ Real.pi) := by linarith [Real.cos_le_one (min θ Real.pi)]
    nlinarith
  -- Use `1 - cos x = 2 * sin(x/2)^2`!
  have h1mcos : ∀ x : ℝ, 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := fun x => by
    have := Real.cos_two_mul (x / 2)
    rw [show 2 * (x / 2) = x by ring] at this
    nlinarith [Real.sin_sq_add_cos_sq (x / 2)]
  rw [h1mcos, h1mcos] at hcos_diff
  have hsin_half_lt : Real.sin r_min * Real.sin (min θ Real.pi / 2) < Real.sin (δ / 2) := by
    have h1 : 0 ≤ Real.sin (min θ Real.pi / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [min_le_right θ Real.pi])
    have h2 : 0 ≤ Real.sin (δ / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
    nlinarith
  have hsin_δ_le : Real.sin (δ / 2) ≤ δ / 2 := Real.sin_le (by positivity)
  have hsin_θ_ge : (2 / Real.pi) * (min θ Real.pi / 2) ≤ Real.sin (min θ Real.pi / 2) := by
    have h := Real.mul_le_sin (by linarith [le_min hθ0 Real.pi_pos.le] : 0 ≤ min θ Real.pi / 2)
      (by linarith [min_le_right θ Real.pi] : min θ Real.pi / 2 ≤ Real.pi / 2)
    linarith
  have hmin_lt : min θ Real.pi < r_ζ := by
    have h1 : Real.sin r_min * ((2 / Real.pi) * (min θ Real.pi / 2)) < δ / 2 := by nlinarith
    have h2 : Real.sin r_min * min θ Real.pi / Real.pi < δ / 2 := by
      have : Real.sin r_min * ((2 / Real.pi) * (min θ Real.pi / 2)) = Real.sin r_min * min θ Real.pi / Real.pi := by ring
      linarith
    have h3 : Real.sin r_min * min θ Real.pi < Real.pi * (δ / 2) := by
      linarith [(div_lt_iff₀ Real.pi_pos).mp h2]
    have h4 : Real.pi * (δ / 2) < Real.sin r_min * r_ζ := by
      have h5 : δ * (2 * Real.pi) < r_ζ * Real.sin r_min := (lt_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hδ_bound
      nlinarith [Real.pi_pos]
    nlinarith
  have hθ_lt_pi : θ < Real.pi := by
    by_contra hge; push Not at hge; rw [min_eq_right hge] at hmin_lt; linarith
  rwa [min_eq_left hθ_lt_pi.le] at hmin_lt

/-- Angle bound from Euclidean cone distance: if `r_min ≤ r₁, r₂` (`0 < r_min`), `0 ≤ θ`,
    and `euclideanConeDistFormula r₁ r₂ θ < δ` with `0 < δ < r_ζ * r_min / (2 * Real.pi)` (`r_ζ < π`),
    then `θ < r_ζ`! -/
lemma angle_lt_of_euclideanConeDistFormula_lt {r_min r₁ r₂ θ δ r_ζ : ℝ}
    (hr_min : 0 < r_min) (hr₁_ge : r_min ≤ r₁) (hr₂_ge : r_min ≤ r₂)
    (hθ0 : 0 ≤ θ) (hδ0 : 0 < δ) (hr_ζ_lt : r_ζ < Real.pi)
    (hδ_bound : δ < r_ζ * r_min / (2 * Real.pi))
    (hlt : euclideanConeDistFormula r₁ r₂ θ < δ) :
    θ < r_ζ := by
  have hsq_lt : r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos (min θ Real.pi) < δ ^ 2 := by
    unfold euclideanConeDistFormula at hlt
    have hnn : 0 ≤ r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos (min θ Real.pi) := by
      have := Real.cos_le_one (min θ Real.pi); nlinarith [sq_nonneg (r₁ - r₂), mul_pos (lt_of_lt_of_le hr_min hr₁_ge) (lt_of_lt_of_le hr_min hr₂_ge)]
    have h := sq_lt_sq' (by linarith [Real.sqrt_nonneg (r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos (min θ Real.pi))]) hlt
    rwa [Real.sq_sqrt hnn] at h
  have h1mcos : 1 - Real.cos (min θ Real.pi) = 2 * Real.sin (min θ Real.pi / 2) ^ 2 := by
    have := Real.cos_two_mul (min θ Real.pi / 2)
    rw [show 2 * (min θ Real.pi / 2) = min θ Real.pi by ring] at this
    nlinarith [Real.sin_sq_add_cos_sq (min θ Real.pi / 2)]
  have h2r : 4 * r_min ^ 2 * Real.sin (min θ Real.pi / 2) ^ 2 < δ ^ 2 := by
    have h1 : 2 * r₁ * r₂ * (1 - Real.cos (min θ Real.pi)) ≤ r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos (min θ Real.pi) := by
      nlinarith [sq_nonneg (r₁ - r₂)]
    have h2 : r_min ^ 2 ≤ r₁ * r₂ := by nlinarith
    have h3 : 0 ≤ 1 - Real.cos (min θ Real.pi) := by linarith [Real.cos_le_one (min θ Real.pi)]
    nlinarith [h1mcos]
  have hsin_lt : 2 * r_min * Real.sin (min θ Real.pi / 2) < δ := by
    have h1 : 0 ≤ Real.sin (min θ Real.pi / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [le_min hθ0 Real.pi_pos.le]) (by linarith [min_le_right θ Real.pi, Real.pi_pos])
    nlinarith
  have hsin_ge : (2 / Real.pi) * (min θ Real.pi / 2) ≤ Real.sin (min θ Real.pi / 2) := by
    have h := Real.mul_le_sin (by linarith [le_min hθ0 Real.pi_pos.le] : 0 ≤ min θ Real.pi / 2)
      (by linarith [min_le_right θ Real.pi] : min θ Real.pi / 2 ≤ Real.pi / 2)
    linarith
  have hmin_lt : min θ Real.pi < r_ζ := by
    have h1 : 2 * r_min * ((2 / Real.pi) * (min θ Real.pi / 2)) < δ := by nlinarith
    have h2 : 2 * r_min * min θ Real.pi / Real.pi < δ := by
      have : 2 * r_min * ((2 / Real.pi) * (min θ Real.pi / 2)) = 2 * r_min * min θ Real.pi / Real.pi := by ring
      linarith
    have h3 : 2 * r_min * min θ Real.pi < Real.pi * δ := by linarith [(div_lt_iff₀ Real.pi_pos).mp h2]
    have h4 : Real.pi * δ < 2 * r_min * r_ζ := by
      have h5 : δ * (2 * Real.pi) < r_ζ * r_min := (lt_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hδ_bound
      nlinarith [Real.pi_pos]
    nlinarith
  have hθ_lt_pi : θ < Real.pi := by
    by_contra hge; push Not at hge; rw [min_eq_right hge] at hmin_lt; linarith
  rwa [min_eq_left hθ_lt_pi.le] at hmin_lt

/-- **Spherical Cone-Chart Regularity Equivalence (`S^{k+1} → S^{k+2}`):**
    Inside a spherical cone chart `e : Metric.ball p (ρ / 2) ≃ ConePt (PathCompletion Λ) (ρ / 2)`,
    for any `r₀ ∈ (0, ρ / 2)` and `ζ ∈ bdry Λ`, letting `q := (e.symm (some (r₀, ζ))).1`:
    `IsSphRegBdryPt D q ↔ IsSphRegBdryPt Λ ζ`! -/
theorem isSphRegBdryPt_iff_cone {k : ℕ} (D : ProperSphericalDomain (k + 2))
    (Λ : ProperSphericalDomain (k + 1))
    {x₀ : ArcSphere (k + 2)} {e_x : EuclideanVec (k + 2) ≃ₗᵢ[ℝ] (ℝ ∙ x₀.toSphere.1)ᗮ}
    {ρ : ℝ} (hρ : 0 < ρ) (hρ_lt : ρ < Real.pi / 4)
    (hC_sub : ∀ r : ℝ, 0 < r → r < 2 * ρ → ∀ ω : ArcSphere (k + 1), ω ∈ Λ.U → sphConePt x₀ e_x r ω ∈ D.U)
    {p : PathCompletion D.toOpenDomain}
    (e : Metric.ball p (ρ / 2) ≃ ConePt (PathCompletion Λ.toOpenDomain) (ρ / 2))
    (he_apex : e ⟨p, Metric.mem_ball_self (half_pos hρ)⟩ = none)
    (he_ofPt : ∀ (r : Set.Ioo (0 : ℝ) (ρ / 2)) (ω : PathMetric Λ.toOpenDomain),
      ∃ hx : PathCompletion.ofPt (⟨sphConePt x₀ e_x r.1 ω.val, hC_sub r.1 r.2.1 (by linarith [r.2.2]) ω.val ω.mem⟩ :
          PathMetric D.toOpenDomain) ∈ Metric.ball p (ρ / 2),
        e ⟨_, hx⟩ = some (r, PathCompletion.ofPt ω))
    (he_isom : ∀ a b : Metric.ball p (ρ / 2), dist a.1 b.1 = sphericalConeDist (e a) (e b))
    (he_bdry : ∀ a : Metric.ball p (ρ / 2),
      a.1 ∈ PathCompletion.bdry D.toOpenDomain ↔
        e a = none ∨ ∃ (r : Set.Ioo (0 : ℝ) (ρ / 2)) (ζ : PathCompletion Λ.toOpenDomain),
          e a = some (r, ζ) ∧ ζ ∈ PathCompletion.bdry Λ.toOpenDomain)
    (r₀ : Set.Ioo (0 : ℝ) (ρ / 2)) {ζ : PathCompletion Λ.toOpenDomain}
    (hζB : ζ ∈ PathCompletion.bdry Λ.toOpenDomain) :
    IsSphRegBdryPt D (e.symm (some (r₀, ζ))).1 ↔ IsSphRegBdryPt Λ ζ := by
  let q_sub : Metric.ball p (ρ / 2) := e.symm (some (r₀, ζ))
  let q : PathCompletion D.toOpenDomain := q_sub.1
  have hqB : q ∈ PathCompletion.bdry D.toOpenDomain :=
    (he_bdry q_sub).mpr (Or.inr ⟨r₀, ζ, e.apply_symm_apply _, hζB⟩)
  have hq_proj : PathCompletion.proj D.toOpenDomain q = sphConePt x₀ e_x r₀.1 (PathCompletion.proj Λ.toOpenDomain ζ) :=
    proj_sphCone_symm hρ hC_sub e he_ofPt he_isom r₀ ζ
  have hd_qp : dist q p = r₀.1 := by
    have := he_isom q_sub ⟨p, Metric.mem_ball_self (half_pos hρ)⟩
    simpa [q_sub, q, he_apex, sphericalConeDist] using this
  have hsin_r0 : 0 < Real.sin r₀.1 := Real.sin_pos_of_pos_of_lt_pi r₀.2.1 (by linarith [r₀.2.2, hρ_lt])
  have hcone_le_angle : ∀ θ : ℝ, 0 ≤ θ → θ ≤ Real.pi → sphericalConeDistFormula r₀.1 r₀.1 θ ≤ θ := by
    intro θ hθ0 hθpi
    unfold sphericalConeDistFormula; rw [min_eq_left hθpi]
    have h1 := Real.cos_le_one θ; have hsc := Real.sin_sq_add_cos_sq r₀.1
    conv_rhs => rw [← Real.arccos_cos hθ0 hθpi]
    exact Real.arccos_le_arccos (by nlinarith [sq_nonneg (Real.cos r₀.1)])
  constructor
  · -- `(→)`: `IsSphRegBdryPt D q → IsSphRegBdryPt Λ ζ`!
    intro hqReg
    cases k with
    | zero => exact hζB
    | succ m =>
      rcases hqReg with ⟨_, δ, hδ, hδ_lt, N, hN_norm, hNq, e_q, heq_center, heq_isom, heq_B, heq_ofPt⟩
      set η := min (min (r₀.1 / 2) ((ρ / 2 - r₀.1) / 2)) (δ / 2)
      have hη : 0 < η := lt_min (lt_min (half_pos r₀.2.1) (half_pos (sub_pos.mpr r₀.2.2))) (half_pos hδ)
      have hray_orth : ∀ t : ℝ, |t - r₀.1| < η →
          ⟪N, (sphConePt x₀ e_x t (PathCompletion.proj Λ.toOpenDomain ζ)).toSphere.1⟫_ℝ = 0 := by
        intro t ht
        have ht0 : 0 < t := by linarith [(abs_lt.mp ht).1, show η ≤ r₀.1 / 2 from (min_le_left _ _).trans (min_le_left _ _)]
        have htρ : t < ρ / 2 := by linarith [(abs_lt.mp ht).2, show η ≤ (ρ / 2 - r₀.1) / 2 from (min_le_left _ _).trans (min_le_right _ _)]
        let rt : Set.Ioo (0 : ℝ) (ρ / 2) := ⟨t, ht0, htρ⟩
        let qt_sub : Metric.ball p (ρ / 2) := e.symm (some (rt, ζ))
        have hqt_ball : qt_sub.1 ∈ Metric.ball q δ := by
          rw [Metric.mem_ball]
          have hd := he_isom qt_sub q_sub
          simp only [qt_sub, q_sub, e.apply_symm_apply, sphericalConeDist, dist_self,
            sphericalConeDistFormula, min_eq_left Real.pi_pos.le, Real.cos_zero, mul_one] at hd
          rw [← Real.cos_sub, ← Real.cos_abs] at hd
          have habs_le : |rt.1 - r₀.1| ≤ Real.pi := by
            change |t - r₀.1| ≤ Real.pi; rw [abs_le]; constructor <;> linarith [r₀.2.1, r₀.2.2, ht0, htρ, hρ_lt]
          rw [hd, Real.arccos_cos (abs_nonneg _) habs_le]
          exact lt_trans (lt_of_lt_of_le ht (min_le_right _ _)) (half_lt_self hδ)
        have hqtB : qt_sub.1 ∈ PathCompletion.bdry D.toOpenDomain :=
          (he_bdry qt_sub).mpr (Or.inr ⟨rt, ζ, e.apply_symm_apply _, hζB⟩)
        have h0 := (heq_B ⟨qt_sub.1, hqt_ball⟩).mp hqtB
        rw [sphHalfBall_eq_proj e_q heq_isom heq_ofPt ⟨qt_sub.1, hqt_ball⟩,
          proj_sphCone_symm hρ hC_sub e he_ofPt he_isom rt ζ] at h0
        exact h0
      have h0_eq := hray_orth r₀.1 (by simpa using hη)
      have h1_eq := hray_orth (r₀.1 + η / 2) (by rw [add_sub_cancel_left, abs_of_pos (half_pos hη)]; linarith)
      have hNx₀ : ⟪N, x₀.toSphere.1⟫_ℝ = 0 := by
        simp only [sphConePt, inner_add_right, inner_smul_right] at h0_eq h1_eq
        have hsin_ne : Real.sin (η / 2) ≠ 0 :=
          (Real.sin_pos_of_pos_of_lt_pi (half_pos hη) (by linarith [min_le_right (min (r₀.1 / 2) ((ρ / 2 - r₀.1) / 2)) (δ / 2), hδ_lt])).ne'
        have hdet : Real.sin (η / 2) * ⟪N, x₀.toSphere.1⟫_ℝ = 0 := by
          have hsub : Real.sin (r₀.1 + η / 2) * Real.cos r₀.1 - Real.cos (r₀.1 + η / 2) * Real.sin r₀.1 = Real.sin (η / 2) := by
            rw [← Real.sin_sub]; ring_nf
          linear_combination Real.sin (r₀.1 + η / 2) * h0_eq - Real.sin r₀.1 * h1_eq - ⟪N, x₀.toSphere.1⟫_ℝ * (hsub - Real.sin (η / 2))
        exact (mul_eq_zero.mp hdet).resolve_left hsin_ne
      let n_ζ : EuclideanVec (m + 3) := e_x.symm ⟨N, by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm]; exact hNx₀⟩
      have hn_ζ_norm : ‖n_ζ‖ = 1 := by
        change ‖e_x.symm _‖ = 1; rw [e_x.symm.norm_map]; exact hN_norm
      have hn_ζ_inner : ∀ ω : ArcSphere (m + 2),
          ⟪n_ζ, ω.toSphere.1⟫_ℝ = ⟪N, (e_x ω.toSphere.1).1⟫_ℝ := fun ω => by
        rw [← e_x.inner_map_map]; simp only [n_ζ, e_x.apply_symm_apply]; rfl
      have hn_ζ_orth : ⟪n_ζ, (PathCompletion.proj Λ.toOpenDomain ζ).toSphere.1⟫_ℝ = 0 := by
        rw [hn_ζ_inner]
        simp only [sphConePt, inner_add_right, inner_smul_right, hNx₀, mul_zero, zero_add] at h0_eq
        exact (mul_eq_zero.mp h0_eq).resolve_left hsin_r0.ne'
      set r_ζ := min (min (δ / 2) (Real.pi / 8)) (min (r₀.1 / 2) ((ρ / 2 - r₀.1) / 2))
      have hr_ζ : 0 < r_ζ := lt_min (lt_min (half_pos hδ) (by positivity))
        (lt_min (half_pos r₀.2.1) (half_pos (sub_pos.mpr r₀.2.2)))
      have hr_ζ_lt : r_ζ < Real.pi / 4 := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by linarith [Real.pi_pos])
      have hr_ζ_δ : r_ζ < δ := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hδ)
      have hr_ζ_gap : r_ζ < ρ / 2 - r₀.1 := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (half_lt_self (sub_pos.mpr r₀.2.2))
      refine isSphRegBdryPt_of_local_halfBall Λ hζB hr_ζ hr_ζ_lt hn_ζ_norm hn_ζ_orth ?_ ?_ ?_
      · intro u hu_dist hu_neg
        let y := sphConePt x₀ e_x r₀.1 u
        have hy_dist_rζ : sphericalArcDist y.toSphere (PathCompletion.proj D.toOpenDomain q).toSphere < r_ζ := by
          rw [hq_proj]
          change dist (sphConePt x₀ e_x r₀.1 u) (sphConePt x₀ e_x r₀.1 (PathCompletion.proj Λ.toOpenDomain ζ)) < r_ζ
          rw [dist_sphConePt]
          exact lt_of_le_of_lt (hcone_le_angle _ dist_nonneg (hd_sphericalArcDist_le_pi _ _)) hu_dist
        have hy_dist : sphericalArcDist y.toSphere (PathCompletion.proj D.toOpenDomain q).toSphere < δ :=
          lt_trans hy_dist_rζ hr_ζ_δ
        have hy_neg : ⟪N, y.toSphere.1⟫_ℝ < 0 := by
          have : ⟪N, y.toSphere.1⟫_ℝ = Real.sin r₀.1 * ⟪n_ζ, u.toSphere.1⟫_ℝ := by
            rw [hn_ζ_inner]; simp [y, sphConePt, inner_add_right, inner_smul_right, hNx₀]
          rw [this]; exact mul_neg_of_pos_of_neg hsin_r0 hu_neg
        let z_q := e_q.symm ⟨y.toSphere, hy_dist, hy_neg.le⟩
        have hz_dist_q : dist z_q.1 q = sphericalArcDist y.toSphere (PathCompletion.proj D.toOpenDomain q).toSphere := by
          have h := heq_isom z_q ⟨q, Metric.mem_ball_self hδ⟩
          rw [heq_center] at h
          have hz_eq : (e_q z_q).1 = y.toSphere := congrArg Subtype.val (e_q.apply_symm_apply _)
          rwa [hz_eq] at h
        have hz_proj : PathCompletion.proj D.toOpenDomain z_q.1 = y := by
          apply ArcSphere.ext
          rw [← sphHalfBall_eq_proj e_q heq_isom heq_ofPt z_q]
          exact congrArg Subtype.val (e_q.apply_symm_apply _)
        have hz_notB : z_q.1 ∉ PathCompletion.bdry D.toOpenDomain := fun hB => by
          have h0 := (heq_B z_q).mp hB; rw [e_q.apply_symm_apply] at h0; linarith
        have hz_ball_p : z_q.1 ∈ Metric.ball p (ρ / 2) := by
          rw [Metric.mem_ball]
          have := dist_triangle z_q.1 q p
          linarith
        rcases hez : e ⟨z_q.1, hz_ball_p⟩ with _ | ⟨rz, ζz⟩
        · exfalso; exact hz_notB ((he_bdry ⟨z_q.1, hz_ball_p⟩).mpr (Or.inl hez))
        · have hζz_notB : ζz ∉ PathCompletion.bdry Λ.toOpenDomain := fun hB =>
            hz_notB ((he_bdry ⟨z_q.1, hz_ball_p⟩).mpr (Or.inr ⟨rz, ζz, hez, hB⟩))
          obtain ⟨ω, hω⟩ : ζz ∈ Set.range (PathCompletion.ofPt : PathMetric Λ.toOpenDomain → _) := by
            simpa [PathCompletion.bdry] using hζz_notB
          have hz_proj2 : PathCompletion.proj D.toOpenDomain z_q.1 = sphConePt x₀ e_x rz.1 ω.val := by
            have hsym : (⟨z_q.1, hz_ball_p⟩ : Metric.ball p (ρ / 2)) = e.symm (some (rz, ζz)) :=
              e.injective (by rw [hez, e.apply_symm_apply])
            rw [congrArg (fun a : Metric.ball p (ρ / 2) => PathCompletion.proj D.toOpenDomain a.1) hsym,
              proj_sphCone_symm hρ hC_sub e he_ofPt he_isom rz ζz, ← hω, PathCompletion.proj_ofPt]
          have hrz_eq : rz = r₀ := Subtype.ext (by
            have h1 := congrArg (fun v => dist v x₀) (hz_proj2.symm.trans hz_proj)
            rw [dist_sphConePt_apex x₀ e_x rz.2.1.le (by linarith [rz.2.2, hρ_lt]),
              dist_sphConePt_apex x₀ e_x r₀.2.1.le (by linarith [r₀.2.2, hρ_lt])] at h1
            exact h1)
          have hω_val : ω.val = u := by
            have h1 := congrArg (fun v : ArcSphere (m + 3) => v.toSphere.1) (hz_proj2.symm.trans hz_proj)
            simp only [y, sphConePt, hrz_eq] at h1
            have h2 : (e_x ω.val.toSphere.1).1 = (e_x u.toSphere.1).1 :=
              smul_right_injective _ hsin_r0.ne' (add_left_cancel h1)
            exact ArcSphere.ext (Subtype.ext (e_x.injective (Subtype.ext h2)))
          have hω_dist : dist (PathCompletion.ofPt ω) ζ = dist u (PathCompletion.proj Λ.toOpenDomain ζ) := by
            have hd1 : dist z_q.1 q = sphericalConeDistFormula r₀.1 r₀.1 (dist (PathCompletion.ofPt ω) ζ) := by
              have h := he_isom ⟨z_q.1, hz_ball_p⟩ q_sub
              simpa [q_sub, hez, hrz_eq, ← hω, sphericalConeDist] using h
            have hd2 : dist z_q.1 q = sphericalConeDistFormula r₀.1 r₀.1 (dist u (PathCompletion.proj Λ.toOpenDomain ζ)) := by
              rw [hz_dist_q, hq_proj]; exact dist_sphConePt x₀ e_x r₀.1 r₀.1 u (PathCompletion.proj Λ.toOpenDomain ζ)
            exact (sphericalConeDistFormula_self_eq_iff r₀.2.1 (by linarith [r₀.2.2, hρ_lt])
              dist_nonneg (lt_trans hu_dist (lt_trans hr_ζ_lt (by linarith [Real.pi_pos]))) dist_nonneg
              (hd2.symm.trans hd1)).symm
          exact ⟨ω, hω_val, Metric.mem_ball.mpr (hω_dist ▸ hu_dist)⟩
      · intro ω hω_ball
        obtain ⟨hx, he_eq⟩ := he_ofPt r₀ ω
        let z_sub : Metric.ball p (ρ / 2) := ⟨_, hx⟩
        have hz_ball_q : z_sub.1 ∈ Metric.ball q δ := by
          rw [Metric.mem_ball]
          have h := he_isom z_sub q_sub
          simp only [z_sub, q_sub, he_eq, e.apply_symm_apply, sphericalConeDist] at h
          rw [h]
          have hlt := Metric.mem_ball.mp hω_ball
          exact lt_of_le_of_lt (hcone_le_angle _ dist_nonneg (lt_trans hlt (lt_trans hr_ζ_lt (by linarith [Real.pi_pos]))).le)
            (lt_trans hlt hr_ζ_δ)
        have hz_notB : z_sub.1 ∉ PathCompletion.bdry D.toOpenDomain := fun hB => hB ⟨_, rfl⟩
        have hle := (e_q ⟨z_sub.1, hz_ball_q⟩).2.2
        have hne : ⟪N, (e_q ⟨z_sub.1, hz_ball_q⟩).1.1⟫_ℝ ≠ 0 := fun h0 => hz_notB ((heq_B ⟨z_sub.1, hz_ball_q⟩).mpr h0)
        have hlt : ⟪N, (e_q ⟨z_sub.1, hz_ball_q⟩).1.1⟫_ℝ < 0 := lt_of_le_of_ne hle hne
        rw [heq_ofPt _ hz_ball_q] at hlt
        have hcalc : ⟪N, (sphConePt x₀ e_x r₀.1 ω.val).toSphere.1⟫_ℝ = Real.sin r₀.1 * ⟪n_ζ, ω.val.toSphere.1⟫_ℝ := by
          rw [hn_ζ_inner]; simp [sphConePt, inner_add_right, inner_smul_right, hNx₀]
        change ⟪N, (sphConePt x₀ e_x r₀.1 ω.val).toSphere.1⟫_ℝ < 0 at hlt
        rw [hcalc] at hlt; nlinarith
      · intro ω₁ ω₂ hω₁ hω₂
        obtain ⟨hx₁, he₁⟩ := he_ofPt r₀ ω₁
        obtain ⟨hx₂, he₂⟩ := he_ofPt r₀ ω₂
        let z₁ : Metric.ball p (ρ / 2) := ⟨_, hx₁⟩
        let z₂ : Metric.ball p (ρ / 2) := ⟨_, hx₂⟩
        have hz₁_q : z₁.1 ∈ Metric.ball q δ := by
          rw [Metric.mem_ball]; have h := he_isom z₁ q_sub; simp only [z₁, q_sub, he₁, e.apply_symm_apply, sphericalConeDist] at h
          rw [h]; have hlt := Metric.mem_ball.mp hω₁
          exact lt_of_le_of_lt (hcone_le_angle _ dist_nonneg (lt_trans hlt (lt_trans hr_ζ_lt (by linarith [Real.pi_pos]))).le) (lt_trans hlt hr_ζ_δ)
        have hz₂_q : z₂.1 ∈ Metric.ball q δ := by
          rw [Metric.mem_ball]; have h := he_isom z₂ q_sub; simp only [z₂, q_sub, he₂, e.apply_symm_apply, sphericalConeDist] at h
          rw [h]; have hlt := Metric.mem_ball.mp hω₂
          exact lt_of_le_of_lt (hcone_le_angle _ dist_nonneg (lt_trans hlt (lt_trans hr_ζ_lt (by linarith [Real.pi_pos]))).le) (lt_trans hlt hr_ζ_δ)
        have h1 : dist z₁.1 z₂.1 = sphericalConeDistFormula r₀.1 r₀.1 (dist ω₁ ω₂) := by
          have h := he_isom z₁ z₂; simp only [z₁, z₂, he₁, he₂, sphericalConeDist] at h
          change dist z₁.1 z₂.1 = sphericalConeDistFormula r₀.1 r₀.1 (dist (PathCompletion.ofPt ω₁) (PathCompletion.ofPt ω₂)) at h
          rwa [(PathCompletion.isometry_ofPt Λ.toOpenDomain).dist_eq] at h
        have h2 : dist z₁.1 z₂.1 = sphericalConeDistFormula r₀.1 r₀.1 (dist ω₁.val ω₂.val) := by
          have h := heq_isom ⟨z₁.1, hz₁_q⟩ ⟨z₂.1, hz₂_q⟩
          rw [heq_ofPt _ hz₁_q, heq_ofPt _ hz₂_q] at h
          exact h.trans (dist_sphConePt x₀ e_x r₀.1 r₀.1 ω₁.val ω₂.val)
        have hlt_pi : dist ω₁.val ω₂.val < Real.pi := by
          have hle1 : dist ω₁.val ω₂.val ≤ dist ω₁ ω₂ := PathMetric.dist_val_le ω₁ ω₂
          have hle2 : dist (PathCompletion.ofPt ω₁) (PathCompletion.ofPt ω₂) < 2 * r_ζ := by
            have htri := dist_triangle (PathCompletion.ofPt ω₁) ζ (PathCompletion.ofPt ω₂)
            rw [dist_comm ζ] at htri; linarith [Metric.mem_ball.mp hω₁, Metric.mem_ball.mp hω₂]
          rw [(PathCompletion.isometry_ofPt _).dist_eq] at hle2
          linarith [hr_ζ_lt]
        exact (sphericalConeDistFormula_self_eq_iff r₀.2.1 (by linarith [r₀.2.2, hρ_lt])
          dist_nonneg hlt_pi dist_nonneg (h2.symm.trans h1)).symm
  · -- `(←)`: `IsSphRegBdryPt Λ ζ → IsSphRegBdryPt D q`!
    intro hζReg
    obtain ⟨r_ζ, hr_ζ, hr_ζ_lt, n_ζ, hn_ζ_norm, hn_ζ_orth, e_ζ, heζ_center, heζ_isom, heζ_B, heζ_ofPt⟩ :=
      isSphRegBdryPt_to_halfBall Λ hζReg
    let N : EuclideanVec (k + 3) := (e_x n_ζ).1
    have hN_norm : ‖N‖ = 1 := by change ‖e_x n_ζ‖ = 1; rw [e_x.norm_map, hn_ζ_norm]
    have hNx₀ : ⟪N, x₀.toSphere.1⟫_ℝ = 0 := by
      rw [real_inner_comm]; exact (Submodule.mem_orthogonal_singleton_iff_inner_right).mp (e_x n_ζ).2
    have hN_cone : ∀ (r : ℝ) (ω : ArcSphere (k + 1)),
        ⟪N, (sphConePt x₀ e_x r ω).toSphere.1⟫_ℝ = Real.sin r * ⟪n_ζ, ω.toSphere.1⟫_ℝ := fun r ω => by
      have he_in : ⟪N, (e_x ω.toSphere.1).1⟫_ℝ = ⟪n_ζ, ω.toSphere.1⟫_ℝ := e_x.inner_map_map n_ζ ω.toSphere.1
      simp [sphConePt, inner_add_right, inner_smul_right, hNx₀, he_in]
    have hNq : ⟪N, (PathCompletion.proj D.toOpenDomain q).toSphere.1⟫_ℝ = 0 := by
      rw [hq_proj, hN_cone, hn_ζ_orth, mul_zero]
    have hsin_min : 0 < Real.sin (r₀.1 / 2) := Real.sin_pos_of_pos_of_lt_pi (half_pos r₀.2.1) (by linarith [r₀.2.2, hρ_lt])
    set δ := min (min (r₀.1 / 2) ((ρ / 2 - r₀.1) / 2)) (min (Real.pi / 8) (r_ζ * Real.sin (r₀.1 / 2) / (4 * Real.pi)))
    have hδ : 0 < δ := lt_min (lt_min (half_pos r₀.2.1) (half_pos (sub_pos.mpr r₀.2.2)))
      (lt_min (by positivity) (div_pos (mul_pos hr_ζ hsin_min) (by positivity)))
    have hδ_lt : δ < Real.pi / 4 := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith [Real.pi_pos])
    have hδ_r0 : δ ≤ r₀.1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have hδ_gap : δ ≤ (ρ / 2 - r₀.1) / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have hδ_ang : δ < r_ζ * Real.sin (r₀.1 / 2) / (2 * Real.pi) := by
      have h1 : δ ≤ r_ζ * Real.sin (r₀.1 / 2) / (4 * Real.pi) := (min_le_right _ _).trans (min_le_right _ _)
      have hpos : 0 < r_ζ * Real.sin (r₀.1 / 2) / (4 * Real.pi) := div_pos (mul_pos hr_ζ hsin_min) (by positivity)
      have h2 : r_ζ * Real.sin (r₀.1 / 2) / (2 * Real.pi) = 2 * (r_ζ * Real.sin (r₀.1 / 2) / (4 * Real.pi)) := by ring
      linarith
    have hball_q_sub_p : Metric.ball q δ ⊆ Metric.ball p (ρ / 2) := fun z hz => by
      rw [Metric.mem_ball] at hz ⊢; linarith [dist_triangle z q p, hd_qp, hδ_gap, r₀.2.2]
    refine isSphRegBdryPt_of_local_halfBall D hqB hδ hδ_lt hN_norm hNq ?_ ?_ ?_
    · intro y hy_dist hy_neg
      change dist y (PathCompletion.proj D.toOpenDomain q) < δ at hy_dist
      have hy_dist_x₀ : dist y x₀ < ρ / 2 := by
        have htri := dist_triangle y (PathCompletion.proj D.toOpenDomain q) x₀
        rw [hq_proj, dist_sphConePt_apex x₀ e_x r₀.2.1.le (by linarith [r₀.2.2, hρ_lt])] at htri
        rw [hq_proj] at hy_dist
        linarith [hδ_gap]
      have hy_ne_x₀ : y ≠ x₀ := fun h => by
        have h1 : dist y (PathCompletion.proj D.toOpenDomain q) = r₀.1 := by
          rw [h, dist_comm, hq_proj, dist_sphConePt_apex x₀ e_x r₀.2.1.le (by linarith [r₀.2.2, hρ_lt])]
        linarith [hδ_r0]
      obtain ⟨ry, uy, hry0, hry_pi2, hry_eq, hy_cone⟩ :=
        exists_sphConePt_of_mem_ball x₀ e_x hy_ne_x₀ (by linarith [hρ_lt])
      have hry_ge : r₀.1 / 2 ≤ ry := by
        have h1 := dist_triangle (PathCompletion.proj D.toOpenDomain q) y x₀
        rw [dist_comm (PathCompletion.proj D.toOpenDomain q) y,
          hq_proj, dist_sphConePt_apex x₀ e_x r₀.2.1.le (by linarith [r₀.2.2, hρ_lt])] at h1
        rw [hq_proj] at hy_dist
        linarith [hry_eq, hδ_r0]
      have hry_lt : ry < ρ / 2 := hry_eq ▸ hy_dist_x₀
      have hcd_lt : sphericalConeDistFormula ry r₀.1 (dist uy (PathCompletion.proj Λ.toOpenDomain ζ)) < δ := by
        rw [← dist_sphConePt x₀ e_x, ← hy_cone, ← hq_proj]; exact hy_dist
      have huy_dist : dist uy (PathCompletion.proj Λ.toOpenDomain ζ) < r_ζ :=
        angle_lt_of_sphericalConeDistFormula_lt (half_pos r₀.2.1) hry_ge hry_pi2 (by linarith)
          (by linarith [r₀.2.2, hρ_lt]) dist_nonneg hδ (by linarith [hr_ζ_lt]) hδ_ang hcd_lt
      have huy_neg : ⟪n_ζ, uy.toSphere.1⟫_ℝ < 0 := by
        rw [hy_cone, hN_cone] at hy_neg
        have hsin_ry : 0 < Real.sin ry := Real.sin_pos_of_pos_of_lt_pi hry0 (lt_trans hry_pi2 (half_lt_self Real.pi_pos))
        nlinarith
      let ζy := e_ζ.symm ⟨uy.toSphere, huy_dist, huy_neg.le⟩
      have hζy_notB : ζy.1 ∉ PathCompletion.bdry Λ.toOpenDomain := fun hB => by
        have h0 := (heζ_B ζy).mp hB; rw [e_ζ.apply_symm_apply] at h0; linarith
      obtain ⟨ω, hω⟩ : ζy.1 ∈ Set.range (PathCompletion.ofPt : PathMetric Λ.toOpenDomain → _) := by
        simpa [PathCompletion.bdry] using hζy_notB
      have hω_val : ω.val = uy := by
        have h1 : (e_ζ ζy).1 = uy.toSphere := congrArg Subtype.val (e_ζ.apply_symm_apply _)
        have h2 : (e_ζ ζy).1 = ω.val.toSphere := by
          have hsub : ζy = ⟨PathCompletion.ofPt ω, hω ▸ ζy.2⟩ := Subtype.ext hω.symm
          rw [hsub]; exact heζ_ofPt ω _
        exact ArcSphere.ext (h2.symm.trans h1)
      have hω_dist : dist (PathCompletion.ofPt ω) ζ = dist uy (PathCompletion.proj Λ.toOpenDomain ζ) := by
        have h := heζ_isom ζy ⟨ζ, Metric.mem_ball_self hr_ζ⟩
        have h1 : (e_ζ ζy).1 = uy.toSphere := congrArg Subtype.val (e_ζ.apply_symm_apply _)
        rw [← hω, h1, heζ_center] at h; exact h
      obtain ⟨hx_ball, he_eq⟩ := he_ofPt ⟨ry, hry0, hry_lt⟩ ω
      refine ⟨⟨sphConePt x₀ e_x ry ω.val, hC_sub ry hry0 (by linarith) ω.val ω.mem⟩,
        by dsimp only; rw [hω_val, ← hy_cone], Metric.mem_ball.mpr ?_⟩
      have h := he_isom ⟨_, hx_ball⟩ q_sub
      simp only [q_sub, he_eq, e.apply_symm_apply, sphericalConeDist] at h
      rw [h, hω_dist]; exact hcd_lt
    · intro x_z hx_ball
      have hx_p : PathCompletion.ofPt x_z ∈ Metric.ball p (ρ / 2) := hball_q_sub_p hx_ball
      rcases hez : e ⟨PathCompletion.ofPt x_z, hx_p⟩ with _ | ⟨rz, ζz⟩
      · exfalso; exact ((he_bdry ⟨PathCompletion.ofPt x_z, hx_p⟩).mpr (Or.inl hez)) ⟨x_z, rfl⟩
      · have hζz_notB : ζz ∉ PathCompletion.bdry Λ.toOpenDomain := fun hB =>
          ((he_bdry ⟨PathCompletion.ofPt x_z, hx_p⟩).mpr (Or.inr ⟨rz, ζz, hez, hB⟩)) ⟨x_z, rfl⟩
        obtain ⟨ω, hω⟩ : ζz ∈ Set.range (PathCompletion.ofPt : PathMetric Λ.toOpenDomain → _) := by
          simpa [PathCompletion.bdry] using hζz_notB
        have hx_cone : x_z.val = sphConePt x₀ e_x rz.1 ω.val := by
          have hsym : (⟨PathCompletion.ofPt x_z, hx_p⟩ : Metric.ball p (ρ / 2)) = e.symm (some (rz, ζz)) :=
            e.injective (by rw [hez, e.apply_symm_apply])
          have hp1 := congrArg (fun a : Metric.ball p (ρ / 2) => PathCompletion.proj D.toOpenDomain a.1) hsym
          rw [PathCompletion.proj_ofPt, proj_sphCone_symm hρ hC_sub e he_ofPt he_isom rz ζz, ← hω,
            PathCompletion.proj_ofPt] at hp1
          exact hp1
        have hcd_lt : sphericalConeDistFormula rz.1 r₀.1 (dist (PathCompletion.ofPt ω) ζ) < δ := by
          have h := he_isom ⟨PathCompletion.ofPt x_z, hx_p⟩ q_sub
          simp only [q_sub, hez, ← hω, e.apply_symm_apply, sphericalConeDist] at h
          rw [← h]; exact Metric.mem_ball.mp hx_ball
        have hrz_ge : r₀.1 / 2 ≤ rz.1 := by
          have h1 := dist_triangle q (PathCompletion.ofPt x_z) p
          have h2 : dist (PathCompletion.ofPt x_z) p = rz.1 := by
            have := he_isom ⟨PathCompletion.ofPt x_z, hx_p⟩ ⟨p, Metric.mem_ball_self (half_pos hρ)⟩
            simpa [hez, he_apex, sphericalConeDist] using this
          have hx_lt : dist (PathCompletion.ofPt x_z) q < δ := Metric.mem_ball.mp hx_ball
          rw [dist_comm q (PathCompletion.ofPt x_z)] at h1
          linarith [hx_lt, hd_qp, hδ_r0]
        have hω_ball : PathCompletion.ofPt ω ∈ Metric.ball ζ r_ζ := Metric.mem_ball.mpr
          (angle_lt_of_sphericalConeDistFormula_lt (half_pos r₀.2.1) hrz_ge (by linarith [rz.2.2, hρ_lt])
            (by linarith) (by linarith [r₀.2.2, hρ_lt]) dist_nonneg hδ (by linarith [hr_ζ_lt]) hδ_ang hcd_lt)
        have hneg_ω : ⟪n_ζ, ω.val.toSphere.1⟫_ℝ < 0 := by
          have hle := (e_ζ ⟨PathCompletion.ofPt ω, hω_ball⟩).2.2
          have hne : ⟪n_ζ, (e_ζ ⟨PathCompletion.ofPt ω, hω_ball⟩).1.1⟫_ℝ ≠ 0 := fun h0 =>
            ((heζ_B ⟨PathCompletion.ofPt ω, hω_ball⟩).mpr h0) ⟨ω, rfl⟩
          rw [heζ_ofPt ω hω_ball] at hle hne
          exact lt_of_le_of_ne hle hne
        rw [hx_cone, hN_cone]
        exact mul_neg_of_pos_of_neg (Real.sin_pos_of_pos_of_lt_pi rz.2.1 (by linarith [rz.2.2, hρ_lt])) hneg_ω
    · intro x₁ x₂ hx₁ hx₂
      have hx₁p := hball_q_sub_p hx₁
      have hx₂p := hball_q_sub_p hx₂
      rcases he₁ : e ⟨PathCompletion.ofPt x₁, hx₁p⟩ with _ | ⟨r₁, ζ₁⟩
      · exfalso; exact ((he_bdry ⟨PathCompletion.ofPt x₁, hx₁p⟩).mpr (Or.inl he₁)) ⟨x₁, rfl⟩
      rcases he₂ : e ⟨PathCompletion.ofPt x₂, hx₂p⟩ with _ | ⟨r₂, ζ₂⟩
      · exfalso; exact ((he_bdry ⟨PathCompletion.ofPt x₂, hx₂p⟩).mpr (Or.inl he₂)) ⟨x₂, rfl⟩
      have hζ₁_notB : ζ₁ ∉ PathCompletion.bdry Λ.toOpenDomain := fun hB =>
        ((he_bdry ⟨PathCompletion.ofPt x₁, hx₁p⟩).mpr (Or.inr ⟨r₁, ζ₁, he₁, hB⟩)) ⟨x₁, rfl⟩
      have hζ₂_notB : ζ₂ ∉ PathCompletion.bdry Λ.toOpenDomain := fun hB =>
        ((he_bdry ⟨PathCompletion.ofPt x₂, hx₂p⟩).mpr (Or.inr ⟨r₂, ζ₂, he₂, hB⟩)) ⟨x₂, rfl⟩
      obtain ⟨ω₁, hω₁⟩ : ζ₁ ∈ Set.range (PathCompletion.ofPt : PathMetric Λ.toOpenDomain → _) := by
        simpa [PathCompletion.bdry] using hζ₁_notB
      obtain ⟨ω₂, hω₂⟩ : ζ₂ ∈ Set.range (PathCompletion.ofPt : PathMetric Λ.toOpenDomain → _) := by
        simpa [PathCompletion.bdry] using hζ₂_notB
      have hball_ω : ∀ (x_z : PathMetric D.toOpenDomain) (hxp : PathCompletion.ofPt x_z ∈ Metric.ball p (ρ / 2))
          (hxq : PathCompletion.ofPt x_z ∈ Metric.ball q δ)
          (rz : Set.Ioo (0 : ℝ) (ρ / 2)) (ω : PathMetric Λ.toOpenDomain),
          e ⟨PathCompletion.ofPt x_z, hxp⟩ = some (rz, PathCompletion.ofPt ω) →
          PathCompletion.ofPt ω ∈ Metric.ball ζ r_ζ ∧ x_z.val = sphConePt x₀ e_x rz.1 ω.val := by
        intro x_z hxp hxq rz ω hez
        have hcd_lt : sphericalConeDistFormula rz.1 r₀.1 (dist (PathCompletion.ofPt ω) ζ) < δ := by
          have h := he_isom ⟨PathCompletion.ofPt x_z, hxp⟩ q_sub
          simp only [q_sub, hez, e.apply_symm_apply, sphericalConeDist] at h
          rw [← h]; exact Metric.mem_ball.mp hxq
        have hrz_ge : r₀.1 / 2 ≤ rz.1 := by
          have h1 := dist_triangle q (PathCompletion.ofPt x_z) p
          have h2 : dist (PathCompletion.ofPt x_z) p = rz.1 := by
            have := he_isom ⟨PathCompletion.ofPt x_z, hxp⟩ ⟨p, Metric.mem_ball_self (half_pos hρ)⟩
            simpa [hez, he_apex, sphericalConeDist] using this
          have hx_lt : dist (PathCompletion.ofPt x_z) q < δ := Metric.mem_ball.mp hxq
          rw [dist_comm q (PathCompletion.ofPt x_z)] at h1
          linarith [hx_lt, hd_qp, hδ_r0]
        have hωb : PathCompletion.ofPt ω ∈ Metric.ball ζ r_ζ := Metric.mem_ball.mpr
          (angle_lt_of_sphericalConeDistFormula_lt (half_pos r₀.2.1) hrz_ge (by linarith [rz.2.2, hρ_lt])
            (by linarith) (by linarith [r₀.2.2, hρ_lt]) dist_nonneg hδ (by linarith [hr_ζ_lt]) hδ_ang hcd_lt)
        have hxc : x_z.val = sphConePt x₀ e_x rz.1 ω.val := by
          have hsym : (⟨PathCompletion.ofPt x_z, hxp⟩ : Metric.ball p (ρ / 2)) = e.symm (some (rz, PathCompletion.ofPt ω)) :=
            e.injective (by rw [hez, e.apply_symm_apply])
          have hp1 := congrArg (fun a : Metric.ball p (ρ / 2) => PathCompletion.proj D.toOpenDomain a.1) hsym
          rw [PathCompletion.proj_ofPt, proj_sphCone_symm hρ hC_sub e he_ofPt he_isom rz (PathCompletion.ofPt ω),
            PathCompletion.proj_ofPt] at hp1
          exact hp1
        exact ⟨hωb, hxc⟩
      obtain ⟨hω₁b, hx₁c⟩ := hball_ω x₁ hx₁p hx₁ r₁ ω₁ (hω₁ ▸ he₁)
      obtain ⟨hω₂b, hx₂c⟩ := hball_ω x₂ hx₂p hx₂ r₂ ω₂ (hω₂ ▸ he₂)
      have hω_isom : dist ω₁ ω₂ = dist ω₁.val ω₂.val := by
        have h := heζ_isom ⟨PathCompletion.ofPt ω₁, hω₁b⟩ ⟨PathCompletion.ofPt ω₂, hω₂b⟩
        rw [(PathCompletion.isometry_ofPt _).dist_eq, heζ_ofPt ω₁ hω₁b, heζ_ofPt ω₂ hω₂b] at h
        exact h
      have h := he_isom ⟨PathCompletion.ofPt x₁, hx₁p⟩ ⟨PathCompletion.ofPt x₂, hx₂p⟩
      rw [(PathCompletion.isometry_ofPt _).dist_eq, he₁, he₂, ← hω₁, ← hω₂] at h
      simp only [sphericalConeDist, (PathCompletion.isometry_ofPt _).dist_eq, hω_isom] at h
      rw [h, hx₁c, hx₂c, dist_sphConePt]

/-- **Euclidean Cone-Chart Regularity Equivalence (`S^{k+1} → ℝ^{k+2}`):**
    Inside a Euclidean cone chart `e : Metric.ball p (ρ / 2) ≃ ConePt (PathCompletion Λ) (ρ / 2)`,
    for any `r₀ ∈ (0, ρ / 2)` and `ζ ∈ bdry Λ`, letting `q := (e.symm (some (r₀, ζ))).1`:
    `IsEuclidRegBdryPt D q ↔ IsSphRegBdryPt Λ ζ`! -/
theorem isEuclidRegBdryPt_iff_cone {k : ℕ} (D : OpenDomain (euclidAmbient (k + 2)))
    (Λ : ProperSphericalDomain (k + 1))
    {x₀ : EuclideanVec (k + 2)} {ρ : ℝ} (hρ : 0 < ρ)
    (hC_sub : ∀ r : ℝ, 0 < r → r < 2 * ρ → ∀ ω : ArcSphere (k + 1), ω ∈ Λ.U → x₀ + r • ω.toSphere.1 ∈ D.U)
    {p : PathCompletion D}
    (e : Metric.ball p (ρ / 2) ≃ ConePt (PathCompletion Λ.toOpenDomain) (ρ / 2))
    (he_apex : e ⟨p, Metric.mem_ball_self (half_pos hρ)⟩ = none)
    (he_ofPt : ∀ (r : Set.Ioo (0 : ℝ) (ρ / 2)) (ω : PathMetric Λ.toOpenDomain),
      ∃ hx : PathCompletion.ofPt (⟨x₀ + r.1 • ω.val.toSphere.1, hC_sub r.1 r.2.1 (by linarith [r.2.2]) ω.val ω.mem⟩ :
          PathMetric D) ∈ Metric.ball p (ρ / 2),
        e ⟨_, hx⟩ = some (r, PathCompletion.ofPt ω))
    (he_isom : ∀ a b : Metric.ball p (ρ / 2), dist a.1 b.1 = euclideanConeDist (e a) (e b))
    (he_bdry : ∀ a : Metric.ball p (ρ / 2),
      a.1 ∈ PathCompletion.bdry D ↔
        e a = none ∨ ∃ (r : Set.Ioo (0 : ℝ) (ρ / 2)) (ζ : PathCompletion Λ.toOpenDomain),
          e a = some (r, ζ) ∧ ζ ∈ PathCompletion.bdry Λ.toOpenDomain)
    (r₀ : Set.Ioo (0 : ℝ) (ρ / 2)) {ζ : PathCompletion Λ.toOpenDomain}
    (hζB : ζ ∈ PathCompletion.bdry Λ.toOpenDomain) :
    IsEuclidRegBdryPt D (e.symm (some (r₀, ζ))).1 ↔ IsSphRegBdryPt Λ ζ := by
  let q_sub : Metric.ball p (ρ / 2) := e.symm (some (r₀, ζ))
  let q : PathCompletion D := q_sub.1
  have hqB : q ∈ PathCompletion.bdry D :=
    (he_bdry q_sub).mpr (Or.inr ⟨r₀, ζ, e.apply_symm_apply _, hζB⟩)
  have hq_proj : PathCompletion.proj D q = x₀ + r₀.1 • (PathCompletion.proj Λ.toOpenDomain ζ).toSphere.1 :=
    proj_euclidCone_symm hρ hC_sub e he_ofPt he_isom r₀ ζ
  have hd_qp : dist q p = r₀.1 := by
    have := he_isom q_sub ⟨p, Metric.mem_ball_self (half_pos hρ)⟩
    simpa [q_sub, q, he_apex, euclideanConeDist] using this
  have hcone_le : ∀ θ : ℝ, 0 ≤ θ → euclideanConeDistFormula r₀.1 r₀.1 θ ≤ r₀.1 * θ := by
    intro θ hθ0
    unfold euclideanConeDistFormula
    have h1m : 1 - Real.cos (min θ Real.pi) = 2 * Real.sin (min θ Real.pi / 2) ^ 2 := by
      have := Real.cos_two_mul (min θ Real.pi / 2)
      rw [show 2 * (min θ Real.pi / 2) = min θ Real.pi by ring] at this
      nlinarith [Real.sin_sq_add_cos_sq (min θ Real.pi / 2)]
    have hsq : r₀.1 ^ 2 + r₀.1 ^ 2 - 2 * r₀.1 * r₀.1 * Real.cos (min θ Real.pi) =
        (2 * r₀.1 * Real.sin (min θ Real.pi / 2)) ^ 2 := by nlinarith [h1m]
    have hr0_pos : 0 < r₀.1 := r₀.2.1
    rw [hsq, Real.sqrt_sq (mul_nonneg (by positivity)
      (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [le_min hθ0 Real.pi_pos.le])
        (by linarith [min_le_right θ Real.pi, Real.pi_pos])))]
    have hsin_le : Real.sin (min θ Real.pi / 2) ≤ min θ Real.pi / 2 := Real.sin_le (by linarith [le_min hθ0 Real.pi_pos.le])
    have hmin_le : min θ Real.pi ≤ θ := min_le_left _ _
    nlinarith [r₀.2.1]
  constructor
  · -- `(→)`: `IsEuclidRegBdryPt D q → IsSphRegBdryPt Λ ζ`!
    intro hqReg
    cases k with
    | zero => exact hζB
    | succ m =>
      rcases hqReg with ⟨_, δ, hδ, N, hN_norm, e_q, heq_center, heq_isom, heq_B, heq_ofPt⟩
      set η := min (min (r₀.1 / 2) ((ρ / 2 - r₀.1) / 2)) (δ / 2)
      have hη : 0 < η := lt_min (lt_min (half_pos r₀.2.1) (half_pos (sub_pos.mpr r₀.2.2))) (half_pos hδ)
      -- Radial ray `t ↦ x₀ + t • proj ζ` at `t = r₀ + η / 2` lies on `{⟪N, y - proj q⟫ = 0}`, forcing `⟪N, proj ζ⟫ = 0`!
      have hN_orth : ⟪N, (PathCompletion.proj Λ.toOpenDomain ζ).toSphere.1⟫_ℝ = 0 := by
        let t := r₀.1 + η / 2
        have ht0 : 0 < t := show 0 < r₀.1 + η / 2 by linarith [r₀.2.1, hη]
        have htρ : t < ρ / 2 := show r₀.1 + η / 2 < ρ / 2 by
          linarith [show η ≤ (ρ / 2 - r₀.1) / 2 from (min_le_left _ _).trans (min_le_right _ _)]
        let rt : Set.Ioo (0 : ℝ) (ρ / 2) := ⟨t, ht0, htρ⟩
        let qt_sub : Metric.ball p (ρ / 2) := e.symm (some (rt, ζ))
        have hqt_ball : qt_sub.1 ∈ Metric.ball q δ := by
          rw [Metric.mem_ball]
          have hd := he_isom qt_sub q_sub
          simp only [qt_sub, q_sub, e.apply_symm_apply, euclideanConeDist, dist_self,
            euclideanConeDistFormula, min_eq_left Real.pi_pos.le, Real.cos_zero, mul_one] at hd
          have hsq : t ^ 2 + r₀.1 ^ 2 - 2 * t * r₀.1 = (η / 2) ^ 2 := by dsimp only [t]; ring
          rw [hd, hsq, Real.sqrt_sq (half_pos hη).le]
          linarith [min_le_right (min (r₀.1 / 2) ((ρ / 2 - r₀.1) / 2)) (δ / 2)]
        have hqtB : qt_sub.1 ∈ PathCompletion.bdry D :=
          (he_bdry qt_sub).mpr (Or.inr ⟨rt, ζ, e.apply_symm_apply _, hζB⟩)
        have h0 := (heq_B ⟨qt_sub.1, hqt_ball⟩).mp hqtB
        rw [euclidHalfBall_eq_proj e_q heq_isom heq_ofPt ⟨qt_sub.1, hqt_ball⟩,
          proj_euclidCone_symm hρ hC_sub e he_ofPt he_isom rt ζ, hq_proj] at h0
        have hsub : (x₀ + t • (PathCompletion.proj Λ.toOpenDomain ζ).toSphere.1) -
            (x₀ + r₀.1 • (PathCompletion.proj Λ.toOpenDomain ζ).toSphere.1) =
            (η / 2) • (PathCompletion.proj Λ.toOpenDomain ζ).toSphere.1 := by
          dsimp only [t]; module
        rw [hsub, inner_smul_right] at h0
        exact (mul_eq_zero.mp h0).resolve_left (half_pos hη).ne'
      -- Choose `r_ζ ∈ (0, π / 4)` with `r₀ * r_ζ < min δ (ρ / 2 - r₀)`!
      have hr0_pos : 0 < r₀.1 := r₀.2.1
      set r_ζ := min (Real.pi / 8) (min (δ / (2 * r₀.1)) ((ρ / 2 - r₀.1) / (2 * r₀.1)))
      have hr_ζ : 0 < r_ζ := lt_min (by positivity)
        (lt_min (div_pos hδ (by positivity)) (div_pos (sub_pos.mpr r₀.2.2) (by positivity)))
      have hr_ζ_lt : r_ζ < Real.pi / 4 := lt_of_le_of_lt (min_le_left _ _) (by linarith [Real.pi_pos])
      have hr0_rζ_δ : r₀.1 * r_ζ < δ := by
        have h1 : r_ζ ≤ δ / (2 * r₀.1) := (min_le_right _ _).trans (min_le_left _ _)
        have h2 : r₀.1 * r_ζ ≤ δ / 2 := by
          calc r₀.1 * r_ζ ≤ r₀.1 * (δ / (2 * r₀.1)) := mul_le_mul_of_nonneg_left h1 r₀.2.1.le
            _ = δ / 2 := by field_simp [r₀.2.1.ne']
        linarith
      have hr0_rζ_gap : r₀.1 * r_ζ < ρ / 2 - r₀.1 := by
        have h1 : r_ζ ≤ (ρ / 2 - r₀.1) / (2 * r₀.1) := (min_le_right _ _).trans (min_le_right _ _)
        have h2 : r₀.1 * r_ζ ≤ (ρ / 2 - r₀.1) / 2 := by
          calc r₀.1 * r_ζ ≤ r₀.1 * ((ρ / 2 - r₀.1) / (2 * r₀.1)) := mul_le_mul_of_nonneg_left h1 r₀.2.1.le
            _ = (ρ / 2 - r₀.1) / 2 := by field_simp [r₀.2.1.ne']
        linarith [sub_pos.mpr r₀.2.2]
      refine isSphRegBdryPt_of_local_halfBall Λ hζB hr_ζ hr_ζ_lt hN_norm hN_orth ?_ ?_ ?_
      · intro u hu_dist hu_neg
        let y : EuclideanVec (m + 3) := x₀ + r₀.1 • u.toSphere.1
        have hy_dist_val : dist y (PathCompletion.proj D q) = euclideanConeDistFormula r₀.1 r₀.1 (dist u (PathCompletion.proj Λ.toOpenDomain ζ)) := by
          rw [hq_proj]; exact dist_euclid_cone_pts x₀ u (PathCompletion.proj Λ.toOpenDomain ζ)
        have hy_dist_r0 : dist y (PathCompletion.proj D q) < r₀.1 * r_ζ := by
          rw [hy_dist_val]; exact lt_of_le_of_lt (hcone_le _ dist_nonneg) (mul_lt_mul_of_pos_left hu_dist r₀.2.1)
        have hy_dist : dist y (PathCompletion.proj D q) < δ := lt_trans hy_dist_r0 hr0_rζ_δ
        have hy_neg : ⟪N, y - PathCompletion.proj D q⟫_ℝ < 0 := by
          rw [hq_proj]
          have hsub : y - (x₀ + r₀.1 • (PathCompletion.proj Λ.toOpenDomain ζ).toSphere.1) =
              r₀.1 • u.toSphere.1 - r₀.1 • (PathCompletion.proj Λ.toOpenDomain ζ).toSphere.1 := by simp only [y]; abel
          rw [hsub, inner_sub_right, inner_smul_right, inner_smul_right, hN_orth, mul_zero, sub_zero]
          exact mul_neg_of_pos_of_neg r₀.2.1 hu_neg
        let z_q := e_q.symm ⟨y, hy_dist, hy_neg.le⟩
        have hz_dist_q : dist z_q.1 q = dist y (PathCompletion.proj D q) := by
          have h := heq_isom z_q ⟨q, Metric.mem_ball_self hδ⟩
          rw [heq_center] at h
          have hz_eq : (e_q z_q).1 = y := congrArg Subtype.val (e_q.apply_symm_apply _)
          rwa [hz_eq] at h
        have hz_proj : PathCompletion.proj D z_q.1 = y := by
          rw [← euclidHalfBall_eq_proj e_q heq_isom heq_ofPt z_q]
          exact congrArg Subtype.val (e_q.apply_symm_apply _)
        have hz_notB : z_q.1 ∉ PathCompletion.bdry D := fun hB => by
          have h0 := (heq_B z_q).mp hB; rw [e_q.apply_symm_apply] at h0; linarith
        have hz_ball_p : z_q.1 ∈ Metric.ball p (ρ / 2) := by
          rw [Metric.mem_ball]; linarith [dist_triangle z_q.1 q p, hz_dist_q, hy_dist_r0, hr0_rζ_gap, hd_qp]
        rcases hez : e ⟨z_q.1, hz_ball_p⟩ with _ | ⟨rz, ζz⟩
        · exfalso; exact hz_notB ((he_bdry ⟨z_q.1, hz_ball_p⟩).mpr (Or.inl hez))
        · have hζz_notB : ζz ∉ PathCompletion.bdry Λ.toOpenDomain := fun hB =>
            hz_notB ((he_bdry ⟨z_q.1, hz_ball_p⟩).mpr (Or.inr ⟨rz, ζz, hez, hB⟩))
          obtain ⟨ω, hω⟩ : ζz ∈ Set.range (PathCompletion.ofPt : PathMetric Λ.toOpenDomain → _) := by
            simpa [PathCompletion.bdry] using hζz_notB
          have hz_proj2 : PathCompletion.proj D z_q.1 = x₀ + rz.1 • ω.val.toSphere.1 := by
            have hsym : (⟨z_q.1, hz_ball_p⟩ : Metric.ball p (ρ / 2)) = e.symm (some (rz, ζz)) :=
              e.injective (by rw [hez, e.apply_symm_apply])
            rw [congrArg (fun a : Metric.ball p (ρ / 2) => PathCompletion.proj D a.1) hsym,
              proj_euclidCone_symm hρ hC_sub e he_ofPt he_isom rz ζz, ← hω, PathCompletion.proj_ofPt]
          have hrz_eq : rz = r₀ := Subtype.ext (by
            have h1 := congrArg (fun v => ‖v - x₀‖) (hz_proj2.symm.trans hz_proj)
            simp only [y, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg rz.2.1.le,
              Real.norm_of_nonneg r₀.2.1.le, ω.val.norm_vec, u.norm_vec, mul_one] at h1
            exact h1)
          have hω_val : ω.val = u := by
            have h1 := congrArg (· - x₀) (hz_proj2.symm.trans hz_proj)
            simp only [y, add_sub_cancel_left, hrz_eq] at h1
            exact ArcSphere.ext (Subtype.ext (smul_right_injective _ r₀.2.1.ne' h1))
          have hω_dist : dist (PathCompletion.ofPt ω) ζ = dist u (PathCompletion.proj Λ.toOpenDomain ζ) := by
            have hd1 : dist z_q.1 q = euclideanConeDistFormula r₀.1 r₀.1 (dist (PathCompletion.ofPt ω) ζ) := by
              have h := he_isom ⟨z_q.1, hz_ball_p⟩ q_sub
              simpa [q_sub, hez, hrz_eq, ← hω, euclideanConeDist] using h
            exact (euclideanConeDistFormula_self_eq_iff r₀.2.1
              dist_nonneg (lt_trans hu_dist (lt_trans hr_ζ_lt (by linarith [Real.pi_pos]))) dist_nonneg
              ((hz_dist_q.trans hy_dist_val).symm.trans hd1)).symm
          exact ⟨ω, hω_val, Metric.mem_ball.mpr (hω_dist ▸ hu_dist)⟩
      · intro ω hω_ball
        obtain ⟨hx, he_eq⟩ := he_ofPt r₀ ω
        let z_sub : Metric.ball p (ρ / 2) := ⟨_, hx⟩
        have hz_ball_q : z_sub.1 ∈ Metric.ball q δ := by
          rw [Metric.mem_ball]
          have h := he_isom z_sub q_sub
          simp only [z_sub, q_sub, he_eq, e.apply_symm_apply, euclideanConeDist] at h
          rw [h]
          exact lt_of_le_of_lt (hcone_le _ dist_nonneg)
            (lt_trans (mul_lt_mul_of_pos_left (Metric.mem_ball.mp hω_ball) r₀.2.1) hr0_rζ_δ)
        have hz_notB : z_sub.1 ∉ PathCompletion.bdry D := fun hB => hB ⟨_, rfl⟩
        have hle := (e_q ⟨z_sub.1, hz_ball_q⟩).2.2
        have hne : ⟪N, (e_q ⟨z_sub.1, hz_ball_q⟩).1 - PathCompletion.proj D q⟫_ℝ ≠ 0 := fun h0 =>
          hz_notB ((heq_B ⟨z_sub.1, hz_ball_q⟩).mpr h0)
        have hlt := lt_of_le_of_ne hle hne
        rw [heq_ofPt _ hz_ball_q, hq_proj] at hlt
        have hsub : (x₀ + r₀.1 • ω.val.toSphere.1) - (x₀ + r₀.1 • (PathCompletion.proj Λ.toOpenDomain ζ).toSphere.1) =
            r₀.1 • ω.val.toSphere.1 - r₀.1 • (PathCompletion.proj Λ.toOpenDomain ζ).toSphere.1 := by abel
        change ⟪N, (x₀ + r₀.1 • ω.val.toSphere.1) - (x₀ + r₀.1 • (PathCompletion.proj Λ.toOpenDomain ζ).toSphere.1)⟫_ℝ < 0 at hlt
        rw [hsub, inner_sub_right, inner_smul_right, inner_smul_right, hN_orth, mul_zero, sub_zero] at hlt
        nlinarith [r₀.2.1]
      · intro ω₁ ω₂ hω₁ hω₂
        obtain ⟨hx₁, he₁⟩ := he_ofPt r₀ ω₁
        obtain ⟨hx₂, he₂⟩ := he_ofPt r₀ ω₂
        let z₁ : Metric.ball p (ρ / 2) := ⟨_, hx₁⟩
        let z₂ : Metric.ball p (ρ / 2) := ⟨_, hx₂⟩
        have hz₁_q : z₁.1 ∈ Metric.ball q δ := by
          rw [Metric.mem_ball]; have h := he_isom z₁ q_sub; simp only [z₁, q_sub, he₁, e.apply_symm_apply, euclideanConeDist] at h
          rw [h]; exact lt_of_le_of_lt (hcone_le _ dist_nonneg) (lt_trans (mul_lt_mul_of_pos_left (Metric.mem_ball.mp hω₁) r₀.2.1) hr0_rζ_δ)
        have hz₂_q : z₂.1 ∈ Metric.ball q δ := by
          rw [Metric.mem_ball]; have h := he_isom z₂ q_sub; simp only [z₂, q_sub, he₂, e.apply_symm_apply, euclideanConeDist] at h
          rw [h]; exact lt_of_le_of_lt (hcone_le _ dist_nonneg) (lt_trans (mul_lt_mul_of_pos_left (Metric.mem_ball.mp hω₂) r₀.2.1) hr0_rζ_δ)
        have h1 : dist z₁.1 z₂.1 = euclideanConeDistFormula r₀.1 r₀.1 (dist ω₁ ω₂) := by
          have h := he_isom z₁ z₂; simp only [z₁, z₂, he₁, he₂, euclideanConeDist] at h
          change dist z₁.1 z₂.1 = euclideanConeDistFormula r₀.1 r₀.1 (dist (PathCompletion.ofPt ω₁) (PathCompletion.ofPt ω₂)) at h
          rwa [(PathCompletion.isometry_ofPt Λ.toOpenDomain).dist_eq] at h
        have h2 : dist z₁.1 z₂.1 = euclideanConeDistFormula r₀.1 r₀.1 (dist ω₁.val ω₂.val) := by
          have h := heq_isom ⟨z₁.1, hz₁_q⟩ ⟨z₂.1, hz₂_q⟩
          rw [heq_ofPt _ hz₁_q, heq_ofPt _ hz₂_q] at h
          exact h.trans (dist_euclid_cone_pts x₀ ω₁.val ω₂.val)
        have hlt_pi : dist ω₁.val ω₂.val < Real.pi := by
          have hle1 : dist ω₁.val ω₂.val ≤ dist ω₁ ω₂ := PathMetric.dist_val_le ω₁ ω₂
          have hle2 : dist (PathCompletion.ofPt ω₁) (PathCompletion.ofPt ω₂) < 2 * r_ζ := by
            have htri := dist_triangle (PathCompletion.ofPt ω₁) ζ (PathCompletion.ofPt ω₂)
            rw [dist_comm ζ] at htri; linarith [Metric.mem_ball.mp hω₁, Metric.mem_ball.mp hω₂]
          rw [(PathCompletion.isometry_ofPt _).dist_eq] at hle2
          linarith [hr_ζ_lt]
        exact (euclideanConeDistFormula_self_eq_iff r₀.2.1 dist_nonneg hlt_pi dist_nonneg (h2.symm.trans h1)).symm
  · -- `(←)`: `IsSphRegBdryPt Λ ζ → IsEuclidRegBdryPt D q`!
    intro hζReg
    obtain ⟨r_ζ, hr_ζ, hr_ζ_lt, n_ζ, hn_ζ_norm, hn_ζ_orth, e_ζ, heζ_center, heζ_isom, heζ_B, heζ_ofPt⟩ :=
      isSphRegBdryPt_to_halfBall Λ hζReg
    set δ := min (min (r₀.1 / 2) ((ρ / 2 - r₀.1) / 2)) (r_ζ * (r₀.1 / 2) / (4 * Real.pi))
    have hδ : 0 < δ := lt_min (lt_min (half_pos r₀.2.1) (half_pos (sub_pos.mpr r₀.2.2)))
      (div_pos (mul_pos hr_ζ (half_pos r₀.2.1)) (by positivity))
    have hδ_r0 : δ ≤ r₀.1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have hδ_gap : δ ≤ (ρ / 2 - r₀.1) / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have hδ_ang : δ < r_ζ * (r₀.1 / 2) / (2 * Real.pi) := by
      have h1 : δ ≤ r_ζ * (r₀.1 / 2) / (4 * Real.pi) := min_le_right _ _
      have hpos : 0 < r_ζ * (r₀.1 / 2) / (4 * Real.pi) := div_pos (mul_pos hr_ζ (half_pos r₀.2.1)) (by positivity)
      have h2 : r_ζ * (r₀.1 / 2) / (2 * Real.pi) = 2 * (r_ζ * (r₀.1 / 2) / (4 * Real.pi)) := by ring
      linarith
    have hball_q_sub_p : Metric.ball q δ ⊆ Metric.ball p (ρ / 2) := fun z hz => by
      rw [Metric.mem_ball] at hz ⊢; linarith [dist_triangle z q p, hd_qp, hδ_gap, r₀.2.2]
    refine isEuclidRegBdryPt_of_local_halfBall D hqB hδ hn_ζ_norm ?_ ?_ ?_
    · intro y hy_dist hy_neg
      change dist y (PathCompletion.proj D q) < δ at hy_dist
      change ⟪n_ζ, y - PathCompletion.proj D q⟫_ℝ < 0 at hy_neg
      have hproj_x₀ : dist (PathCompletion.proj D q) x₀ = r₀.1 := by
        rw [hq_proj, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg r₀.2.1.le,
          (PathCompletion.proj Λ.toOpenDomain ζ).norm_vec, mul_one]
      have hy_ge : r₀.1 / 2 ≤ ‖y - x₀‖ := by
        have h1 := dist_triangle (PathCompletion.proj D q) y x₀
        rw [dist_comm (PathCompletion.proj D q) y, hproj_x₀, dist_eq_norm y x₀] at h1
        linarith [hδ_r0]
      have hy_lt : ‖y - x₀‖ < ρ / 2 := by
        have h1 := dist_triangle y (PathCompletion.proj D q) x₀
        rw [hproj_x₀, dist_eq_norm y x₀] at h1; linarith [hδ_gap]
      have hry0 : 0 < ‖y - x₀‖ := lt_of_lt_of_le (half_pos r₀.2.1) hy_ge
      let uy : ArcSphere (k + 1) := ⟨⟨‖y - x₀‖⁻¹ • (y - x₀), by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hry0.le),
          inv_mul_cancel₀ hry0.ne']⟩⟩
      have hy_eq : y = x₀ + ‖y - x₀‖ • uy.toSphere.1 := by
        simp only [uy, smul_smul, mul_inv_cancel₀ hry0.ne', one_smul]; abel
      have hcd_lt : euclideanConeDistFormula ‖y - x₀‖ r₀.1 (dist uy (PathCompletion.proj Λ.toOpenDomain ζ)) < δ := by
        rw [← dist_euclid_cone_pts x₀, ← hy_eq, ← hq_proj]; exact hy_dist
      have huy_dist : dist uy (PathCompletion.proj Λ.toOpenDomain ζ) < r_ζ :=
        angle_lt_of_euclideanConeDistFormula_lt (half_pos r₀.2.1) hy_ge (by linarith)
          dist_nonneg hδ (by linarith [hr_ζ_lt]) hδ_ang hcd_lt
      have huy_neg : ⟪n_ζ, uy.toSphere.1⟫_ℝ < 0 := by
        have hsub : y - PathCompletion.proj D q = ‖y - x₀‖ • uy.toSphere.1 -
            r₀.1 • (PathCompletion.proj Λ.toOpenDomain ζ).toSphere.1 := by
          rw [hq_proj]; nth_rw 1 [hy_eq]; abel
        have hinner : ⟪n_ζ, y - PathCompletion.proj D q⟫_ℝ = ‖y - x₀‖ * ⟪n_ζ, uy.toSphere.1⟫_ℝ := by
          rw [hsub, inner_sub_right, inner_smul_right n_ζ uy.toSphere.1,
            inner_smul_right n_ζ (PathCompletion.proj Λ.toOpenDomain ζ).toSphere.1, hn_ζ_orth, mul_zero, sub_zero]
        rw [hinner] at hy_neg; nlinarith
      let ζy := e_ζ.symm ⟨uy.toSphere, huy_dist, huy_neg.le⟩
      have hζy_notB : ζy.1 ∉ PathCompletion.bdry Λ.toOpenDomain := fun hB => by
        have h0 := (heζ_B ζy).mp hB; rw [e_ζ.apply_symm_apply] at h0; linarith
      obtain ⟨ω, hω⟩ : ζy.1 ∈ Set.range (PathCompletion.ofPt : PathMetric Λ.toOpenDomain → _) := by
        simpa [PathCompletion.bdry] using hζy_notB
      have hω_val : ω.val = uy := by
        have h1 : (e_ζ ζy).1 = uy.toSphere := congrArg Subtype.val (e_ζ.apply_symm_apply _)
        have h2 : (e_ζ ζy).1 = ω.val.toSphere := by
          have hsub : ζy = ⟨PathCompletion.ofPt ω, hω ▸ ζy.2⟩ := Subtype.ext hω.symm
          rw [hsub]; exact heζ_ofPt ω _
        exact ArcSphere.ext (h2.symm.trans h1)
      have hω_dist : dist (PathCompletion.ofPt ω) ζ = dist uy (PathCompletion.proj Λ.toOpenDomain ζ) := by
        have h := heζ_isom ζy ⟨ζ, Metric.mem_ball_self hr_ζ⟩
        have h1 : (e_ζ ζy).1 = uy.toSphere := congrArg Subtype.val (e_ζ.apply_symm_apply _)
        rw [← hω, h1, heζ_center] at h; exact h
      obtain ⟨hx_ball, he_eq⟩ := he_ofPt ⟨‖y - x₀‖, hry0, hy_lt⟩ ω
      refine ⟨⟨x₀ + ‖y - x₀‖ • ω.val.toSphere.1, hC_sub ‖y - x₀‖ hry0 (by linarith) ω.val ω.mem⟩,
        by dsimp only; rw [hω_val, ← hy_eq], Metric.mem_ball.mpr ?_⟩
      have h := he_isom ⟨_, hx_ball⟩ q_sub
      simp only [q_sub, he_eq, e.apply_symm_apply, euclideanConeDist] at h
      rw [h, hω_dist]; exact hcd_lt
    · intro x_z hx_ball
      have hx_p := hball_q_sub_p hx_ball
      rcases hez : e ⟨PathCompletion.ofPt x_z, hx_p⟩ with _ | ⟨rz, ζz⟩
      · exfalso; exact ((he_bdry ⟨PathCompletion.ofPt x_z, hx_p⟩).mpr (Or.inl hez)) ⟨x_z, rfl⟩
      · have hζz_notB : ζz ∉ PathCompletion.bdry Λ.toOpenDomain := fun hB =>
          ((he_bdry ⟨PathCompletion.ofPt x_z, hx_p⟩).mpr (Or.inr ⟨rz, ζz, hez, hB⟩)) ⟨x_z, rfl⟩
        obtain ⟨ω, hω⟩ : ζz ∈ Set.range (PathCompletion.ofPt : PathMetric Λ.toOpenDomain → _) := by
          simpa [PathCompletion.bdry] using hζz_notB
        have hx_cone : x_z.val = x₀ + rz.1 • ω.val.toSphere.1 := by
          have hsym : (⟨PathCompletion.ofPt x_z, hx_p⟩ : Metric.ball p (ρ / 2)) = e.symm (some (rz, ζz)) :=
            e.injective (by rw [hez, e.apply_symm_apply])
          have hp1 := congrArg (fun a : Metric.ball p (ρ / 2) => PathCompletion.proj D a.1) hsym
          rw [PathCompletion.proj_ofPt, proj_euclidCone_symm hρ hC_sub e he_ofPt he_isom rz ζz, ← hω,
            PathCompletion.proj_ofPt] at hp1
          exact hp1
        have hcd_lt : euclideanConeDistFormula rz.1 r₀.1 (dist (PathCompletion.ofPt ω) ζ) < δ := by
          have h := he_isom ⟨PathCompletion.ofPt x_z, hx_p⟩ q_sub
          simp only [q_sub, hez, ← hω, e.apply_symm_apply, euclideanConeDist] at h
          rw [← h]; exact Metric.mem_ball.mp hx_ball
        have hrz_ge : r₀.1 / 2 ≤ rz.1 := by
          have h1 := dist_triangle q (PathCompletion.ofPt x_z) p
          have h2 : dist (PathCompletion.ofPt x_z) p = rz.1 := by
            have := he_isom ⟨PathCompletion.ofPt x_z, hx_p⟩ ⟨p, Metric.mem_ball_self (half_pos hρ)⟩
            simpa [hez, he_apex, euclideanConeDist] using this
          have hx_lt : dist (PathCompletion.ofPt x_z) q < δ := Metric.mem_ball.mp hx_ball
          rw [dist_comm q (PathCompletion.ofPt x_z)] at h1
          linarith [hx_lt, hd_qp, hδ_r0]
        have hω_ball : PathCompletion.ofPt ω ∈ Metric.ball ζ r_ζ := Metric.mem_ball.mpr
          (angle_lt_of_euclideanConeDistFormula_lt (half_pos r₀.2.1) hrz_ge (by linarith)
            dist_nonneg hδ (by linarith [hr_ζ_lt]) hδ_ang hcd_lt)
        have hneg_ω : ⟪n_ζ, ω.val.toSphere.1⟫_ℝ < 0 := by
          have hle := (e_ζ ⟨PathCompletion.ofPt ω, hω_ball⟩).2.2
          have hne : ⟪n_ζ, (e_ζ ⟨PathCompletion.ofPt ω, hω_ball⟩).1.1⟫_ℝ ≠ 0 := fun h0 =>
            ((heζ_B ⟨PathCompletion.ofPt ω, hω_ball⟩).mpr h0) ⟨ω, rfl⟩
          rw [heζ_ofPt ω hω_ball] at hle hne
          exact lt_of_le_of_ne hle hne
        have hsub : x_z.val - PathCompletion.proj D q = rz.1 • ω.val.toSphere.1 -
            r₀.1 • (PathCompletion.proj Λ.toOpenDomain ζ).toSphere.1 := by rw [hx_cone, hq_proj]; abel
        rw [hsub, inner_sub_right, inner_smul_right, inner_smul_right, hn_ζ_orth, mul_zero, sub_zero]
        exact mul_neg_of_pos_of_neg rz.2.1 hneg_ω
    · intro x₁ x₂ hx₁ hx₂
      have hx₁p := hball_q_sub_p hx₁
      have hx₂p := hball_q_sub_p hx₂
      rcases he₁ : e ⟨PathCompletion.ofPt x₁, hx₁p⟩ with _ | ⟨r₁, ζ₁⟩
      · exfalso; exact ((he_bdry ⟨PathCompletion.ofPt x₁, hx₁p⟩).mpr (Or.inl he₁)) ⟨x₁, rfl⟩
      rcases he₂ : e ⟨PathCompletion.ofPt x₂, hx₂p⟩ with _ | ⟨r₂, ζ₂⟩
      · exfalso; exact ((he_bdry ⟨PathCompletion.ofPt x₂, hx₂p⟩).mpr (Or.inl he₂)) ⟨x₂, rfl⟩
      have hζ₁_notB : ζ₁ ∉ PathCompletion.bdry Λ.toOpenDomain := fun hB =>
        ((he_bdry ⟨PathCompletion.ofPt x₁, hx₁p⟩).mpr (Or.inr ⟨r₁, ζ₁, he₁, hB⟩)) ⟨x₁, rfl⟩
      have hζ₂_notB : ζ₂ ∉ PathCompletion.bdry Λ.toOpenDomain := fun hB =>
        ((he_bdry ⟨PathCompletion.ofPt x₂, hx₂p⟩).mpr (Or.inr ⟨r₂, ζ₂, he₂, hB⟩)) ⟨x₂, rfl⟩
      obtain ⟨ω₁, hω₁⟩ : ζ₁ ∈ Set.range (PathCompletion.ofPt : PathMetric Λ.toOpenDomain → _) := by
        simpa [PathCompletion.bdry] using hζ₁_notB
      obtain ⟨ω₂, hω₂⟩ : ζ₂ ∈ Set.range (PathCompletion.ofPt : PathMetric Λ.toOpenDomain → _) := by
        simpa [PathCompletion.bdry] using hζ₂_notB
      have hball_ω : ∀ (x_z : PathMetric D) (hxp : PathCompletion.ofPt x_z ∈ Metric.ball p (ρ / 2))
          (hxq : PathCompletion.ofPt x_z ∈ Metric.ball q δ)
          (rz : Set.Ioo (0 : ℝ) (ρ / 2)) (ω : PathMetric Λ.toOpenDomain),
          e ⟨PathCompletion.ofPt x_z, hxp⟩ = some (rz, PathCompletion.ofPt ω) →
          PathCompletion.ofPt ω ∈ Metric.ball ζ r_ζ ∧ x_z.val = x₀ + rz.1 • ω.val.toSphere.1 := by
        intro x_z hxp hxq rz ω hez
        have hcd_lt : euclideanConeDistFormula rz.1 r₀.1 (dist (PathCompletion.ofPt ω) ζ) < δ := by
          have h := he_isom ⟨PathCompletion.ofPt x_z, hxp⟩ q_sub
          simp only [q_sub, hez, e.apply_symm_apply, euclideanConeDist] at h
          rw [← h]; exact Metric.mem_ball.mp hxq
        have hrz_ge : r₀.1 / 2 ≤ rz.1 := by
          have h1 := dist_triangle q (PathCompletion.ofPt x_z) p
          have h2 : dist (PathCompletion.ofPt x_z) p = rz.1 := by
            have := he_isom ⟨PathCompletion.ofPt x_z, hxp⟩ ⟨p, Metric.mem_ball_self (half_pos hρ)⟩
            simpa [hez, he_apex, euclideanConeDist] using this
          have hx_lt : dist (PathCompletion.ofPt x_z) q < δ := Metric.mem_ball.mp hxq
          rw [dist_comm q (PathCompletion.ofPt x_z)] at h1
          linarith [hx_lt, hd_qp, hδ_r0]
        have hωb : PathCompletion.ofPt ω ∈ Metric.ball ζ r_ζ := Metric.mem_ball.mpr
          (angle_lt_of_euclideanConeDistFormula_lt (half_pos r₀.2.1) hrz_ge (by linarith)
            dist_nonneg hδ (by linarith [hr_ζ_lt]) hδ_ang hcd_lt)
        have hxc : x_z.val = x₀ + rz.1 • ω.val.toSphere.1 := by
          have hsym : (⟨PathCompletion.ofPt x_z, hxp⟩ : Metric.ball p (ρ / 2)) = e.symm (some (rz, PathCompletion.ofPt ω)) :=
            e.injective (by rw [hez, e.apply_symm_apply])
          have hp1 := congrArg (fun a : Metric.ball p (ρ / 2) => PathCompletion.proj D a.1) hsym
          rw [PathCompletion.proj_ofPt, proj_euclidCone_symm hρ hC_sub e he_ofPt he_isom rz (PathCompletion.ofPt ω),
            PathCompletion.proj_ofPt] at hp1
          exact hp1
        exact ⟨hωb, hxc⟩
      obtain ⟨hω₁b, hx₁c⟩ := hball_ω x₁ hx₁p hx₁ r₁ ω₁ (hω₁ ▸ he₁)
      obtain ⟨hω₂b, hx₂c⟩ := hball_ω x₂ hx₂p hx₂ r₂ ω₂ (hω₂ ▸ he₂)
      have hω_isom : dist ω₁ ω₂ = dist ω₁.val ω₂.val := by
        have h := heζ_isom ⟨PathCompletion.ofPt ω₁, hω₁b⟩ ⟨PathCompletion.ofPt ω₂, hω₂b⟩
        rw [(PathCompletion.isometry_ofPt _).dist_eq, heζ_ofPt ω₁ hω₁b, heζ_ofPt ω₂ hω₂b] at h
        exact h
      have h := he_isom ⟨PathCompletion.ofPt x₁, hx₁p⟩ ⟨PathCompletion.ofPt x₂, hx₂p⟩
      rw [(PathCompletion.isometry_ofPt _).dist_eq, he₁, he₂, ← hω₁, ← hω₂] at h
      simp only [euclideanConeDist, (PathCompletion.isometry_ofPt _).dist_eq, hω_isom] at h
      rw [h, hx₁c, hx₂c, dist_euclid_cone_pts]

/-- Every `IsEuclidRegBdryPt D p` (with half-ball chart `(ρ, n, e)`) satisfies the local open
    half-ball and frontier hypotheses needed by `local_hemisphere_hyperplane_and_facet`! -/
lemma isEuclidRegBdryPt_halfSpace_hyp {k : ℕ} {D : OpenDomain (euclidAmbient (k + 2))}
    {p : PathCompletion D} {ρ : ℝ} (_hρ : 0 < ρ) {n : EuclideanVec (k + 2)}
    (e : Metric.ball p ρ ≃
      { y : EuclideanVec (k + 2) // dist y (PathCompletion.proj D p) < ρ ∧ ⟪n, y - PathCompletion.proj D p⟫_ℝ ≤ 0 })
    (he_isom : ∀ a b : Metric.ball p ρ, dist a.1 b.1 = dist (e a).1 (e b).1)
    (he_B : ∀ a : Metric.ball p ρ, a.1 ∈ PathCompletion.bdry D ↔ ⟪n, (e a).1 - PathCompletion.proj D p⟫_ℝ = 0)
    (he_ofPt : ∀ (x : PathMetric D) (hx : PathCompletion.ofPt x ∈ Metric.ball p ρ), (e ⟨PathCompletion.ofPt x, hx⟩).1 = x.val) :
    (∀ y ∈ Metric.ball (PathCompletion.proj D p) ρ, ⟪n, y - PathCompletion.proj D p⟫_ℝ < 0 → y ∈ D.U) ∧
    (∀ y ∈ Metric.ball (PathCompletion.proj D p) ρ, ⟪n, y - PathCompletion.proj D p⟫_ℝ = 0 → y ∈ frontier D.U) := by
  constructor
  · intro y hy_ball hy_neg
    let a := e.symm ⟨y, Metric.mem_ball.mp hy_ball, hy_neg.le⟩
    have ha_notB : a.1 ∉ PathCompletion.bdry D := fun hB => by
      have h0 := (he_B a).mp hB; rw [e.apply_symm_apply] at h0; linarith
    have ha_proj : PathCompletion.proj D a.1 = y := by
      rw [← euclidHalfBall_eq_proj e he_isom he_ofPt a]
      exact congrArg Subtype.val (e.apply_symm_apply _)
    obtain ⟨x, hx⟩ : a.1 ∈ Set.range (PathCompletion.ofPt : PathMetric D → _) := by
      simpa [PathCompletion.bdry] using ha_notB
    rw [← hx, PathCompletion.proj_ofPt] at ha_proj
    exact ha_proj ▸ x.mem
  · intro y hy_ball hy_zero
    let a := e.symm ⟨y, Metric.mem_ball.mp hy_ball, hy_zero.le⟩
    have haB : a.1 ∈ PathCompletion.bdry D := (he_B a).mpr (by rw [e.apply_symm_apply]; exact hy_zero)
    have ha_proj : PathCompletion.proj D a.1 = y := by
      rw [← euclidHalfBall_eq_proj e he_isom he_ofPt a]
      exact congrArg Subtype.val (e.apply_symm_apply _)
    exact ha_proj ▸ PathCompletion.proj_mem_frontier_of_mem_bdry D haB

end ConeRegCompatibility

end PolyhedralBilliards

end
