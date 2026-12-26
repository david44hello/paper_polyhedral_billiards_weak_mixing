-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.Defs
public import PolyhedralBilliards.ConeGeometry
public import PolyhedralBilliards.ConeMetric
public import PolyhedralBilliards.HaarCocycle
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Unit Tangent Bundle, Liouville Measure, Geodesic Flow and Logarithmic Cutoffs

For any compact, connected, oriented flat polyhedral cone `d`-manifold `M : FlatConeMfd d hd`:
1. Constructs the unit tangent bundle `UnitTangent M` (`SM°`) directly from the oriented flat atlas
   `M.charts` as a quotient of `chart × Mreg × S^{d-1}` by the locally constant `SO(d)` transition
   rotations, with chart trivializations `utChartEquiv M c` and Borel measurable structure.
2. Constructs the normalized Liouville probability measure `ν` (`dν = dμ dσ`)
   and proves it agrees with `(Vol_d(M°)⁻¹ • volM) × σ` on every flat chart.
3. Constructs the unit-speed flat geodesic flow `Ψ_t` with maximal exit times
   `T_±(z) ∈ (0, ∞]`. Theorem `exists_liouville_and_geodesic_flow` gives the bad-set measure
   bound, a full-measure invariant regular set, measure preservation and strong continuity
   of the Koopman group `U_t` on `L²(SM°, ν)`.
4. Proves **Lemma 2.4** (`lemma_2_4_log_cutoff_mfd`): smooth compactly supported logarithmic
   capacity cutoffs `ψ_η ∈ C_c^∞(M°)` with `∫ ‖∇_x ψ_η‖² dVol ≤ C₂ / log(1/η)`.
The radial mollification arguments of Lemma 2.5 are in the separate radial mollifier modules.
-/

@[expose] public section

namespace PolyhedralBilliards

open scoped BigOperators InnerProductSpace ENNReal Topology Classical
open MeasureTheory Set Metric Filter

section UnitTangentBundle

variable {d : ℕ} {hd : 2 ≤ d} (M : FlatConeMfd d hd)

/-- Regular locus `M° = M \ Σ` of a flat cone manifold `M`. -/
abbrev MReg (M : FlatConeMfd d hd) := { x : M.core.Carrier // x ∉ M.core.Sigma }

private lemma orthGroup_ext {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R₁ R₂ : OrthGroup E} (h : ∀ v : E, orthApply R₁ v = orthApply R₂ v) : R₁ = R₂ := by
  apply Subtype.ext
  apply Units.ext
  ext v
  exact h v

private lemma orthApply_eq_of_ball {d : ℕ} {R₁ R₂ : OrthGroup (EuclideanVec d)}
    {t₁ t₂ y₀ : EuclideanVec d} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ y ∈ Metric.ball y₀ δ, orthApply R₁ y + t₁ = orthApply R₂ y + t₂) :
    R₁ = R₂ := by
  have h0 : orthApply R₁ y₀ + t₁ = orthApply R₂ y₀ + t₂ := h y₀ (Metric.mem_ball_self hδ)
  apply orthGroup_ext
  intro v
  by_cases hv : v = 0
  · subst hv; simp [orthApply_zero]
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    set s : ℝ := (δ / 2) / ‖v‖
    have hs_pos : 0 < s := by positivity
    have hmem : y₀ + s • v ∈ Metric.ball y₀ δ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hs_pos.le]
      simp only [s]
      rw [div_mul_cancel₀ _ hv_pos.ne']
      linarith
    have h1 := h (y₀ + s • v) hmem
    rw [orthApply_add, orthApply_add, orthApply_smul, orthApply_smul] at h1
    have h2 : s • orthApply R₁ v = s • orthApply R₂ v := by
      have : s • orthApply R₁ v + (orthApply R₁ y₀ + t₁) =
          s • orthApply R₂ v + (orthApply R₂ y₀ + t₂) := by
        calc s • orthApply R₁ v + (orthApply R₁ y₀ + t₁)
            = orthApply R₁ y₀ + s • orthApply R₁ v + t₁ := by abel
          _ = orthApply R₂ y₀ + s • orthApply R₂ v + t₂ := h1
          _ = s • orthApply R₂ v + (orthApply R₂ y₀ + t₂) := by abel
      rw [h0] at this
      exact add_right_cancel this
    exact smul_right_injective (EuclideanVec d) hs_pos.ne' h2

private lemma flatChart_continuousOn_toFun {X : Type*} [MetricSpace X] {Sigma : Set X} {d : ℕ}
    (c : FlatChart X Sigma d) : ContinuousOn c.toFun c.source := by
  intro x hx
  obtain ⟨r, hr, hsub, hisom⟩ := c.localIsom x hx
  have hcont_at : ContinuousAt c.toFun x := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min r ε, lt_min hr hε, fun y hy => ?_⟩
    have hyr : y ∈ Metric.ball x r := Metric.mem_ball.mpr (lt_of_lt_of_le hy (min_le_left _ _))
    rw [hisom y hyr x (Metric.mem_ball_self hr)]
    exact lt_of_lt_of_le hy (min_le_right _ _)
  exact hcont_at.continuousWithinAt

private lemma flatChart_ball_subset_image {X : Type*} [MetricSpace X] {Sigma : Set X} {d : ℕ}
    (c : FlatChart X Sigma d) {x : X} (hx : x ∈ c.source) {r : ℝ} (hr : 0 < r)
    (_hsub : Metric.ball x r ⊆ c.source) :
    ∃ δ > 0, Metric.ball (c.toFun x) δ ⊆ c.target ∧
      Metric.ball (c.toFun x) δ ⊆ c.toFun '' Metric.ball x r := by
  have hy₀ : c.toFun x ∈ c.target := c.mapsTo hx
  have hcont_inv : ContinuousAt c.invFun (c.toFun x) :=
    c.continuousOn_invFun.continuousAt (c.isOpen_target.mem_nhds hy₀)
  have hpre : c.invFun ⁻¹' Metric.ball x r ∈ 𝓝 (c.toFun x) := by
    have hx_mem : c.invFun (c.toFun x) ∈ Metric.ball x r := by
      rw [c.left_inv x hx]; exact Metric.mem_ball_self hr
    exact hcont_inv.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hx_mem)
  have hmem : c.target ∩ (c.invFun ⁻¹' Metric.ball x r) ∈ 𝓝 (c.toFun x) :=
    Filter.inter_mem (c.isOpen_target.mem_nhds hy₀) hpre
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hmem
  refine ⟨δ, hδ, hball.trans Set.inter_subset_left, fun y hy => ?_⟩
  have hyt : y ∈ c.target := (hball hy).1
  have hyb : c.invFun y ∈ Metric.ball x r := (hball hy).2
  exact ⟨c.invFun y, hyb, c.right_inv y hyt⟩

/-- Local Mazur-Ulam rigidity on an open ball in `ℝ^d`: any map `h : ℝ^d → ℝ^d` that is
    isometric on `ball y₀ ε` (`ε > 0`) agrees on `ball y₀ ε` with `y ↦ orthApply R (y - y₀) + h y₀`
    for a unique `R ∈ O(d)`. -/
private lemma local_isometry_eq_orthApply_add {d : ℕ} {h : EuclideanVec d → EuclideanVec d}
    {y₀ : EuclideanVec d} {ε : ℝ} (hε : 0 < ε)
    (hisom : ∀ u ∈ Metric.ball y₀ ε, ∀ v ∈ Metric.ball y₀ ε, dist (h u) (h v) = dist u v) :
    ∃ R : OrthGroup (EuclideanVec d),
      ∀ y ∈ Metric.ball y₀ ε, h y = orthApply R (y - y₀) + h y₀ := by
  let g : EuclideanVec d → EuclideanVec d := fun u => h (y₀ + u) - h y₀
  have hg0 : g 0 = 0 := by simp [g]
  have hgisom : ∀ u ∈ Metric.ball (0 : EuclideanVec d) ε, ∀ v ∈ Metric.ball (0 : EuclideanVec d) ε,
      dist (g u) (g v) = dist u v := by
    intro u hu v hv
    have hu' : y₀ + u ∈ Metric.ball y₀ ε := by simpa [Metric.mem_ball, dist_eq_norm] using hu
    have hv' : y₀ + v ∈ Metric.ball y₀ ε := by simpa [Metric.mem_ball, dist_eq_norm] using hv
    have h1 := hisom (y₀ + u) hu' (y₀ + v) hv'
    simpa [g, dist_eq_norm] using h1
  have hgnorm : ∀ u ∈ Metric.ball (0 : EuclideanVec d) ε, ‖g u‖ = ‖u‖ := by
    intro u hu
    have h1 := hgisom u hu 0 (Metric.mem_ball_self hε)
    simpa [hg0, dist_zero_right] using h1
  have hginner : ∀ u ∈ Metric.ball (0 : EuclideanVec d) ε, ∀ v ∈ Metric.ball (0 : EuclideanVec d) ε,
      ⟪g u, g v⟫_ℝ = ⟪u, v⟫_ℝ := by
    intro u hu v hv
    have h1 : ‖g u - g v‖ = ‖u - v‖ := by
      simpa [dist_eq_norm] using hgisom u hu v hv
    have hsq1 := norm_sub_sq_real (g u) (g v)
    have hsq2 := norm_sub_sq_real u v
    rw [hgnorm u hu, hgnorm v hv] at hsq1
    have hsq : ‖g u - g v‖ ^ 2 = ‖u - v‖ ^ 2 := by rw [h1]
    linarith
  set s : ℝ := ε / 2
  have hs : 0 < s := by positivity
  let e : Fin d → EuclideanVec d := fun i => stdBasisVec i
  have he_inner : ∀ i j : Fin d, ⟪e i, e j⟫_ℝ = if i = j then 1 else 0 := by
    intro i j
    simp only [e, stdBasisVec, EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul,
      EuclideanSpace.single]
    change (Pi.single (M := fun _ : Fin d => ℝ) j (1 : ℝ)) i = if i = j then 1 else 0
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have he_norm : ∀ i : Fin d, ‖e i‖ = 1 := fun i => by
    have hsq : ‖e i‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, he_inner i i]; simp
    nlinarith [norm_nonneg (e i)]
  have hs_mem : ∀ i : Fin d, s • e i ∈ Metric.ball (0 : EuclideanVec d) ε := fun i => by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hs.le, he_norm i, mul_one]
    simp only [s]; linarith
  let w : Fin d → EuclideanVec d := fun i => s⁻¹ • g (s • e i)
  have hw_inner : ∀ i j : Fin d, ⟪w i, w j⟫_ℝ = if i = j then 1 else 0 := by
    intro i j
    simp only [w, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    rw [hginner (s • e i) (hs_mem i) (s • e j) (hs_mem j), inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]
    have hsimp : s⁻¹ * (s⁻¹ * (s * (s * ⟪e i, e j⟫_ℝ))) = ⟪e i, e j⟫_ℝ := by
      field_simp [hs.ne']
    rw [hsimp, he_inner]
  let Llin : EuclideanVec d →ₗ[ℝ] EuclideanVec d :=
    { toFun := fun v => ∑ i : Fin d, v i • w i
      map_add' := fun u v => by
        simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  let L : EuclideanVec d →L[ℝ] EuclideanVec d := Llin.toContinuousLinearMap
  have hL_norm : ∀ v : EuclideanVec d, ‖L v‖ = ‖v‖ := by
    intro v
    have hsq : ‖L v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
      change ⟪∑ i : Fin d, v i • w i, ∑ j : Fin d, v j • w j⟫_ℝ = ∑ i : Fin d, ‖v i‖ ^ 2
      simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        hw_inner, mul_ite, mul_one, mul_zero, Real.norm_eq_abs, sq_abs]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_ite_eq']
      simp [sq]
    nlinarith [norm_nonneg (L v), norm_nonneg v]
  have hL_inj : Function.Injective Llin := by
    intro u v huv
    have h0 : L (u - v) = 0 := by
      change Llin (u - v) = 0; rw [map_sub, huv, sub_self]
    have h1 : ‖u - v‖ = 0 := by rw [← hL_norm (u - v), h0, norm_zero]
    exact sub_eq_zero.mp (norm_eq_zero.mp h1)
  have hL_bi : Function.Bijective Llin :=
    LinearMap.injective_iff_surjective.mp hL_inj |> fun hsurj => ⟨hL_inj, hsurj⟩
  let Leq : EuclideanVec d ≃ₗ[ℝ] EuclideanVec d := LinearEquiv.ofBijective Llin hL_bi
  let Linv : EuclideanVec d →L[ℝ] EuclideanVec d := Leq.symm.toLinearMap.toContinuousLinearMap
  let R : OrthGroup (EuclideanVec d) :=
    ⟨⟨L, Linv,
      ContinuousLinearMap.ext fun v => Leq.apply_symm_apply v,
      ContinuousLinearMap.ext fun v => Leq.symm_apply_apply v⟩,
     hL_norm⟩
  refine ⟨R, fun y hy => ?_⟩
  set u : EuclideanVec d := y - y₀
  have hu : u ∈ Metric.ball (0 : EuclideanVec d) ε := by
    simpa [u, Metric.mem_ball, dist_eq_norm] using hy
  have hgu_w : ∀ i : Fin d, ⟪g u, w i⟫_ℝ = u i := by
    intro i
    simp only [w, inner_smul_right]
    rw [hginner u hu (s • e i) (hs_mem i), inner_smul_right]
    have hcancel : s⁻¹ * (s * ⟪u, e i⟫_ℝ) = ⟪u, e i⟫_ℝ := by field_simp [hs.ne']
    rw [hcancel]
    simp [e, stdBasisVec, EuclideanSpace.inner_single_right]
  have hgu_L : ⟪g u, L u⟫_ℝ = ‖u‖ ^ 2 := by
    change ⟪g u, ∑ i : Fin d, u i • w i⟫_ℝ = ‖u‖ ^ 2
    rw [inner_sum, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_right, hgu_w i, Real.norm_eq_abs, sq_abs, sq]
  have hdiff_sq : ‖g u - L u‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, hgnorm u hu, hL_norm u, hgu_L]
    ring
  have hdiff_zero : g u = L u := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (g u - L u)]))
  have hy_eq : y₀ + u = y := by simp [u]
  change h y = L u + h y₀
  rw [← hdiff_zero]
  simp [g, hy_eq]

/-- Uniqueness of the `SO(d)` transition rotation between two flat charts at an overlap point. -/
theorem flatChart_transition_unique {c₁ c₂ : FlatChart M.core.Carrier M.core.Sigma d}
    (hc₁ : c₁ ∈ M.charts) (hc₂ : c₂ ∈ M.charts)
    {x : M.core.Carrier} (hx : x ∈ c₁.source ∩ c₂.source) :
    ∃! R : OrthGroup (EuclideanVec d),
      R ∈ SpecialOrthGroup (EuclideanVec d) ∧
      ∃ (r : ℝ) (t : EuclideanVec d), 0 < r ∧
        Metric.ball x r ⊆ c₁.source ∩ c₂.source ∧
        ∀ z ∈ Metric.ball x r, c₂.toFun z = orthApply R (c₁.toFun z) + t := by
  obtain ⟨r, R, t, hr, hR, hsub, heq⟩ := M.oriented_atlas.2 c₁ hc₁ c₂ hc₂ x hx
  refine ⟨R, ⟨hR, r, t, hr, hsub, heq⟩, ?_⟩
  rintro R' ⟨_, r', t', hr', hsub', heq'⟩
  set ρ : ℝ := min r r'
  have hρ : 0 < ρ := lt_min hr hr'
  have hρ_sub : Metric.ball x ρ ⊆ c₁.source :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans (hsub.trans Set.inter_subset_left)
  obtain ⟨δ, hδ, _, hball_im⟩ := flatChart_ball_subset_image c₁ hx.1 hρ hρ_sub
  refine (orthApply_eq_of_ball (t₁ := t) (t₂ := t') (y₀ := c₁.toFun x) hδ fun y hy => ?_).symm
  obtain ⟨z, hz, rfl⟩ := hball_im hy
  have hz1 : z ∈ Metric.ball x r := Metric.ball_subset_ball (min_le_left _ _) hz
  have hz2 : z ∈ Metric.ball x r' := Metric.ball_subset_ball (min_le_right _ _) hz
  rw [← heq z hz1, ← heq' z hz2]

/-- Canonical `SO(d)` transition rotation `R_{c₂, c₁}(x)` at `x ∈ c₁.source ∩ c₂.source`
    (equals `1` off overlaps). -/
noncomputable def chartRot (c₁ c₂ : FlatChart M.core.Carrier M.core.Sigma d)
    (x : M.core.Carrier) : OrthGroup (EuclideanVec d) := by
  classical
  exact if h : c₁ ∈ M.charts ∧ c₂ ∈ M.charts ∧ x ∈ c₁.source ∩ c₂.source then
    Classical.choose (flatChart_transition_unique M h.1 h.2.1 h.2.2).exists
  else 1

private lemma chartRot_spec {c₁ c₂ : FlatChart M.core.Carrier M.core.Sigma d}
    (hc₁ : c₁ ∈ M.charts) (hc₂ : c₂ ∈ M.charts)
    {x : M.core.Carrier} (hx : x ∈ c₁.source ∩ c₂.source) :
    chartRot M c₁ c₂ x ∈ SpecialOrthGroup (EuclideanVec d) ∧
    ∃ (r : ℝ) (t : EuclideanVec d), 0 < r ∧
      Metric.ball x r ⊆ c₁.source ∩ c₂.source ∧
      ∀ z ∈ Metric.ball x r, c₂.toFun z = orthApply (chartRot M c₁ c₂ x) (c₁.toFun z) + t := by
  have h : c₁ ∈ M.charts ∧ c₂ ∈ M.charts ∧ x ∈ c₁.source ∩ c₂.source := ⟨hc₁, hc₂, hx⟩
  simp only [chartRot, h, and_self, ↓reduceDIte]
  exact Classical.choose_spec (flatChart_transition_unique M hc₁ hc₂ hx).exists

private lemma chartRot_eq_of_spec {c₁ c₂ : FlatChart M.core.Carrier M.core.Sigma d}
    (hc₁ : c₁ ∈ M.charts) (hc₂ : c₂ ∈ M.charts)
    {x : M.core.Carrier} (hx : x ∈ c₁.source ∩ c₂.source)
    {R : OrthGroup (EuclideanVec d)} (hR : R ∈ SpecialOrthGroup (EuclideanVec d))
    {r : ℝ} {t : EuclideanVec d} (hr : 0 < r) (hsub : Metric.ball x r ⊆ c₁.source ∩ c₂.source)
    (heq : ∀ z ∈ Metric.ball x r, c₂.toFun z = orthApply R (c₁.toFun z) + t) :
    chartRot M c₁ c₂ x = R := by
  have huniq := flatChart_transition_unique M hc₁ hc₂ hx
  exact huniq.unique (chartRot_spec M hc₁ hc₂ hx) ⟨hR, r, t, hr, hsub, heq⟩

theorem chartRot_self {c : FlatChart M.core.Carrier M.core.Sigma d} (hc : c ∈ M.charts)
    {x : M.core.Carrier} (hx : x ∈ c.source) :
    chartRot M c c x = 1 := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp c.isOpen_source x hx
  refine chartRot_eq_of_spec M hc hc ⟨hx, hx⟩ (Subgroup.one_mem _) (t := 0) hr ?_ ?_
  · rw [Set.inter_self]; exact hsub
  · intro z _; simp [haar_orthApply_one]

theorem chartRot_mul {c₁ c₂ c₃ : FlatChart M.core.Carrier M.core.Sigma d}
    (hc₁ : c₁ ∈ M.charts) (hc₂ : c₂ ∈ M.charts) (hc₃ : c₃ ∈ M.charts)
    {x : M.core.Carrier} (hx₁ : x ∈ c₁.source) (hx₂ : x ∈ c₂.source) (hx₃ : x ∈ c₃.source) :
    chartRot M c₂ c₃ x * chartRot M c₁ c₂ x = chartRot M c₁ c₃ x := by
  obtain ⟨hR₁₂, r₁₂, t₁₂, hr₁₂, hsub₁₂, heq₁₂⟩ := chartRot_spec M hc₁ hc₂ ⟨hx₁, hx₂⟩
  obtain ⟨hR₂₃, r₂₃, t₂₃, hr₂₃, hsub₂₃, heq₂₃⟩ := chartRot_spec M hc₂ hc₃ ⟨hx₂, hx₃⟩
  set r : ℝ := min r₁₂ r₂₃
  have hr : 0 < r := lt_min hr₁₂ hr₂₃
  refine (chartRot_eq_of_spec M hc₁ hc₃ ⟨hx₁, hx₃⟩ (Subgroup.mul_mem _ hR₂₃ hR₁₂)
    (t := orthApply (chartRot M c₂ c₃ x) t₁₂ + t₂₃) hr ?_ ?_).symm
  · intro z hz
    exact ⟨(hsub₁₂ (Metric.ball_subset_ball (min_le_left _ _) hz)).1,
      (hsub₂₃ (Metric.ball_subset_ball (min_le_right _ _) hz)).2⟩
  · intro z hz
    have hz1 := heq₁₂ z (Metric.ball_subset_ball (min_le_left _ _) hz)
    have hz2 := heq₂₃ z (Metric.ball_subset_ball (min_le_right _ _) hz)
    rw [hz2, hz1, orthApply_add, ← haar_orthApply_mul]
    abel

theorem chartRot_locally_const {c₁ c₂ : FlatChart M.core.Carrier M.core.Sigma d}
    (hc₁ : c₁ ∈ M.charts) (hc₂ : c₂ ∈ M.charts)
    {x : M.core.Carrier} (hx : x ∈ c₁.source ∩ c₂.source) :
    ∃ r > 0, Metric.ball x r ⊆ c₁.source ∩ c₂.source ∧
      ∀ z ∈ Metric.ball x r, chartRot M c₁ c₂ z = chartRot M c₁ c₂ x := by
  obtain ⟨hR, r, t, hr, hsub, heq⟩ := chartRot_spec M hc₁ hc₂ hx
  refine ⟨r, hr, hsub, fun z hz => ?_⟩
  set ρ : ℝ := r - dist z x
  have hρ : 0 < ρ := sub_pos.mpr (Metric.mem_ball.mp hz)
  have hball : Metric.ball z ρ ⊆ Metric.ball x r := fun w hw => by
    rw [Metric.mem_ball] at hw ⊢
    linarith [dist_triangle w z x]
  exact chartRot_eq_of_spec M hc₁ hc₂ (hsub hz) hR hρ (hball.trans hsub)
    (fun w hw => heq w (hball hw))

/-- Raw chart-triple `(c, x, v)` representing a unit tangent vector at `x ∈ c.source`. -/
structure UnitTangentRaw where
  chart : FlatChart M.core.Carrier M.core.Sigma d
  hchart : chart ∈ M.charts
  pt : MReg M
  hpt : pt.1 ∈ chart.source
  vel : Metric.sphere (0 : EuclideanVec d) 1

/-- Equivalence relation gluing chart triples across overlaps via `chartRot`. -/
def unitTangentRel (p q : UnitTangentRaw M) : Prop :=
  p.pt = q.pt ∧ q.vel = orthSphereMap (chartRot M p.chart q.chart p.pt.1) p.vel

theorem unitTangentRel_equivalence : Equivalence (unitTangentRel M) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p
    refine ⟨rfl, ?_⟩
    rw [chartRot_self M p.hchart p.hpt, orthSphereMap_one]
  · intro p q ⟨hpt, hvel⟩
    refine ⟨hpt.symm, ?_⟩
    have hmul := chartRot_mul M p.hchart q.hchart p.hchart p.hpt (hpt ▸ q.hpt) p.hpt
    rw [chartRot_self M p.hchart p.hpt] at hmul
    rw [hvel, ← hpt, ← orthSphereMap_mul, hmul, orthSphereMap_one]
  · intro p q r ⟨hpt₁, hvel₁⟩ ⟨hpt₂, hvel₂⟩
    refine ⟨hpt₁.trans hpt₂, ?_⟩
    have hmul := chartRot_mul M p.hchart q.hchart r.hchart p.hpt (hpt₁ ▸ q.hpt)
      ((hpt₁.trans hpt₂) ▸ r.hpt)
    rw [hvel₂, ← hpt₁, hvel₁, ← orthSphereMap_mul, hmul]

/-- Setoid defining the unit tangent bundle `SM°`. -/
def unitTangentSetoid : Setoid (UnitTangentRaw M) where
  r := unitTangentRel M
  iseqv := unitTangentRel_equivalence M

/-- Unit tangent bundle `SM°` of the flat cone manifold `M`. -/
def UnitTangent : Type := Quotient (unitTangentSetoid M)

/-- Footpoint projection `π_M : SM° → M°`. -/
def utProj : UnitTangent M → MReg M :=
  Quotient.lift (fun p => p.pt) (fun _ _ h => h.1)

/-- Embed a chart coordinate pair `(x, v)` (`x ∈ c.source`, `v ∈ S^{d-1}`) into `SM°`. -/
def utMk (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
    (x : MReg M) (hx : x.1 ∈ c.source) (v : Metric.sphere (0 : EuclideanVec d) 1) :
    UnitTangent M :=
  Quotient.mk (unitTangentSetoid M) ⟨c, hc, x, hx, v⟩

/-- Chart trivialization `S(c.source) ≃ (c.source ∩ M°) × S^{d-1}`. -/
noncomputable def utChartEquiv (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts) :
    { z : UnitTangent M // (utProj M z).1 ∈ c.source } ≃
      { x : MReg M // x.1 ∈ c.source } × Metric.sphere (0 : EuclideanVec d) 1 where
  toFun z :=
    let p : UnitTangentRaw M := Quotient.out z.1
    have hp_pt : p.pt = utProj M z.1 := by
      have hq : Quotient.mk (unitTangentSetoid M) p = z.1 := Quotient.out_eq z.1
      change utProj M (Quotient.mk (unitTangentSetoid M) p) = utProj M z.1
      rw [hq]
    (⟨utProj M z.1, z.2⟩, orthSphereMap (chartRot M p.chart c p.pt.1) p.vel)
  invFun xv := ⟨utMk M c hc xv.1.1 xv.1.2 xv.2, xv.1.2⟩
  left_inv z := by
    apply Subtype.ext
    dsimp only
    let p := Quotient.out z.1
    have hq : Quotient.mk (unitTangentSetoid M) p = z.1 := Quotient.out_eq z.1
    have hp_pt : p.pt = utProj M z.1 := by
      change utProj M (Quotient.mk (unitTangentSetoid M) p) = utProj M z.1; rw [hq]
    refine (Quotient.sound ?_).trans hq
    refine ⟨hp_pt.symm, ?_⟩
    have hmul := chartRot_mul M p.hchart hc p.hchart p.hpt (hp_pt ▸ z.2) p.hpt
    rw [chartRot_self M p.hchart p.hpt] at hmul
    apply Subtype.ext
    change p.vel.1 = orthApply (chartRot M c p.chart (utProj M z.1).1)
        (orthApply (chartRot M p.chart c p.pt.1) p.vel.1)
    rw [← hp_pt]
    change p.vel.1 = orthApply (chartRot M c p.chart p.pt.1 * chartRot M p.chart c p.pt.1) p.vel.1
    rw [hmul]; simp
  right_inv xv := by
    refine Prod.ext (Subtype.ext rfl) (Subtype.ext ?_)
    dsimp only
    let q : UnitTangentRaw M := ⟨c, hc, xv.1.1, xv.1.2, xv.2⟩
    let p : UnitTangentRaw M := Quotient.out (Quotient.mk (unitTangentSetoid M) q)
    have hrel : unitTangentRel M p q := Quotient.exact (Quotient.out_eq (Quotient.mk (unitTangentSetoid M) q))
    have hvel : q.vel = orthSphereMap (chartRot M p.chart q.chart p.pt.1) p.vel := hrel.2
    exact congrArg Subtype.val hvel.symm

/-- Topology on `UnitTangent M` induced as the coinduced topology from all flat chart maps. -/
instance instTopologicalSpaceUnitTangent : TopologicalSpace (UnitTangent M) :=
  ⨆ (c : { c : FlatChart M.core.Carrier M.core.Sigma d // c ∈ M.charts }),
    TopologicalSpace.coinduced
      (fun xv : { x : MReg M // x.1 ∈ c.1.source } × Metric.sphere (0 : EuclideanVec d) 1 =>
        utMk M c.1 c.2 xv.1.1 xv.1.2 xv.2)
      inferInstance

instance instMeasurableSpaceUnitTangent : MeasurableSpace (UnitTangent M) :=
  borel (UnitTangent M)

instance instBorelSpaceUnitTangent : BorelSpace (UnitTangent M) := ⟨rfl⟩

/-- Distance to the singular locus on `M°`: `r(x) = regularScale x Σ`. -/
noncomputable def distToSigma (x : MReg M) : ℝ :=
  regularScale x.1 M.core.Sigma

/-- Smooth compactly supported scalar function on `M°`: supported away from `Σ` and `C^∞` in
    every flat chart `c ∈ M.charts`. -/
def IsSmoothCompactOnM (φ : MReg M → ℝ) : Prop :=
  (∃ δ > 0, ∀ x : MReg M, distToSigma M x < δ → φ x = 0) ∧
  ∀ c ∈ M.charts, ContDiffOn ℝ (⊤ : ℕ∞)
    (fun y : EuclideanVec d =>
      if hy : y ∈ c.target then φ ⟨c.invFun y, Set.disjoint_left.mp c.disjoint_sigma (c.invMapsTo hy)⟩ else 0)
    c.target

/-- Pointwise spatial gradient norm squared `‖∇_x φ(x)‖²` on `M°` computed in any flat chart. -/
noncomputable def spatialGradNormSqOnM (φ : MReg M → ℝ) (x : MReg M) : ℝ := by
  classical
  let c := Classical.choose (M.oriented_atlas.1 x.1 x.2)
  let f : EuclideanVec d → ℝ := fun y =>
    if hy : y ∈ c.target then φ ⟨c.invFun y, Set.disjoint_left.mp c.disjoint_sigma (c.invMapsTo hy)⟩ else 0
  exact ‖fderiv ℝ f (c.toFun x.1)‖ ^ 2

private lemma distToSigma_pos (hne : FlatBounds M) (x : MReg M) :
    0 < distToSigma M x := by
  unfold distToSigma
  rcases lt_or_eq_of_le (regularScale_nonneg (x := x.1) (s := M.core.Sigma)) with h | h
  · exact h
  · exfalso
    have hmem := mem_closure_of_regularScale_zero h.symm
    rw [M.core.isClosed_Sigma.closure_eq] at hmem
    exact x.2 hmem

private lemma globalBall_chart_transition {x₀ : M.core.Carrier} {R₀ : ℝ} {_hR₀ : 0 < R₀}
    (φ₀ : Metric.ball x₀ R₀ ≃ Metric.ball (0 : EuclideanVec d) R₀)
    (hφ₀_isom : ∀ a b : Metric.ball x₀ R₀, dist a.1 b.1 = dist (φ₀ a).1 (φ₀ b).1)
    {c : FlatChart M.core.Carrier M.core.Sigma d}
    {y₀ : EuclideanVec d} (hy₀ : y₀ ∈ c.target)
    (hmem₀ : c.invFun y₀ ∈ Metric.ball x₀ R₀) :
    ∃ (δ : ℝ) (R : OrthGroup (EuclideanVec d)), 0 < δ ∧
      Metric.ball y₀ δ ⊆ c.target ∧
      (∀ y ∈ Metric.ball y₀ δ, c.invFun y ∈ Metric.ball x₀ R₀) ∧
      ∀ (y : EuclideanVec d) (_hy : y ∈ Metric.ball y₀ δ)
        (hym : c.invFun y ∈ Metric.ball x₀ R₀),
        (φ₀ ⟨c.invFun y, hym⟩).1 = orthApply R (y - y₀) + (φ₀ ⟨c.invFun y₀, hmem₀⟩).1 := by
  have hx_src : c.invFun y₀ ∈ c.source := c.invMapsTo hy₀
  obtain ⟨r₁, hr₁, hsub₁, hisom₁⟩ := c.localIsom (c.invFun y₀) hx_src
  set r₂ : ℝ := min r₁ (R₀ - dist (c.invFun y₀) x₀)
  have hr₂ : 0 < r₂ := lt_min hr₁ (sub_pos.mpr (Metric.mem_ball.mp hmem₀))
  have hcont_inv : ContinuousAt c.invFun y₀ :=
    c.continuousOn_invFun.continuousAt (c.isOpen_target.mem_nhds hy₀)
  have hnhds : c.target ∩ (c.invFun ⁻¹' Metric.ball (c.invFun y₀) r₂) ∈ 𝓝 y₀ :=
    Filter.inter_mem (c.isOpen_target.mem_nhds hy₀)
      (hcont_inv.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₂)))
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  have hδ_tgt : Metric.ball y₀ δ ⊆ c.target := hδ_sub.trans Set.inter_subset_left
  have hδ_ball : ∀ y ∈ Metric.ball y₀ δ, c.invFun y ∈ Metric.ball x₀ R₀ := fun y hy => by
    have h1 : dist (c.invFun y) (c.invFun y₀) < r₂ := Metric.mem_ball.mp (hδ_sub hy).2
    rw [Metric.mem_ball]
    have h2 : r₂ ≤ R₀ - dist (c.invFun y₀) x₀ := min_le_right _ _
    linarith [dist_triangle (c.invFun y) (c.invFun y₀) x₀]
  let h : EuclideanVec d → EuclideanVec d := fun y =>
    if hm : c.invFun y ∈ Metric.ball x₀ R₀ then (φ₀ ⟨c.invFun y, hm⟩).1 else 0
  have h_isom : ∀ u ∈ Metric.ball y₀ δ, ∀ v ∈ Metric.ball y₀ δ, dist (h u) (h v) = dist u v := by
    intro u hu v hv
    have hum := hδ_ball u hu
    have hvm := hδ_ball v hv
    simp only [h, hum, hvm, ↓reduceDIte]
    rw [← hφ₀_isom ⟨c.invFun u, hum⟩ ⟨c.invFun v, hvm⟩]
    have hu1 : c.invFun u ∈ Metric.ball (c.invFun y₀) r₁ :=
      Metric.ball_subset_ball (min_le_left _ _) (hδ_sub hu).2
    have hv1 : c.invFun v ∈ Metric.ball (c.invFun y₀) r₁ :=
      Metric.ball_subset_ball (min_le_left _ _) (hδ_sub hv).2
    have hdist := hisom₁ (c.invFun u) hu1 (c.invFun v) hv1
    rw [c.right_inv u (hδ_tgt hu), c.right_inv v (hδ_tgt hv)] at hdist
    exact hdist.symm
  obtain ⟨R, hR⟩ := local_isometry_eq_orthApply_add hδ h_isom
  refine ⟨δ, R, hδ, hδ_tgt, hδ_ball, fun y hy hym => ?_⟩
  have h1 := hR y hy
  simpa only [h, hym, hmem₀, ↓reduceDIte] using h1

private lemma globalBall_ball_transition {x₀ x : M.core.Carrier} {R₀ Rx r : ℝ}
    {_hR₀ : 0 < R₀} {hRx : 0 < Rx} (hr : 0 < r) (hrx : r ≤ Rx)
    (hdist_le : dist x x₀ + r ≤ R₀)
    (φ₀ : Metric.ball x₀ R₀ ≃ Metric.ball (0 : EuclideanVec d) R₀)
    (hφ₀_isom : ∀ a b : Metric.ball x₀ R₀, dist a.1 b.1 = dist (φ₀ a).1 (φ₀ b).1)
    (φx : Metric.ball x Rx ≃ Metric.ball (0 : EuclideanVec d) Rx)
    (hφx_0 : φx ⟨x, Metric.mem_ball_self hRx⟩ = ⟨0, Metric.mem_ball_self hRx⟩)
    (hφx_isom : ∀ a b : Metric.ball x Rx, dist a.1 b.1 = dist (φx a).1 (φx b).1) :
    ∃ R : OrthGroup (EuclideanVec d),
      ∀ (u : EuclideanVec d) (_hu : u ∈ Metric.ball (0 : EuclideanVec d) r)
        (hux : u ∈ Metric.ball (0 : EuclideanVec d) Rx)
        (hm : (φx.symm ⟨u, hux⟩).1 ∈ Metric.ball x₀ R₀)
        (hx0 : x ∈ Metric.ball x₀ R₀),
        (φ₀ ⟨(φx.symm ⟨u, hux⟩).1, hm⟩).1 = orthApply R u + (φ₀ ⟨x, hx0⟩).1 := by
  have hx0_mem : x ∈ Metric.ball x₀ R₀ := by
    rw [Metric.mem_ball]; linarith
  have hsymm_0 : (φx.symm ⟨0, Metric.mem_ball_self hRx⟩).1 = x := by
    have h1 : φx.symm ⟨0, Metric.mem_ball_self hRx⟩ = ⟨x, Metric.mem_ball_self hRx⟩ := by
      rw [← hφx_0, Equiv.symm_apply_apply]
    exact congrArg Subtype.val h1
  have hsymm_mem : ∀ u ∈ Metric.ball (0 : EuclideanVec d) r,
      ∃ hux : u ∈ Metric.ball (0 : EuclideanVec d) Rx,
        (φx.symm ⟨u, hux⟩).1 ∈ Metric.ball x₀ R₀ := fun u hu => by
    have hux : u ∈ Metric.ball (0 : EuclideanVec d) Rx := Metric.ball_subset_ball hrx hu
    refine ⟨hux, ?_⟩
    rw [Metric.mem_ball]
    have hd : dist (φx.symm ⟨u, hux⟩).1 x = dist u 0 := by
      have h1 := hφx_isom (φx.symm ⟨u, hux⟩) ⟨x, Metric.mem_ball_self hRx⟩
      rw [Equiv.apply_symm_apply, hφx_0] at h1
      exact h1
    have hu_lt : dist u 0 < r := Metric.mem_ball.mp hu
    linarith [dist_triangle (φx.symm ⟨u, hux⟩).1 x x₀]
  let h : EuclideanVec d → EuclideanVec d := fun u =>
    if hux : u ∈ Metric.ball (0 : EuclideanVec d) Rx then
      if hm : (φx.symm ⟨u, hux⟩).1 ∈ Metric.ball x₀ R₀ then
        (φ₀ ⟨(φx.symm ⟨u, hux⟩).1, hm⟩).1
      else 0
    else 0
  have h_isom : ∀ u ∈ Metric.ball (0 : EuclideanVec d) r,
      ∀ v ∈ Metric.ball (0 : EuclideanVec d) r, dist (h u) (h v) = dist u v := by
    intro u hu v hv
    obtain ⟨hux, hum⟩ := hsymm_mem u hu
    obtain ⟨hvx, hvm⟩ := hsymm_mem v hv
    simp only [h, hux, hvx, hum, hvm, ↓reduceDIte]
    rw [← hφ₀_isom ⟨(φx.symm ⟨u, hux⟩).1, hum⟩ ⟨(φx.symm ⟨v, hvx⟩).1, hvm⟩]
    have h1 := hφx_isom (φx.symm ⟨u, hux⟩) (φx.symm ⟨v, hvx⟩)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h1
    exact h1
  obtain ⟨R, hR⟩ := local_isometry_eq_orthApply_add hr h_isom
  refine ⟨R, fun u hu hux hm hx0 => ?_⟩
  have h1 := hR u hu
  have h0_val : h 0 = (φ₀ ⟨x, hx0⟩).1 := by
    have h0x : (0 : EuclideanVec d) ∈ Metric.ball (0 : EuclideanVec d) Rx := Metric.mem_ball_self hRx
    have h0m : (φx.symm ⟨0, h0x⟩).1 ∈ Metric.ball x₀ R₀ := by rw [hsymm_0]; exact hx0
    simp only [h, h0x, h0m, ↓reduceDIte]
    exact congrArg (fun a => (φ₀ a).1) (Subtype.ext hsymm_0)
  simpa only [h, hux, hm, ↓reduceDIte, sub_zero, h0_val] using h1

/-! ### Stage 3.1: Topology and Borel Structure of `UnitTangent M` -/

private lemma utMk_eq_iff {c₁ c₂ : FlatChart M.core.Carrier M.core.Sigma d}
    (hc₁ : c₁ ∈ M.charts) (hc₂ : c₂ ∈ M.charts)
    {x₁ x₂ : MReg M} (hx₁ : x₁.1 ∈ c₁.source) (hx₂ : x₂.1 ∈ c₂.source)
    (v₁ v₂ : Metric.sphere (0 : EuclideanVec d) 1) :
    utMk M c₁ hc₁ x₁ hx₁ v₁ = utMk M c₂ hc₂ x₂ hx₂ v₂ ↔
      x₁ = x₂ ∧ v₂ = orthSphereMap (chartRot M c₁ c₂ x₁.1) v₁ := by
  unfold utMk
  exact Quotient.eq (r := unitTangentSetoid M)

private lemma utChartEquiv_utMk (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
    (x : MReg M) (hx : x.1 ∈ c.source) (v : Metric.sphere (0 : EuclideanVec d) 1) :
    utChartEquiv M c hc ⟨utMk M c hc x hx v, hx⟩ = (⟨x, hx⟩, v) :=
  (utChartEquiv M c hc).right_inv (⟨x, hx⟩, v)

private lemma utChartEquiv_snd_trans {c₁ c₂ : FlatChart M.core.Carrier M.core.Sigma d}
    (hc₁ : c₁ ∈ M.charts) (hc₂ : c₂ ∈ M.charts)
    {z : UnitTangent M} (hz₁ : (utProj M z).1 ∈ c₁.source) (hz₂ : (utProj M z).1 ∈ c₂.source) :
    (utChartEquiv M c₂ hc₂ ⟨z, hz₂⟩).2 =
      orthSphereMap (chartRot M c₁ c₂ (utProj M z).1) (utChartEquiv M c₁ hc₁ ⟨z, hz₁⟩).2 := by
  have hz_eq1 : z = utMk M c₁ hc₁ (utProj M z) hz₁ (utChartEquiv M c₁ hc₁ ⟨z, hz₁⟩).2 :=
    (congrArg Subtype.val ((utChartEquiv M c₁ hc₁).left_inv ⟨z, hz₁⟩)).symm
  have hz_eq2 : z = utMk M c₂ hc₂ (utProj M z) hz₂ (utChartEquiv M c₂ hc₂ ⟨z, hz₂⟩).2 :=
    (congrArg Subtype.val ((utChartEquiv M c₂ hc₂).left_inv ⟨z, hz₂⟩)).symm
  exact ((utMk_eq_iff M hc₁ hc₂ hz₁ hz₂ _ _).mp (hz_eq1.symm.trans hz_eq2)).2

private def utChartMap (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts) :
    { x : MReg M // x.1 ∈ c.source } × Metric.sphere (0 : EuclideanVec d) 1 → UnitTangent M :=
  fun xv => utMk M c hc xv.1.1 xv.1.2 xv.2

private lemma utChartMap_injective (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts) :
    Function.Injective (utChartMap M c hc) := by
  intro ⟨⟨x₁, hx₁⟩, v₁⟩ ⟨⟨x₂, hx₂⟩, v₂⟩ h
  have h1 := (utMk_eq_iff M hc hc hx₁ hx₂ v₁ v₂).mp h
  rw [chartRot_self M hc hx₁, orthSphereMap_one] at h1
  exact Prod.ext (Subtype.ext h1.1) h1.2.symm

private lemma utChartMap_continuous (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts) :
    Continuous (utChartMap M c hc) := by
  rw [continuous_def]
  intro U hU
  rw [isOpen_iSup_iff] at hU
  exact isOpen_coinduced.mp (hU ⟨c, hc⟩)

private lemma utChartMap_isOpenMap (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts) :
    IsOpenMap (utChartMap M c hc) := by
  intro U hU
  rw [isOpen_iSup_iff]
  rintro ⟨c', hc'⟩
  rw [isOpen_coinduced, isOpen_iff_mem_nhds]
  rintro ⟨⟨x₀, hx₀'⟩, v₀⟩ hmem
  rcases hmem with ⟨⟨⟨x₁, hx₁⟩, v₁⟩, hU1, heq⟩
  have hrel := (utMk_eq_iff M hc hc' hx₁ hx₀' v₁ v₀).mp heq
  have hx_eq : x₁ = x₀ := hrel.1
  subst hx_eq
  have hx₀ : x₁.1 ∈ c.source := hx₁
  obtain ⟨r, hr, hball_sub, hrot_const⟩ := chartRot_locally_const M hc' hc ⟨hx₀', hx₀⟩
  set R := chartRot M c' c x₁.1
  have hv₁_eq : v₁ = orthSphereMap R v₀ := by
    have hmul := chartRot_mul M hc hc' hc hx₀ hx₀' hx₀
    rw [chartRot_self M hc hx₀] at hmul
    rw [hrel.2, ← orthSphereMap_mul, hmul, orthSphereMap_one]
  let W_x : Set { x : MReg M // x.1 ∈ c'.source } := { x | x.1.1 ∈ Metric.ball x₁.1 r }
  have hW_x_open : IsOpen W_x :=
    Metric.isOpen_ball.preimage (continuous_subtypeVal.comp continuous_subtypeVal)
  let φ_x : { x : MReg M // x.1 ∈ c'.source } → { x : MReg M // x.1 ∈ c.source } := fun x =>
    if hx : x.1.1 ∈ c.source then ⟨x.1, hx⟩ else ⟨x₁, hx₀⟩
  have hφ_cont : ContinuousOn (fun p : { x : MReg M // x.1 ∈ c'.source } ×
      Metric.sphere (0 : EuclideanVec d) 1 => (φ_x p.1, orthSphereMap R p.2))
      (W_x ×ˢ Set.univ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let g : (W_x ×ˢ (Set.univ : Set (Metric.sphere (0 : EuclideanVec d) 1))) →
        { x : MReg M // x.1 ∈ c.source } × Metric.sphere (0 : EuclideanVec d) 1 := fun p =>
      (⟨p.1.1.1, (hball_sub p.2.1).2⟩, orthSphereMap R p.1.2)
    have hg_cont : Continuous g :=
      (Continuous.subtype_mk (continuous_subtypeVal.comp (continuous_fst.comp continuous_subtypeVal)) _).prodMk
        ((haar_continuous_orthSphereMap R).comp (continuous_snd.comp continuous_subtypeVal))
    exact hg_cont.congr fun p => by
      have hmem_c : p.1.1.1.1 ∈ c.source := (hball_sub p.2.1).2
      simp only [g, Set.domRestrict_apply, φ_x, hmem_c, ↓reduceDIte]
  have hpt_W : (⟨x₁, hx₀'⟩, v₀) ∈ W_x ×ˢ Set.univ := ⟨Metric.mem_ball_self hr, trivial⟩
  have hpt_U : (φ_x ⟨x₁, hx₀'⟩, orthSphereMap R v₀) ∈ U := by
    simp only [φ_x, hx₀, ↓reduceDIte, ← hv₁_eq]; exact hU1
  have hopen_pre : IsOpen ((W_x ×ˢ Set.univ) ∩
      (fun p : { x : MReg M // x.1 ∈ c'.source } × Metric.sphere (0 : EuclideanVec d) 1 =>
        (φ_x p.1, orthSphereMap R p.2)) ⁻¹' U) :=
    hφ_cont.isOpen_inter_preimage (hW_x_open.prod isOpen_univ) hU
  refine Filter.mem_of_superset (hopen_pre.mem_nhds ⟨hpt_W, hpt_U⟩) ?_
  rintro ⟨⟨x, hx'⟩, v⟩ ⟨⟨hx_ball, _⟩, hmem_U⟩
  have hx_c : x.1 ∈ c.source := (hball_sub hx_ball).2
  change (φ_x ⟨x, hx'⟩, orthSphereMap R v) ∈ U at hmem_U
  have hφ_eq : φ_x ⟨x, hx'⟩ = ⟨x, hx_c⟩ := by simp only [φ_x, hx_c, ↓reduceDIte]
  rw [hφ_eq] at hmem_U
  refine ⟨(⟨x, hx_c⟩, orthSphereMap R v), hmem_U, ?_⟩
  change utMk M c hc x hx_c (orthSphereMap R v) = utMk M c' hc' x hx' v
  rw [utMk_eq_iff]
  refine ⟨rfl, ?_⟩
  have hR_eq : R = chartRot M c' c x.1 := (hrot_const x.1 hx_ball).symm
  have hmul := chartRot_mul M hc' hc hc' hx' hx_c hx'
  rw [chartRot_self M hc' hx'] at hmul
  rw [hR_eq, ← orthSphereMap_mul, hmul, orthSphereMap_one]

private lemma utChartMap_isOpenEmbedding (c : FlatChart M.core.Carrier M.core.Sigma d)
    (hc : c ∈ M.charts) : Topology.IsOpenEmbedding (utChartMap M c hc) :=
  Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (utChartMap_continuous M c hc) (utChartMap_injective M c hc) (utChartMap_isOpenMap M c hc)

private lemma continuous_utProj : Continuous (utProj M) := by
  rw [continuous_def]
  intro U hU
  rw [isOpen_iSup_iff]
  rintro ⟨c, hc⟩
  rw [isOpen_coinduced]
  change IsOpen (utChartMap M c hc ⁻¹' (utProj M ⁻¹' U))
  have heq : utChartMap M c hc ⁻¹' (utProj M ⁻¹' U) =
      (Subtype.val ∘ Prod.fst) ⁻¹' U := rfl
  rw [heq]
  exact hU.preimage (continuous_subtypeVal.comp continuous_fst)

private lemma isOpen_utChartDomain (c : FlatChart M.core.Carrier M.core.Sigma d) :
    IsOpen { z : UnitTangent M | (utProj M z).1 ∈ c.source } :=
  c.isOpen_source.preimage (continuous_subtypeVal.comp (continuous_utProj M))

private noncomputable def flatChartTargetHomeomorph (c : FlatChart M.core.Carrier M.core.Sigma d) :
    { x : MReg M // x.1 ∈ c.source } ≃ₜ c.target where
  toFun x := ⟨c.toFun x.1.1, c.mapsTo x.2⟩
  invFun y := ⟨⟨c.invFun y.1, Set.disjoint_left.mp c.disjoint_sigma (c.invMapsTo y.2)⟩,
    c.invMapsTo y.2⟩
  left_inv x := Subtype.ext (Subtype.ext (c.left_inv x.1.1 x.2))
  right_inv y := Subtype.ext (c.right_inv y.1 y.2)
  continuous_toFun := Continuous.subtype_mk
    ((flatChart_continuousOn_toFun c).comp_continuous
      (continuous_subtypeVal.comp continuous_subtypeVal) (fun x => x.2)) _
  continuous_invFun := Continuous.subtype_mk
    (Continuous.subtype_mk
      (c.continuousOn_invFun.comp_continuous continuous_subtypeVal (fun y => y.2)) _) _

private noncomputable def utChartHomeomorph (c : FlatChart M.core.Carrier M.core.Sigma d)
    (hc : c ∈ M.charts) :
    { z : UnitTangent M // (utProj M z).1 ∈ c.source } ≃ₜ
      { x : MReg M // x.1 ∈ c.source } × Metric.sphere (0 : EuclideanVec d) 1 := by
  let emb := utChartMap_isOpenEmbedding M c hc
  exact
    { toEquiv := utChartEquiv M c hc
      continuous_toFun := by
        rw [continuous_def]
        intro U hU
        have hopen : IsOpen (utChartMap M c hc '' U) := emb.isOpenMap U hU
        change IsOpen ((utChartEquiv M c hc) ⁻¹' U)
        have heq : (utChartEquiv M c hc) ⁻¹' U = Subtype.val ⁻¹' (utChartMap M c hc '' U) := by
          ext ⟨z, hz⟩
          simp only [Set.mem_preimage, Set.mem_image]
          constructor
          · intro hmem
            exact ⟨utChartEquiv M c hc ⟨z, hz⟩, hmem,
              congrArg Subtype.val ((utChartEquiv M c hc).left_inv ⟨z, hz⟩)⟩
          · rintro ⟨xv, hxv, heq⟩
            have hsub : (⟨z, hz⟩ : { z : UnitTangent M // (utProj M z).1 ∈ c.source }) =
                (utChartEquiv M c hc).symm xv := Subtype.ext heq.symm
            rw [hsub, Equiv.apply_symm_apply]
            exact hxv
        rw [heq]
        exact hopen.preimage continuous_subtypeVal
      continuous_invFun := Continuous.subtype_mk (utChartMap_continuous M c hc) _ }

private noncomputable def utFlatCoord (c : FlatChart M.core.Carrier M.core.Sigma d)
    (hc : c ∈ M.charts) :
    { z : UnitTangent M // (utProj M z).1 ∈ c.source } ≃ₜ
      c.target × Metric.sphere (0 : EuclideanVec d) 1 :=
  (utChartHomeomorph M c hc).trans
    ((flatChartTargetHomeomorph M c).prodCongr (Homeomorph.refl _))

private noncomputable def utCoordEmbed (c : FlatChart M.core.Carrier M.core.Sigma d)
    (hc : c ∈ M.charts) :
    c.target × Metric.sphere (0 : EuclideanVec d) 1 → UnitTangent M :=
  fun yv => ((utFlatCoord M c hc).symm yv).1

private lemma utCoordEmbed_isOpenEmbedding (c : FlatChart M.core.Carrier M.core.Sigma d)
    (hc : c ∈ M.charts) : Topology.IsOpenEmbedding (utCoordEmbed M c hc) :=
  (isOpen_utChartDomain M c).isOpenEmbedding_subtypeVal.comp
    (utFlatCoord M c hc).symm.isOpenEmbedding

private lemma utCoordEmbed_measurableEmbedding (c : FlatChart M.core.Carrier M.core.Sigma d)
    (hc : c ∈ M.charts) : MeasurableEmbedding (utCoordEmbed M c hc) :=
  (utCoordEmbed_isOpenEmbedding M c hc).measurableEmbedding

private instance t2Space_unitTangent : T2Space (UnitTangent M) := by
  refine ⟨fun z₁ z₂ hne => ?_⟩
  by_cases hproj : utProj M z₁ = utProj M z₂
  · obtain ⟨c, hc, hx⟩ := M.oriented_atlas.1 (utProj M z₁).1 (utProj M z₁).2
    have hx₂ : (utProj M z₂).1 ∈ c.source := hproj ▸ hx
    have hne_sub : (⟨z₁, hx⟩ : { z : UnitTangent M // (utProj M z).1 ∈ c.source }) ≠ ⟨z₂, hx₂⟩ :=
      fun h => hne (congrArg Subtype.val h)
    let e := utFlatCoord M c hc
    have hne_e : e ⟨z₁, hx⟩ ≠ e ⟨z₂, hx₂⟩ := fun h => hne_sub (e.injective h)
    obtain ⟨U, V, hU, hV, h1U, h2V, hdisj⟩ := t2_separation hne_e
    have hemb := utCoordEmbed_isOpenEmbedding M c hc
    refine ⟨utCoordEmbed M c hc '' U, utCoordEmbed M c hc '' V,
      hemb.isOpenMap U hU, hemb.isOpenMap V hV, ?_, ?_, Set.disjoint_image_of_injective hemb.injective hdisj⟩
    · refine ⟨e ⟨z₁, hx⟩, h1U, ?_⟩
      change (e.symm (e ⟨z₁, hx⟩)).1 = z₁; simp
    · refine ⟨e ⟨z₂, hx₂⟩, h2V, ?_⟩
      change (e.symm (e ⟨z₂, hx₂⟩)).1 = z₂; simp
  · obtain ⟨U, V, hU, hV, h1U, h2V, hdisj⟩ := t2_separation hproj
    exact ⟨utProj M ⁻¹' U, utProj M ⁻¹' V,
      hU.preimage (continuous_utProj M), hV.preimage (continuous_utProj M),
      h1U, h2V, hdisj.preimage (utProj M)⟩

private lemma exists_countable_chart_cover :
    ∃ f : ℕ → { c : FlatChart M.core.Carrier M.core.Sigma d // c ∈ M.charts },
      (⋃ n : ℕ, (f n).1.source) = M.core.Sigmaᶜ := by
  have hunion : (⋃ c : { c : FlatChart M.core.Carrier M.core.Sigma d // c ∈ M.charts }, c.1.source) =
      M.core.Sigmaᶜ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_compl_iff]
    constructor
    · rintro ⟨⟨c, _⟩, hx⟩; exact Set.disjoint_left.mp c.disjoint_sigma hx
    · intro hx; obtain ⟨c, hc, hxc⟩ := M.oriented_atlas.1 x hx; exact ⟨⟨c, hc⟩, hxc⟩
  obtain ⟨t, ht_cnt, ht_eq⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun c : { c : FlatChart M.core.Carrier M.core.Sigma d // c ∈ M.charts } => c.1.source)
    (fun c => c.1.isOpen_source)
  have ht_ne : t.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := M.core.isConnected_reg.nonempty
    have hx_mem : x₀ ∈ ⋃ c ∈ t, c.1.source := by rw [ht_eq, hunion]; exact hx₀
    rcases Set.mem_iUnion₂.mp hx_mem with ⟨c, hct, _⟩
    exact ⟨c, hct⟩
  obtain ⟨f, hf⟩ := ht_cnt.exists_eq_range ht_ne
  refine ⟨f, ?_⟩
  rw [← hunion, ← ht_eq, hf, Set.biUnion_range]

private instance secondCountable_unitTangent :
    SecondCountableTopology (UnitTangent M) := by
  obtain ⟨f, hf⟩ := exists_countable_chart_cover M
  have hbasis : ∀ n : ℕ, ∃ B : Set (Set ((f n).1.target × Metric.sphere (0 : EuclideanVec d) 1)),
      B.Countable ∧ TopologicalSpace.IsTopologicalBasis B := fun n => by
    obtain ⟨B, hB_cnt, _, hB_basis⟩ :=
      TopologicalSpace.exists_countable_basis ((f n).1.target × Metric.sphere (0 : EuclideanVec d) 1)
    exact ⟨B, hB_cnt, hB_basis⟩
  choose B hB_cnt hB_basis using hbasis
  let B_all : Set (Set (UnitTangent M)) :=
    ⋃ n : ℕ, (fun U => utCoordEmbed M (f n).1 (f n).2 '' U) '' B n
  have hB_all_cnt : B_all.Countable :=
    Set.countable_iUnion fun n => (hB_cnt n).image _
  have hB_all_basis : TopologicalSpace.IsTopologicalBasis B_all := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ hmem
      rcases Set.mem_iUnion.mp hmem with ⟨n, U, hU, rfl⟩
      exact (utCoordEmbed_isOpenEmbedding M (f n).1 (f n).2).isOpenMap U
        ((hB_basis n).isOpen hU)
    · intro z W hz hW
      have hx_reg : (utProj M z).1 ∈ M.core.Sigmaᶜ := (utProj M z).2
      rw [← hf] at hx_reg
      rcases Set.mem_iUnion.mp hx_reg with ⟨n, hxn⟩
      let e := utFlatCoord M (f n).1 (f n).2
      have hpre_open : IsOpen (utCoordEmbed M (f n).1 (f n).2 ⁻¹' W) :=
        hW.preimage (utCoordEmbed_isOpenEmbedding M (f n).1 (f n).2).continuous
      have hpt_mem : e ⟨z, hxn⟩ ∈ utCoordEmbed M (f n).1 (f n).2 ⁻¹' W := by
        change (e.symm (e ⟨z, hxn⟩)).1 ∈ W; simpa using hz
      obtain ⟨U, hU_B, hpt_U, hU_sub⟩ := (hB_basis n).exists_subset_of_mem_open hpt_mem hpre_open
      refine ⟨utCoordEmbed M (f n).1 (f n).2 '' U, Set.mem_iUnion.mpr ⟨n, U, hU_B, rfl⟩,
        ⟨e ⟨z, hxn⟩, hpt_U, by change (e.symm (e ⟨z, hxn⟩)).1 = z; simp⟩, ?_⟩
      rintro _ ⟨yv, hyv, rfl⟩
      exact hU_sub hyv
  exact hB_all_basis.secondCountableTopology hB_all_cnt

/-! ### Stage 3.2: Construction of Liouville Probability Measure `ν` -/

private lemma vol_univ_pos : 0 < M.core.vol Set.univ := by
  obtain ⟨x₀, hx₀⟩ := M.core.isConnected_reg.nonempty
  obtain ⟨c, hc, hxc⟩ := M.oriented_atlas.1 x₀ hx₀
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp c.isOpen_target (c.toFun x₀) (c.mapsTo hxc)
  let A : Set M.core.Carrier := c.source ∩ c.toFun ⁻¹' Metric.ball (c.toFun x₀) r
  have hA_open : IsOpen A := (flatChart_continuousOn_toFun c).isOpen_inter_preimage
    c.isOpen_source Metric.isOpen_ball
  have hA_im : c.toFun '' A = Metric.ball (c.toFun x₀) r := by
    ext y
    constructor
    · rintro ⟨x, ⟨_, hy⟩, rfl⟩; exact hy
    · intro hy
      refine ⟨c.invFun y, ⟨c.invMapsTo (hball hy), ?_⟩, c.right_inv y (hball hy)⟩
      rw [Set.mem_preimage, c.right_inv y (hball hy)]; exact hy
  have hpos : 0 < M.core.vol A := by
    rw [M.vol_chart c hc A hA_open.measurableSet Set.inter_subset_left, hA_im]
    exact Metric.measure_ball_pos volume (c.toFun x₀) hr
  exact lt_of_lt_of_le hpos (measure_mono (Set.subset_univ A))

private lemma measurePreserving_affOrthSphere {d : ℕ} [NeZero d] (R : OrthGroup (EuclideanVec d))
    (t : EuclideanVec d) :
    MeasurePreserving
      (fun p : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
        (orthApply R p.1 + t, orthSphereMap R p.2))
      ((volume : Measure (EuclideanVec d)).prod (sphereProbMeasure d))
      ((volume : Measure (EuclideanVec d)).prod (sphereProbMeasure d)) := by
  have h1 : MeasurePreserving (fun y : EuclideanVec d => orthApply R y + t) volume volume :=
    (measurePreserving_add_right volume t).comp (orthToLinearIsometryEquiv R).measurePreserving
  exact h1.prod (haar_measurePreserving_orthSphereMap R)

private noncomputable def utChartMeasure (c : FlatChart M.core.Carrier M.core.Sigma d)
    (hc : c ∈ M.charts) : Measure (UnitTangent M) :=
  Measure.map (utCoordEmbed M c hc)
    (Measure.comap (Prod.map (Subtype.val : c.target → EuclideanVec d) id)
      ((volume : Measure (EuclideanVec d)).prod (sphereProbMeasure d)))

private lemma utChartMeasure_apply (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
    {S : Set (UnitTangent M)} (_hS : MeasurableSet S) :
    utChartMeasure M c hc S =
      ((volume : Measure (EuclideanVec d)).prod (sphereProbMeasure d))
        ((Prod.map (Subtype.val : c.target → EuclideanVec d) id) ''
          (utCoordEmbed M c hc ⁻¹' S)) := by
  have hemb1 : MeasurableEmbedding (utCoordEmbed M c hc) :=
    utCoordEmbed_measurableEmbedding M c hc
  have hemb2 : MeasurableEmbedding (Prod.map (Subtype.val : c.target → EuclideanVec d)
      (id : Metric.sphere (0 : EuclideanVec d) 1 → Metric.sphere (0 : EuclideanVec d) 1)) :=
    (MeasurableEmbedding.subtypeVal c.isOpen_target.measurableSet).prodMap MeasurableEmbedding.id
  rw [utChartMeasure, hemb1.map_apply, hemb2.comap_apply]

private lemma utChartMeasure_eq_on_overlap {c₁ c₂ : FlatChart M.core.Carrier M.core.Sigma d}
    (hc₁ : c₁ ∈ M.charts) (hc₂ : c₂ ∈ M.charts)
    {S : Set (UnitTangent M)} (hS : MeasurableSet S)
    (hS_sub : S ⊆ { z : UnitTangent M | (utProj M z).1 ∈ c₁.source ∩ c₂.source }) :
    utChartMeasure M c₁ hc₁ S = utChartMeasure M c₂ hc₂ S := by
  have : NeZero d := ⟨by omega⟩
  let U := c₁.source ∩ c₂.source
  have hball_ex : ∀ x : U, ∃ (r : ℝ) (t : EuclideanVec d), 0 < r ∧
      Metric.ball x.1 r ⊆ U ∧
      ∀ z ∈ Metric.ball x.1 r, c₂.toFun z = orthApply (chartRot M c₁ c₂ x.1) (c₁.toFun z) + t ∧
        chartRot M c₁ c₂ z = chartRot M c₁ c₂ x.1 := by
    intro ⟨x, hx⟩
    obtain ⟨_, r₁, t, hr₁, hsub₁, heq₁⟩ := chartRot_spec M hc₁ hc₂ hx
    obtain ⟨r₂, hr₂, hsub₂, hconst⟩ := chartRot_locally_const M hc₁ hc₂ hx
    refine ⟨min r₁ r₂, t, lt_min hr₁ hr₂,
      (Metric.ball_subset_ball (min_le_left _ _)).trans hsub₁, fun z hz => ?_⟩
    exact ⟨heq₁ z (Metric.ball_subset_ball (min_le_left _ _) hz),
      hconst z (Metric.ball_subset_ball (min_le_right _ _) hz)⟩
  choose r_x t_x hr_x hsub_x heq_x using hball_ex
  have hunion : (⋃ x : U, Metric.ball x.1 (r_x x)) = U := by
    ext z
    constructor
    · rintro h; rcases Set.mem_iUnion.mp h with ⟨x, hx⟩; exact hsub_x x hx
    · intro hz; exact Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (hr_x ⟨z, hz⟩)⟩
  obtain ⟨I, hI_cnt, hI_eq⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x : U => Metric.ball x.1 (r_x x)) (fun _ => Metric.isOpen_ball)
  by_cases hU_empty : U = ∅
  · have hS_empty : S = ∅ := Set.eq_empty_of_subset_empty (by
      intro z hz
      have h1 : (utProj M z).1 ∈ U := hS_sub hz
      rw [hU_empty] at h1; exact h1)
    rw [hS_empty, measure_empty, measure_empty]
  · have hI_ne : I.Nonempty := by
      obtain ⟨x₀, hx₀⟩ := Set.ne_empty_iff_nonempty.mp hU_empty
      have hmem : x₀ ∈ ⋃ x ∈ I, Metric.ball x.1 (r_x x) := by rw [hI_eq, hunion]; exact hx₀
      rcases Set.mem_iUnion₂.mp hmem with ⟨x, hxI, _⟩
      exact ⟨x, hxI⟩
    obtain ⟨seq, hseq⟩ := hI_cnt.exists_eq_range hI_ne
    have hseq_union : (⋃ n : ℕ, Metric.ball (seq n).1 (r_x (seq n))) = U := by
      calc (⋃ n : ℕ, Metric.ball (seq n).1 (r_x (seq n)))
          = ⋃ x ∈ I, Metric.ball x.1 (r_x x) := by rw [hseq, Set.biUnion_range]
        _ = ⋃ x : U, Metric.ball x.1 (r_x x) := hI_eq
        _ = U := hunion
    let D : ℕ → Set M.core.Carrier := disjointed (fun n => Metric.ball (seq n).1 (r_x (seq n)))
    have hD_meas : ∀ n, MeasurableSet (D n) :=
      MeasurableSet.disjointed fun _ => Metric.isOpen_ball.measurableSet
    have hD_disj : Pairwise (Function.onFun Disjoint D) :=
      disjoint_disjointed (fun n => Metric.ball (seq n).1 (r_x (seq n)))
    have hD_union : (⋃ n, D n) = U := by
      rw [← hseq_union]; exact iUnion_disjointed
    have hD_sub : ∀ n, D n ⊆ Metric.ball (seq n).1 (r_x (seq n)) :=
      fun n => disjointed_subset _ n
    let Sn : ℕ → Set (UnitTangent M) := fun n => S ∩ { z | (utProj M z).1 ∈ D n }
    have hSn_meas : ∀ n, MeasurableSet (Sn n) := fun n =>
      hS.inter ((hD_meas n).preimage (continuous_subtypeVal.comp (continuous_utProj M)).measurable)
    have hSn_disj : Pairwise (Function.onFun Disjoint Sn) := fun i j hij =>
      Set.disjoint_left.mpr fun z hzi hzj => Set.disjoint_left.mp (hD_disj hij) hzi.2 hzj.2
    have hSn_union : (⋃ n, Sn n) = S := by
      ext z
      simp only [Sn, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨_, hz, _⟩; exact hz
      · intro hz
        have hzU : (utProj M z).1 ∈ U := hS_sub hz
        rw [← hD_union] at hzU
        rcases Set.mem_iUnion.mp hzU with ⟨n, hzn⟩
        exact ⟨n, hz, hzn⟩
    have hpiece : ∀ n : ℕ, utChartMeasure M c₁ hc₁ (Sn n) = utChartMeasure M c₂ hc₂ (Sn n) := by
      intro n
      rw [utChartMeasure_apply M c₁ hc₁ (hSn_meas n), utChartMeasure_apply M c₂ hc₂ (hSn_meas n)]
      set R := chartRot M c₁ c₂ (seq n).1
      set t := t_x (seq n)
      let T : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 →
          EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 :=
        fun p => (orthApply R p.1 + t, orthSphereMap R p.2)
      let A₁ := (Prod.map (Subtype.val : c₁.target → EuclideanVec d) id) ''
        (utCoordEmbed M c₁ hc₁ ⁻¹' Sn n)
      let A₂ := (Prod.map (Subtype.val : c₂.target → EuclideanVec d) id) ''
        (utCoordEmbed M c₂ hc₂ ⁻¹' Sn n)
      have hA₂_eq : A₁ = T ⁻¹' A₂ := by
        ext ⟨y, v⟩
        simp only [A₁, A₂, T, Set.mem_preimage, Set.mem_image, Prod.map_apply, id_eq, Prod.exists,
          Prod.mk.injEq]
        constructor
        · rintro ⟨⟨y₁, hy₁⟩, v₁, hSn, hy_eq, hv_eq⟩
          dsimp only at hy_eq hv_eq
          subst hy_eq; subst hv_eq
          set z := utCoordEmbed M c₁ hc₁ (⟨y₁, hy₁⟩, v₁)
          have hz_proj : (utProj M z).1 = c₁.invFun y₁ := rfl
          have hz_ball : (utProj M z).1 ∈ Metric.ball (seq n).1 (r_x (seq n)) := hD_sub n hSn.2
          have hz_c₁ : (utProj M z).1 ∈ c₁.source := (hsub_x (seq n) hz_ball).1
          have hz_c₂ : (utProj M z).1 ∈ c₂.source := (hsub_x (seq n) hz_ball).2
          have htrans := heq_x (seq n) (utProj M z).1 hz_ball
          have hc₁_to : c₁.toFun (utProj M z).1 = y₁ := by rw [hz_proj]; exact c₁.right_inv y₁ hy₁
          have hc₂_to : c₂.toFun (utProj M z).1 = orthApply R y₁ + t := by
            rw [htrans.1, hc₁_to]
          have hy₂ : orthApply R y₁ + t ∈ c₂.target := by rw [← hc₂_to]; exact c₂.mapsTo hz_c₂
          have hv₂_eq : (utChartEquiv M c₂ hc₂ ⟨z, hz_c₂⟩).2 = orthSphereMap R v₁ := by
            rw [utChartEquiv_snd_trans M hc₁ hc₂ hz_c₁ hz_c₂, htrans.2]
            congr 1
            have h1 := utChartEquiv_utMk M c₁ hc₁ (utProj M z) hz_c₁ v₁
            exact congrArg Prod.snd h1
          refine ⟨⟨orthApply R y₁ + t, hy₂⟩, orthSphereMap R v₁, ?_, rfl, rfl⟩
          have hz_eq : utCoordEmbed M c₂ hc₂ (⟨orthApply R y₁ + t, hy₂⟩, orthSphereMap R v₁) = z := by
            have h1 : utFlatCoord M c₂ hc₂ ⟨z, hz_c₂⟩ = (⟨orthApply R y₁ + t, hy₂⟩, orthSphereMap R v₁) := by
              refine Prod.ext (Subtype.ext hc₂_to) hv₂_eq
            change ((utFlatCoord M c₂ hc₂).symm _).1 = z
            rw [← h1, Homeomorph.symm_apply_apply]
          change utCoordEmbed M c₂ hc₂ _ ∈ Sn n
          rw [hz_eq]; exact hSn
        · rintro ⟨⟨y₂, hy₂⟩, v₂, hSn, hy_eq, hv_eq⟩
          dsimp only at hy_eq hv_eq
          set z := utCoordEmbed M c₂ hc₂ (⟨y₂, hy₂⟩, v₂)
          have hz_proj : (utProj M z).1 = c₂.invFun y₂ := rfl
          have hz_ball : (utProj M z).1 ∈ Metric.ball (seq n).1 (r_x (seq n)) := hD_sub n hSn.2
          have hz_c₁ : (utProj M z).1 ∈ c₁.source := (hsub_x (seq n) hz_ball).1
          have hz_c₂ : (utProj M z).1 ∈ c₂.source := (hsub_x (seq n) hz_ball).2
          have htrans := heq_x (seq n) (utProj M z).1 hz_ball
          have hc₂_to : c₂.toFun (utProj M z).1 = y₂ := by rw [hz_proj]; exact c₂.right_inv y₂ hy₂
          have hy₁_eq : c₁.toFun (utProj M z).1 = y := by
            have h1 : orthApply R (c₁.toFun (utProj M z).1) + t = orthApply R y + t := by
              rw [← htrans.1, hc₂_to, hy_eq]
            have h2 := add_right_cancel h1
            have h3 := congrArg (orthApply R⁻¹) h2
            simpa [haar_orthApply_inv_apply] using h3
          have hy₁ : y ∈ c₁.target := by rw [← hy₁_eq]; exact c₁.mapsTo hz_c₁
          have hv₁_eq : (utChartEquiv M c₁ hc₁ ⟨z, hz_c₁⟩).2 = v := by
            have h1 := utChartEquiv_snd_trans M hc₁ hc₂ hz_c₁ hz_c₂
            rw [htrans.2] at h1
            have h2 : (utChartEquiv M c₂ hc₂ ⟨z, hz_c₂⟩).2 = v₂ :=
              congrArg Prod.snd (utChartEquiv_utMk M c₂ hc₂ (utProj M z) hz_c₂ v₂)
            rw [h2, hv_eq] at h1
            have h3 := congrArg (orthSphereMap R⁻¹) h1
            simpa [R, orthSphereMap_inv_apply] using h3.symm
          refine ⟨⟨y, hy₁⟩, v, ?_, rfl, rfl⟩
          have hz_eq : utCoordEmbed M c₁ hc₁ (⟨y, hy₁⟩, v) = z := by
            have h1 : utFlatCoord M c₁ hc₁ ⟨z, hz_c₁⟩ = (⟨y, hy₁⟩, v) := by
              refine Prod.ext (Subtype.ext hy₁_eq) hv₁_eq
            change ((utFlatCoord M c₁ hc₁).symm _).1 = z
            rw [← h1, Homeomorph.symm_apply_apply]
          change utCoordEmbed M c₁ hc₁ _ ∈ Sn n
          rw [hz_eq]; exact hSn
      have hA₂_meas : MeasurableSet A₂ := by
        have hemb2 : MeasurableEmbedding (Prod.map (Subtype.val : c₂.target → EuclideanVec d)
            (id : Metric.sphere (0 : EuclideanVec d) 1 → Metric.sphere (0 : EuclideanVec d) 1)) :=
          (MeasurableEmbedding.subtypeVal c₂.isOpen_target.measurableSet).prodMap MeasurableEmbedding.id
        exact hemb2.measurableSet_image.mpr
          ((utCoordEmbed_measurableEmbedding M c₂ hc₂).measurable (hSn_meas n))
      change ((volume : Measure (EuclideanVec d)).prod (sphereProbMeasure d)) A₁ =
        ((volume : Measure (EuclideanVec d)).prod (sphereProbMeasure d)) A₂
      rw [hA₂_eq]
      exact (measurePreserving_affOrthSphere R t).measure_preimage hA₂_meas.nullMeasurableSet
    rw [← hSn_union, measure_iUnion hSn_disj hSn_meas, measure_iUnion hSn_disj hSn_meas]
    exact tsum_congr hpiece

private noncomputable def liouvilleCover :
    ℕ → { c : FlatChart M.core.Carrier M.core.Sigma d // c ∈ M.charts } :=
  Classical.choose (exists_countable_chart_cover M)

private lemma liouvilleCover_union :
    (⋃ n : ℕ, (liouvilleCover M n).1.source) = M.core.Sigmaᶜ :=
  Classical.choose_spec (exists_countable_chart_cover M)

private noncomputable def liouvillePiece (n : ℕ) : Set M.core.Carrier :=
  disjointed (fun k => (liouvilleCover M k).1.source) n

private lemma liouvillePiece_sub (n : ℕ) :
    liouvillePiece M n ⊆ (liouvilleCover M n).1.source :=
  disjointed_subset _ n

private lemma liouvillePiece_meas (n : ℕ) : MeasurableSet (liouvillePiece M n) :=
  MeasurableSet.disjointed (fun k => (liouvilleCover M k).1.isOpen_source.measurableSet) n

private lemma liouvillePiece_disj : Pairwise (Function.onFun Disjoint (liouvillePiece M)) :=
  disjoint_disjointed (fun n => (liouvilleCover M n).1.source)

private lemma liouvillePiece_union : (⋃ n : ℕ, liouvillePiece M n) = M.core.Sigmaᶜ := by
  rw [← liouvilleCover_union M]; exact iUnion_disjointed

private noncomputable def liouvilleUnnorm : Measure (UnitTangent M) :=
  Measure.sum fun n : ℕ =>
    (utChartMeasure M (liouvilleCover M n).1 (liouvilleCover M n).2).restrict
      { z : UnitTangent M | (utProj M z).1 ∈ liouvillePiece M n }

private noncomputable def liouvilleProb : Measure (UnitTangent M) :=
  (M.core.vol Set.univ)⁻¹ • liouvilleUnnorm M

private lemma liouvilleUnnorm_eq_chart (c : FlatChart M.core.Carrier M.core.Sigma d)
    (hc : c ∈ M.charts) {S : Set (UnitTangent M)} (hS : MeasurableSet S)
    (hS_sub : S ⊆ { z : UnitTangent M | (utProj M z).1 ∈ c.source }) :
    liouvilleUnnorm M S = utChartMeasure M c hc S := by
  rw [liouvilleUnnorm, Measure.sum_apply _ hS]
  let Sn : ℕ → Set (UnitTangent M) := fun n => S ∩ { z | (utProj M z).1 ∈ liouvillePiece M n }
  have hSn_meas : ∀ n, MeasurableSet (Sn n) := fun n =>
    hS.inter ((liouvillePiece_meas M n).preimage
      (continuous_subtypeVal.comp (continuous_utProj M)).measurable)
  have hSn_disj : Pairwise (Function.onFun Disjoint Sn) := fun i j hij =>
    Set.disjoint_left.mpr fun z hzi hzj =>
      Set.disjoint_left.mp (liouvillePiece_disj M hij) hzi.2 hzj.2
  have hSn_union : (⋃ n, Sn n) = S := by
    ext z
    simp only [Sn, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, hz, _⟩; exact hz
    · intro hz
      have hreg : (utProj M z).1 ∈ M.core.Sigmaᶜ := (utProj M z).2
      rw [← liouvillePiece_union M] at hreg
      rcases Set.mem_iUnion.mp hreg with ⟨n, hzn⟩
      exact ⟨n, hz, hzn⟩
  have hterm : ∀ n, (utChartMeasure M (liouvilleCover M n).1 (liouvilleCover M n).2).restrict
      { z : UnitTangent M | (utProj M z).1 ∈ liouvillePiece M n } S =
      utChartMeasure M c hc (Sn n) := fun n => by
    rw [Measure.restrict_apply hS]
    exact utChartMeasure_eq_on_overlap M (liouvilleCover M n).2 hc (hSn_meas n)
      (fun z ⟨hzS, hzE⟩ => ⟨liouvillePiece_sub M n hzE, hS_sub hzS⟩)
  simp_rw [hterm]
  rw [← measure_iUnion hSn_disj hSn_meas, hSn_union]

private lemma liouvilleUnnorm_chart_prod (c : FlatChart M.core.Carrier M.core.Sigma d)
    (hc : c ∈ M.charts) (A : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1))
    (hA : MeasurableSet A) (hA_sub : A ⊆ c.target ×ˢ Set.univ) :
    liouvilleUnnorm M { z | ∃ (hz : (utProj M z).1 ∈ c.source),
      (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } =
      ((volume : Measure (EuclideanVec d)).prod (sphereProbMeasure d)) A := by
  let S : Set (UnitTangent M) := { z | ∃ (hz : (utProj M z).1 ∈ c.source),
    (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A }
  have hpre : utCoordEmbed M c hc ⁻¹' S =
      (Prod.map (Subtype.val : c.target → EuclideanVec d) id) ⁻¹' A := by
    ext ⟨⟨y, hy⟩, v⟩
    simp only [S, Set.mem_preimage, Set.mem_ofPred_eq, Prod.map_apply, id_eq]
    set z := utCoordEmbed M c hc (⟨y, hy⟩, v)
    have hz_src : (utProj M z).1 ∈ c.source := c.invMapsTo hy
    have hz_to : c.toFun (utProj M z).1 = y := c.right_inv y hy
    have hz_vel : (utChartEquiv M c hc ⟨z, hz_src⟩).2 = v :=
      congrArg Prod.snd (utChartEquiv_utMk M c hc (utProj M z) hz_src v)
    constructor
    · rintro ⟨_, hmem⟩; rwa [hz_to, hz_vel] at hmem
    · intro hmem; exact ⟨hz_src, by rwa [hz_to, hz_vel]⟩
  have hS_im : S = utCoordEmbed M c hc ''
      ((Prod.map (Subtype.val : c.target → EuclideanVec d) id) ⁻¹' A) := by
    ext z
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨hz, hmem⟩
      refine ⟨utFlatCoord M c hc ⟨z, hz⟩, hmem, ?_⟩
      change ((utFlatCoord M c hc).symm (utFlatCoord M c hc ⟨z, hz⟩)).1 = z; simp
    · rintro ⟨⟨⟨y, hy⟩, v⟩, hmem, rfl⟩
      have h1 : (⟨y, hy⟩, v) ∈ utCoordEmbed M c hc ⁻¹' S := by rw [hpre]; exact hmem
      exact h1
  have hS_meas : MeasurableSet S := by
    rw [hS_im]
    exact (utCoordEmbed_measurableEmbedding M c hc).measurableSet_image.mpr
      (hA.preimage (measurable_subtypeVal.prodMap measurable_id))
  have hS_sub : S ⊆ { z : UnitTangent M | (utProj M z).1 ∈ c.source } :=
    fun _ ⟨hz, _⟩ => hz
  rw [liouvilleUnnorm_eq_chart M c hc hS_meas hS_sub, utChartMeasure_apply M c hc hS_meas, hpre]
  congr 1
  ext ⟨y, v⟩
  simp only [Set.mem_image, Set.mem_preimage, Prod.map_apply, id_eq, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨y', hy'⟩, v', hmem, rfl, rfl⟩; exact hmem
  · intro hmem
    exact ⟨⟨y, (hA_sub hmem).1⟩, v, hmem, rfl, rfl⟩

private lemma liouvilleUnnorm_preimage_proj {B : Set M.core.Carrier} (hB : MeasurableSet B) :
    liouvilleUnnorm M { z : UnitTangent M | (utProj M z).1 ∈ B } = M.core.vol (B \ M.core.Sigma) := by
  have : NeZero d := ⟨by omega⟩
  let Bn : ℕ → Set M.core.Carrier := fun n => B ∩ liouvillePiece M n
  have hBn_meas : ∀ n, MeasurableSet (Bn n) := fun n => hB.inter (liouvillePiece_meas M n)
  have hBn_disj : Pairwise (Function.onFun Disjoint Bn) := fun i j hij =>
    Set.disjoint_left.mpr fun x hxi hxj =>
      Set.disjoint_left.mp (liouvillePiece_disj M hij) hxi.2 hxj.2
  have hBn_union : (⋃ n, Bn n) = B \ M.core.Sigma := by
    rw [← Set.inter_iUnion, liouvillePiece_union M]; rfl
  let Sn : ℕ → Set (UnitTangent M) := fun n => { z | (utProj M z).1 ∈ Bn n }
  have hSn_meas : ∀ n, MeasurableSet (Sn n) := fun n =>
    (hBn_meas n).preimage (continuous_subtypeVal.comp (continuous_utProj M)).measurable
  have hSn_disj : Pairwise (Function.onFun Disjoint Sn) := fun i j hij =>
    Set.disjoint_left.mpr fun z hzi hzj => Set.disjoint_left.mp (hBn_disj hij) hzi hzj
  have hSn_union : (⋃ n, Sn n) = { z : UnitTangent M | (utProj M z).1 ∈ B } := by
    ext z
    simp only [Sn, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨n, hzn⟩; exact hzn.1
    · intro hz
      have hreg : (utProj M z).1 ∈ B \ M.core.Sigma := ⟨hz, (utProj M z).2⟩
      rw [← hBn_union] at hreg
      exact Set.mem_iUnion.mp hreg
  have hpiece : ∀ n, liouvilleUnnorm M (Sn n) = M.core.vol (Bn n) := fun n => by
    let c := (liouvilleCover M n).1
    have hc := (liouvilleCover M n).2
    have hBn_sub : Bn n ⊆ c.source := fun x hx => liouvillePiece_sub M n hx.2
    have him_meas : MeasurableSet (c.toFun '' Bn n) := by
      have heq : c.toFun '' Bn n = c.target ∩ c.invFun ⁻¹' Bn n := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩; exact ⟨c.mapsTo (hBn_sub hx), by rwa [Set.mem_preimage, c.left_inv x (hBn_sub hx)]⟩
        · rintro ⟨hy, hmem⟩; exact ⟨c.invFun y, hmem, c.right_inv y hy⟩
      rw [heq]
      have hcont_sub : Continuous (fun y : c.target => c.invFun y.1) :=
        c.continuousOn_invFun.comp_continuous continuous_subtypeVal (fun y => y.2)
      have hemb : MeasurableEmbedding (Subtype.val : c.target → EuclideanVec d) :=
        MeasurableEmbedding.subtypeVal c.isOpen_target.measurableSet
      have hpre_eq : c.target ∩ c.invFun ⁻¹' Bn n =
          Subtype.val '' ((fun y : c.target => c.invFun y.1) ⁻¹' Bn n) := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image, Subtype.exists, exists_and_right,
          exists_eq_right]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩
      rw [hpre_eq]
      exact hemb.measurableSet_image.mpr ((hBn_meas n).preimage hcont_sub.measurable)
    have hSn_eq : Sn n = { z | ∃ (hz : (utProj M z).1 ∈ c.source),
        (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈
          (c.toFun '' Bn n) ×ˢ Set.univ } := by
      ext z
      simp only [Sn, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, and_true, Set.mem_image]
      constructor
      · intro hz
        exact ⟨hBn_sub hz, (utProj M z).1, hz, rfl⟩
      · rintro ⟨hz, x, hx, hfx⟩
        have hxeq : x = (utProj M z).1 := by
          have := congrArg c.invFun hfx
          rwa [c.left_inv x (hBn_sub hx), c.left_inv _ hz] at this
        rwa [← hxeq]
    rw [hSn_eq, liouvilleUnnorm_chart_prod M c hc _ (him_meas.prod MeasurableSet.univ)
      (Set.prod_mono (by rintro _ ⟨x, hx, rfl⟩; exact c.mapsTo (hBn_sub hx)) Subset.rfl),
      Measure.prod_prod, measure_univ, mul_one, M.vol_chart c hc (Bn n) (hBn_meas n) hBn_sub]
  rw [← hSn_union, measure_iUnion hSn_disj hSn_meas, ← hBn_union, measure_iUnion hBn_disj hBn_meas]
  exact tsum_congr hpiece

private lemma isProbabilityMeasure_liouvilleProb (hne : FlatBounds M) :
    IsProbabilityMeasure (liouvilleProb M) := by
  refine ⟨?_⟩
  rw [liouvilleProb, smul_apply, smul_eq_mul]
  have huniv : liouvilleUnnorm M Set.univ = M.core.vol Set.univ := by
    have h1 := liouvilleUnnorm_preimage_proj M MeasurableSet.univ
    have heq : { z : UnitTangent M | (utProj M z).1 ∈ Set.univ } = Set.univ := rfl
    rw [heq] at h1
    rw [h1]
    have hdiff : M.core.vol (Set.univ \ M.core.Sigma) = M.core.vol Set.univ := by
      have hsub := measure_sdiff_null M.core.vol_sigma_zero (s := Set.univ)
      simpa using hsub
    exact hdiff
  rw [huniv]
  exact ENNReal.inv_mul_cancel (vol_univ_pos M).ne' (hne).1.ne

/-! ### Stage 3.3: Velocity Reversal `utFlip` and Global Euclidean Ball Trivializations `utBallEquiv` -/

private noncomputable def negOrth (d : ℕ) : OrthGroup (EuclideanVec d) :=
  ⟨⟨-ContinuousLinearMap.id ℝ (EuclideanVec d),
    -ContinuousLinearMap.id ℝ (EuclideanVec d),
    ContinuousLinearMap.ext fun v => by simp,
    ContinuousLinearMap.ext fun v => by simp⟩,
   fun v => by simp⟩

private lemma negOrth_comm {d : ℕ} (R : OrthGroup (EuclideanVec d)) :
    R * negOrth d = negOrth d * R := by
  apply orthGroup_ext; intro v
  simp [negOrth, orthApply]

private noncomputable def utFlip : UnitTangent M → UnitTangent M :=
  Quotient.lift
    (fun p => utMk M p.chart p.hchart p.pt p.hpt (orthSphereMap (negOrth d) p.vel))
    (fun p q ⟨hpt, hvel⟩ => by
      rw [utMk_eq_iff]
      refine ⟨hpt, ?_⟩
      rw [hvel, ← orthSphereMap_mul, ← orthSphereMap_mul, negOrth_comm])

private lemma utProj_utFlip (z : UnitTangent M) : utProj M (utFlip M z) = utProj M z := by
  induction z using Quotient.ind with
  | _ p => rfl

private lemma utFlip_utFlip (z : UnitTangent M) : utFlip M (utFlip M z) = z := by
  induction z using Quotient.ind with
  | _ p =>
    change utMk M p.chart p.hchart p.pt p.hpt
      (orthSphereMap (negOrth d) (orthSphereMap (negOrth d) p.vel)) =
      utMk M p.chart p.hchart p.pt p.hpt p.vel
    congr 1; apply Subtype.ext; simp [orthSphereMap, negOrth, orthApply]

private lemma utChartEquiv_utFlip (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
    {z : UnitTangent M} (hz : (utProj M z).1 ∈ c.source) :
    (utChartEquiv M c hc ⟨utFlip M z, by rwa [utProj_utFlip]⟩).2 =
      orthSphereMap (negOrth d) (utChartEquiv M c hc ⟨z, hz⟩).2 := by
  have hz_eq : z = utMk M c hc (utProj M z) hz (utChartEquiv M c hc ⟨z, hz⟩).2 :=
    (congrArg Subtype.val ((utChartEquiv M c hc).left_inv ⟨z, hz⟩)).symm
  have hflip_eq : utFlip M z =
      utMk M c hc (utProj M z) hz (orthSphereMap (negOrth d) (utChartEquiv M c hc ⟨z, hz⟩).2) := by
    conv_lhs => rw [hz_eq]
    rfl
  have h1 := utChartEquiv_utMk M c hc (utProj M z) hz
    (orthSphereMap (negOrth d) (utChartEquiv M c hc ⟨z, hz⟩).2)
  have hsub : (⟨utFlip M z, by rwa [utProj_utFlip]⟩ :
      { z : UnitTangent M // (utProj M z).1 ∈ c.source }) =
      ⟨utMk M c hc (utProj M z) hz (orthSphereMap (negOrth d) (utChartEquiv M c hc ⟨z, hz⟩).2), hz⟩ :=
    Subtype.ext hflip_eq
  rw [hsub, h1]

private lemma continuous_utFlip : Continuous (utFlip M) := by
  rw [continuous_def]
  intro U hU
  rw [isOpen_iSup_iff]
  rintro ⟨c, hc⟩
  rw [isOpen_coinduced]
  change IsOpen (utChartMap M c hc ⁻¹' (utFlip M ⁻¹' U))
  have heq : utChartMap M c hc ⁻¹' (utFlip M ⁻¹' U) =
      (fun xv : { x : MReg M // x.1 ∈ c.source } × Metric.sphere (0 : EuclideanVec d) 1 =>
        (xv.1, orthSphereMap (negOrth d) xv.2)) ⁻¹' (utChartMap M c hc ⁻¹' U) := rfl
  rw [heq]
  exact (hU.preimage (utChartMap_continuous M c hc)).preimage
    (continuous_fst.prodMk ((haar_continuous_orthSphereMap (negOrth d)).comp continuous_snd))

private lemma measurePreserving_utFlip :
    MeasurePreserving (utFlip M) (liouvilleProb M) (liouvilleProb M) := by
  have : NeZero d := ⟨by omega⟩
  refine ⟨(continuous_utFlip M).measurable, ?_⟩
  ext S hS
  rw [Measure.map_apply (continuous_utFlip M).measurable hS]
  simp only [liouvilleProb, smul_apply, smul_eq_mul]
  congr 1
  let Sn : ℕ → Set (UnitTangent M) := fun n => S ∩ { z | (utProj M z).1 ∈ liouvillePiece M n }
  have hSn_meas : ∀ n, MeasurableSet (Sn n) := fun n =>
    hS.inter ((liouvillePiece_meas M n).preimage
      (continuous_subtypeVal.comp (continuous_utProj M)).measurable)
  have hSn_disj : Pairwise (Function.onFun Disjoint Sn) := fun i j hij =>
    Set.disjoint_left.mpr fun z hzi hzj =>
      Set.disjoint_left.mp (liouvillePiece_disj M hij) hzi.2 hzj.2
  have hSn_union : (⋃ n, Sn n) = S := by
    ext z
    simp only [Sn, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, hz, _⟩; exact hz
    · intro hz
      have hreg : (utProj M z).1 ∈ M.core.Sigmaᶜ := (utProj M z).2
      rw [← liouvillePiece_union M] at hreg
      rcases Set.mem_iUnion.mp hreg with ⟨n, hzn⟩
      exact ⟨n, hz, hzn⟩
  have hpre_disj : Pairwise (Function.onFun Disjoint fun n => utFlip M ⁻¹' Sn n) := fun i j hij =>
    (hSn_disj hij).preimage (utFlip M)
  have hpre_meas : ∀ n, MeasurableSet (utFlip M ⁻¹' Sn n) := fun n =>
    (hSn_meas n).preimage (continuous_utFlip M).measurable
  have hpre_union : (⋃ n, utFlip M ⁻¹' Sn n) = utFlip M ⁻¹' S := by
    rw [← Set.preimage_iUnion, hSn_union]
  have hpiece : ∀ n, liouvilleUnnorm M (utFlip M ⁻¹' Sn n) = liouvilleUnnorm M (Sn n) := fun n => by
    let c := (liouvilleCover M n).1
    have hc := (liouvilleCover M n).2
    have hsub1 : Sn n ⊆ { z | (utProj M z).1 ∈ c.source } :=
      fun z hz => liouvillePiece_sub M n hz.2
    have hsub2 : utFlip M ⁻¹' Sn n ⊆ { z | (utProj M z).1 ∈ c.source } := fun z hz => by
      have := liouvillePiece_sub M n hz.2; rwa [utProj_utFlip] at this
    rw [liouvilleUnnorm_eq_chart M c hc (hpre_meas n) hsub2,
      liouvilleUnnorm_eq_chart M c hc (hSn_meas n) hsub1,
      utChartMeasure_apply M c hc (hpre_meas n), utChartMeasure_apply M c hc (hSn_meas n)]
    let A := (Prod.map (Subtype.val : c.target → EuclideanVec d) id) '' (utCoordEmbed M c hc ⁻¹' Sn n)
    have hA_meas : MeasurableSet A := by
      have hemb : MeasurableEmbedding (Prod.map (Subtype.val : c.target → EuclideanVec d)
          (id : Metric.sphere (0 : EuclideanVec d) 1 → Metric.sphere (0 : EuclideanVec d) 1)) :=
        (MeasurableEmbedding.subtypeVal c.isOpen_target.measurableSet).prodMap MeasurableEmbedding.id
      exact hemb.measurableSet_image.mpr ((utCoordEmbed_measurableEmbedding M c hc).measurable (hSn_meas n))
    have hpre_A : (Prod.map (Subtype.val : c.target → EuclideanVec d) id) ''
        (utCoordEmbed M c hc ⁻¹' (utFlip M ⁻¹' Sn n)) =
        (Prod.map id (orthSphereMap (negOrth d))) ⁻¹' A := by
      ext ⟨y, v⟩
      simp only [A, Set.mem_preimage, Set.mem_image, Prod.map_apply, id_eq, Prod.exists,
        Prod.mk.injEq]
      constructor
      · rintro ⟨⟨y', hy'⟩, v', hmem, rfl, rfl⟩
        refine ⟨⟨y', hy'⟩, orthSphereMap (negOrth d) v', ?_, rfl, rfl⟩
        exact hmem
      · rintro ⟨⟨y', hy'⟩, v', hmem, rfl, hv_eq⟩
        refine ⟨⟨y', hy'⟩, v, ?_, rfl, rfl⟩
        change utFlip M (utCoordEmbed M c hc (⟨y', hy'⟩, v)) ∈ Sn n
        have hflip_embed : utFlip M (utCoordEmbed M c hc (⟨y', hy'⟩, v)) =
            utCoordEmbed M c hc (⟨y', hy'⟩, orthSphereMap (negOrth d) v) := rfl
        rw [hflip_embed, ← hv_eq]
        exact hmem
    rw [hpre_A]
    exact (MeasurePreserving.id volume |>.prod
      (haar_measurePreserving_orthSphereMap (negOrth d))).measure_preimage hA_meas.nullMeasurableSet
  rw [← hpre_union, ← hSn_union, measure_iUnion hpre_disj hpre_meas, measure_iUnion hSn_disj hSn_meas]
  exact tsum_congr hpiece

/-- Canonical orthogonal rotation `Q ∈ O(d)` comparing a flat chart `c` with a global Euclidean
    ball `φ₀ : ball x₀ R₀ ≃ ball 0 R₀` at `x ∈ c.source ∩ ball x₀ R₀`. -/
private lemma globalBall_chart_rot_unique {x₀ : M.core.Carrier} {R₀ : ℝ} (hR₀ : 0 < R₀)
    (φ₀ : Metric.ball x₀ R₀ ≃ Metric.ball (0 : EuclideanVec d) R₀)
    (hφ₀_isom : ∀ a b : Metric.ball x₀ R₀, dist a.1 b.1 = dist (φ₀ a).1 (φ₀ b).1)
    {c : FlatChart M.core.Carrier M.core.Sigma d} {x : M.core.Carrier}
    (hx_c : x ∈ c.source) (hx_b : x ∈ Metric.ball x₀ R₀) :
    ∃! Q : OrthGroup (EuclideanVec d),
      ∃ δ > 0, Metric.ball (c.toFun x) δ ⊆ c.target ∧
        (∀ y ∈ Metric.ball (c.toFun x) δ, c.invFun y ∈ Metric.ball x₀ R₀) ∧
        ∀ (y : EuclideanVec d) (_hy : y ∈ Metric.ball (c.toFun x) δ)
          (hym : c.invFun y ∈ Metric.ball x₀ R₀),
          (φ₀ ⟨c.invFun y, hym⟩).1 = orthApply Q (y - c.toFun x) + (φ₀ ⟨x, hx_b⟩).1 := by
  have hy₀ : c.toFun x ∈ c.target := c.mapsTo hx_c
  have hmem₀ : c.invFun (c.toFun x) ∈ Metric.ball x₀ R₀ := by rwa [c.left_inv x hx_c]
  obtain ⟨δ, Q, hδ, hδ_tgt, hδ_ball, hδ_eq⟩ :=
    globalBall_chart_transition M (_hR₀ := hR₀) φ₀ hφ₀_isom hy₀ hmem₀
  have hφ_eq : (φ₀ ⟨c.invFun (c.toFun x), hmem₀⟩).1 = (φ₀ ⟨x, hx_b⟩).1 :=
    congrArg (fun a => (φ₀ a).1) (Subtype.ext (c.left_inv x hx_c))
  refine ⟨Q, ⟨δ, hδ, hδ_tgt, hδ_ball, fun y hy hym => by rw [← hφ_eq]; exact hδ_eq y hy hym⟩, ?_⟩
  rintro Q' ⟨δ', hδ', _, hδ'_ball, hδ'_eq⟩
  refine (orthApply_eq_of_ball (t₁ := (φ₀ ⟨x, hx_b⟩).1 - orthApply Q (c.toFun x))
    (t₂ := (φ₀ ⟨x, hx_b⟩).1 - orthApply Q' (c.toFun x))
    (y₀ := c.toFun x) (lt_min hδ hδ') fun y hy => ?_).symm
  have hy1 : y ∈ Metric.ball (c.toFun x) δ := Metric.ball_subset_ball (min_le_left _ _) hy
  have hy2 : y ∈ Metric.ball (c.toFun x) δ' := Metric.ball_subset_ball (min_le_right _ _) hy
  have hym : c.invFun y ∈ Metric.ball x₀ R₀ := hδ_ball y hy1
  have h1 := hδ_eq y hy1 hym
  rw [hφ_eq] at h1
  have h2 := hδ'_eq y hy2 hym
  have h3 : orthApply Q (y - c.toFun x) + (φ₀ ⟨x, hx_b⟩).1 =
      orthApply Q' (y - c.toFun x) + (φ₀ ⟨x, hx_b⟩).1 := h1.symm.trans h2
  rw [orthApply_sub, orthApply_sub] at h3
  calc orthApply Q y + ((φ₀ ⟨x, hx_b⟩).1 - orthApply Q (c.toFun x))
      = orthApply Q y - orthApply Q (c.toFun x) + (φ₀ ⟨x, hx_b⟩).1 := by abel
    _ = orthApply Q' y - orthApply Q' (c.toFun x) + (φ₀ ⟨x, hx_b⟩).1 := h3
    _ = orthApply Q' y + ((φ₀ ⟨x, hx_b⟩).1 - orthApply Q' (c.toFun x)) := by abel

private noncomputable def ballChartRot {x₀ : M.core.Carrier} {R₀ : ℝ} (hR₀ : 0 < R₀)
    (φ₀ : Metric.ball x₀ R₀ ≃ Metric.ball (0 : EuclideanVec d) R₀)
    (hφ₀_isom : ∀ a b : Metric.ball x₀ R₀, dist a.1 b.1 = dist (φ₀ a).1 (φ₀ b).1)
    (c : FlatChart M.core.Carrier M.core.Sigma d) (x : M.core.Carrier) :
    OrthGroup (EuclideanVec d) := by
  classical
  exact if h : x ∈ c.source ∧ x ∈ Metric.ball x₀ R₀ then
    Classical.choose (globalBall_chart_rot_unique M hR₀ φ₀ hφ₀_isom h.1 h.2).exists
  else 1

private lemma ballChartRot_spec {x₀ : M.core.Carrier} {R₀ : ℝ} (hR₀ : 0 < R₀)
    (φ₀ : Metric.ball x₀ R₀ ≃ Metric.ball (0 : EuclideanVec d) R₀)
    (hφ₀_isom : ∀ a b : Metric.ball x₀ R₀, dist a.1 b.1 = dist (φ₀ a).1 (φ₀ b).1)
    {c : FlatChart M.core.Carrier M.core.Sigma d} {x : M.core.Carrier}
    (hx_c : x ∈ c.source) (hx_b : x ∈ Metric.ball x₀ R₀) :
    ∃ δ > 0, Metric.ball (c.toFun x) δ ⊆ c.target ∧
      (∀ y ∈ Metric.ball (c.toFun x) δ, c.invFun y ∈ Metric.ball x₀ R₀) ∧
      ∀ (y : EuclideanVec d) (_hy : y ∈ Metric.ball (c.toFun x) δ)
        (hym : c.invFun y ∈ Metric.ball x₀ R₀),
        (φ₀ ⟨c.invFun y, hym⟩).1 =
          orthApply (ballChartRot M hR₀ φ₀ hφ₀_isom c x) (y - c.toFun x) + (φ₀ ⟨x, hx_b⟩).1 := by
  have h : x ∈ c.source ∧ x ∈ Metric.ball x₀ R₀ := ⟨hx_c, hx_b⟩
  simp only [ballChartRot, h, and_self, ↓reduceDIte]
  exact Classical.choose_spec (globalBall_chart_rot_unique M hR₀ φ₀ hφ₀_isom hx_c hx_b).exists

private lemma ballChartRot_locally_const {x₀ : M.core.Carrier} {R₀ : ℝ} (hR₀ : 0 < R₀)
    (φ₀ : Metric.ball x₀ R₀ ≃ Metric.ball (0 : EuclideanVec d) R₀)
    (hφ₀_isom : ∀ a b : Metric.ball x₀ R₀, dist a.1 b.1 = dist (φ₀ a).1 (φ₀ b).1)
    {c : FlatChart M.core.Carrier M.core.Sigma d} {x : M.core.Carrier}
    (hx_c : x ∈ c.source) (hx_b : x ∈ Metric.ball x₀ R₀) :
    ∃ δ > 0, Metric.ball (c.toFun x) δ ⊆ c.target ∧
      (∀ y ∈ Metric.ball (c.toFun x) δ, c.invFun y ∈ Metric.ball x₀ R₀) ∧
      ∀ y ∈ Metric.ball (c.toFun x) δ,
        ballChartRot M hR₀ φ₀ hφ₀_isom c (c.invFun y) =
          ballChartRot M hR₀ φ₀ hφ₀_isom c x := by
  obtain ⟨δ, hδ, hδ_tgt, hδ_ball, hδ_eq⟩ := ballChartRot_spec M hR₀ φ₀ hφ₀_isom hx_c hx_b
  refine ⟨δ, hδ, hδ_tgt, hδ_ball, fun y hy => ?_⟩
  have hyt : y ∈ c.target := hδ_tgt hy
  have hy_src : c.invFun y ∈ c.source := c.invMapsTo hyt
  have hy_b : c.invFun y ∈ Metric.ball x₀ R₀ := hδ_ball y hy
  have huniq := globalBall_chart_rot_unique M hR₀ φ₀ hφ₀_isom hy_src hy_b
  refine huniq.unique (ballChartRot_spec M hR₀ φ₀ hφ₀_isom hy_src hy_b) ?_
  set δ' : ℝ := δ - dist y (c.toFun x)
  have hδ' : 0 < δ' := sub_pos.mpr (Metric.mem_ball.mp hy)
  have hright : c.toFun (c.invFun y) = y := c.right_inv y hyt
  have hsub' : Metric.ball (c.toFun (c.invFun y)) δ' ⊆ Metric.ball (c.toFun x) δ := by
    rw [hright]; intro w hw; rw [Metric.mem_ball] at hw ⊢; linarith [dist_triangle w y (c.toFun x)]
  refine ⟨δ', hδ', hsub'.trans hδ_tgt, fun w hw => hδ_ball w (hsub' hw), fun w hw hwm => ?_⟩
  have h1 := hδ_eq w (hsub' hw) hwm
  have h2 := hδ_eq y hy hy_b
  rw [hright, h1, h2]
  have hsub_vec : w - c.toFun x = (w - y) + (y - c.toFun x) := by abel
  rw [hsub_vec, orthApply_add]; abel

private lemma ballChartRot_mul_chartRot {x₀ : M.core.Carrier} {R₀ : ℝ} (hR₀ : 0 < R₀)
    (φ₀ : Metric.ball x₀ R₀ ≃ Metric.ball (0 : EuclideanVec d) R₀)
    (hφ₀_isom : ∀ a b : Metric.ball x₀ R₀, dist a.1 b.1 = dist (φ₀ a).1 (φ₀ b).1)
    {c₁ c₂ : FlatChart M.core.Carrier M.core.Sigma d}
    (hc₁ : c₁ ∈ M.charts) (hc₂ : c₂ ∈ M.charts)
    {x : M.core.Carrier} (hx₁ : x ∈ c₁.source) (hx₂ : x ∈ c₂.source) (hx_b : x ∈ Metric.ball x₀ R₀) :
    ballChartRot M hR₀ φ₀ hφ₀_isom c₂ x * chartRot M c₁ c₂ x =
      ballChartRot M hR₀ φ₀ hφ₀_isom c₁ x := by
  obtain ⟨_, r, t, hr, hsub, heq⟩ := chartRot_spec M hc₁ hc₂ ⟨hx₁, hx₂⟩
  obtain ⟨δ₂, hδ₂, hδ₂_tgt, hδ₂_ball, hδ₂_eq⟩ := ballChartRot_spec M hR₀ φ₀ hφ₀_isom hx₂ hx_b
  obtain ⟨δ₁, hδ₁, hδ₁_tgt, hδ₁_im⟩ := flatChart_ball_subset_image c₁ hx₁ hr (hsub.trans Set.inter_subset_left)
  set δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have huniq := globalBall_chart_rot_unique M hR₀ φ₀ hφ₀_isom hx₁ hx_b
  refine (huniq.unique (ballChartRot_spec M hR₀ φ₀ hφ₀_isom hx₁ hx_b) ?_).symm
  refine ⟨δ, hδ, (Metric.ball_subset_ball (min_le_left _ _)).trans hδ₁_tgt, ?_, ?_⟩
  · intro y hy
    have hy1 : y ∈ Metric.ball (c₁.toFun x) δ₁ := Metric.ball_subset_ball (min_le_left _ _) hy
    obtain ⟨z, hz, hzy⟩ := hδ₁_im hy1
    have hz_eq : c₁.invFun y = z := by rw [← hzy, c₁.left_inv z (hsub hz).1]
    have hcz : c₂.toFun z ∈ Metric.ball (c₂.toFun x) δ₂ := by
      rw [heq z hz, heq x (Metric.mem_ball_self hr), Metric.mem_ball, dist_eq_norm]
      have hsub_e : orthApply (chartRot M c₁ c₂ x) (c₁.toFun z) + t -
          (orthApply (chartRot M c₁ c₂ x) (c₁.toFun x) + t) =
          orthApply (chartRot M c₁ c₂ x) (c₁.toFun z - c₁.toFun x) := by
        rw [orthApply_sub]; abel
      rw [hsub_e, haar_orthApply_norm, hzy]
      exact lt_of_lt_of_le (Metric.mem_ball.mp hy) (min_le_right _ _)
    have hinv_eq : c₂.invFun (c₂.toFun z) = z := c₂.left_inv z (hsub hz).2
    rw [hz_eq, ← hinv_eq]
    exact hδ₂_ball _ hcz
  · intro y hy hym
    have hy1 : y ∈ Metric.ball (c₁.toFun x) δ₁ := Metric.ball_subset_ball (min_le_left _ _) hy
    obtain ⟨z, hz, hzy⟩ := hδ₁_im hy1
    have hz_eq : c₁.invFun y = z := by rw [← hzy, c₁.left_inv z (hsub hz).1]
    have hcz : c₂.toFun z ∈ Metric.ball (c₂.toFun x) δ₂ := by
      rw [heq z hz, heq x (Metric.mem_ball_self hr), Metric.mem_ball, dist_eq_norm]
      have hsub_e : orthApply (chartRot M c₁ c₂ x) (c₁.toFun z) + t -
          (orthApply (chartRot M c₁ c₂ x) (c₁.toFun x) + t) =
          orthApply (chartRot M c₁ c₂ x) (c₁.toFun z - c₁.toFun x) := by
        rw [orthApply_sub]; abel
      rw [hsub_e, haar_orthApply_norm, hzy]
      exact lt_of_lt_of_le (Metric.mem_ball.mp hy) (min_le_right _ _)
    have hinv_eq : c₂.invFun (c₂.toFun z) = z := c₂.left_inv z (hsub hz).2
    have h2 := hδ₂_eq (c₂.toFun z) hcz (by rwa [hinv_eq, ← hz_eq])
    have hsub_c₂ : c₂.toFun z - c₂.toFun x = orthApply (chartRot M c₁ c₂ x) (y - c₁.toFun x) := by
      rw [heq z hz, heq x (Metric.mem_ball_self hr), hzy, orthApply_sub]; abel
    rw [hsub_c₂, ← haar_orthApply_mul] at h2
    have harg : (⟨c₁.invFun y, hym⟩ : Metric.ball x₀ R₀) =
        ⟨c₂.invFun (c₂.toFun z), by rwa [hinv_eq, ← hz_eq]⟩ :=
      Subtype.ext (hz_eq.trans hinv_eq.symm)
    rw [harg, h2]

private noncomputable def utBallEquiv {x₀ : M.core.Carrier} {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hsub : Metric.ball x₀ R₀ ⊆ M.core.Sigmaᶜ)
    (φ₀ : Metric.ball x₀ R₀ ≃ Metric.ball (0 : EuclideanVec d) R₀)
    (hφ₀_isom : ∀ a b : Metric.ball x₀ R₀, dist a.1 b.1 = dist (φ₀ a).1 (φ₀ b).1) :
    { z : UnitTangent M // (utProj M z).1 ∈ Metric.ball x₀ R₀ } ≃
      Metric.ball (0 : EuclideanVec d) R₀ × Metric.sphere (0 : EuclideanVec d) 1 where
  toFun z :=
    let x := utProj M z.1
    let c := Classical.choose (M.oriented_atlas.1 x.1 x.2)
    let hc := (Classical.choose_spec (M.oriented_atlas.1 x.1 x.2)).1
    let hx := (Classical.choose_spec (M.oriented_atlas.1 x.1 x.2)).2
    (φ₀ ⟨x.1, z.2⟩,
      orthSphereMap (ballChartRot M hR₀ φ₀ hφ₀_isom c x.1) (utChartEquiv M c hc ⟨z.1, hx⟩).2)
  invFun yu :=
    let x_ball := φ₀.symm yu.1
    let x : MReg M := ⟨x_ball.1, hsub x_ball.2⟩
    let c := Classical.choose (M.oriented_atlas.1 x.1 x.2)
    let hc := (Classical.choose_spec (M.oriented_atlas.1 x.1 x.2)).1
    let hx := (Classical.choose_spec (M.oriented_atlas.1 x.1 x.2)).2
    ⟨utMk M c hc x hx (orthSphereMap (ballChartRot M hR₀ φ₀ hφ₀_isom c x.1)⁻¹ yu.2), x_ball.2⟩
  left_inv z := by
    apply Subtype.ext
    dsimp only
    simp only [Equiv.symm_apply_apply, orthSphereMap_inv_apply]
    set c := Classical.choose (M.oriented_atlas.1 (utProj M z.1).1 (utProj M z.1).2)
    have hc := (Classical.choose_spec (M.oriented_atlas.1 (utProj M z.1).1 (utProj M z.1).2)).1
    have hx := (Classical.choose_spec (M.oriented_atlas.1 (utProj M z.1).1 (utProj M z.1).2)).2
    exact congrArg Subtype.val ((utChartEquiv M c hc).left_inv ⟨z.1, hx⟩)
  right_inv yu := by
    dsimp only
    let x_ball := φ₀.symm yu.1
    let x : MReg M := ⟨x_ball.1, hsub x_ball.2⟩
    let c := Classical.choose (M.oriented_atlas.1 x.1 x.2)
    have hc := (Classical.choose_spec (M.oriented_atlas.1 x.1 x.2)).1
    have hx := (Classical.choose_spec (M.oriented_atlas.1 x.1 x.2)).2
    refine Prod.ext ?_ ?_
    · change φ₀ ⟨x_ball.1, x_ball.2⟩ = yu.1
      exact Equiv.apply_symm_apply φ₀ yu.1
    · have h1 := utChartEquiv_utMk M c hc x hx
        (orthSphereMap (ballChartRot M hR₀ φ₀ hφ₀_isom c x.1)⁻¹ yu.2)
      change orthSphereMap (ballChartRot M hR₀ φ₀ hφ₀_isom c x.1)
        (utChartEquiv M c hc ⟨utMk M c hc x hx _, hx⟩).2 = yu.2
      rw [h1, orthSphereMap_apply_inv]

private lemma utBallEquiv_snd_chart {x₀ : M.core.Carrier} {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hsub : Metric.ball x₀ R₀ ⊆ M.core.Sigmaᶜ)
    (φ₀ : Metric.ball x₀ R₀ ≃ Metric.ball (0 : EuclideanVec d) R₀)
    (hφ₀_isom : ∀ a b : Metric.ball x₀ R₀, dist a.1 b.1 = dist (φ₀ a).1 (φ₀ b).1)
    {c : FlatChart M.core.Carrier M.core.Sigma d} (hc : c ∈ M.charts)
    {z : UnitTangent M} (hz_c : (utProj M z).1 ∈ c.source) (hz_b : (utProj M z).1 ∈ Metric.ball x₀ R₀) :
    (utBallEquiv M hR₀ hsub φ₀ hφ₀_isom ⟨z, hz_b⟩).2 =
      orthSphereMap (ballChartRot M hR₀ φ₀ hφ₀_isom c (utProj M z).1)
        (utChartEquiv M c hc ⟨z, hz_c⟩).2 := by
  let c₀ := Classical.choose (M.oriented_atlas.1 (utProj M z).1 (utProj M z).2)
  have hc₀ := (Classical.choose_spec (M.oriented_atlas.1 (utProj M z).1 (utProj M z).2)).1
  have hx₀ := (Classical.choose_spec (M.oriented_atlas.1 (utProj M z).1 (utProj M z).2)).2
  change orthSphereMap (ballChartRot M hR₀ φ₀ hφ₀_isom c₀ (utProj M z).1)
      (utChartEquiv M c₀ hc₀ ⟨z, hx₀⟩).2 =
    orthSphereMap (ballChartRot M hR₀ φ₀ hφ₀_isom c (utProj M z).1)
      (utChartEquiv M c hc ⟨z, hz_c⟩).2
  rw [utChartEquiv_snd_trans M hc hc₀ hz_c hx₀, ← orthSphereMap_mul,
    ballChartRot_mul_chartRot M hR₀ φ₀ hφ₀_isom hc hc₀ hz_c hx₀ hz_b]

private noncomputable def utBallEmbed {x₀ : M.core.Carrier} {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hsub : Metric.ball x₀ R₀ ⊆ M.core.Sigmaᶜ)
    (φ₀ : Metric.ball x₀ R₀ ≃ Metric.ball (0 : EuclideanVec d) R₀)
    (hφ₀_isom : ∀ a b : Metric.ball x₀ R₀, dist a.1 b.1 = dist (φ₀ a).1 (φ₀ b).1) :
    Metric.ball (0 : EuclideanVec d) R₀ × Metric.sphere (0 : EuclideanVec d) 1 → UnitTangent M :=
  fun yu => ((utBallEquiv M hR₀ hsub φ₀ hφ₀_isom).symm yu).1

private lemma utBallEquiv_isHomeomorph {x₀ : M.core.Carrier} {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hsub : Metric.ball x₀ R₀ ⊆ M.core.Sigmaᶜ)
    (φ₀ : Metric.ball x₀ R₀ ≃ Metric.ball (0 : EuclideanVec d) R₀)
    (hφ₀_isom : ∀ a b : Metric.ball x₀ R₀, dist a.1 b.1 = dist (φ₀ a).1 (φ₀ b).1) :
    Continuous (utBallEquiv M hR₀ hsub φ₀ hφ₀_isom) ∧
    Continuous (utBallEmbed M hR₀ hsub φ₀ hφ₀_isom) := by
  have hφ₀_cont : Continuous φ₀ := by
    rw [Metric.continuous_iff]
    intro a ε hε
    exact ⟨ε, hε, fun b hb => by simpa only [Subtype.dist_eq, ← hφ₀_isom b a] using hb⟩
  have hcont_to : Continuous (utBallEquiv M hR₀ hsub φ₀ hφ₀_isom) := by
    rw [continuous_iff_continuousAt]
    rintro ⟨z₀, hz₀_b⟩
    obtain ⟨c, hc, hz₀_c⟩ := M.oriented_atlas.1 (utProj M z₀).1 (utProj M z₀).2
    obtain ⟨δ, hδ, hδ_tgt, hδ_ball, hδ_const⟩ :=
      ballChartRot_locally_const M hR₀ φ₀ hφ₀_isom hz₀_c hz₀_b
    let W : Set { z : UnitTangent M // (utProj M z).1 ∈ Metric.ball x₀ R₀ } :=
      { z | ∃ hz_c : (utProj M z.1).1 ∈ c.source,
            c.toFun (utProj M z.1).1 ∈ Metric.ball (c.toFun (utProj M z₀).1) δ }
    have hW_open : IsOpen W := by
      have heq : W = Subtype.val ⁻¹' (utCoordEmbed M c hc ''
          ((Subtype.val ⁻¹' Metric.ball (c.toFun (utProj M z₀).1) δ) ×ˢ Set.univ)) := by
        ext ⟨z, hz_b⟩
        simp only [W, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod,
          Set.mem_univ, and_true, Prod.exists]
        constructor
        · rintro ⟨hz_c, hmem⟩
          refine ⟨⟨c.toFun (utProj M z).1, c.mapsTo hz_c⟩, (utChartEquiv M c hc ⟨z, hz_c⟩).2, hmem, ?_⟩
          change ((utFlatCoord M c hc).symm (utFlatCoord M c hc ⟨z, hz_c⟩)).1 = z; simp
        · rintro ⟨⟨y, hy⟩, v, hmem, heqz⟩
          have hz_eq : z = utCoordEmbed M c hc (⟨y, hy⟩, v) := heqz.symm
          subst hz_eq
          refine ⟨c.invMapsTo hy, ?_⟩
          have hto : c.toFun (utProj M (utCoordEmbed M c hc (⟨y, hy⟩, v))).1 = y := c.right_inv y hy
          rwa [hto]
      rw [heq]
      exact ((utCoordEmbed_isOpenEmbedding M c hc).isOpenMap _
        ((Metric.isOpen_ball.preimage continuous_subtypeVal).prod isOpen_univ)).preimage
          continuous_subtypeVal
    have hz₀_W : ⟨z₀, hz₀_b⟩ ∈ W := ⟨hz₀_c, Metric.mem_ball_self hδ⟩
    set Q := ballChartRot M hR₀ φ₀ hφ₀_isom c (utProj M z₀).1
    let g : { z : UnitTangent M // (utProj M z).1 ∈ Metric.ball x₀ R₀ } →
        Metric.ball (0 : EuclideanVec d) R₀ × Metric.sphere (0 : EuclideanVec d) 1 := fun z =>
      (φ₀ ⟨(utProj M z.1).1, z.2⟩,
        if hz_c : (utProj M z.1).1 ∈ c.source then
          orthSphereMap Q (utChartEquiv M c hc ⟨z.1, hz_c⟩).2
        else (utBallEquiv M hR₀ hsub φ₀ hφ₀_isom z).2)
    have hev : utBallEquiv M hR₀ hsub φ₀ hφ₀_isom =ᶠ[𝓝 ⟨z₀, hz₀_b⟩] g := by
      filter_upwards [hW_open.mem_nhds hz₀_W] with ⟨z, hz_b⟩ ⟨hz_c, hmem⟩
      refine Prod.ext rfl ?_
      simp only [g, hz_c, ↓reduceDIte]
      rw [utBallEquiv_snd_chart M hR₀ hsub φ₀ hφ₀_isom hc hz_c hz_b]
      have hconst := hδ_const (c.toFun (utProj M z).1) hmem
      rw [c.left_inv _ hz_c] at hconst
      rw [hconst]
    have hg_cont : ContinuousAt g ⟨z₀, hz₀_b⟩ := by
      refine ContinuousAt.prodMk ?_ ?_
      · exact (hφ₀_cont.comp (Continuous.subtype_mk
          (continuous_subtypeVal.comp ((continuous_utProj M).comp continuous_subtypeVal)) _)).continuousAt
      · have hopen_c : IsOpen { z : { z : UnitTangent M // (utProj M z).1 ∈ Metric.ball x₀ R₀ } |
            (utProj M z.1).1 ∈ c.source } :=
          (isOpen_utChartDomain M c).preimage continuous_subtypeVal
        have hev2 : (fun z => (g z).2) =ᶠ[𝓝 ⟨z₀, hz₀_b⟩]
            (fun z => if hz_c : (utProj M z.1).1 ∈ c.source then
              orthSphereMap Q (utChartHomeomorph M c hc ⟨z.1, hz_c⟩).2 else
              orthSphereMap Q (utChartHomeomorph M c hc ⟨z₀, hz₀_c⟩).2) := by
          filter_upwards [hopen_c.mem_nhds hz₀_c] with z hz_c
          simp only [g, hz_c, ↓reduceDIte]; rfl
        have hcont2 : ContinuousAt (fun z : { z : UnitTangent M // (utProj M z).1 ∈ Metric.ball x₀ R₀ } =>
            if hz_c : (utProj M z.1).1 ∈ c.source then
              orthSphereMap Q (utChartHomeomorph M c hc ⟨z.1, hz_c⟩).2 else
              orthSphereMap Q (utChartHomeomorph M c hc ⟨z₀, hz₀_c⟩).2) ⟨z₀, hz₀_b⟩ := by
          let f_on : { z : { z : UnitTangent M // (utProj M z).1 ∈ Metric.ball x₀ R₀ } //
              (utProj M z.1).1 ∈ c.source } → Metric.sphere (0 : EuclideanVec d) 1 := fun z =>
            orthSphereMap Q (utChartHomeomorph M c hc ⟨z.1.1, z.2⟩).2
          have hf_on_cont : Continuous f_on :=
            (haar_continuous_orthSphereMap Q).comp (continuous_snd.comp
              ((utChartHomeomorph M c hc).continuous.comp
                (Continuous.subtype_mk (continuous_subtypeVal.comp continuous_subtypeVal) _)))
          have hcont_on : ContinuousOn
              (fun z : { z : UnitTangent M // (utProj M z).1 ∈ Metric.ball x₀ R₀ } =>
                if hz_c : (utProj M z.1).1 ∈ c.source then
                  orthSphereMap Q (utChartHomeomorph M c hc ⟨z.1, hz_c⟩).2 else
                  orthSphereMap Q (utChartHomeomorph M c hc ⟨z₀, hz₀_c⟩).2)
              { z | (utProj M z.1).1 ∈ c.source } := by
            rw [continuousOn_iff_continuous_domRestrict]
            exact hf_on_cont.congr fun z => by simp only [f_on, Set.domRestrict_apply, z.2, ↓reduceDIte]
          exact hcont_on.continuousAt (hopen_c.mem_nhds hz₀_c)
        exact hcont2.congr hev2.symm
    exact hg_cont.congr hev.symm
  have hcont_symm : Continuous (utBallEmbed M hR₀ hsub φ₀ hφ₀_isom) := by
    rw [continuous_iff_continuousAt]
    rintro ⟨y₀, u₀⟩
    let x := φ₀.symm y₀
    obtain ⟨c, hc, hx_c⟩ := M.oriented_atlas.1 x.1 (hsub x.2)
    obtain ⟨δ₁, hδ₁, hδ₁_tgt, hδ₁_ball, hδ₁_const⟩ :=
      ballChartRot_locally_const M hR₀ φ₀ hφ₀_isom hx_c x.2
    obtain ⟨δ₂, hδ₂, hδ₂_tgt, hδ₂_ball, hδ₂_eq⟩ :=
      ballChartRot_spec M hR₀ φ₀ hφ₀_isom hx_c x.2
    set r : ℝ := min δ₁ δ₂
    have hr : 0 < r := lt_min hδ₁ hδ₂
    set Q := ballChartRot M hR₀ φ₀ hφ₀_isom c x.1
    have hφx : (φ₀ ⟨x.1, x.2⟩).1 = y₀.1 := congrArg Subtype.val (Equiv.apply_symm_apply φ₀ y₀)
    let w : EuclideanVec d → EuclideanVec d := fun y => c.toFun x.1 + orthApply Q⁻¹ (y - y₀.1)
    have hw_ball : ∀ y : Metric.ball (0 : EuclideanVec d) R₀, y.1 ∈ Metric.ball y₀.1 r →
        w y.1 ∈ Metric.ball (c.toFun x.1) r := fun y hy => by
      rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
      have heq_sub : w y.1 - c.toFun x.1 = orthApply Q⁻¹ (y.1 - y₀.1) := by simp [w]
      rw [heq_sub, haar_orthApply_norm]
      exact hy
    let U : Set (Metric.ball (0 : EuclideanVec d) R₀ × Metric.sphere (0 : EuclideanVec d) 1) :=
      (Subtype.val ⁻¹' Metric.ball y₀.1 r) ×ˢ Set.univ
    have hU_open : IsOpen U :=
      (Metric.isOpen_ball.preimage continuous_subtypeVal).prod isOpen_univ
    have hpt_U : (y₀, u₀) ∈ U := ⟨Metric.mem_ball_self hr, trivial⟩
    have hcont_on : ContinuousOn (utBallEmbed M hR₀ hsub φ₀ hφ₀_isom) U := by
      have hmap_cont : ContinuousOn
          (fun p : Metric.ball (0 : EuclideanVec d) R₀ × Metric.sphere (0 : EuclideanVec d) 1 =>
            if h : w p.1.1 ∈ c.target then
              utCoordEmbed M c hc (⟨w p.1.1, h⟩, orthSphereMap Q⁻¹ p.2)
            else utBallEmbed M hR₀ hsub φ₀ hφ₀_isom p) U := by
        let gU : U → c.target × Metric.sphere (0 : EuclideanVec d) 1 := fun p =>
          (⟨w p.1.1.1, hδ₁_tgt (Metric.ball_subset_ball (min_le_left _ _) (hw_ball p.1.1 p.2.1))⟩,
           orthSphereMap Q⁻¹ p.1.2)
        have hgU_cont : Continuous gU := by
          refine Continuous.prodMk (Continuous.subtype_mk ?_ _)
            ((haar_continuous_orthSphereMap Q⁻¹).comp (continuous_snd.comp continuous_subtypeVal))
          exact continuous_const.add ((orthToLinearIsometryEquiv Q⁻¹).continuous.comp
            ((continuous_subtypeVal.comp (continuous_fst.comp continuous_subtypeVal)).sub continuous_const))
        have hcomp_cont : Continuous (utCoordEmbed M c hc ∘ gU) :=
          (utCoordEmbed_isOpenEmbedding M c hc).continuous.comp hgU_cont
        rw [continuousOn_iff_continuous_domRestrict]
        refine hcomp_cont.congr fun p => ?_
        have hwt : w p.1.1.1 ∈ c.target :=
          hδ₁_tgt (Metric.ball_subset_ball (min_le_left _ _) (hw_ball p.1.1 p.2.1))
        simp only [Function.comp_apply, Set.domRestrict_apply, gU, hwt, ↓reduceDIte]
      refine hmap_cont.congr fun ⟨y, u⟩ ⟨hy, _⟩ => ?_
      have hwr : w y.1 ∈ Metric.ball (c.toFun x.1) r := hw_ball y hy
      have hw1 : w y.1 ∈ Metric.ball (c.toFun x.1) δ₁ := Metric.ball_subset_ball (min_le_left _ _) hwr
      have hw2 : w y.1 ∈ Metric.ball (c.toFun x.1) δ₂ := Metric.ball_subset_ball (min_le_right _ _) hwr
      have hwt : w y.1 ∈ c.target := hδ₁_tgt hw1
      have hwb : c.invFun (w y.1) ∈ Metric.ball x₀ R₀ := hδ₁_ball (w y.1) hw1
      simp only [hwt, ↓reduceDIte]
      have hφ_inv : φ₀ ⟨c.invFun (w y.1), hwb⟩ = y := by
        apply Subtype.ext
        rw [hδ₂_eq (w y.1) hw2 hwb, hφx]
        simp only [w, add_sub_cancel_left, haar_orthApply_apply_inv, sub_add_cancel]
      have hrot_eq : ballChartRot M hR₀ φ₀ hφ₀_isom c (c.invFun (w y.1)) = Q := hδ₁_const (w y.1) hw1
      set z := utCoordEmbed M c hc (⟨w y.1, hwt⟩, orthSphereMap Q⁻¹ u)
      have hz_proj : (utProj M z).1 = c.invFun (w y.1) := rfl
      have hz_b : (utProj M z).1 ∈ Metric.ball x₀ R₀ := by rw [hz_proj]; exact hwb
      have hz_c : (utProj M z).1 ∈ c.source := by rw [hz_proj]; exact c.invMapsTo hwt
      have heq_e : utBallEquiv M hR₀ hsub φ₀ hφ₀_isom ⟨z, hz_b⟩ = (y, u) := by
        refine Prod.ext ?_ ?_
        · change φ₀ ⟨(utProj M z).1, hz_b⟩ = y
          have hsub_eq : (⟨(utProj M z).1, hz_b⟩ : Metric.ball x₀ R₀) = ⟨c.invFun (w y.1), hwb⟩ :=
            Subtype.ext hz_proj
          rw [hsub_eq, hφ_inv]
        · rw [utBallEquiv_snd_chart M hR₀ hsub φ₀ hφ₀_isom hc hz_c hz_b, hz_proj, hrot_eq]
          have hvel : (utChartEquiv M c hc ⟨z, hz_c⟩).2 = orthSphereMap Q⁻¹ u :=
            congrArg Prod.snd (utChartEquiv_utMk M c hc (utProj M z) hz_c (orthSphereMap Q⁻¹ u))
          rw [hvel, orthSphereMap_apply_inv]
      have hinv : (utBallEquiv M hR₀ hsub φ₀ hφ₀_isom).symm (y, u) = ⟨z, hz_b⟩ := by
        rw [← heq_e, Equiv.symm_apply_apply]
      exact congrArg Subtype.val hinv
    exact hcont_on.continuousAt (hU_open.mem_nhds hpt_U)
  exact ⟨hcont_to, hcont_symm⟩

private lemma utBallEmbed_isOpenEmbedding {x₀ : M.core.Carrier} {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hsub : Metric.ball x₀ R₀ ⊆ M.core.Sigmaᶜ)
    (φ₀ : Metric.ball x₀ R₀ ≃ Metric.ball (0 : EuclideanVec d) R₀)
    (hφ₀_isom : ∀ a b : Metric.ball x₀ R₀, dist a.1 b.1 = dist (φ₀ a).1 (φ₀ b).1) :
    Topology.IsOpenEmbedding (utBallEmbed M hR₀ hsub φ₀ hφ₀_isom) := by
  obtain ⟨hcont_to, hcont_symm⟩ := utBallEquiv_isHomeomorph M hR₀ hsub φ₀ hφ₀_isom
  let h : { z : UnitTangent M // (utProj M z).1 ∈ Metric.ball x₀ R₀ } ≃ₜ
      Metric.ball (0 : EuclideanVec d) R₀ × Metric.sphere (0 : EuclideanVec d) 1 :=
    { toEquiv := utBallEquiv M hR₀ hsub φ₀ hφ₀_isom
      continuous_toFun := hcont_to
      continuous_invFun := Continuous.subtype_mk hcont_symm _ }
  have hopen : IsOpen { z : UnitTangent M | (utProj M z).1 ∈ Metric.ball x₀ R₀ } :=
    Metric.isOpen_ball.preimage (continuous_subtypeVal.comp (continuous_utProj M))
  exact hopen.isOpenEmbedding_subtypeVal.comp h.symm.isOpenEmbedding

private lemma liouvilleUnnorm_utBall_apply {x₀ : M.core.Carrier} {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hsub : Metric.ball x₀ R₀ ⊆ M.core.Sigmaᶜ)
    (φ₀ : Metric.ball x₀ R₀ ≃ Metric.ball (0 : EuclideanVec d) R₀)
    (hφ₀_isom : ∀ a b : Metric.ball x₀ R₀, dist a.1 b.1 = dist (φ₀ a).1 (φ₀ b).1)
    {S : Set (UnitTangent M)} (hS : MeasurableSet S)
    (hS_sub : S ⊆ { z : UnitTangent M | (utProj M z).1 ∈ Metric.ball x₀ R₀ }) :
    liouvilleUnnorm M S =
      ((volume : Measure (EuclideanVec d)).prod (sphereProbMeasure d))
        ((Prod.map (Subtype.val : Metric.ball (0 : EuclideanVec d) R₀ → EuclideanVec d) id) ''
          (utBallEmbed M hR₀ hsub φ₀ hφ₀_isom ⁻¹' S)) := by
  have : NeZero d := ⟨by omega⟩
  let U := Metric.ball x₀ R₀
  have hcov : ∀ x : U, ∃ (c : FlatChart M.core.Carrier M.core.Sigma d) (_hc : c ∈ M.charts)
      (W : Set M.core.Carrier), IsOpen W ∧ x.1 ∈ W ∧ W ⊆ c.source ∩ U ∧
      ∃ (Q : OrthGroup (EuclideanVec d)) (t : EuclideanVec d),
        ∀ (w : M.core.Carrier), w ∈ W → ∀ (hwU : w ∈ U),
          (φ₀ ⟨w, hwU⟩).1 = orthApply Q (c.toFun w) + t ∧
          ballChartRot M hR₀ φ₀ hφ₀_isom c w = Q := by
    intro ⟨x, hx⟩
    obtain ⟨c, hc, hxc⟩ := M.oriented_atlas.1 x (hsub hx)
    obtain ⟨δ₁, hδ₁, hδ₁_tgt, hδ₁_ball, hδ₁_const⟩ :=
      ballChartRot_locally_const M hR₀ φ₀ hφ₀_isom hxc hx
    obtain ⟨δ₂, hδ₂, hδ₂_tgt, hδ₂_ball, hδ₂_eq⟩ :=
      ballChartRot_spec M hR₀ φ₀ hφ₀_isom hxc hx
    set δ : ℝ := min δ₁ δ₂
    have hδ : 0 < δ := lt_min hδ₁ hδ₂
    let W : Set M.core.Carrier := c.source ∩ c.toFun ⁻¹' Metric.ball (c.toFun x) δ
    have hW_open : IsOpen W :=
      (flatChart_continuousOn_toFun c).isOpen_inter_preimage c.isOpen_source Metric.isOpen_ball
    have hW_sub : W ⊆ c.source ∩ U := fun w ⟨hwc, hwb⟩ => by
      refine ⟨hwc, ?_⟩
      have h1 := hδ₁_ball (c.toFun w) (Metric.ball_subset_ball (min_le_left _ _) hwb)
      rwa [c.left_inv w hwc] at h1
    set Q := ballChartRot M hR₀ φ₀ hφ₀_isom c x
    refine ⟨c, hc, W, hW_open, ⟨hxc, Metric.mem_ball_self hδ⟩, hW_sub,
      Q, (φ₀ ⟨x, hx⟩).1 - orthApply Q (c.toFun x), fun w ⟨hwc, hwb⟩ hwU => ?_⟩
    have hw1 : c.toFun w ∈ Metric.ball (c.toFun x) δ₁ := Metric.ball_subset_ball (min_le_left _ _) hwb
    have hw2 : c.toFun w ∈ Metric.ball (c.toFun x) δ₂ := Metric.ball_subset_ball (min_le_right _ _) hwb
    have hrot := hδ₁_const (c.toFun w) hw1
    rw [c.left_inv w hwc] at hrot
    have heq := hδ₂_eq (c.toFun w) hw2 (by rw [c.left_inv w hwc]; exact hwU)
    have hsub_w : (⟨c.invFun (c.toFun w), by rw [c.left_inv w hwc]; exact hwU⟩ :
        Metric.ball x₀ R₀) = ⟨w, hwU⟩ := Subtype.ext (c.left_inv w hwc)
    rw [hsub_w, orthApply_sub] at heq
    exact ⟨by rw [heq]; abel, hrot⟩
  choose c_x hc_x W_x hW_open hW_mem hW_sub Q_x t_x hQ_eq using hcov
  have hunion : (⋃ x : U, W_x x) = U := by
    ext z
    constructor
    · intro h; rcases Set.mem_iUnion.mp h with ⟨x, hx⟩; exact (hW_sub x hx).2
    · intro hz; exact Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hW_mem ⟨z, hz⟩⟩
  obtain ⟨I, hI_cnt, hI_eq⟩ := TopologicalSpace.isOpen_iUnion_countable W_x hW_open
  have hI_ne : I.Nonempty := by
    have hmem : x₀ ∈ ⋃ x ∈ I, W_x x := by rw [hI_eq, hunion]; exact Metric.mem_ball_self hR₀
    rcases Set.mem_iUnion₂.mp hmem with ⟨x, hxI, _⟩
    exact ⟨x, hxI⟩
  obtain ⟨seq, hseq⟩ := hI_cnt.exists_eq_range hI_ne
  have hseq_union : (⋃ n : ℕ, W_x (seq n)) = U := by
    calc (⋃ n : ℕ, W_x (seq n)) = ⋃ x ∈ I, W_x x := by rw [hseq, Set.biUnion_range]
      _ = ⋃ x : U, W_x x := hI_eq
      _ = U := hunion
  let D : ℕ → Set M.core.Carrier := disjointed (fun n => W_x (seq n))
  have hD_meas : ∀ n, MeasurableSet (D n) :=
    MeasurableSet.disjointed fun n => (hW_open (seq n)).measurableSet
  have hD_disj : Pairwise (Function.onFun Disjoint D) := disjoint_disjointed (fun n => W_x (seq n))
  have hD_union : (⋃ n, D n) = U := by rw [← hseq_union]; exact iUnion_disjointed
  have hD_sub : ∀ n, D n ⊆ W_x (seq n) := fun n => disjointed_subset _ n
  let Sn : ℕ → Set (UnitTangent M) := fun n => S ∩ { z | (utProj M z).1 ∈ D n }
  have hSn_meas : ∀ n, MeasurableSet (Sn n) := fun n =>
    hS.inter ((hD_meas n).preimage (continuous_subtypeVal.comp (continuous_utProj M)).measurable)
  have hSn_disj : Pairwise (Function.onFun Disjoint Sn) := fun i j hij =>
    Set.disjoint_left.mpr fun z hzi hzj => Set.disjoint_left.mp (hD_disj hij) hzi.2 hzj.2
  have hSn_union : (⋃ n, Sn n) = S := by
    ext z
    simp only [Sn, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, hz, _⟩; exact hz
    · intro hz
      have hzU : (utProj M z).1 ∈ U := hS_sub hz
      rw [← hD_union] at hzU
      rcases Set.mem_iUnion.mp hzU with ⟨n, hzn⟩
      exact ⟨n, hz, hzn⟩
  let embB := utBallEmbed M hR₀ hsub φ₀ hφ₀_isom
  have hembB_meas : MeasurableEmbedding embB :=
    (utBallEmbed_isOpenEmbedding M hR₀ hsub φ₀ hφ₀_isom).measurableEmbedding
  let liftB : Metric.ball (0 : EuclideanVec d) R₀ × Metric.sphere (0 : EuclideanVec d) 1 →
      EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 :=
    Prod.map (Subtype.val : Metric.ball (0 : EuclideanVec d) R₀ → EuclideanVec d) id
  have hliftB_emb : MeasurableEmbedding liftB :=
    (MeasurableEmbedding.subtypeVal Metric.isOpen_ball.measurableSet).prodMap MeasurableEmbedding.id
  let Bn : ℕ → Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1) :=
    fun n => liftB '' (embB ⁻¹' Sn n)
  have hBn_meas : ∀ n, MeasurableSet (Bn n) := fun n =>
    hliftB_emb.measurableSet_image.mpr (hembB_meas.measurable (hSn_meas n))
  have hBn_disj : Pairwise (Function.onFun Disjoint Bn) := fun i j hij => by
    change Disjoint (Bn i) (Bn j)
    rw [Set.disjoint_left]
    rintro p ⟨q₁, hq₁, rfl⟩ ⟨q₂, hq₂, hqeq⟩
    have hqq : q₁ = q₂ := hliftB_emb.injective hqeq.symm
    subst hqq
    exact Set.disjoint_left.mp (hSn_disj hij) hq₁ hq₂
  have hBn_union : (⋃ n, Bn n) = liftB '' (embB ⁻¹' S) := by
    rw [← Set.image_iUnion, ← Set.preimage_iUnion, hSn_union]
  have hpiece : ∀ n, liouvilleUnnorm M (Sn n) =
      ((volume : Measure (EuclideanVec d)).prod (sphereProbMeasure d)) (Bn n) := fun n => by
    let c := c_x (seq n)
    have hc := hc_x (seq n)
    have hSn_sub_c : Sn n ⊆ { z | (utProj M z).1 ∈ c.source } :=
      fun z hz => (hW_sub (seq n) (hD_sub n hz.2)).1
    rw [liouvilleUnnorm_eq_chart M c hc (hSn_meas n) hSn_sub_c,
      utChartMeasure_apply M c hc (hSn_meas n)]
    set Q := Q_x (seq n)
    set t := t_x (seq n)
    let T : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 →
        EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 :=
      fun p => (orthApply Q p.1 + t, orthSphereMap Q p.2)
    have hpre_eq : (Prod.map (Subtype.val : c.target → EuclideanVec d) id) ''
        (utCoordEmbed M c hc ⁻¹' Sn n) = T ⁻¹' Bn n := by
      ext ⟨y, v⟩
      simp only [Bn, T, liftB, Set.mem_preimage, Set.mem_image, Prod.map_apply, id_eq, Prod.exists,
        Prod.mk.injEq]
      constructor
      · rintro ⟨⟨y₁, hy₁⟩, v₁, hSn, rfl, rfl⟩
        set z := utCoordEmbed M c hc (⟨y₁, hy₁⟩, v₁)
        have hz_proj : (utProj M z).1 = c.invFun y₁ := rfl
        have hz_W : (utProj M z).1 ∈ W_x (seq n) := hD_sub n hSn.2
        have hz_c : (utProj M z).1 ∈ c.source := (hW_sub (seq n) hz_W).1
        have hz_U : (utProj M z).1 ∈ U := (hW_sub (seq n) hz_W).2
        have htrans := hQ_eq (seq n) (utProj M z).1 hz_W hz_U
        have hc_to : c.toFun (utProj M z).1 = y₁ := by rw [hz_proj]; exact c.right_inv y₁ hy₁
        have hy_b : orthApply Q y₁ + t ∈ Metric.ball (0 : EuclideanVec d) R₀ := by
          rw [← hc_to, ← htrans.1]; exact (φ₀ ⟨(utProj M z).1, hz_U⟩).2
        have heq_e : utBallEquiv M hR₀ hsub φ₀ hφ₀_isom ⟨z, hz_U⟩ =
            (⟨orthApply Q y₁ + t, hy_b⟩, orthSphereMap Q v₁) := by
          refine Prod.ext (Subtype.ext ?_) ?_
          · change (φ₀ ⟨(utProj M z).1, hz_U⟩).1 = orthApply Q y₁ + t
            rw [htrans.1, hc_to]
          · rw [utBallEquiv_snd_chart M hR₀ hsub φ₀ hφ₀_isom hc hz_c hz_U, htrans.2]
            congr 1
            exact congrArg Prod.snd (utChartEquiv_utMk M c hc (utProj M z) hz_c v₁)
        refine ⟨⟨orthApply Q y₁ + t, hy_b⟩, orthSphereMap Q v₁, ?_, rfl, rfl⟩
        have hz_eq : embB (⟨orthApply Q y₁ + t, hy_b⟩, orthSphereMap Q v₁) = z := by
          change ((utBallEquiv M hR₀ hsub φ₀ hφ₀_isom).symm _).1 = z
          rw [← heq_e, Equiv.symm_apply_apply]
        change embB _ ∈ Sn n
        rw [hz_eq]; exact hSn
      · rintro ⟨⟨y₂, hy₂⟩, u₂, hSn, hy_eq, hv_eq⟩
        set z := embB (⟨y₂, hy₂⟩, u₂)
        have hz_W : (utProj M z).1 ∈ W_x (seq n) := hD_sub n hSn.2
        have hz_c : (utProj M z).1 ∈ c.source := (hW_sub (seq n) hz_W).1
        have hz_U : (utProj M z).1 ∈ U := (hW_sub (seq n) hz_W).2
        have htrans := hQ_eq (seq n) (utProj M z).1 hz_W hz_U
        have hz_pair : utBallEquiv M hR₀ hsub φ₀ hφ₀_isom ⟨z, hz_U⟩ = (⟨y₂, hy₂⟩, u₂) := by
          have hsub_z : (⟨z, hz_U⟩ : { z : UnitTangent M // (utProj M z).1 ∈ Metric.ball x₀ R₀ }) =
              (utBallEquiv M hR₀ hsub φ₀ hφ₀_isom).symm (⟨y₂, hy₂⟩, u₂) := Subtype.ext rfl
          rw [hsub_z, Equiv.apply_symm_apply]
        have hφ_z : (φ₀ ⟨(utProj M z).1, hz_U⟩).1 = y₂ :=
          congrArg (fun p => p.1.1) hz_pair
        have hc_to : c.toFun (utProj M z).1 = y := by
          have h1 : orthApply Q (c.toFun (utProj M z).1) + t = orthApply Q y + t := by
            rw [← htrans.1, hφ_z]
            exact hy_eq
          have h2 := add_right_cancel h1
          have h3 := congrArg (orthApply Q⁻¹) h2
          simpa [haar_orthApply_inv_apply] using h3
        have hy_tgt : y ∈ c.target := by rw [← hc_to]; exact c.mapsTo hz_c
        have hv_c : (utChartEquiv M c hc ⟨z, hz_c⟩).2 = v := by
          have h1 := utBallEquiv_snd_chart M hR₀ hsub φ₀ hφ₀_isom hc hz_c hz_U
          rw [htrans.2] at h1
          have h2 : (utBallEquiv M hR₀ hsub φ₀ hφ₀_isom ⟨z, hz_U⟩).2 = u₂ := congrArg Prod.snd hz_pair
          rw [h2, hv_eq] at h1
          have h3 := congrArg (orthSphereMap Q⁻¹) h1
          simpa [Q, orthSphereMap_inv_apply] using h3.symm
        refine ⟨⟨y, hy_tgt⟩, v, ?_, rfl, rfl⟩
        have hz_eq : utCoordEmbed M c hc (⟨y, hy_tgt⟩, v) = z := by
          have h1 : utFlatCoord M c hc ⟨z, hz_c⟩ = (⟨y, hy_tgt⟩, v) :=
            Prod.ext (Subtype.ext hc_to) hv_c
          change ((utFlatCoord M c hc).symm _).1 = z
          rw [← h1, Homeomorph.symm_apply_apply]
        change utCoordEmbed M c hc _ ∈ Sn n
        rw [hz_eq]; exact hSn
    rw [hpre_eq]
    exact (measurePreserving_affOrthSphere Q t).measure_preimage (hBn_meas n).nullMeasurableSet
  change liouvilleUnnorm M S =
    ((volume : Measure (EuclideanVec d)).prod (sphereProbMeasure d)) (liftB '' (embB ⁻¹' S))
  rw [← hBn_union, ← hSn_union, measure_iUnion hSn_disj hSn_meas, measure_iUnion hBn_disj hBn_meas]
  exact tsum_congr hpiece

/-! ### Stage 3.4: Maximal Flat Geodesics (`IsGeodesicOn`, `exitPlus`, `exitMinus`, `rawFlow`) -/

private def IsGeodesicOn (I : Set ℝ) (γ : ℝ → UnitTangent M) : Prop :=
  ∀ t₀ ∈ I, ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
    (h₀ : (utProj M (γ t₀)).1 ∈ c.source),
    ∃ δ > 0, Set.Ioo (t₀ - δ) (t₀ + δ) ⊆ I ∧
      ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ),
        ∃ (ht : (utProj M (γ t)).1 ∈ c.source),
          let v₀ := (utChartEquiv M c hc ⟨γ t₀, h₀⟩).2
          c.toFun (utProj M (γ t)).1 = c.toFun (utProj M (γ t₀)).1 + (t - t₀) • v₀.1 ∧
          (utChartEquiv M c hc ⟨γ t, ht⟩).2 = v₀

private lemma isGeodesicOn_of_exists_chart {I : Set ℝ} {γ : ℝ → UnitTangent M}
    (h : ∀ t₀ ∈ I, ∃ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
      (h₀ : (utProj M (γ t₀)).1 ∈ c.source) (δ : ℝ), 0 < δ ∧ Set.Ioo (t₀ - δ) (t₀ + δ) ⊆ I ∧
        ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ),
          ∃ (ht : (utProj M (γ t)).1 ∈ c.source),
            let v₀ := (utChartEquiv M c hc ⟨γ t₀, h₀⟩).2
            c.toFun (utProj M (γ t)).1 = c.toFun (utProj M (γ t₀)).1 + (t - t₀) • v₀.1 ∧
            (utChartEquiv M c hc ⟨γ t, ht⟩).2 = v₀) :
    IsGeodesicOn M I γ := by
  intro t₀ ht₀ c' hc' h₀'
  obtain ⟨c, hc, h₀, δ₁, hδ₁, hI₁, hline⟩ := h t₀ ht₀
  obtain ⟨_, r₁, tr, hr₁, hsub₁, heq₁⟩ := chartRot_spec M hc hc' ⟨h₀, h₀'⟩
  obtain ⟨r₂, hr₂, _hsub₂, hconst⟩ := chartRot_locally_const M hc hc' ⟨h₀, h₀'⟩
  obtain ⟨r₃, hr₃, hsub₃, hisom₃⟩ := c.localIsom (utProj M (γ t₀)).1 h₀
  set r : ℝ := min (min r₁ r₂) r₃
  have hr : 0 < r := lt_min (lt_min hr₁ hr₂) hr₃
  obtain ⟨ρ, hρ, _, hball_im⟩ := flatChart_ball_subset_image c h₀ hr
    ((Metric.ball_subset_ball (min_le_right _ _)).trans hsub₃)
  set δ : ℝ := min δ₁ ρ
  have hδ : 0 < δ := lt_min hδ₁ hρ
  refine ⟨δ, hδ, (Set.Ioo_subset_Ioo (by linarith [min_le_left δ₁ ρ])
    (by linarith [min_le_left δ₁ ρ])).trans hI₁, fun t ht => ?_⟩
  have ht1 : t ∈ Set.Ioo (t₀ - δ₁) (t₀ + δ₁) :=
    Set.Ioo_subset_Ioo (by linarith [min_le_left δ₁ ρ]) (by linarith [min_le_left δ₁ ρ]) ht
  obtain ⟨ht_c, hpos_c, hvel_c⟩ := hline t ht1
  set v₀ := (utChartEquiv M c hc ⟨γ t₀, h₀⟩).2
  have hv₀_norm : ‖v₀.1‖ = 1 := mem_sphere_zero_iff_norm.mp v₀.2
  have hto_ball : c.toFun (utProj M (γ t)).1 ∈ Metric.ball (c.toFun (utProj M (γ t₀)).1) ρ := by
    rw [Metric.mem_ball, dist_eq_norm, hpos_c, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      hv₀_norm, mul_one]
    have hlt : |t - t₀| < δ := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact lt_of_lt_of_le hlt (min_le_right _ _)
  obtain ⟨w, hw_ball, hw_eq⟩ := hball_im hto_ball
  have hw_c : w ∈ c.source := hsub₃ (Metric.ball_subset_ball (min_le_right _ _) hw_ball)
  have hw_pt : (utProj M (γ t)).1 = w := by
    have h1 := congrArg c.invFun hw_eq
    rw [c.left_inv w hw_c, c.left_inv _ ht_c] at h1
    exact h1.symm
  have hpt_r1 : (utProj M (γ t)).1 ∈ Metric.ball (utProj M (γ t₀)).1 r₁ := by
    rw [hw_pt]; exact Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hw_ball
  have hpt_r2 : (utProj M (γ t)).1 ∈ Metric.ball (utProj M (γ t₀)).1 r₂ := by
    rw [hw_pt]; exact Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hw_ball
  have ht_c' : (utProj M (γ t)).1 ∈ c'.source := (hsub₁ hpt_r1).2
  refine ⟨ht_c', ?_, ?_⟩
  · have h1 := heq₁ (utProj M (γ t)).1 hpt_r1
    have h2 := heq₁ (utProj M (γ t₀)).1 (Metric.mem_ball_self hr₁)
    rw [h1, hpos_c, orthApply_add, orthApply_smul, h2]
    have hv' : ((utChartEquiv M c' hc' ⟨γ t₀, h₀'⟩).2).1 =
        orthApply (chartRot M c c' (utProj M (γ t₀)).1) v₀.1 :=
      congrArg Subtype.val (utChartEquiv_snd_trans M hc hc' h₀ h₀')
    rw [hv']; abel
  · rw [utChartEquiv_snd_trans M hc hc' ht_c ht_c', hconst _ hpt_r2, hvel_c,
      ← utChartEquiv_snd_trans M hc hc' h₀ h₀']

private lemma IsGeodesicOn.continuousOn {I : Set ℝ} {γ : ℝ → UnitTangent M}
    (hγ : IsGeodesicOn M I γ) : ContinuousOn γ I := by
  intro t₀ ht₀
  obtain ⟨c, hc, h₀⟩ := M.oriented_atlas.1 (utProj M (γ t₀)).1 (utProj M (γ t₀)).2
  obtain ⟨δ, hδ, hI_sub, hline⟩ := hγ t₀ ht₀ c hc h₀
  set y₀ := c.toFun (utProj M (γ t₀)).1
  set v₀ := (utChartEquiv M c hc ⟨γ t₀, h₀⟩).2
  have hcont_on : ContinuousOn γ (Set.Ioo (t₀ - δ) (t₀ + δ)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let g : Set.Ioo (t₀ - δ) (t₀ + δ) → c.target × Metric.sphere (0 : EuclideanVec d) 1 := fun t =>
      (⟨y₀ + (t.1 - t₀) • v₀.1, by
        obtain ⟨ht, hpos, _⟩ := hline t.1 t.2
        rw [← hpos]; exact c.mapsTo ht⟩, v₀)
    have hg_cont : Continuous g :=
      (Continuous.subtype_mk (continuous_const.add
        ((continuous_subtypeVal.sub continuous_const).smul continuous_const)) _).prodMk continuous_const
    have hcomp : Continuous (utCoordEmbed M c hc ∘ g) :=
      (utCoordEmbed_isOpenEmbedding M c hc).continuous.comp hg_cont
    refine hcomp.congr fun t => ?_
    obtain ⟨ht, hpos, hvel⟩ := hline t.1 t.2
    have hcoord : utFlatCoord M c hc ⟨γ t.1, ht⟩ = g t :=
      Prod.ext (Subtype.ext hpos) hvel
    change ((utFlatCoord M c hc).symm (g t)).1 = γ t.1
    rw [← hcoord, Homeomorph.symm_apply_apply]
  have hmem : Set.Ioo (t₀ - δ) (t₀ + δ) ∈ 𝓝 t₀ :=
    isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
  exact (hcont_on.continuousAt hmem).continuousWithinAt

private lemma IsGeodesicOn.eq_on_of_eq {I : Set ℝ} (hI_open : IsOpen I) (hI_conn : IsPreconnected I)
    {γ₁ γ₂ : ℝ → UnitTangent M} (h₁ : IsGeodesicOn M I γ₁) (h₂ : IsGeodesicOn M I γ₂)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (heq₀ : γ₁ t₀ = γ₂ t₀) :
    ∀ t ∈ I, γ₁ t = γ₂ t := by
  let S : Set ℝ := { t ∈ I | γ₁ t = γ₂ t }
  let T : Set ℝ := { t ∈ I | γ₁ t ≠ γ₂ t }
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro t ⟨htI, hteq⟩
    obtain ⟨c, hc, h₀⟩ := M.oriented_atlas.1 (utProj M (γ₁ t)).1 (utProj M (γ₁ t)).2
    have h₀' : (utProj M (γ₂ t)).1 ∈ c.source := by rwa [← hteq]
    obtain ⟨δ₁, hδ₁, hsub₁, hline₁⟩ := h₁ t htI c hc h₀
    obtain ⟨δ₂, hδ₂, hsub₂, hline₂⟩ := h₂ t htI c hc h₀'
    set δ := min δ₁ δ₂
    have hδ : 0 < δ := lt_min hδ₁ hδ₂
    refine Filter.mem_of_superset
      (isOpen_Ioo.mem_nhds (show t ∈ Set.Ioo (t - δ) (t + δ) from ⟨by linarith, by linarith⟩)) ?_
    intro u hu
    have hu1 : u ∈ Set.Ioo (t - δ₁) (t + δ₁) :=
      Set.Ioo_subset_Ioo (by linarith [min_le_left δ₁ δ₂]) (by linarith [min_le_left δ₁ δ₂]) hu
    have hu2 : u ∈ Set.Ioo (t - δ₂) (t + δ₂) :=
      Set.Ioo_subset_Ioo (by linarith [min_le_right δ₁ δ₂]) (by linarith [min_le_right δ₁ δ₂]) hu
    refine ⟨hsub₁ hu1, ?_⟩
    obtain ⟨hu_c1, hpos1, hvel1⟩ := hline₁ u hu1
    obtain ⟨hu_c2, hpos2, hvel2⟩ := hline₂ u hu2
    have hsub_t : (⟨γ₁ t, h₀⟩ : { z : UnitTangent M // (utProj M z).1 ∈ c.source }) = ⟨γ₂ t, h₀'⟩ :=
      Subtype.ext hteq
    have hv_eq : (utChartEquiv M c hc ⟨γ₁ t, h₀⟩).2 = (utChartEquiv M c hc ⟨γ₂ t, h₀'⟩).2 :=
      congrArg (fun p => (utChartEquiv M c hc p).2) hsub_t
    have hpos_eq : c.toFun (utProj M (γ₁ u)).1 = c.toFun (utProj M (γ₂ u)).1 := by
      rw [hpos1, hpos2, hv_eq, hteq]
    have hvel_eq : (utChartEquiv M c hc ⟨γ₁ u, hu_c1⟩).2 = (utChartEquiv M c hc ⟨γ₂ u, hu_c2⟩).2 := by
      rw [hvel1, hvel2, hv_eq]
    have hflat_eq : utFlatCoord M c hc ⟨γ₁ u, hu_c1⟩ = utFlatCoord M c hc ⟨γ₂ u, hu_c2⟩ :=
      Prod.ext (Subtype.ext hpos_eq) hvel_eq
    exact congrArg Subtype.val ((utFlatCoord M c hc).injective hflat_eq)
  have hT_open : IsOpen T := by
    rw [isOpen_iff_mem_nhds]
    intro t ⟨htI, htne⟩
    obtain ⟨U, V, hU, hV, h1U, h2V, hdisj⟩ := t2_separation htne
    have hnhds1 : γ₁ ⁻¹' U ∈ 𝓝 t :=
      (h₁.continuousOn.continuousAt (hI_open.mem_nhds htI)).preimage_mem_nhds (hU.mem_nhds h1U)
    have hnhds2 : γ₂ ⁻¹' V ∈ 𝓝 t :=
      (h₂.continuousOn.continuousAt (hI_open.mem_nhds htI)).preimage_mem_nhds (hV.mem_nhds h2V)
    refine Filter.mem_of_superset (Filter.inter_mem (hI_open.mem_nhds htI)
      (Filter.inter_mem hnhds1 hnhds2)) ?_
    intro u ⟨huI, hu1, hu2⟩
    refine ⟨huI, fun heq => Set.disjoint_left.mp hdisj hu1 (heq ▸ hu2)⟩
  intro t htI
  by_contra hne
  have hcov : I ⊆ S ∪ T := fun u hu => by
    by_cases h : γ₁ u = γ₂ u
    · exact Or.inl ⟨hu, h⟩
    · exact Or.inr ⟨hu, h⟩
  obtain ⟨u, _, ⟨_, hu1⟩, ⟨_, hu2⟩⟩ :=
    hI_conn S T hS_open hT_open hcov ⟨t₀, ht₀, ht₀, heq₀⟩ ⟨t, htI, htI, hne⟩
  exact hu2 hu1

private lemma IsGeodesicOn.mono {M : FlatConeMfd d hd} {I J : Set ℝ} {γ : ℝ → UnitTangent M}
    (hγ : IsGeodesicOn M I γ) (hJI : J ⊆ I) (hJ_open : IsOpen J) :
    IsGeodesicOn M J γ := by
  intro t₀ ht₀ c hc h₀
  obtain ⟨δ₁, hδ₁, _hsub₁, hline⟩ := hγ t₀ (hJI ht₀) c hc h₀
  obtain ⟨δ₂, hδ₂, hball⟩ := Metric.isOpen_iff.mp hJ_open t₀ ht₀
  set δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  refine ⟨δ, hδ, fun t ht => hball (Metric.mem_ball.mpr (by
    rw [Real.dist_eq]; exact abs_lt.mpr ⟨by linarith [ht.1, min_le_right δ₁ δ₂],
      by linarith [ht.2, min_le_right δ₁ δ₂]⟩)), fun t ht =>
    hline t (Set.Ioo_subset_Ioo (by linarith [min_le_left δ₁ δ₂])
      (by linarith [min_le_left δ₁ δ₂]) ht)⟩

private lemma IsGeodesicOn.shift {M : FlatConeMfd d hd} {I : Set ℝ} {γ : ℝ → UnitTangent M}
    (hγ : IsGeodesicOn M I γ) (s : ℝ) :
    IsGeodesicOn M ((fun t => t + s) ⁻¹' I) (fun t => γ (t + s)) := by
  intro t₀ ht₀ c hc h₀
  obtain ⟨δ, hδ, hsub, hline⟩ := hγ (t₀ + s) ht₀ c hc h₀
  refine ⟨δ, hδ, fun t ht => hsub ⟨by linarith [ht.1], by linarith [ht.2]⟩, fun t ht => ?_⟩
  obtain ⟨ht_c, hpos, hvel⟩ := hline (t + s) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨ht_c, ?_, hvel⟩
  rw [hpos]; congr 2; ring

private lemma IsGeodesicOn.reverse {M : FlatConeMfd d hd} {I : Set ℝ} {γ : ℝ → UnitTangent M}
    (hγ : IsGeodesicOn M I γ) :
    IsGeodesicOn M (Neg.neg ⁻¹' I) (fun t => utFlip M (γ (-t))) := by
  intro t₀ ht₀ c hc h₀
  have h₀' : (utProj M (γ (-t₀))).1 ∈ c.source := by simpa [utProj_utFlip] using h₀
  obtain ⟨δ, hδ, hsub, hline⟩ := hγ (-t₀) ht₀ c hc h₀'
  refine ⟨δ, hδ, fun t ht => hsub ⟨by linarith [ht.2], by linarith [ht.1]⟩, fun t ht => ?_⟩
  obtain ⟨ht_c, hpos, hvel⟩ := hline (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have ht_c' : (utProj M (utFlip M (γ (-t)))).1 ∈ c.source := by simpa [utProj_utFlip] using ht_c
  refine ⟨ht_c', ?_, ?_⟩
  · have hv_flip : ((utChartEquiv M c hc ⟨utFlip M (γ (-t₀)), h₀⟩).2).1 =
        -((utChartEquiv M c hc ⟨γ (-t₀), h₀'⟩).2).1 := by
      have h1 := utChartEquiv_utFlip M c hc h₀'
      exact congrArg Subtype.val h1
    simp only [utProj_utFlip] at hpos ⊢
    rw [hpos, hv_flip]
    rw [smul_neg, ← neg_smul]
    congr 2; ring
  · rw [utChartEquiv_utFlip M c hc ht_c, hvel, utChartEquiv_utFlip M c hc h₀']

private lemma IsGeodesicOn.glue {M : FlatConeMfd d hd} {a₁ b₁ a₂ b₂ : ℝ}
    {γ₁ γ₂ : ℝ → UnitTangent M}
    (h₁ : IsGeodesicOn M (Set.Ioo a₁ b₁) γ₁) (h₂ : IsGeodesicOn M (Set.Ioo a₂ b₂) γ₂)
    {t₀ : ℝ} (ht₀₁ : t₀ ∈ Set.Ioo a₁ b₁) (ht₀₂ : t₀ ∈ Set.Ioo a₂ b₂) (heq₀ : γ₁ t₀ = γ₂ t₀) :
    IsGeodesicOn M (Set.Ioo (min a₁ a₂) (max b₁ b₂))
      (fun t => if t ∈ Set.Ioo a₁ b₁ then γ₁ t else γ₂ t) := by
  have hoverlap : ∀ t ∈ Set.Ioo a₁ b₁ ∩ Set.Ioo a₂ b₂, γ₁ t = γ₂ t := by
    have hinter_eq : Set.Ioo a₁ b₁ ∩ Set.Ioo a₂ b₂ = Set.Ioo (max a₁ a₂) (min b₁ b₂) :=
      Set.Ioo_inter_Ioo
    have hopen : IsOpen (Set.Ioo a₁ b₁ ∩ Set.Ioo a₂ b₂) := isOpen_Ioo.inter isOpen_Ioo
    have hconn : IsPreconnected (Set.Ioo a₁ b₁ ∩ Set.Ioo a₂ b₂) := by
      rw [hinter_eq]; exact isPreconnected_Ioo
    exact IsGeodesicOn.eq_on_of_eq M hopen hconn
      (h₁.mono Set.inter_subset_left hopen) (h₂.mono Set.inter_subset_right hopen)
      ⟨ht₀₁, ht₀₂⟩ heq₀
  let γ : ℝ → UnitTangent M := fun t => if t ∈ Set.Ioo a₁ b₁ then γ₁ t else γ₂ t
  have hγ_eq1 : ∀ t ∈ Set.Ioo a₁ b₁, γ t = γ₁ t := fun t ht => by simp only [γ, ht, ↓reduceIte]
  have hγ_eq2 : ∀ t ∈ Set.Ioo a₂ b₂, γ t = γ₂ t := fun t ht => by
    by_cases ht1 : t ∈ Set.Ioo a₁ b₁
    · simp only [γ, ht1, ↓reduceIte]; exact hoverlap t ⟨ht1, ht⟩
    · simp only [γ, ht1, ↓reduceIte]
  intro t ht c hc h₀
  have hmem_union : t ∈ Set.Ioo a₁ b₁ ∨ t ∈ Set.Ioo a₂ b₂ := by
    rcases lt_or_ge t b₁ with htb₁ | htb₁
    · rcases lt_or_ge a₁ t with ha₁t | ha₁t
      · exact Or.inl ⟨ha₁t, htb₁⟩
      · exact Or.inr ⟨lt_of_lt_of_le (by
          rcases min_cases a₁ a₂ with ⟨hmin, _⟩ | ⟨hmin, _⟩
          · linarith [ht.1]
          · linarith [ht.1]) (le_rfl), lt_of_le_of_lt ha₁t (ht₀₁.1.trans ht₀₂.2)⟩
    · exact Or.inr ⟨lt_of_lt_of_le (ht₀₂.1.trans ht₀₁.2) htb₁, by
        rcases max_cases b₁ b₂ with ⟨hmax, _⟩ | ⟨hmax, _⟩
        · linarith [ht.2]
        · linarith [ht.2]⟩
  rcases hmem_union with ht1 | ht2
  · have h₀1 : (utProj M (γ₁ t)).1 ∈ c.source := by
      have h1 := hγ_eq1 t ht1; change (utProj M (γ t)).1 ∈ c.source at h₀; rwa [h1] at h₀
    obtain ⟨δ, hδ, hsub, hline⟩ := h₁ t ht1 c hc h₀1
    refine ⟨δ, hδ, hsub.trans (Set.Ioo_subset_Ioo (min_le_left _ _) (le_max_left _ _)), fun u hu => ?_⟩
    obtain ⟨hu_c, hpos, hvel⟩ := hline u hu
    have hu1 : u ∈ Set.Ioo a₁ b₁ := hsub hu
    have hgu : (if u ∈ Set.Ioo a₁ b₁ then γ₁ u else γ₂ u) = γ₁ u := hγ_eq1 u hu1
    have hgt : (if t ∈ Set.Ioo a₁ b₁ then γ₁ t else γ₂ t) = γ₁ t := hγ_eq1 t ht1
    have hsub_t : (⟨if t ∈ Set.Ioo a₁ b₁ then γ₁ t else γ₂ t, h₀⟩ :
        { z : UnitTangent M // (utProj M z).1 ∈ c.source }) = ⟨γ₁ t, h₀1⟩ := Subtype.ext hgt
    have hsub_u : (⟨if u ∈ Set.Ioo a₁ b₁ then γ₁ u else γ₂ u, by rwa [hgu]⟩ :
        { z : UnitTangent M // (utProj M z).1 ∈ c.source }) = ⟨γ₁ u, hu_c⟩ := Subtype.ext hgu
    refine ⟨by dsimp only; rwa [hgu], ?_, ?_⟩
    · dsimp only
      rw [hsub_t, hgu, hgt, hpos]
    · dsimp only
      rw [hsub_u, hsub_t, hvel]
  · have h₀2 : (utProj M (γ₂ t)).1 ∈ c.source := by
      have h1 := hγ_eq2 t ht2; change (utProj M (γ t)).1 ∈ c.source at h₀; rwa [h1] at h₀
    obtain ⟨δ, hδ, hsub, hline⟩ := h₂ t ht2 c hc h₀2
    refine ⟨δ, hδ, hsub.trans (Set.Ioo_subset_Ioo (min_le_right _ _) (le_max_right _ _)), fun u hu => ?_⟩
    obtain ⟨hu_c, hpos, hvel⟩ := hline u hu
    have hu2 : u ∈ Set.Ioo a₂ b₂ := hsub hu
    have hgu : (if u ∈ Set.Ioo a₁ b₁ then γ₁ u else γ₂ u) = γ₂ u := hγ_eq2 u hu2
    have hgt : (if t ∈ Set.Ioo a₁ b₁ then γ₁ t else γ₂ t) = γ₂ t := hγ_eq2 t ht2
    have hsub_t : (⟨if t ∈ Set.Ioo a₁ b₁ then γ₁ t else γ₂ t, h₀⟩ :
        { z : UnitTangent M // (utProj M z).1 ∈ c.source }) = ⟨γ₂ t, h₀2⟩ := Subtype.ext hgt
    have hsub_u : (⟨if u ∈ Set.Ioo a₁ b₁ then γ₁ u else γ₂ u, by rwa [hgu]⟩ :
        { z : UnitTangent M // (utProj M z).1 ∈ c.source }) = ⟨γ₂ u, hu_c⟩ := Subtype.ext hgu
    refine ⟨by dsimp only; rwa [hgu], ?_, ?_⟩
    · dsimp only
      rw [hsub_t, hgu, hgt, hpos]
    · dsimp only
      rw [hsub_u, hsub_t, hvel]

private lemma IsGeodesicOn.distToSigma_lip {M : FlatConeMfd d hd} {I : Set ℝ} {γ : ℝ → UnitTangent M}
    (hγ : IsGeodesicOn M I γ) {s t : ℝ} (hst : s ≤ t) (hIcc : Set.Icc s t ⊆ I) :
    |distToSigma M (utProj M (γ t)) - distToSigma M (utProj M (γ s))| ≤ t - s := by
  let r : ℝ → ℝ := fun u => distToSigma M (utProj M (γ u))
  have hloc_lip : ∀ u₀ ∈ Set.Icc s t, ∃ δ > 0, ∀ u ∈ Set.Ioo (u₀ - δ) (u₀ + δ),
      |r u - r u₀| ≤ |u - u₀| := by
    intro u₀ hu₀
    obtain ⟨c, hc, h₀⟩ := M.oriented_atlas.1 (utProj M (γ u₀)).1 (utProj M (γ u₀)).2
    obtain ⟨δ₁, hδ₁, _, hline⟩ := hγ u₀ (hIcc hu₀) c hc h₀
    obtain ⟨ρ, hρ, hsub_ρ, hisom⟩ := c.localIsom (utProj M (γ u₀)).1 h₀
    obtain ⟨ρ', hρ', _, hball_im⟩ := flatChart_ball_subset_image c h₀ hρ hsub_ρ
    set δ := min δ₁ ρ'
    refine ⟨δ, lt_min hδ₁ hρ', fun u hu => ?_⟩
    have hu1 : u ∈ Set.Ioo (u₀ - δ₁) (u₀ + δ₁) :=
      Set.Ioo_subset_Ioo (by linarith [min_le_left δ₁ ρ']) (by linarith [min_le_left δ₁ ρ']) hu
    obtain ⟨hu_c, hpos, _⟩ := hline u hu1
    set v₀ := (utChartEquiv M c hc ⟨γ u₀, h₀⟩).2
    have hv₀_norm : ‖v₀.1‖ = 1 := mem_sphere_zero_iff_norm.mp v₀.2
    have hto_ball : c.toFun (utProj M (γ u)).1 ∈ Metric.ball (c.toFun (utProj M (γ u₀)).1) ρ' := by
      rw [Metric.mem_ball, dist_eq_norm, hpos, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        hv₀_norm, mul_one]
      have hlt : |u - u₀| < δ := abs_lt.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
      exact lt_of_lt_of_le hlt (min_le_right _ _)
    obtain ⟨w, hw_ball, hw_eq⟩ := hball_im hto_ball
    have hw_pt : (utProj M (γ u)).1 = w := by
      have h1 := congrArg c.invFun hw_eq
      rw [c.left_inv w (hsub_ρ hw_ball), c.left_inv _ hu_c] at h1
      exact h1.symm
    have hdist : dist (utProj M (γ u)).1 (utProj M (γ u₀)).1 = |u - u₀| := by
      rw [← hisom _ (hw_pt ▸ hw_ball) _ (Metric.mem_ball_self hρ), dist_eq_norm, hpos,
        add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hv₀_norm, mul_one]
    rw [← hdist, abs_sub_le_iff]
    dsimp only [r, distToSigma]
    have h1 := regularScale_le_regularScale_add_dist (x := (utProj M (γ u)).1)
      (y := (utProj M (γ u₀)).1) (s := M.core.Sigma)
    have h2 := regularScale_le_regularScale_add_dist (x := (utProj M (γ u₀)).1)
      (y := (utProj M (γ u)).1) (s := M.core.Sigma)
    rw [dist_comm (utProj M (γ u₀)).1 (utProj M (γ u)).1] at h2
    exact ⟨by linarith, by linarith⟩
  let S : Set ℝ := { u ∈ Set.Icc s t | ∀ w ∈ Set.Icc s u, |r w - r s| ≤ w - s }
  have hs_S : s ∈ S := ⟨⟨le_rfl, hst⟩, fun w ⟨hw1, hw2⟩ => by
    have hws : w = s := le_antisymm hw2 hw1
    rw [hws, sub_self, abs_zero, sub_self]⟩
  have hS_bdd : BddAbove S := ⟨t, fun _ hu => hu.1.2⟩
  set ustar := sSup S
  have hus_ge : s ≤ ustar := le_csSup hS_bdd hs_S
  have hus_le : ustar ≤ t := csSup_le ⟨s, hs_S⟩ fun _ hu => hu.1.2
  have hus_S : ustar ∈ S := by
    refine ⟨⟨hus_ge, hus_le⟩, fun w ⟨hws, hwu⟩ => ?_⟩
    rcases eq_or_lt_of_le hwu with rfl | hwlt
    · -- Continuity of `r` at `ustar`:
      by_contra hgt
      push Not at hgt
      set gap := (|r ustar - r s| - (ustar - s)) / 3
      have hgap : 0 < gap := by simp only [gap]; linarith
      obtain ⟨δ, hδ, hδ_lip⟩ := hloc_lip ustar ⟨hus_ge, hus_le⟩
      obtain ⟨u, huS, hu_gt⟩ := exists_lt_of_lt_csSup ⟨s, hs_S⟩
        (show ustar - min δ gap < ustar by linarith [lt_min hδ hgap])
      have hu_le : u ≤ ustar := le_csSup hS_bdd huS
      have hu_lt_δ : u ∈ Set.Ioo (ustar - δ) (ustar + δ) :=
        ⟨by linarith [min_le_left δ gap], by linarith⟩
      have h1 := hδ_lip u hu_lt_δ
      have h2 := huS.2 u ⟨huS.1.1, le_rfl⟩
      have htri : |r ustar - r s| ≤ |r ustar - r u| + |r u - r s| := by
        simpa [sub_add_sub_cancel] using abs_add_le (r ustar - r u) (r u - r s)
      rw [abs_sub_comm (r ustar) (r u)] at htri
      have habs_u : |u - ustar| = ustar - u := by rw [abs_of_nonpos (by linarith)]; ring
      rw [habs_u] at h1
      linarith [min_le_right δ gap]
    · obtain ⟨u, huS, hwu'⟩ := exists_lt_of_lt_csSup ⟨s, hs_S⟩ hwlt
      exact huS.2 w ⟨hws, hwu'.le⟩
  have hustar_eq : ustar = t := by
    by_contra hne
    have hlt : ustar < t := lt_of_le_of_ne hus_le hne
    obtain ⟨δ, hδ, hδ_lip⟩ := hloc_lip ustar ⟨hus_ge, hus_le⟩
    set u' := min t (ustar + δ / 2)
    have hu'_gt : ustar < u' := lt_min hlt (by linarith)
    have hu'_S : u' ∈ S := by
      refine ⟨⟨hus_ge.trans hu'_gt.le, min_le_left _ _⟩, fun w ⟨hws, hwu'⟩ => ?_⟩
      rcases le_or_gt w ustar with hw1 | hw2
      · exact hus_S.2 w ⟨hws, hw1⟩
      · have hw_le : w ≤ ustar + δ / 2 := hwu'.trans (min_le_right t (ustar + δ / 2))
        have hw_oo : w ∈ Set.Ioo (ustar - δ) (ustar + δ) := ⟨by linarith, by linarith⟩
        have h1 := hδ_lip w hw_oo
        rw [abs_of_nonneg (sub_nonneg.mpr hw2.le)] at h1
        have h2 := hus_S.2 ustar ⟨hus_ge, le_rfl⟩
        have htri : |r w - r s| ≤ |r w - r ustar| + |r ustar - r s| := by
          simpa [sub_add_sub_cancel] using abs_add_le (r w - r ustar) (r ustar - r s)
        linarith
    exact not_lt_of_ge (le_csSup hS_bdd hu'_S) hu'_gt
  rw [← hustar_eq]
  exact hus_S.2 ustar ⟨hus_ge, le_rfl⟩

/-- Straight-line motion inside a global Euclidean ball `φ₀` is a geodesic on every open interval
    staying inside `ball 0 R₀`. -/
private lemma ballGeod_isGeodesicOn {x₀ : M.core.Carrier} {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hsub : Metric.ball x₀ R₀ ⊆ M.core.Sigmaᶜ)
    (φ₀ : Metric.ball x₀ R₀ ≃ Metric.ball (0 : EuclideanVec d) R₀)
    (hφ₀_isom : ∀ a b : Metric.ball x₀ R₀, dist a.1 b.1 = dist (φ₀ a).1 (φ₀ b).1)
    {y : Metric.ball (0 : EuclideanVec d) R₀} {u : Metric.sphere (0 : EuclideanVec d) 1}
    {a b : ℝ} (hstay : ∀ t ∈ Set.Ioo a b, y.1 + t • u.1 ∈ Metric.ball (0 : EuclideanVec d) R₀) :
    IsGeodesicOn M (Set.Ioo a b) (fun t =>
      if ht : y.1 + t • u.1 ∈ Metric.ball (0 : EuclideanVec d) R₀ then
        utBallEmbed M hR₀ hsub φ₀ hφ₀_isom (⟨y.1 + t • u.1, ht⟩, u)
      else utBallEmbed M hR₀ hsub φ₀ hφ₀_isom (y, u)) := by
  let γ : ℝ → UnitTangent M := fun t =>
    if ht : y.1 + t • u.1 ∈ Metric.ball (0 : EuclideanVec d) R₀ then
      utBallEmbed M hR₀ hsub φ₀ hφ₀_isom (⟨y.1 + t • u.1, ht⟩, u)
    else utBallEmbed M hR₀ hsub φ₀ hφ₀_isom (y, u)
  refine isGeodesicOn_of_exists_chart M fun t₀ ht₀ => ?_
  have ht₀_b : y.1 + t₀ • u.1 ∈ Metric.ball (0 : EuclideanVec d) R₀ := hstay t₀ ht₀
  have hγ₀ : γ t₀ = utBallEmbed M hR₀ hsub φ₀ hφ₀_isom (⟨y.1 + t₀ • u.1, ht₀_b⟩, u) := by
    simp only [γ, ht₀_b, ↓reduceDIte]
  let x := φ₀.symm ⟨y.1 + t₀ • u.1, ht₀_b⟩
  have hproj₀ : (utProj M (γ t₀)).1 = x.1 := by rw [hγ₀]; rfl
  obtain ⟨c, hc, hx_c⟩ := M.oriented_atlas.1 x.1 (hsub x.2)
  have h₀ : (utProj M (γ t₀)).1 ∈ c.source := by rw [hproj₀]; exact hx_c
  obtain ⟨δ₁, hδ₁, hδ₁_tgt, hδ₁_ball, hδ₁_const⟩ :=
    ballChartRot_locally_const M hR₀ φ₀ hφ₀_isom hx_c x.2
  obtain ⟨δ₂, hδ₂, hδ₂_tgt, hδ₂_ball, hδ₂_eq⟩ :=
    ballChartRot_spec M hR₀ φ₀ hφ₀_isom hx_c x.2
  set δ := min (min δ₁ δ₂) (min (t₀ - a) (b - t₀))
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (lt_min (sub_pos.mpr ht₀.1) (sub_pos.mpr ht₀.2))
  set Q := ballChartRot M hR₀ φ₀ hφ₀_isom c x.1
  have hu_norm : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have hφx : (φ₀ x).1 = y.1 + t₀ • u.1 := congrArg Subtype.val (Equiv.apply_symm_apply φ₀ _)
  have hv₀_eq : (utChartEquiv M c hc ⟨γ t₀, h₀⟩).2 = orthSphereMap Q⁻¹ u := by
    have hz₀_b : (utProj M (γ t₀)).1 ∈ Metric.ball x₀ R₀ := by rw [hproj₀]; exact x.2
    have h1 := utBallEquiv_snd_chart M hR₀ hsub φ₀ hφ₀_isom hc h₀ hz₀_b
    have h2 : (utBallEquiv M hR₀ hsub φ₀ hφ₀_isom ⟨γ t₀, hz₀_b⟩).2 = u := by
      have hsub_z : (⟨γ t₀, hz₀_b⟩ : { z : UnitTangent M // (utProj M z).1 ∈ Metric.ball x₀ R₀ }) =
          (utBallEquiv M hR₀ hsub φ₀ hφ₀_isom).symm (⟨y.1 + t₀ • u.1, ht₀_b⟩, u) := Subtype.ext hγ₀
      rw [hsub_z, Equiv.apply_symm_apply]
    rw [h2, hproj₀] at h1
    have h3 := congrArg (orthSphereMap Q⁻¹) h1
    simpa [Q, orthSphereMap_inv_apply] using h3.symm
  have hsub_I : Set.Ioo (t₀ - δ) (t₀ + δ) ⊆ Set.Ioo a b := fun t ht =>
    ⟨by linarith [ht.1, min_le_right (min δ₁ δ₂) (min (t₀ - a) (b - t₀)), min_le_left (t₀ - a) (b - t₀)],
     by linarith [ht.2, min_le_right (min δ₁ δ₂) (min (t₀ - a) (b - t₀)), min_le_right (t₀ - a) (b - t₀)]⟩
  refine ⟨c, hc, h₀, δ, hδ, hsub_I, fun t ht => ?_⟩
  have ht_ab : t ∈ Set.Ioo a b := hsub_I ht
  have ht_b : y.1 + t • u.1 ∈ Metric.ball (0 : EuclideanVec d) R₀ := hstay t ht_ab
  have hγt : γ t = utBallEmbed M hR₀ hsub φ₀ hφ₀_isom (⟨y.1 + t • u.1, ht_b⟩, u) := by
    simp only [γ, ht_b, ↓reduceDIte]
  let wt : EuclideanVec d := c.toFun x.1 + (t - t₀) • (orthSphereMap Q⁻¹ u).1
  have hwt_dist : dist wt (c.toFun x.1) < min δ₁ δ₂ := by
    rw [dist_eq_norm]
    have hsub_w : wt - c.toFun x.1 = (t - t₀) • (orthSphereMap Q⁻¹ u).1 := by simp [wt]
    rw [hsub_w, norm_smul, Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp (orthSphereMap Q⁻¹ u).2, mul_one]
    have hlt : |t - t₀| < δ := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact lt_of_lt_of_le hlt (min_le_left _ _)
  have hwt1 : wt ∈ Metric.ball (c.toFun x.1) δ₁ :=
    Metric.mem_ball.mpr (lt_of_lt_of_le hwt_dist (min_le_left _ _))
  have hwt2 : wt ∈ Metric.ball (c.toFun x.1) δ₂ :=
    Metric.mem_ball.mpr (lt_of_lt_of_le hwt_dist (min_le_right _ _))
  have hwt_tgt : wt ∈ c.target := hδ₁_tgt hwt1
  have hwt_ball : c.invFun wt ∈ Metric.ball x₀ R₀ := hδ₁_ball wt hwt1
  have hφ_wt : φ₀ ⟨c.invFun wt, hwt_ball⟩ = ⟨y.1 + t • u.1, ht_b⟩ := by
    apply Subtype.ext
    rw [hδ₂_eq wt hwt2 hwt_ball, hφx]
    have hsub_w : wt - c.toFun x.1 = orthApply Q⁻¹ ((t - t₀) • u.1) := by
      simp [wt, orthSphereMap, orthApply_smul]
    rw [hsub_w, haar_orthApply_apply_inv, sub_smul]
    abel_nf
  have hsymm_wt : φ₀.symm ⟨y.1 + t • u.1, ht_b⟩ = ⟨c.invFun wt, hwt_ball⟩ := by
    rw [← hφ_wt, Equiv.symm_apply_apply]
  have hproj_t : (utProj M (γ t)).1 = c.invFun wt := by
    rw [hγt]; exact congrArg Subtype.val hsymm_wt
  have ht_c : (utProj M (γ t)).1 ∈ c.source := by rw [hproj_t]; exact c.invMapsTo hwt_tgt
  have hzt_b : (utProj M (γ t)).1 ∈ Metric.ball x₀ R₀ := by rw [hproj_t]; exact hwt_ball
  refine ⟨ht_c, ?_, ?_⟩
  · rw [hproj_t, c.right_inv wt hwt_tgt, hproj₀, hv₀_eq]
  · have h1 := utBallEquiv_snd_chart M hR₀ hsub φ₀ hφ₀_isom hc ht_c hzt_b
    have h2 : (utBallEquiv M hR₀ hsub φ₀ hφ₀_isom ⟨γ t, hzt_b⟩).2 = u := by
      have hsub_z : (⟨γ t, hzt_b⟩ : { z : UnitTangent M // (utProj M z).1 ∈ Metric.ball x₀ R₀ }) =
          (utBallEquiv M hR₀ hsub φ₀ hφ₀_isom).symm (⟨y.1 + t • u.1, ht_b⟩, u) := Subtype.ext hγt
      rw [hsub_z, Equiv.apply_symm_apply]
    rw [h2, hproj_t, hδ₁_const wt hwt1] at h1
    have h3 := congrArg (orthSphereMap Q⁻¹) h1
    have hvel_eq : (utChartEquiv M c hc ⟨γ t, ht_c⟩).2 = orthSphereMap Q⁻¹ u := by
      simpa [Q, orthSphereMap_inv_apply] using h3.symm
    change (utChartEquiv M c hc ⟨γ t, ht_c⟩).2 = (utChartEquiv M c hc ⟨γ t₀, h₀⟩).2
    rw [hvel_eq, hv₀_eq]

private def ValidGeod (z : UnitTangent M) (a b : ℝ) : Prop :=
  a < 0 ∧ 0 < b ∧ ∃ γ : ℝ → UnitTangent M, γ 0 = z ∧ IsGeodesicOn M (Set.Ioo a b) γ

private noncomputable def exitPlus (z : UnitTangent M) : ℝ≥0∞ :=
  ⨆ (b : ℝ) (_ : ∃ a < 0, ValidGeod M z a b), ENNReal.ofReal b

private noncomputable def exitMinus (z : UnitTangent M) : ℝ≥0∞ :=
  ⨆ (a : ℝ) (_ : ∃ b > 0, ValidGeod M z a b), ENNReal.ofReal (-a)

private def InGeodDom (z : UnitTangent M) (t : ℝ) : Prop :=
  (0 ≤ t → ENNReal.ofReal t < exitPlus M z) ∧ (t ≤ 0 → ENNReal.ofReal (-t) < exitMinus M z)

private lemma exists_short_validGeod (hne : FlatBounds M) (z : UnitTangent M) :
    ∃ (c₀ : ℝ), 0 < c₀ ∧
      ValidGeod M z (-(c₀ * distToSigma M (utProj M z))) (c₀ * distToSigma M (utProj M z)) := by
  obtain ⟨_, _, ⟨c₀, hc₀_pos, _hc₀_le, hballs⟩⟩ := id hne
  let x := utProj M z
  have hr_pos : 0 < distToSigma M x := distToSigma_pos M hne x
  set R := c₀ * distToSigma M x
  have hR_pos : 0 < R := mul_pos hc₀_pos hr_pos
  obtain ⟨hsub, φ₀, hφ₀_0, hφ₀_isom⟩ := hballs x.1 x.2
  have hz_b : (utProj M z).1 ∈ Metric.ball x.1 R := Metric.mem_ball_self hR_pos
  set yu := utBallEquiv M hR_pos hsub φ₀ hφ₀_isom ⟨z, hz_b⟩
  have hy0 : yu.1 = ⟨0, Metric.mem_ball_self hR_pos⟩ := hφ₀_0
  have hstay : ∀ t ∈ Set.Ioo (-R) R, yu.1.1 + t • yu.2.1 ∈ Metric.ball (0 : EuclideanVec d) R := by
    intro t ht
    rw [hy0, Metric.mem_ball, dist_zero_right, zero_add, norm_smul, Real.norm_eq_abs,
      mem_sphere_zero_iff_norm.mp yu.2.2, mul_one]
    exact abs_lt.mpr ht
  refine ⟨c₀, hc₀_pos, neg_lt_zero.mpr hR_pos, hR_pos, _, ?_,
    ballGeod_isGeodesicOn M hR_pos hsub φ₀ hφ₀_isom hstay⟩
  have h0_mem : yu.1.1 + (0 : ℝ) • yu.2.1 ∈ Metric.ball (0 : EuclideanVec d) R := by
    rw [zero_smul, add_zero, hy0]; exact Metric.mem_ball_self hR_pos
  simp only [h0_mem, ↓reduceDIte]
  have hpair : (⟨yu.1.1 + (0 : ℝ) • yu.2.1, h0_mem⟩, yu.2) = yu := by
    refine Prod.ext (Subtype.ext (by simp)) rfl
  rw [hpair]
  change ((utBallEquiv M hR_pos hsub φ₀ hφ₀_isom).symm
    (utBallEquiv M hR_pos hsub φ₀ hφ₀_isom ⟨z, hz_b⟩)).1 = z
  simp

private lemma exitPlus_ge_of_valid {z : UnitTangent M} {a b : ℝ} (h : ValidGeod M z a b) :
    ENNReal.ofReal b ≤ exitPlus M z :=
  le_iSup₂_of_le b ⟨a, h.1, h⟩ le_rfl

private lemma exitMinus_ge_of_valid {z : UnitTangent M} {a b : ℝ} (h : ValidGeod M z a b) :
    ENNReal.ofReal (-a) ≤ exitMinus M z :=
  le_iSup₂_of_le a ⟨b, h.2.1, h⟩ le_rfl

private lemma exitPlus_pos (hne : FlatBounds M) (z : UnitTangent M) :
    0 < exitPlus M z := by
  obtain ⟨c₀, hc₀, hv⟩ := exists_short_validGeod M hne z
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (mul_pos hc₀ (distToSigma_pos M hne (utProj M z))))
    (exitPlus_ge_of_valid M hv)

private lemma exitMinus_eq_exitPlus_flip (z : UnitTangent M) :
    exitMinus M z = exitPlus M (utFlip M z) := by
  have hvalid_iff : ∀ a b : ℝ, ValidGeod M z a b ↔ ValidGeod M (utFlip M z) (-b) (-a) := by
    intro a b
    constructor
    · rintro ⟨ha, hb, γ, hγ0, hγ⟩
      refine ⟨neg_lt_zero.mpr hb, neg_pos.mpr ha, fun t => utFlip M (γ (-t)),
        by simp [hγ0], ?_⟩
      have hrev := hγ.reverse
      have hpre : Neg.neg ⁻¹' Set.Ioo a b = Set.Ioo (-b) (-a) := by
        ext t; simp only [Set.mem_preimage, Set.mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
      rwa [hpre] at hrev
    · rintro ⟨hb, ha, γ, hγ0, hγ⟩
      refine ⟨by linarith, by linarith, fun t => utFlip M (γ (-t)), by simp [hγ0, utFlip_utFlip], ?_⟩
      have hrev := hγ.reverse
      have hpre : Neg.neg ⁻¹' Set.Ioo (-b) (-a) = Set.Ioo a b := by
        ext t; simp only [Set.mem_preimage, Set.mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
      rwa [hpre] at hrev
  apply le_antisymm
  · refine iSup₂_le fun a ⟨b, hb, hv⟩ => ?_
    exact le_iSup₂_of_le (-a) ⟨-b, neg_lt_zero.mpr hb, (hvalid_iff a b).mp hv⟩ le_rfl
  · refine iSup₂_le fun b ⟨a, ha, hv⟩ => ?_
    have hv' : ValidGeod M z (-b) (-a) := (hvalid_iff (-b) (-a)).mpr (by simpa using hv)
    exact le_iSup₂_of_le (-b) ⟨-a, neg_pos.mpr ha, hv'⟩ (by simp)

private lemma exitMinus_pos (hne : FlatBounds M) (z : UnitTangent M) :
    0 < exitMinus M z := by
  rw [exitMinus_eq_exitPlus_flip]; exact exitPlus_pos M hne (utFlip M z)

private lemma exists_validGeod_of_inGeodDom (_hne : FlatBounds M) {z : UnitTangent M} {t : ℝ}
    (ht : InGeodDom M z t) :
    ∃ a b : ℝ, a < t ∧ t < b ∧ ValidGeod M z a b := by
  rcases le_total 0 t with ht0 | ht0
  · have hlt := ht.1 ht0
    rcases lt_iSup_iff.mp hlt with ⟨b, hb⟩
    rcases lt_iSup_iff.mp hb with ⟨⟨a, _, hv⟩, htb⟩
    have htb_real : t < b := (ENNReal.ofReal_lt_ofReal_iff hv.2.1).mp htb
    exact ⟨a, b, lt_of_lt_of_le hv.1 ht0, htb_real, hv⟩
  · have hlt := ht.2 ht0
    rcases lt_iSup_iff.mp hlt with ⟨a, ha⟩
    rcases lt_iSup_iff.mp ha with ⟨⟨b, _, hv⟩, hta⟩
    have hta_real : -t < -a := (ENNReal.ofReal_lt_ofReal_iff (neg_pos.mpr hv.1)).mp hta
    exact ⟨a, b, by linarith, lt_of_le_of_lt ht0 hv.2.1, hv⟩

private noncomputable def rawFlow (t : ℝ) (z : UnitTangent M) : UnitTangent M := by
  classical
  exact if h : ∃ a b : ℝ, a < t ∧ t < b ∧ ValidGeod M z a b then
    (Classical.choose (Classical.choose_spec (Classical.choose_spec h)).2.2.2.2) t
  else z

private lemma rawFlow_eq_of_isGeodesicOn {z : UnitTangent M} {a b t : ℝ} {γ : ℝ → UnitTangent M}
    (ha : a < 0) (hb : 0 < b) (hγ0 : γ 0 = z) (hγ : IsGeodesicOn M (Set.Ioo a b) γ)
    (ht : t ∈ Set.Ioo a b) :
    rawFlow M t z = γ t := by
  have hex : ∃ a' b' : ℝ, a' < t ∧ t < b' ∧ ValidGeod M z a' b' :=
    ⟨a, b, ht.1, ht.2, ha, hb, γ, hγ0, hγ⟩
  simp only [rawFlow, hex, ↓reduceDIte]
  set a' := Classical.choose hex
  set b' := Classical.choose (Classical.choose_spec hex)
  have hspec := Classical.choose_spec (Classical.choose_spec hex)
  set γ' := Classical.choose hspec.2.2.2.2
  have hγ'spec := Classical.choose_spec hspec.2.2.2.2
  let J := Set.Ioo a' b' ∩ Set.Ioo a b
  have hJ_open : IsOpen J := isOpen_Ioo.inter isOpen_Ioo
  have hJ_conn : IsPreconnected J := by
    change IsPreconnected (Set.Ioo a' b' ∩ Set.Ioo a b)
    rw [Set.Ioo_inter_Ioo]; exact isPreconnected_Ioo
  exact IsGeodesicOn.eq_on_of_eq M hJ_open hJ_conn
    (hγ'spec.2.mono Set.inter_subset_left hJ_open) (hγ.mono Set.inter_subset_right hJ_open)
    ⟨⟨hspec.2.2.1, hspec.2.2.2.1⟩, ⟨ha, hb⟩⟩ (hγ'spec.1.trans hγ0.symm) t ⟨⟨hspec.1, hspec.2.1⟩, ht⟩

private lemma rawFlow_zero (hne : FlatBounds M) (z : UnitTangent M) :
    rawFlow M 0 z = z := by
  obtain ⟨c₀, hc₀, ha, hb, γ, hγ0, hγ⟩ := exists_short_validGeod M hne z
  rw [rawFlow_eq_of_isGeodesicOn M ha hb hγ0 hγ ⟨ha, hb⟩, hγ0]

private lemma rawFlow_neg_eq_flip (hne : FlatBounds M) (t : ℝ) (z : UnitTangent M) :
    rawFlow M (-t) z = utFlip M (rawFlow M t (utFlip M z)) := by
  by_cases h : InGeodDom M z (-t)
  · obtain ⟨a, b, hat, htb, ha, hb, γ, hγ0, hγ⟩ := exists_validGeod_of_inGeodDom M hne h
    rw [rawFlow_eq_of_isGeodesicOn M ha hb hγ0 hγ ⟨hat, htb⟩]
    have hrev := hγ.reverse
    have hpre : Neg.neg ⁻¹' Set.Ioo a b = Set.Ioo (-b) (-a) := by
      ext u; simp only [Set.mem_preimage, Set.mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [hpre] at hrev
    rw [rawFlow_eq_of_isGeodesicOn M (neg_lt_zero.mpr hb) (neg_pos.mpr ha)
      (by simp [hγ0]) hrev ⟨by linarith, by linarith⟩, utFlip_utFlip]
  · have h' : ¬ InGeodDom M (utFlip M z) t := by
      intro ht
      apply h
      refine ⟨fun hnt => ?_, fun hnt => ?_⟩
      · have h1 := ht.2 (by linarith); rwa [exitMinus_eq_exitPlus_flip, utFlip_utFlip] at h1
      · have h1 := ht.1 (by linarith); rwa [exitMinus_eq_exitPlus_flip, neg_neg]
    have hno1 : ¬ ∃ a b : ℝ, a < -t ∧ -t < b ∧ ValidGeod M z a b := by
      rintro ⟨a, b, hat, htb, hv⟩
      apply h
      refine ⟨fun hnt => lt_of_lt_of_le (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hnt htb) |>.mpr htb)
          (exitPlus_ge_of_valid M hv),
        fun hnt => lt_of_lt_of_le (ENNReal.ofReal_lt_ofReal_iff (by linarith) |>.mpr (by linarith))
          (exitMinus_ge_of_valid M hv)⟩
    have hno2 : ¬ ∃ a b : ℝ, a < t ∧ t < b ∧ ValidGeod M (utFlip M z) a b := by
      rintro ⟨a, b, hat, htb, hv⟩
      apply h'
      refine ⟨fun ht0 => lt_of_lt_of_le (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ht0 htb) |>.mpr htb)
          (exitPlus_ge_of_valid M hv),
        fun ht0 => lt_of_lt_of_le (ENNReal.ofReal_lt_ofReal_iff (by linarith) |>.mpr (by linarith))
          (exitMinus_ge_of_valid M hv)⟩
    simp only [rawFlow, hno1, hno2, ↓reduceDIte, utFlip_utFlip]

private lemma validGeod_of_lt_exit (hne : FlatBounds M) {z : UnitTangent M} {a b : ℝ}
    (ha : a < 0) (hb : 0 < b)
    (ha_lt : ENNReal.ofReal (-a) < exitMinus M z) (hb_lt : ENNReal.ofReal b < exitPlus M z) :
    ValidGeod M z a b := by
  obtain ⟨a₁, b₁, _, htb₁, ha₁, hb₁, γ₁, hγ₁0, hγ₁⟩ := exists_validGeod_of_inGeodDom M hne
    ⟨fun _ => hb_lt, fun h => absurd h (not_le.mpr hb)⟩
  obtain ⟨a₂, b₂, ha₂, _, ha₂0, hb₂0, γ₂, hγ₂0, hγ₂⟩ := exists_validGeod_of_inGeodDom M hne
    ⟨fun h => absurd h (not_le.mpr ha), fun _ => ha_lt⟩
  have hglue := hγ₁.glue hγ₂ ⟨ha₁, hb₁⟩ ⟨ha₂0, hb₂0⟩ (hγ₁0.trans hγ₂0.symm)
  refine ⟨ha, hb, _, by simp [ha₁, hb₁, hγ₁0],
    hglue.mono (Set.Ioo_subset_Ioo ((min_le_right _ _).trans ha₂.le) (htb₁.le.trans (le_max_left _ _)))
      isOpen_Ioo⟩

private lemma rawFlow_isGeodesicOn_Ioo (hne : FlatBounds M) {z : UnitTangent M} {a b : ℝ}
    (ha : a < 0) (hb : 0 < b)
    (ha_lt : ENNReal.ofReal (-a) < exitMinus M z) (hb_lt : ENNReal.ofReal b < exitPlus M z) :
    IsGeodesicOn M (Set.Ioo a b) (fun t => rawFlow M t z) := by
  obtain ⟨_, _, γ, hγ0, hγ⟩ := validGeod_of_lt_exit M hne ha hb ha_lt hb_lt
  have heq : ∀ t ∈ Set.Ioo a b, rawFlow M t z = γ t :=
    fun t ht => rawFlow_eq_of_isGeodesicOn M ha hb hγ0 hγ ht
  intro t₀ ht₀ c hc h₀
  have h₀' : (utProj M (γ t₀)).1 ∈ c.source := by
    have h1 := heq t₀ ht₀; change (utProj M (rawFlow M t₀ z)).1 ∈ c.source at h₀; rwa [h1] at h₀
  obtain ⟨δ, hδ, hsub, hline⟩ := hγ t₀ ht₀ c hc h₀'
  refine ⟨δ, hδ, hsub, fun t ht => ?_⟩
  obtain ⟨ht_c, hpos, hvel⟩ := hline t ht
  have hsub_0 : (⟨rawFlow M t₀ z, h₀⟩ : { z : UnitTangent M // (utProj M z).1 ∈ c.source }) =
      ⟨γ t₀, h₀'⟩ := Subtype.ext (heq t₀ ht₀)
  have hsub_t : (⟨rawFlow M t z, by rwa [heq t (hsub ht)]⟩ :
      { z : UnitTangent M // (utProj M z).1 ∈ c.source }) = ⟨γ t, ht_c⟩ :=
    Subtype.ext (heq t (hsub ht))
  refine ⟨by dsimp only; rwa [heq t (hsub ht)], ?_, ?_⟩
  · dsimp only
    rw [hsub_0, heq t (hsub ht), heq t₀ ht₀, hpos]
  · dsimp only
    rw [hsub_t, hsub_0, hvel]

private lemma rawFlow_add_and_exit (hne : FlatBounds M) {z : UnitTangent M} {s : ℝ}
    (hs0 : 0 ≤ s) (hs : ENNReal.ofReal s < exitPlus M z) :
    exitPlus M (rawFlow M s z) + ENNReal.ofReal s = exitPlus M z ∧
    exitMinus M (rawFlow M s z) = exitMinus M z + ENNReal.ofReal s ∧
    (∀ t : ℝ, InGeodDom M (rawFlow M s z) t →
      InGeodDom M z (s + t) ∧ rawFlow M t (rawFlow M s z) = rawFlow M (s + t) z) := by
  obtain ⟨a₀, b₀, _, hsb₀, ha₀, hb₀, γ₀, hγ₀0, hγ₀⟩ :=
    exists_validGeod_of_inGeodDom M hne ⟨fun _ => hs, fun h => by
      have : s = 0 := le_antisymm h hs0; rw [this, neg_zero, ENNReal.ofReal_zero]; exact exitMinus_pos M hne z⟩
  have hraw_s : rawFlow M s z = γ₀ s := rawFlow_eq_of_isGeodesicOn M ha₀ hb₀ hγ₀0 hγ₀ ⟨lt_of_lt_of_le ha₀ hs0, hsb₀⟩
  have hvalid_shift_fwd : ∀ a b : ℝ, ValidGeod M z a b → s < b →
      ValidGeod M (rawFlow M s z) (a - s) (b - s) := by
    intro a b ⟨ha, hb, γ, hγ0, hγ⟩ hsb
    have hraw_eq : rawFlow M s z = γ s :=
      rawFlow_eq_of_isGeodesicOn M ha hb hγ0 hγ ⟨lt_of_lt_of_le ha hs0, hsb⟩
    refine ⟨by linarith, by linarith, fun t => γ (t + s), by simpa using hraw_eq.symm, ?_⟩
    have hsh := hγ.shift s
    have hpre : (fun t => t + s) ⁻¹' Set.Ioo a b = Set.Ioo (a - s) (b - s) := by
      ext t; simp only [Set.mem_preimage, Set.mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    rwa [hpre] at hsh
  have hvalid_shift_bwd : ∀ a b : ℝ, ValidGeod M (rawFlow M s z) a b →
      ValidGeod M z (min a₀ (a + s)) (max b₀ (b + s)) := by
    intro a b ⟨ha, hb, γ, hγ0, hγ⟩
    have hsh := hγ.shift (-s)
    have hpre : (fun t => t + -s) ⁻¹' Set.Ioo a b = Set.Ioo (a + s) (b + s) := by
      ext t; simp only [Set.mem_preimage, Set.mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [hpre] at hsh
    have hglue := hγ₀.glue hsh ⟨lt_of_lt_of_le ha₀ hs0, hsb₀⟩
      ⟨by linarith, by linarith⟩ (by simpa [hraw_s] using hγ0.symm)
    refine ⟨lt_of_le_of_lt (min_le_left _ _) ha₀, lt_of_lt_of_le hb₀ (le_max_left _ _), _,
      by simp [ha₀, hb₀, hγ₀0], hglue⟩
  have hexitP : exitPlus M (rawFlow M s z) + ENNReal.ofReal s = exitPlus M z := by
    apply le_antisymm
    · unfold exitPlus
      rw [ENNReal.iSup_add]
      refine iSup_le fun b => ?_
      by_cases hb_ex : ∃ a < 0, ValidGeod M (rawFlow M s z) a b
      · have : Nonempty (∃ a < 0, ValidGeod M (rawFlow M s z) a b) := ⟨hb_ex⟩
        rw [ENNReal.iSup_add]
        refine iSup_le fun ⟨a, _, hv⟩ => ?_
        have hv' := hvalid_shift_bwd a b hv
        calc ENNReal.ofReal b + ENNReal.ofReal s
            = ENNReal.ofReal (b + s) := (ENNReal.ofReal_add hv.2.1.le hs0).symm
          _ ≤ ENNReal.ofReal (max b₀ (b + s)) := ENNReal.ofReal_le_ofReal (le_max_right _ _)
          _ ≤ exitPlus M z := exitPlus_ge_of_valid M hv'
      · simp only [hb_ex, iSup_false, bot_eq_zero, zero_add]
        exact hs.le
    · refine iSup₂_le fun b ⟨a, _, hv⟩ => ?_
      by_cases hsb : s < b
      · have hv' := hvalid_shift_fwd a b hv hsb
        calc ENNReal.ofReal b = ENNReal.ofReal ((b - s) + s) := by ring_nf
          _ = ENNReal.ofReal (b - s) + ENNReal.ofReal s := ENNReal.ofReal_add (by linarith) hs0
          _ ≤ exitPlus M (rawFlow M s z) + ENNReal.ofReal s := by
              gcongr; exact exitPlus_ge_of_valid M hv'
      · push Not at hsb
        exact (ENNReal.ofReal_le_ofReal hsb).trans le_add_self
  have hexitM : exitMinus M (rawFlow M s z) = exitMinus M z + ENNReal.ofReal s := by
    apply le_antisymm
    · refine iSup₂_le fun a ⟨b, _, hv⟩ => ?_
      have hv' := hvalid_shift_bwd a b hv
      by_cases has : a + s < 0
      · have hle : ENNReal.ofReal (-(a + s)) ≤ exitMinus M z :=
          (ENNReal.ofReal_le_ofReal (by linarith [min_le_right a₀ (a + s)])).trans (exitMinus_ge_of_valid M hv')
        calc ENNReal.ofReal (-a) = ENNReal.ofReal (-(a + s) + s) := by ring_nf
          _ = ENNReal.ofReal (-(a + s)) + ENNReal.ofReal s := ENNReal.ofReal_add (by linarith) hs0
          _ ≤ exitMinus M z + ENNReal.ofReal s := by gcongr
      · push Not at has
        exact (ENNReal.ofReal_le_ofReal (by linarith)).trans le_add_self
    · unfold exitMinus
      rw [ENNReal.iSup_add]
      refine iSup_le fun a => ?_
      by_cases ha_ex : ∃ b > 0, ValidGeod M z a b
      · have : Nonempty (∃ b > 0, ValidGeod M z a b) := ⟨ha_ex⟩
        rw [ENNReal.iSup_add]
        refine iSup_le fun ⟨b, _, hv⟩ => ?_
        have hglue := hv.2.2.choose_spec.2.glue hγ₀ ⟨hv.1, hv.2.1⟩ ⟨ha₀, hb₀⟩
          (hv.2.2.choose_spec.1.trans hγ₀0.symm)
        have hv_big : ValidGeod M z (min a a₀) (max b b₀) :=
          ⟨lt_of_le_of_lt (min_le_left _ _) hv.1, lt_of_lt_of_le hb₀ (le_max_right _ _), _,
            by simp [hv.1, hv.2.1, hv.2.2.choose_spec.1], hglue⟩
        have hv' := hvalid_shift_fwd (min a a₀) (max b b₀) hv_big (lt_of_lt_of_le hsb₀ (le_max_right _ _))
        calc ENNReal.ofReal (-a) + ENNReal.ofReal s
            = ENNReal.ofReal (-a + s) := (ENNReal.ofReal_add (by linarith [hv.1]) hs0).symm
          _ ≤ ENNReal.ofReal (-(min a a₀ - s)) := ENNReal.ofReal_le_ofReal (by linarith [min_le_left a a₀])
          _ ≤ exitMinus M (rawFlow M s z) := exitMinus_ge_of_valid M hv'
      · simp only [ha_ex, iSup_false, bot_eq_zero, zero_add]
        have hv' := hvalid_shift_fwd a₀ b₀ ⟨ha₀, hb₀, γ₀, hγ₀0, hγ₀⟩ hsb₀
        exact (ENNReal.ofReal_le_ofReal (by linarith)).trans (exitMinus_ge_of_valid M hv')
  refine ⟨hexitP, hexitM, fun t ht => ?_⟩
  obtain ⟨a, b, hat, htb, hv⟩ := exists_validGeod_of_inGeodDom M hne ht
  have hv_z := hvalid_shift_bwd a b hv
  obtain ⟨ha', hb', γ, hγ0, hγ⟩ := hv_z
  have hst_mem : s + t ∈ Set.Ioo (min a₀ (a + s)) (max b₀ (b + s)) :=
    ⟨lt_of_le_of_lt (min_le_right _ _) (by linarith), lt_of_lt_of_le (by linarith) (le_max_right _ _)⟩
  refine ⟨⟨fun hst0 => lt_of_lt_of_le (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hst0 hst_mem.2) |>.mpr hst_mem.2)
      (exitPlus_ge_of_valid M ⟨ha', hb', γ, hγ0, hγ⟩),
    fun hst0 => lt_of_lt_of_le (ENNReal.ofReal_lt_ofReal_iff (by linarith [hst_mem.1]) |>.mpr (by linarith [hst_mem.1]))
      (exitMinus_ge_of_valid M ⟨ha', hb', γ, hγ0, hγ⟩)⟩, ?_⟩
  rw [rawFlow_eq_of_isGeodesicOn M ha' hb' hγ0 hγ hst_mem]
  have hsh := hγ.shift s
  have hpre : (fun u => u + s) ⁻¹' Set.Ioo (min a₀ (a + s)) (max b₀ (b + s)) =
      Set.Ioo (min a₀ (a + s) - s) (max b₀ (b + s) - s) := by
    ext u; simp only [Set.mem_preimage, Set.mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [hpre] at hsh
  have hs_in : s ∈ Set.Ioo (min a₀ (a + s)) (max b₀ (b + s)) :=
    ⟨lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le ha₀ hs0), lt_of_lt_of_le hsb₀ (le_max_left _ _)⟩
  have hγ_s : γ s = rawFlow M s z := (rawFlow_eq_of_isGeodesicOn M ha' hb' hγ0 hγ hs_in).symm
  rw [rawFlow_eq_of_isGeodesicOn M (by linarith [hs_in.1]) (by linarith [hs_in.2])
    (by simpa using hγ_s) hsh ⟨by linarith [hst_mem.1], by linarith [hst_mem.2]⟩]
  congr 1; ring

private lemma exitPlus_approach_sigma (hne : FlatBounds M) (z : UnitTangent M)
    (hlt : exitPlus M z < ⊤) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℝ, 0 ≤ t ∧ ENNReal.ofReal t < exitPlus M z ∧
      distToSigma M (utProj M (rawFlow M t z)) ≤ δ := by
  obtain ⟨_, _, ⟨c₀, hc₀_pos, _hc₀_le, hballs⟩⟩ := id hne
  by_contra hno
  push Not at hno
  set T : ℝ := (exitPlus M z).toReal
  have hT_pos : 0 < T := ENNReal.toReal_pos (exitPlus_pos M hne z).ne' hlt.ne
  have hT_eq : ENNReal.ofReal T = exitPlus M z := ENNReal.ofReal_toReal hlt.ne
  set t₁ : ℝ := max 0 (T - c₀ * δ / 2)
  have ht₁0 : 0 ≤ t₁ := le_max_left _ _
  have ht₁_lt : t₁ < T := max_lt hT_pos (by linarith [mul_pos hc₀_pos hδ])
  have ht₁_exit : ENNReal.ofReal t₁ < exitPlus M z := by
    rw [← hT_eq]; exact (ENNReal.ofReal_lt_ofReal_iff hT_pos).mpr ht₁_lt
  have hr_gt : δ < distToSigma M (utProj M (rawFlow M t₁ z)) := hno t₁ ht₁0 ht₁_exit
  have hR_gt : c₀ * δ < c₀ * distToSigma M (utProj M (rawFlow M t₁ z)) :=
    mul_lt_mul_of_pos_left hr_gt hc₀_pos
  -- Build geodesic at `z₁ = rawFlow M t₁ z` of length `c₀ * distToSigma z₁ > c₀ * δ`:
  set z₁ := rawFlow M t₁ z
  obtain ⟨hsub, φ₁, hφ₁_0, hφ₁_isom⟩ := hballs (utProj M z₁).1 (utProj M z₁).2
  have hR₁_pos : 0 < c₀ * distToSigma M (utProj M z₁) := lt_trans (mul_pos hc₀_pos hδ) hR_gt
  have hz₁_b : (utProj M z₁).1 ∈ Metric.ball (utProj M z₁).1 (c₀ * distToSigma M (utProj M z₁)) :=
    Metric.mem_ball_self hR₁_pos
  set yu := utBallEquiv M hR₁_pos hsub φ₁ hφ₁_isom ⟨z₁, hz₁_b⟩
  have hstay : ∀ u ∈ Set.Ioo (-(c₀ * distToSigma M (utProj M z₁))) (c₀ * distToSigma M (utProj M z₁)),
      yu.1.1 + u • yu.2.1 ∈ Metric.ball (0 : EuclideanVec d) (c₀ * distToSigma M (utProj M z₁)) := by
    intro u hu
    have hy0 : yu.1 = ⟨0, Metric.mem_ball_self hR₁_pos⟩ := hφ₁_0
    rw [hy0, Metric.mem_ball, dist_zero_right, zero_add, norm_smul, Real.norm_eq_abs,
      mem_sphere_zero_iff_norm.mp yu.2.2, mul_one]
    exact abs_lt.mpr hu
  have hv₁ : ValidGeod M z₁ (-(c₀ * distToSigma M (utProj M z₁))) (c₀ * distToSigma M (utProj M z₁)) := by
    refine ⟨neg_lt_zero.mpr hR₁_pos, hR₁_pos, _, ?_,
      ballGeod_isGeodesicOn M hR₁_pos hsub φ₁ hφ₁_isom hstay⟩
    have h0_mem : yu.1.1 + (0 : ℝ) • yu.2.1 ∈ Metric.ball (0 : EuclideanVec d) (c₀ * distToSigma M (utProj M z₁)) := by
      have hy0 : yu.1 = ⟨0, Metric.mem_ball_self hR₁_pos⟩ := hφ₁_0
      rw [zero_smul, add_zero, hy0]; exact Metric.mem_ball_self hR₁_pos
    simp only [h0_mem, ↓reduceDIte]
    have hpair : (⟨yu.1.1 + (0 : ℝ) • yu.2.1, h0_mem⟩, yu.2) = yu := Prod.ext (Subtype.ext (by simp)) rfl
    rw [hpair]
    change ((utBallEquiv M hR₁_pos hsub φ₁ hφ₁_isom).symm
      (utBallEquiv M hR₁_pos hsub φ₁ hφ₁_isom ⟨z₁, hz₁_b⟩)).1 = z₁
    simp
  have hexit_z₁ : ENNReal.ofReal (c₀ * distToSigma M (utProj M z₁)) ≤ exitPlus M z₁ :=
    exitPlus_ge_of_valid M hv₁
  have hadd := (rawFlow_add_and_exit M hne ht₁0 ht₁_exit).1
  have hgt_T : exitPlus M z < ENNReal.ofReal (c₀ * distToSigma M (utProj M z₁)) + ENNReal.ofReal t₁ := by
    rw [← hT_eq, ← ENNReal.ofReal_add hR₁_pos.le ht₁0]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by
      have : T - c₀ * δ / 2 ≤ t₁ := le_max_right _ _
      linarith)
  have hle_T : ENNReal.ofReal (c₀ * distToSigma M (utProj M z₁)) + ENNReal.ofReal t₁ ≤ exitPlus M z := by
    rw [← hadd]; gcongr
  exact not_lt_of_ge hle_T hgt_T

/-! ### Stage 3.5: Measure Preservation of `rawFlow` and Full-Measure Regular Set `ℛ` -/

private lemma measurePreserving_shear {d : ℕ} [NeZero d] (s : ℝ) :
    MeasurePreserving
      (fun p : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 => (p.1 + s • p.2.1, p.2))
      ((volume : Measure (EuclideanVec d)).prod (sphereProbMeasure d))
      ((volume : Measure (EuclideanVec d)).prod (sphereProbMeasure d)) := by
  let f : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 →
      EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 :=
    fun p => (p.1 + s • p.2.1, p.2)
  have hf_meas : Measurable f :=
    (continuous_fst.add ((continuous_const (y := s)).smul (continuous_subtypeVal.comp continuous_snd))).prodMk
      continuous_snd |>.measurable
  refine ⟨hf_meas, ?_⟩
  ext A hA
  rw [Measure.map_apply hf_meas hA, Measure.prod_apply_symm (hf_meas hA), Measure.prod_apply_symm hA]
  refine lintegral_congr fun u => ?_
  have hsec : (fun y : EuclideanVec d => (y, u)) ⁻¹' (f ⁻¹' A) =
      (fun y : EuclideanVec d => y + s • u.1) ⁻¹' ((fun y : EuclideanVec d => (y, u)) ⁻¹' A) := rfl
  rw [hsec]
  exact measure_preimage_add_right volume (s • u.1) _

private lemma rawFlow_short_props (hne : FlatBounds M) (c₀ : ℝ) (hc₀_pos : 0 < c₀)
    (hballs : ∀ (x : M.core.Carrier) (hx : x ∉ M.core.Sigma),
      HasGlobalEuclideanBall d M.core.Sigma x (c₀ * regularScale x M.core.Sigma)
        (mul_pos hc₀_pos (distToSigma_pos M hne ⟨x, hx⟩)))
    (z₀ : UnitTangent M) {s : ℝ} (hs : |s| < c₀ * distToSigma M (utProj M z₀) / 4) :
    ∃ U : Set (UnitTangent M), IsOpen U ∧ z₀ ∈ U ∧
      (∀ z ∈ U, ENNReal.ofReal |s| < exitPlus M z ∧ ENNReal.ofReal |s| < exitMinus M z) ∧
      ContinuousOn (rawFlow M s) U ∧
      ∀ S ⊆ U, MeasurableSet S →
        MeasurableSet (rawFlow M s '' S) ∧ liouvilleUnnorm M (rawFlow M s '' S) = liouvilleUnnorm M S := by
  have : NeZero d := ⟨by omega⟩
  set x₀ := utProj M z₀
  set R₀ := c₀ * distToSigma M x₀
  have hR₀_pos : 0 < R₀ := mul_pos hc₀_pos (distToSigma_pos M hne x₀)
  obtain ⟨hsub, φ₀, hφ₀_0, hφ₀_isom⟩ := hballs x₀.1 x₀.2
  let U : Set (UnitTangent M) := { z | dist (utProj M z).1 x₀.1 < R₀ / 4 }
  have hU_open : IsOpen U :=
    Metric.isOpen_ball.preimage (continuous_subtypeVal.comp (continuous_utProj M))
  have hz₀_U : z₀ ∈ U := by change dist x₀.1 x₀.1 < R₀ / 4; rw [dist_self]; positivity
  have hU_sub : U ⊆ { z | (utProj M z).1 ∈ Metric.ball x₀.1 R₀ } := fun z hz => by
    change dist (utProj M z).1 x₀.1 < R₀
    linarith [show dist (utProj M z).1 x₀.1 < R₀ / 4 from hz]
  let embB := utBallEmbed M hR₀_pos hsub φ₀ hφ₀_isom
  have hembB_open : Topology.IsOpenEmbedding embB :=
    utBallEmbed_isOpenEmbedding M hR₀_pos hsub φ₀ hφ₀_isom
  have hraw_formula : ∀ (z : UnitTangent M) (hz : z ∈ U),
      let yu := utBallEquiv M hR₀_pos hsub φ₀ hφ₀_isom ⟨z, hU_sub hz⟩
      ENNReal.ofReal |s| < exitPlus M z ∧ ENNReal.ofReal |s| < exitMinus M z ∧
      ∃ hmem : yu.1.1 + s • yu.2.1 ∈ Metric.ball (0 : EuclideanVec d) R₀,
        rawFlow M s z = embB (⟨yu.1.1 + s • yu.2.1, hmem⟩, yu.2) := by
    intro z hz
    dsimp only
    set yu := utBallEquiv M hR₀_pos hsub φ₀ hφ₀_isom ⟨z, hU_sub hz⟩
    have hy_norm : ‖yu.1.1‖ < R₀ / 4 := by
      have h1 := hφ₀_isom ⟨(utProj M z).1, hU_sub hz⟩ ⟨x₀.1, Metric.mem_ball_self hR₀_pos⟩
      rw [hφ₀_0, dist_zero_right] at h1
      change ‖(φ₀ ⟨(utProj M z).1, hU_sub hz⟩).1‖ < R₀ / 4
      rw [← h1]; exact hz
    have hstay : ∀ t ∈ Set.Ioo (-(R₀ / 2)) (R₀ / 2),
        yu.1.1 + t • yu.2.1 ∈ Metric.ball (0 : EuclideanVec d) R₀ := fun t ht => by
      rw [Metric.mem_ball, dist_zero_right]
      calc ‖yu.1.1 + t • yu.2.1‖ ≤ ‖yu.1.1‖ + ‖t • yu.2.1‖ := norm_add_le _ _
        _ = ‖yu.1.1‖ + |t| := by
            rw [norm_smul, Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp yu.2.2, mul_one]
        _ < R₀ / 4 + R₀ / 2 := add_lt_add hy_norm (abs_lt.mpr ht)
        _ < R₀ := by linarith
    have hgeod := ballGeod_isGeodesicOn M hR₀_pos hsub φ₀ hφ₀_isom hstay
    have h0_mem : yu.1.1 + (0 : ℝ) • yu.2.1 ∈ Metric.ball (0 : EuclideanVec d) R₀ :=
      hstay 0 ⟨by linarith, by linarith⟩
    have hγ0 : (if ht : yu.1.1 + (0 : ℝ) • yu.2.1 ∈ Metric.ball (0 : EuclideanVec d) R₀ then
        embB (⟨yu.1.1 + (0 : ℝ) • yu.2.1, ht⟩, yu.2) else embB (yu.1, yu.2)) = z := by
      simp only [h0_mem, ↓reduceDIte]
      have hpair : (⟨yu.1.1 + (0 : ℝ) • yu.2.1, h0_mem⟩, yu.2) = yu := Prod.ext (Subtype.ext (by simp)) rfl
      rw [hpair]
      change ((utBallEquiv M hR₀_pos hsub φ₀ hφ₀_isom).symm
        (utBallEquiv M hR₀_pos hsub φ₀ hφ₀_isom ⟨z, hU_sub hz⟩)).1 = z
      simp
    have hv : ValidGeod M z (-(R₀ / 2)) (R₀ / 2) := ⟨by linarith, by linarith, _, hγ0, hgeod⟩
    have hs_lt : |s| < R₀ / 2 := by linarith
    have hs_mem : s ∈ Set.Ioo (-(R₀ / 2)) (R₀ / 2) := abs_lt.mp hs_lt
    have hsm : yu.1.1 + s • yu.2.1 ∈ Metric.ball (0 : EuclideanVec d) R₀ := hstay s hs_mem
    have hR2_pos : 0 < R₀ / 2 := half_pos hR₀_pos
    refine ⟨lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hR2_pos).mpr hs_lt)
        (exitPlus_ge_of_valid M hv),
      lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
        (exitMinus_ge_of_valid M hv),
      hsm, ?_⟩
    rw [rawFlow_eq_of_isGeodesicOn M (by linarith) (by linarith) hγ0 hgeod hs_mem]
    simp only [hsm, ↓reduceDIte]; rfl
  refine ⟨U, hU_open, hz₀_U, fun z hz => ⟨(hraw_formula z hz).1, (hraw_formula z hz).2.1⟩, ?_, ?_⟩
  · -- Continuity of `rawFlow M s` on `U`
    rw [continuousOn_iff_continuous_domRestrict]
    obtain ⟨hcont_to, _⟩ := utBallEquiv_isHomeomorph M hR₀_pos hsub φ₀ hφ₀_isom
    let g : U → Metric.ball (0 : EuclideanVec d) R₀ × Metric.sphere (0 : EuclideanVec d) 1 := fun z =>
      let yu := utBallEquiv M hR₀_pos hsub φ₀ hφ₀_isom ⟨z.1, hU_sub z.2⟩
      (⟨yu.1.1 + s • yu.2.1, (hraw_formula z.1 z.2).2.2.choose⟩, yu.2)
    have htoU : Continuous (fun z : U => utBallEquiv M hR₀_pos hsub φ₀ hφ₀_isom ⟨z.1, hU_sub z.2⟩) :=
      hcont_to.comp (Continuous.subtype_mk continuous_subtypeVal _)
    have hg_cont : Continuous g :=
      (Continuous.subtype_mk ((continuous_subtypeVal.comp (continuous_fst.comp htoU)).add
        ((continuous_const (y := s)).smul (continuous_subtypeVal.comp (continuous_snd.comp htoU)))) _).prodMk
        (continuous_snd.comp htoU)
    exact (hembB_open.continuous.comp hg_cont).congr fun z => by
      simp only [Function.comp_apply, Set.domRestrict_apply, g]
      exact (hraw_formula z.1 z.2).2.2.choose_spec.symm
  · -- Measurability & Liouville measure preservation on measurable subsets `S ⊆ U`
    intro S hSU hS_meas
    let liftB : Metric.ball (0 : EuclideanVec d) R₀ × Metric.sphere (0 : EuclideanVec d) 1 →
        EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 :=
      Prod.map (Subtype.val : Metric.ball (0 : EuclideanVec d) R₀ → EuclideanVec d) id
    have hliftB_emb : MeasurableEmbedding liftB :=
      (MeasurableEmbedding.subtypeVal Metric.isOpen_ball.measurableSet).prodMap MeasurableEmbedding.id
    let shearS : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 →
        EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 := fun p => (p.1 + s • p.2.1, p.2)
    let shearNeg : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 →
        EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 := fun p => (p.1 + (-s) • p.2.1, p.2)
    have hsh_left : Function.LeftInverse shearNeg shearS := fun ⟨y, u⟩ => by
      simp [shearS, shearNeg, neg_smul]
    have hsh_right : Function.RightInverse shearNeg shearS := fun ⟨y, u⟩ => by
      simp [shearS, shearNeg, neg_smul]
    have hsh_homeo : Homeomorph (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1)
        (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1) :=
      { toFun := shearS
        invFun := shearNeg
        left_inv := hsh_left
        right_inv := hsh_right
        continuous_toFun := (continuous_fst.add ((continuous_const (y := s)).smul
          (continuous_subtypeVal.comp continuous_snd))).prodMk continuous_snd
        continuous_invFun := (continuous_fst.add ((continuous_const (y := -s)).smul
          (continuous_subtypeVal.comp continuous_snd))).prodMk continuous_snd }
    have him_sub : rawFlow M s '' S ⊆ { z | (utProj M z).1 ∈ Metric.ball x₀.1 R₀ } := by
      rintro _ ⟨z, hzS, rfl⟩
      obtain ⟨hmem, heq⟩ := (hraw_formula z (hSU hzS)).2.2
      rw [heq]; exact (φ₀.symm ⟨_, hmem⟩).2
    let A := liftB '' (embB ⁻¹' S)
    have hA_meas : MeasurableSet A :=
      hliftB_emb.measurableSet_image.mpr (hembB_open.measurableEmbedding.measurable hS_meas)
    have hpre_im : liftB '' (embB ⁻¹' (rawFlow M s '' S)) = shearNeg ⁻¹' A := by
      ext ⟨y, u⟩
      simp only [A, shearNeg, liftB, Set.mem_preimage, Set.mem_image, Prod.map_apply, id_eq,
        Prod.exists, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨y', hy'⟩, u', ⟨z, hzS, hz_eq⟩, rfl, rfl⟩
        obtain ⟨hmem, hraw⟩ := (hraw_formula z (hSU hzS)).2.2
        have heq_p : ((⟨(utBallEquiv M hR₀_pos hsub φ₀ hφ₀_isom ⟨z, hU_sub (hSU hzS)⟩).1.1 +
            s • (utBallEquiv M hR₀_pos hsub φ₀ hφ₀_isom ⟨z, hU_sub (hSU hzS)⟩).2.1, hmem⟩ :
              Metric.ball (0 : EuclideanVec d) R₀),
            (utBallEquiv M hR₀_pos hsub φ₀ hφ₀_isom ⟨z, hU_sub (hSU hzS)⟩).2) = (⟨y', hy'⟩, u') :=
          hembB_open.injective (hraw.symm.trans hz_eq)
        have hy_eq : (utBallEquiv M hR₀_pos hsub φ₀ hφ₀_isom ⟨z, hU_sub (hSU hzS)⟩).1.1 +
            s • (utBallEquiv M hR₀_pos hsub φ₀ hφ₀_isom ⟨z, hU_sub (hSU hzS)⟩).2.1 = y' :=
          congrArg (fun p => p.1.1) heq_p
        have hu_eq : (utBallEquiv M hR₀_pos hsub φ₀ hφ₀_isom ⟨z, hU_sub (hSU hzS)⟩).2 = u' :=
          congrArg Prod.snd heq_p
        refine ⟨(utBallEquiv M hR₀_pos hsub φ₀ hφ₀_isom ⟨z, hU_sub (hSU hzS)⟩).1, u', ?_, ?_, rfl⟩
        · rw [← hu_eq]
          have hinv : embB (utBallEquiv M hR₀_pos hsub φ₀ hφ₀_isom ⟨z, hU_sub (hSU hzS)⟩) = z := by
            change ((utBallEquiv M hR₀_pos hsub φ₀ hφ₀_isom).symm _).1 = z; simp
          rw [hinv]; exact hzS
        · change (utBallEquiv M hR₀_pos hsub φ₀ hφ₀_isom ⟨z, hU_sub (hSU hzS)⟩).1.1 = y' + (-s) • u'
          rw [← hy_eq, hu_eq, neg_smul]; abel
      · rintro ⟨⟨y₀, hy₀⟩, u₀, hmemS, hy_eq, rfl⟩
        set z := embB (⟨y₀, hy₀⟩, u₀)
        have hzU : z ∈ U := hSU hmemS
        obtain ⟨hmem, hraw⟩ := (hraw_formula z hzU).2.2
        have hpair : utBallEquiv M hR₀_pos hsub φ₀ hφ₀_isom ⟨z, hU_sub hzU⟩ = (⟨y₀, hy₀⟩, u₀) := by
          have hsub_z : (⟨z, hU_sub hzU⟩ : { z : UnitTangent M // (utProj M z).1 ∈ Metric.ball x₀.1 R₀ }) =
              (utBallEquiv M hR₀_pos hsub φ₀ hφ₀_isom).symm (⟨y₀, hy₀⟩, u₀) := Subtype.ext rfl
          rw [hsub_z, Equiv.apply_symm_apply]
        have hy_sum : y₀ + s • u₀.1 = y := by
          have h1 : y₀ = y + (-s) • u₀.1 := hy_eq
          rw [h1, neg_smul]; abel
        have hy_ball : y ∈ Metric.ball (0 : EuclideanVec d) R₀ := by
          rw [← hy_sum]
          have h1 : (utBallEquiv M hR₀_pos hsub φ₀ hφ₀_isom ⟨z, hU_sub hzU⟩).1.1 +
              s • (utBallEquiv M hR₀_pos hsub φ₀ hφ₀_isom ⟨z, hU_sub hzU⟩).2.1 = y₀ + s • u₀.1 := by
            rw [hpair]
          rwa [← h1]
        refine ⟨⟨y, hy_ball⟩, u₀, ⟨z, hmemS, ?_⟩, rfl, rfl⟩
        rw [hraw]
        have h2 : (utBallEquiv M hR₀_pos hsub φ₀ hφ₀_isom ⟨z, hU_sub hzU⟩).2 = u₀ :=
          congrArg Prod.snd hpair
        have h1 : (utBallEquiv M hR₀_pos hsub φ₀ hφ₀_isom ⟨z, hU_sub hzU⟩).1.1 +
            s • (utBallEquiv M hR₀_pos hsub φ₀ hφ₀_isom ⟨z, hU_sub hzU⟩).2.1 = y := by
          rw [hpair, hy_sum]
        exact congrArg embB (Prod.ext (Subtype.ext h1) h2)
    have him_meas : MeasurableSet (rawFlow M s '' S) := by
      have hpre_meas : MeasurableSet (embB ⁻¹' (rawFlow M s '' S)) := by
        rw [← hliftB_emb.measurableSet_image, hpre_im]
        have hsh_neg_meas : Measurable shearNeg :=
          ((continuous_fst.add ((continuous_const (y := -s)).smul
            (continuous_subtypeVal.comp continuous_snd))).prodMk continuous_snd).measurable
        exact hA_meas.preimage hsh_neg_meas
      have him_eq : rawFlow M s '' S = embB '' (embB ⁻¹' (rawFlow M s '' S)) := by
        ext z
        simp only [Set.mem_image, Set.mem_preimage]
        constructor
        · intro hz
          refine ⟨utBallEquiv M hR₀_pos hsub φ₀ hφ₀_isom ⟨z, him_sub hz⟩, ?_, ?_⟩
          · change embB _ ∈ rawFlow M s '' S
            have h1 : embB (utBallEquiv M hR₀_pos hsub φ₀ hφ₀_isom ⟨z, him_sub hz⟩) = z := by
              change ((utBallEquiv M hR₀_pos hsub φ₀ hφ₀_isom).symm _).1 = z; simp
            rwa [h1]
          · change ((utBallEquiv M hR₀_pos hsub φ₀ hφ₀_isom).symm _).1 = z; simp
        · rintro ⟨_, hmem, rfl⟩; exact hmem
      rw [him_eq]
      exact hembB_open.measurableEmbedding.measurableSet_image.mpr hpre_meas
    refine ⟨him_meas, ?_⟩
    rw [liouvilleUnnorm_utBall_apply M hR₀_pos hsub φ₀ hφ₀_isom him_meas him_sub,
      liouvilleUnnorm_utBall_apply M hR₀_pos hsub φ₀ hφ₀_isom hS_meas (hSU.trans hU_sub)]
    change ((volume : Measure (EuclideanVec d)).prod (sphereProbMeasure d))
      (liftB '' (embB ⁻¹' (rawFlow M s '' S))) =
      ((volume : Measure (EuclideanVec d)).prod (sphereProbMeasure d)) A
    rw [hpre_im]
    exact (measurePreserving_shear (-s)).measure_preimage hA_meas.nullMeasurableSet

private lemma rawFlow_long_props (hne : FlatBounds M) {s : ℝ} (hs : 0 ≤ s) :
    IsOpen { z : UnitTangent M | ENNReal.ofReal s < exitPlus M z } ∧
    ContinuousOn (rawFlow M s) { z : UnitTangent M | ENNReal.ofReal s < exitPlus M z } ∧
    ∀ z₀ : UnitTangent M, ENNReal.ofReal s < exitPlus M z₀ →
      ∃ V : Set (UnitTangent M), IsOpen V ∧ z₀ ∈ V ∧
        V ⊆ { z : UnitTangent M | ENNReal.ofReal s < exitPlus M z } ∧
        ∀ S ⊆ V, MeasurableSet S →
          MeasurableSet (rawFlow M s '' S) ∧ liouvilleUnnorm M (rawFlow M s '' S) = liouvilleUnnorm M S := by
  obtain ⟨_, _, ⟨c₀, hc₀_pos, _hc₀_le, hballs⟩⟩ := id hne
  have hpoint : ∀ z₀ : UnitTangent M, ENNReal.ofReal s < exitPlus M z₀ →
      ∃ V : Set (UnitTangent M), IsOpen V ∧ z₀ ∈ V ∧
        V ⊆ { z : UnitTangent M | ENNReal.ofReal s < exitPlus M z } ∧
        ContinuousOn (rawFlow M s) V ∧
        ∀ S ⊆ V, MeasurableSet S →
          MeasurableSet (rawFlow M s '' S) ∧ liouvilleUnnorm M (rawFlow M s '' S) = liouvilleUnnorm M S := by
    intro z₀ hz₀
    obtain ⟨a, b, _, hsb, ha, hb, γ, hγ0, hγ⟩ := exists_validGeod_of_inGeodDom M hne
      ⟨fun _ => hz₀, fun h => by
        have hs0 : s = 0 := le_antisymm h hs
        rw [hs0, neg_zero, ENNReal.ofReal_zero]; exact exitMinus_pos M hne z₀⟩
    have hcont_r : ContinuousOn (fun t => distToSigma M (utProj M (γ t))) (Set.Icc 0 s) :=
      ((continuous_regularScale_pt M.core.Sigma).comp
        (continuous_subtypeVal.comp (continuous_utProj M))).comp_continuousOn
        (hγ.continuousOn.mono fun t ht => ⟨lt_of_lt_of_le ha ht.1, lt_of_le_of_lt ht.2 hsb⟩)
    obtain ⟨tmin, htmin_mem, htmin_le⟩ :=
      isCompact_Icc.exists_isMinOn ⟨0, le_rfl, hs⟩ hcont_r
    set m := distToSigma M (utProj M (γ tmin))
    have hm_pos : 0 < m := distToSigma_pos M hne (utProj M (γ tmin))
    obtain ⟨N, hN⟩ := exists_nat_gt (8 * s / (c₀ * m))
    set n : ℕ := N + 1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    set h : ℝ := s / (n : ℝ)
    have hh_nn : 0 ≤ h := div_nonneg hs hn_pos.le
    have hh_lt : h < c₀ * m / 8 := by
      simp only [h]
      rw [div_lt_iff₀ hn_pos]
      have h1 : 8 * s < (N : ℝ) * (c₀ * m) := (div_lt_iff₀ (mul_pos hc₀_pos hm_pos)).mp hN
      have h2 : (N : ℝ) < (n : ℝ) := by simp only [n]; push_cast; linarith
      nlinarith [mul_pos hc₀_pos hm_pos]
    have hstep : ∀ k : ℕ, k ≤ n →
        ∃ V : Set (UnitTangent M), IsOpen V ∧ z₀ ∈ V ∧
          V ⊆ { z | ENNReal.ofReal ((k : ℝ) * h) < exitPlus M z } ∧
          ContinuousOn (rawFlow M ((k : ℝ) * h)) V ∧
          ∀ S ⊆ V, MeasurableSet S →
            MeasurableSet (rawFlow M ((k : ℝ) * h) '' S) ∧
            liouvilleUnnorm M (rawFlow M ((k : ℝ) * h) '' S) = liouvilleUnnorm M S := by
      intro k hk
      induction k with
      | zero =>
        refine ⟨Set.univ, isOpen_univ, trivial, fun z _ => by
          simpa using exitPlus_pos M hne z, ?_, ?_⟩
        · have heq : rawFlow M ((0 : ℕ) * h) = id := by
            ext z; simpa using rawFlow_zero M hne z
          rw [heq]; exact continuousOn_id
        · intro S _ hS
          have heq : rawFlow M ((0 : ℕ) * h) = id := by
            ext z; simpa using rawFlow_zero M hne z
          rw [heq, Set.image_id]; exact ⟨hS, rfl⟩
      | succ k ih =>
        obtain ⟨Vk, hVk_open, hz₀_Vk, hVk_sub, hVk_cont, hVk_pres⟩ := ih (Nat.le_of_succ_le hk)
        have hkh_le_s : (k : ℝ) * h ≤ s := by
          simp only [h]
          have h1 : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.le_of_succ_le hk)
          calc (k : ℝ) * (s / (n : ℝ)) ≤ (n : ℝ) * (s / (n : ℝ)) :=
                mul_le_mul_of_nonneg_right h1 (div_nonneg hs hn_pos.le)
            _ = s := mul_div_cancel₀ s hn_pos.ne'
        have hkh_nn : 0 ≤ (k : ℝ) * h := mul_nonneg (Nat.cast_nonneg k) hh_nn
        set zk := rawFlow M ((k : ℝ) * h) z₀
        have hzk_eq : zk = γ ((k : ℝ) * h) :=
          rawFlow_eq_of_isGeodesicOn M ha hb hγ0 hγ ⟨lt_of_lt_of_le ha hkh_nn, lt_of_le_of_lt hkh_le_s hsb⟩
        have hzk_m : m ≤ distToSigma M (utProj M zk) := by
          rw [hzk_eq]; exact htmin_le ⟨hkh_nn, hkh_le_s⟩
        have hh_abs : |h| < c₀ * distToSigma M (utProj M zk) / 4 := by
          rw [abs_of_nonneg hh_nn]
          have : c₀ * m ≤ c₀ * distToSigma M (utProj M zk) := mul_le_mul_of_nonneg_left hzk_m hc₀_pos.le
          linarith
        obtain ⟨U, hU_open, hzk_U, hU_dom, hU_cont, hU_pres⟩ :=
          rawFlow_short_props M hne c₀ hc₀_pos hballs zk hh_abs
        let V := Vk ∩ rawFlow M ((k : ℝ) * h) ⁻¹' U
        have hV_open : IsOpen V := hVk_cont.isOpen_inter_preimage hVk_open hU_open
        have hz₀_V : z₀ ∈ V := ⟨hz₀_Vk, hzk_U⟩
        have hV_eq : ∀ z ∈ V,
            ENNReal.ofReal (((k + 1 : ℕ) : ℝ) * h) < exitPlus M z ∧
            rawFlow M (((k + 1 : ℕ) : ℝ) * h) z = rawFlow M h (rawFlow M ((k : ℝ) * h) z) := by
          intro z ⟨hzVk, hzU⟩
          have hkh_exit : ENNReal.ofReal ((k : ℝ) * h) < exitPlus M z := hVk_sub hzVk
          have hh_exit : ENNReal.ofReal h < exitPlus M (rawFlow M ((k : ℝ) * h) z) := by
            have := (hU_dom _ hzU).1; rwa [abs_of_nonneg hh_nn] at this
          obtain ⟨hadd_exit, _, hadd_flow⟩ := rawFlow_add_and_exit M hne hkh_nn hkh_exit
          have hdom_h : InGeodDom M (rawFlow M ((k : ℝ) * h) z) h :=
            ⟨fun _ => hh_exit, fun hh0 => by
              have h0 : h = 0 := le_antisymm hh0 hh_nn
              rw [h0, neg_zero, ENNReal.ofReal_zero]; exact exitMinus_pos M hne _⟩
          have hsum_eq : (k : ℝ) * h + h = ((k + 1 : ℕ) : ℝ) * h := by push_cast; ring
          obtain ⟨hdom_sum, hflow_sum⟩ := hadd_flow h hdom_h
          rw [hsum_eq] at hdom_sum hflow_sum
          exact ⟨hdom_sum.1 (by positivity), hflow_sum.symm⟩
        refine ⟨V, hV_open, hz₀_V, fun z hz => (hV_eq z hz).1, ?_, ?_⟩
        · exact (hU_cont.comp (hVk_cont.mono Set.inter_subset_left)
            (fun _ hz => hz.2)).congr fun z hz => (hV_eq z hz).2
        · intro S hSV hS_meas
          have him_eq : rawFlow M (((k + 1 : ℕ) : ℝ) * h) '' S =
              rawFlow M h '' (rawFlow M ((k : ℝ) * h) '' S) := by
            ext w
            simp only [Set.mem_image]
            constructor
            · rintro ⟨z, hzS, rfl⟩
              exact ⟨rawFlow M ((k : ℝ) * h) z, ⟨z, hzS, rfl⟩, (hV_eq z (hSV hzS)).2.symm⟩
            · rintro ⟨_, ⟨z, hzS, rfl⟩, rfl⟩
              exact ⟨z, hzS, (hV_eq z (hSV hzS)).2⟩
          obtain ⟨hSk_meas, hSk_vol⟩ := hVk_pres S (hSV.trans Set.inter_subset_left) hS_meas
          have hSk_sub : rawFlow M ((k : ℝ) * h) '' S ⊆ U := by
            rintro _ ⟨z, hzS, rfl⟩; exact (hSV hzS).2
          obtain ⟨hS_im_meas, hS_im_vol⟩ := hU_pres _ hSk_sub hSk_meas
          rw [him_eq]
          exact ⟨hS_im_meas, hS_im_vol.trans hSk_vol⟩
    obtain ⟨V, hV_open, hz₀_V, hV_sub, hV_cont, hV_pres⟩ := hstep n le_rfl
    have hnh : (n : ℝ) * h = s := mul_div_cancel₀ s hn_pos.ne'
    rw [hnh] at hV_sub hV_cont hV_pres
    exact ⟨V, hV_open, hz₀_V, hV_sub, hV_cont, hV_pres⟩
  refine ⟨?_, ?_, fun z₀ hz₀ => ?_⟩
  · rw [isOpen_iff_mem_nhds]
    intro z₀ hz₀
    obtain ⟨V, hV_open, hz₀_V, hV_sub, _, _⟩ := hpoint z₀ hz₀
    exact Filter.mem_of_superset (hV_open.mem_nhds hz₀_V) hV_sub
  · intro z₀ hz₀
    obtain ⟨V, hV_open, hz₀_V, _, hV_cont, _⟩ := hpoint z₀ hz₀
    exact (hV_cont.continuousAt (hV_open.mem_nhds hz₀_V)).continuousWithinAt
  · obtain ⟨V, hV_open, hz₀_V, hV_sub, _, hV_pres⟩ := hpoint z₀ hz₀
    exact ⟨V, hV_open, hz₀_V, hV_sub, hV_pres⟩

private lemma liouvilleProb_rawFlow_le (hne : FlatBounds M) {s : ℝ} (hs : 0 ≤ s)
    {A : Set (UnitTangent M)} (hA : MeasurableSet A) :
    liouvilleProb M { z | ENNReal.ofReal s < exitPlus M z ∧ rawFlow M s z ∈ A } ≤
      liouvilleProb M A := by
  simp only [liouvilleProb, smul_apply, smul_eq_mul]
  refine mul_le_mul_right ?_ _
  let Ds : Set (UnitTangent M) := { z | ENNReal.ofReal s < exitPlus M z }
  obtain ⟨hDs_open, hDs_cont, hDs_loc⟩ := rawFlow_long_props M hne hs
  by_cases hDs_empty : Ds = ∅
  · have hsub : { z | ENNReal.ofReal s < exitPlus M z ∧ rawFlow M s z ∈ A } = ∅ :=
      Set.eq_empty_of_subset_empty (fun z hz => by
        have h1 : z ∈ Ds := hz.1; rw [hDs_empty] at h1; exact h1)
    rw [hsub, measure_empty]; exact bot_le
  · choose V_z hV_open hV_mem hV_sub hV_pres using fun z : Ds => hDs_loc z.1 z.2
    have hunion : (⋃ z : Ds, V_z z) = Ds := by
      ext w
      constructor
      · intro h; rcases Set.mem_iUnion.mp h with ⟨z, hz⟩; exact hV_sub z hz
      · intro hw; exact Set.mem_iUnion.mpr ⟨⟨w, hw⟩, hV_mem ⟨w, hw⟩⟩
    obtain ⟨I, hI_cnt, hI_eq⟩ := TopologicalSpace.isOpen_iUnion_countable V_z hV_open
    have hI_ne : I.Nonempty := by
      obtain ⟨z₀, hz₀⟩ := Set.ne_empty_iff_nonempty.mp hDs_empty
      have hmem : z₀ ∈ ⋃ z ∈ I, V_z z := by rw [hI_eq, hunion]; exact hz₀
      rcases Set.mem_iUnion₂.mp hmem with ⟨z, hzI, _⟩
      exact ⟨z, hzI⟩
    obtain ⟨seq, hseq⟩ := hI_cnt.exists_eq_range hI_ne
    have hseq_union : (⋃ n : ℕ, V_z (seq n)) = Ds := by
      calc (⋃ n : ℕ, V_z (seq n)) = ⋃ z ∈ I, V_z z := by rw [hseq, Set.biUnion_range]
        _ = ⋃ z : Ds, V_z z := hI_eq
        _ = Ds := hunion
    let W : ℕ → Set (UnitTangent M) := disjointed (fun n => V_z (seq n))
    have hW_meas : ∀ n, MeasurableSet (W n) :=
      MeasurableSet.disjointed fun n => (hV_open (seq n)).measurableSet
    have hW_disj : Pairwise (Function.onFun Disjoint W) :=
      disjoint_disjointed (fun n => V_z (seq n))
    have hW_union : (⋃ n, W n) = Ds := by rw [← hseq_union]; exact iUnion_disjointed
    have hW_sub : ∀ n, W n ⊆ V_z (seq n) := fun n => disjointed_subset _ n
    have hpre_meas : MeasurableSet (Ds ∩ rawFlow M s ⁻¹' A) := by
      have hcont_sub : Continuous (fun z : Ds => rawFlow M s z.1) :=
        continuousOn_iff_continuous_domRestrict.mp hDs_cont
      have hemb : MeasurableEmbedding (Subtype.val : Ds → UnitTangent M) :=
        MeasurableEmbedding.subtypeVal hDs_open.measurableSet
      have heq : Ds ∩ rawFlow M s ⁻¹' A = Subtype.val '' ((fun z : Ds => rawFlow M s z.1) ⁻¹' A) := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image, Subtype.exists,
          exists_and_right, exists_eq_right]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩
      rw [heq]
      exact hemb.measurableSet_image.mpr (hA.preimage hcont_sub.measurable)
    let Sn : ℕ → Set (UnitTangent M) := fun n => W n ∩ (Ds ∩ rawFlow M s ⁻¹' A)
    have hSn_meas : ∀ n, MeasurableSet (Sn n) := fun n => (hW_meas n).inter hpre_meas
    have hSn_disj : Pairwise (Function.onFun Disjoint Sn) := fun i j hij =>
      Set.disjoint_left.mpr fun z hzi hzj => Set.disjoint_left.mp (hW_disj hij) hzi.1 hzj.1
    have hSn_union : (⋃ n, Sn n) = { z | ENNReal.ofReal s < exitPlus M z ∧ rawFlow M s z ∈ A } := by
      rw [← Set.iUnion_inter, hW_union]
      ext z; simp [Ds]
    have hinj : Set.InjOn (rawFlow M s) Ds := by
      intro z₁ hz₁ z₂ hz₂ heq
      have hdom1 : InGeodDom M (rawFlow M s z₁) (-s) := by
        refine ⟨fun h => by
          have hs0 : s = 0 := le_antisymm (by linarith) hs
          rw [hs0, neg_zero, ENNReal.ofReal_zero]; exact exitPlus_pos M hne _,
          fun _ => ?_⟩
        rw [neg_neg, (rawFlow_add_and_exit M hne hs hz₁).2.1, add_comm]
        exact ENNReal.lt_add_right ENNReal.ofReal_ne_top (exitMinus_pos M hne z₁).ne'
      have hdom2 : InGeodDom M (rawFlow M s z₂) (-s) := by
        refine ⟨fun h => by
          have hs0 : s = 0 := le_antisymm (by linarith) hs
          rw [hs0, neg_zero, ENNReal.ofReal_zero]; exact exitPlus_pos M hne _,
          fun _ => ?_⟩
        rw [neg_neg, (rawFlow_add_and_exit M hne hs hz₂).2.1, add_comm]
        exact ENNReal.lt_add_right ENNReal.ofReal_ne_top (exitMinus_pos M hne z₂).ne'
      have h1 := ((rawFlow_add_and_exit M hne hs hz₁).2.2 (-s) hdom1).2
      have h2 := ((rawFlow_add_and_exit M hne hs hz₂).2.2 (-s) hdom2).2
      rw [add_neg_cancel, rawFlow_zero M hne z₁] at h1
      rw [add_neg_cancel, rawFlow_zero M hne z₂] at h2
      rw [← h1, ← h2, heq]
    have him_meas : ∀ n, MeasurableSet (rawFlow M s '' Sn n) := fun n =>
      (hV_pres (seq n) (Sn n) (Set.inter_subset_left.trans (hW_sub n)) (hSn_meas n)).1
    have him_disj : Pairwise (Function.onFun Disjoint fun n => rawFlow M s '' Sn n) := fun i j hij => by
      change Disjoint (rawFlow M s '' Sn i) (rawFlow M s '' Sn j)
      rw [Set.disjoint_left]
      rintro w ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, heq⟩
      have hzz : z₁ = z₂ := hinj hz₁.2.1 hz₂.2.1 heq.symm
      subst hzz
      exact Set.disjoint_left.mp (hSn_disj hij) hz₁ hz₂
    have him_sub : (⋃ n, rawFlow M s '' Sn n) ⊆ A := by
      rintro w hw
      rcases Set.mem_iUnion.mp hw with ⟨n, z, hz, rfl⟩
      exact hz.2.2
    calc liouvilleUnnorm M { z | ENNReal.ofReal s < exitPlus M z ∧ rawFlow M s z ∈ A }
        = liouvilleUnnorm M (⋃ n, Sn n) := by rw [hSn_union]
      _ = ∑' n, liouvilleUnnorm M (Sn n) := measure_iUnion hSn_disj hSn_meas
      _ = ∑' n, liouvilleUnnorm M (rawFlow M s '' Sn n) := tsum_congr fun n =>
          (hV_pres (seq n) (Sn n) (Set.inter_subset_left.trans (hW_sub n)) (hSn_meas n)).2.symm
      _ = liouvilleUnnorm M (⋃ n, rawFlow M s '' Sn n) := (measure_iUnion him_disj him_meas).symm
      _ ≤ liouvilleUnnorm M A := measure_mono him_sub

/-! ### Stage 3.6: Global Flow `geodFlow`, Strong Continuity of Koopman Group, and Assembly -/

private def regGeodSet : Set (UnitTangent M) :=
  { z | exitPlus M z = ⊤ ∧ exitMinus M z = ⊤ }

private lemma regGeodSet_meas (hne : FlatBounds M) :
    MeasurableSet (regGeodSet M) := by
  have hplus_eq : { z : UnitTangent M | exitPlus M z = ⊤ } =
      ⋂ n : ℕ, { z : UnitTangent M | ENNReal.ofReal (n : ℝ) < exitPlus M z } := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro h n; rw [h]; exact ENNReal.ofReal_lt_top
    · intro h
      by_contra hne_top
      obtain ⟨n, hn⟩ := exists_nat_gt (exitPlus M z).toReal
      have hlt := h n
      have hle : exitPlus M z ≤ ENNReal.ofReal (n : ℝ) := by
        rw [← ENNReal.ofReal_toReal hne_top]
        exact ENNReal.ofReal_le_ofReal hn.le
      exact not_lt_of_ge hle hlt
  have hplus_meas : MeasurableSet { z : UnitTangent M | exitPlus M z = ⊤ } := by
    rw [hplus_eq]
    exact MeasurableSet.iInter fun n =>
      (rawFlow_long_props M hne (Nat.cast_nonneg n)).1.measurableSet
  have hminus_eq : { z : UnitTangent M | exitMinus M z = ⊤ } =
      utFlip M ⁻¹' { z : UnitTangent M | exitPlus M z = ⊤ } := by
    ext z; simp [exitMinus_eq_exitPlus_flip]
  have hminus_meas : MeasurableSet { z : UnitTangent M | exitMinus M z = ⊤ } := by
    rw [hminus_eq]
    exact hplus_meas.preimage (continuous_utFlip M).measurable
  exact hplus_meas.inter hminus_meas

private lemma liouvilleProb_tube_le (hne : FlatBounds M) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t →
      liouvilleProb M { z | distToSigma M (utProj M z) ≤ t } ≤ ENNReal.ofReal (C * t ^ 2) := by
  obtain ⟨hvol_lt_top, ⟨C₁, hC₁_pos, hvol_tube⟩, _⟩ := id hne
  have hvol_pos : 0 < (M.core.vol Set.univ).toReal :=
    ENNReal.toReal_pos (vol_univ_pos M).ne' hvol_lt_top.ne
  refine ⟨C₁ / (M.core.vol Set.univ).toReal, div_pos hC₁_pos hvol_pos, fun t ht => ?_⟩
  rw [liouvilleProb, smul_apply, smul_eq_mul]
  have hB_meas : MeasurableSet { x : M.core.Carrier | regularScale x M.core.Sigma ≤ t } :=
    measurableSet_le (continuous_regularScale_pt M.core.Sigma).measurable measurable_const
  have hproj := liouvilleUnnorm_preimage_proj M hB_meas
  change (M.core.vol Set.univ)⁻¹ *
      liouvilleUnnorm M { z : UnitTangent M | (utProj M z).1 ∈ { x | regularScale x M.core.Sigma ≤ t } } ≤ _
  rw [hproj]
  have hdiff_eq : { x : M.core.Carrier | regularScale x M.core.Sigma ≤ t } \ M.core.Sigma =
      { x : M.core.Carrier | x ∉ M.core.Sigma ∧ regularScale x M.core.Sigma ≤ t } := by
    ext x; simp [and_comm]
  rw [hdiff_eq]
  calc (M.core.vol Set.univ)⁻¹ *
        M.core.vol { x : M.core.Carrier | x ∉ M.core.Sigma ∧ regularScale x M.core.Sigma ≤ t }
      ≤ (M.core.vol Set.univ)⁻¹ * ENNReal.ofReal (C₁ * t ^ 2) := mul_le_mul_right (hvol_tube t ht) _
    _ = ENNReal.ofReal ((M.core.vol Set.univ).toReal)⁻¹ * ENNReal.ofReal (C₁ * t ^ 2) := by
        rw [ENNReal.ofReal_inv_of_pos hvol_pos, ENNReal.ofReal_toReal hvol_lt_top.ne]
    _ = ENNReal.ofReal (((M.core.vol Set.univ).toReal)⁻¹ * (C₁ * t ^ 2)) :=
        (ENNReal.ofReal_mul (inv_nonneg.mpr hvol_pos.le)).symm
    _ = ENNReal.ofReal (C₁ / (M.core.vol Set.univ).toReal * t ^ 2) := by
        congr 1; ring

private lemma rawFlow_distToSigma_lip (hne : FlatBounds M) (z : UnitTangent M)
    {s t : ℝ} (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hs : ENNReal.ofReal s < exitPlus M z) (ht : ENNReal.ofReal t < exitPlus M z) :
    |distToSigma M (utProj M (rawFlow M s z)) - distToSigma M (utProj M (rawFlow M t z))| ≤ |s - t| := by
  obtain ⟨a, b, _, hmax_lt, ha, hb, γ, hγ0, hγ⟩ := exists_validGeod_of_inGeodDom M hne
    ⟨fun _ => max_lt hs ht |> fun hm => by rwa [← ENNReal.ofReal_max] at hm,
     fun h => by
       have h0 : max s t = 0 := le_antisymm h (le_max_of_le_left hs0)
       rw [h0, neg_zero, ENNReal.ofReal_zero]; exact exitMinus_pos M hne z⟩
  have hs_mem : s ∈ Set.Ioo a b := ⟨lt_of_lt_of_le ha hs0, lt_of_le_of_lt (le_max_left s t) hmax_lt⟩
  have ht_mem : t ∈ Set.Ioo a b := ⟨lt_of_lt_of_le ha ht0, lt_of_le_of_lt (le_max_right s t) hmax_lt⟩
  rw [rawFlow_eq_of_isGeodesicOn M ha hb hγ0 hγ hs_mem,
    rawFlow_eq_of_isGeodesicOn M ha hb hγ0 hγ ht_mem]
  rcases le_total s t with hst | hts
  · rw [abs_sub_comm, abs_sub_comm s t, abs_of_nonneg (sub_nonneg.mpr hst)]
    exact hγ.distToSigma_lip hst fun u hu => ⟨lt_of_lt_of_le hs_mem.1 hu.1, lt_of_le_of_lt hu.2 ht_mem.2⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr hts)]
    exact hγ.distToSigma_lip hts fun u hu => ⟨lt_of_lt_of_le ht_mem.1 hu.1, lt_of_le_of_lt hu.2 hs_mem.2⟩

private lemma liouvilleProb_regGeodSet_compl (hne : FlatBounds M) :
    liouvilleProb M (regGeodSet M)ᶜ = 0 := by
  obtain ⟨C, hC_pos, hvol⟩ := liouvilleProb_tube_le M hne
  have hr_meas : Measurable (fun z : UnitTangent M => distToSigma M (utProj M z)) :=
    ((continuous_regularScale_pt M.core.Sigma).comp
      (continuous_subtypeVal.comp (continuous_utProj M))).measurable
  have hplus_null : liouvilleProb M { z : UnitTangent M | exitPlus M z < ⊤ } = 0 :=
    finite_exit_time_measure_zero (liouvilleProb M) (fun z => distToSigma M (utProj M z))
      (exitPlus M) (rawFlow M) C hC_pos.le hr_meas
      (fun z s t hs0 ht0 hs ht => rawFlow_distToSigma_lip M hne z hs0 ht0 hs ht)
      hvol (fun s hs A hA => liouvilleProb_rawFlow_le M hne hs hA)
      (fun z h0 => absurd h0 (exitPlus_pos M hne z).ne')
      (fun z _ hlt δ hδ => exitPlus_approach_sigma M hne z hlt hδ)
  have hminus_null : liouvilleProb M { z : UnitTangent M | exitMinus M z < ⊤ } = 0 := by
    have heq : { z : UnitTangent M | exitMinus M z < ⊤ } =
        utFlip M ⁻¹' { z : UnitTangent M | exitPlus M z < ⊤ } := by
      ext z; simp [exitMinus_eq_exitPlus_flip]
    rw [heq]
    have hmeas : MeasurableSet { z : UnitTangent M | exitPlus M z < ⊤ } := by
      have heq2 : { z : UnitTangent M | exitPlus M z < ⊤ } = { z | exitPlus M z = ⊤ }ᶜ := by
        ext z; simp [lt_top_iff_ne_top]
      rw [heq2]
      have h1 : { z : UnitTangent M | exitPlus M z = ⊤ } =
          ⋂ n : ℕ, { z | ENNReal.ofReal (n : ℝ) < exitPlus M z } := by
        ext z; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        constructor
        · intro h n; rw [h]; exact ENNReal.ofReal_lt_top
        · intro h; by_contra hne_top
          obtain ⟨n, hn⟩ := exists_nat_gt (exitPlus M z).toReal
          exact not_lt_of_ge (by rw [← ENNReal.ofReal_toReal hne_top]; exact ENNReal.ofReal_le_ofReal hn.le) (h n)
      rw [h1]
      exact (MeasurableSet.iInter fun n =>
        (rawFlow_long_props M hne (Nat.cast_nonneg n)).1.measurableSet).compl
    rw [(measurePreserving_utFlip M).measure_preimage hmeas.nullMeasurableSet]
    exact hplus_null
  have hsub : (regGeodSet M)ᶜ ⊆
      { z : UnitTangent M | exitPlus M z < ⊤ } ∪ { z : UnitTangent M | exitMinus M z < ⊤ } := by
    intro z hz
    simp only [regGeodSet, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, lt_top_iff_ne_top] at hz ⊢
    exact hz
  refine measure_mono_null hsub ?_
  rw [measure_union_null_iff]
  exact ⟨hplus_null, hminus_null⟩

private noncomputable def geodFlow (t : ℝ) (z : UnitTangent M) : UnitTangent M :=
  if z ∈ regGeodSet M then rawFlow M t z else z

private lemma utFlip_mem_regGeodSet {z : UnitTangent M} :
    utFlip M z ∈ regGeodSet M ↔ z ∈ regGeodSet M := by
  simp only [regGeodSet, Set.mem_ofPred_eq, exitMinus_eq_exitPlus_flip, utFlip_utFlip, and_comm]

private lemma geodFlow_mem_regGeodSet (hne : FlatBounds M) (t : ℝ) {z : UnitTangent M}
    (hz : z ∈ regGeodSet M) : geodFlow M t z ∈ regGeodSet M := by
  simp only [geodFlow, hz, ↓reduceIte]
  rcases le_total 0 t with ht0 | ht0
  · have ht_lt : ENNReal.ofReal t < exitPlus M z := by rw [hz.1]; exact ENNReal.ofReal_lt_top
    obtain ⟨hP, hM, _⟩ := rawFlow_add_and_exit M hne ht0 ht_lt
    refine ⟨?_, ?_⟩
    · by_contra hne_top
      have hfin : exitPlus M (rawFlow M t z) + ENNReal.ofReal t < ⊤ :=
        ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hne_top, ENNReal.ofReal_lt_top⟩
      rw [hP, hz.1] at hfin
      exact lt_irrefl _ hfin
    · rw [hM, hz.2]; simp
  · have hnt0 : 0 ≤ -t := neg_nonneg.mpr ht0
    have hfz : utFlip M z ∈ regGeodSet M := utFlip_mem_regGeodSet M |>.mpr hz
    have hnt_lt : ENNReal.ofReal (-t) < exitPlus M (utFlip M z) := by
      rw [hfz.1]; exact ENNReal.ofReal_lt_top
    obtain ⟨hP, hM, _⟩ := rawFlow_add_and_exit M hne hnt0 hnt_lt
    have hraw_eq : rawFlow M t z = utFlip M (rawFlow M (-t) (utFlip M z)) := by
      have := rawFlow_neg_eq_flip M hne (-t) z; rwa [neg_neg] at this
    rw [hraw_eq, utFlip_mem_regGeodSet]
    refine ⟨?_, ?_⟩
    · by_contra hne_top
      have hfin : exitPlus M (rawFlow M (-t) (utFlip M z)) + ENNReal.ofReal (-t) < ⊤ :=
        ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hne_top, ENNReal.ofReal_lt_top⟩
      rw [hP, hfz.1] at hfin
      exact lt_irrefl _ hfin
    · rw [hM, hfz.2]; simp

private lemma geodFlow_preimage_regGeodSet (hne : FlatBounds M) (t : ℝ) :
    geodFlow M t ⁻¹' regGeodSet M = regGeodSet M := by
  ext z
  by_cases hz : z ∈ regGeodSet M
  · simp [hz, geodFlow_mem_regGeodSet M hne t hz]
  · simp [geodFlow, hz]

private lemma geodFlow_zero (hne : FlatBounds M) (z : UnitTangent M) :
    geodFlow M 0 z = z := by
  by_cases hz : z ∈ regGeodSet M
  · simp only [geodFlow, hz, ↓reduceIte]; exact rawFlow_zero M hne z
  · simp only [geodFlow, hz, ↓reduceIte]

private lemma geodFlow_add (hne : FlatBounds M) (s t : ℝ) (z : UnitTangent M) :
    geodFlow M (s + t) z = geodFlow M s (geodFlow M t z) := by
  by_cases hz : z ∈ regGeodSet M
  · have hzt : geodFlow M t z ∈ regGeodSet M := geodFlow_mem_regGeodSet M hne t hz
    simp only [geodFlow, hz, ↓reduceIte] at hzt ⊢
    simp only [hzt, ↓reduceIte]
    have hdom_all : ∀ w ∈ regGeodSet M, ∀ u : ℝ, InGeodDom M w u := fun w hw u =>
      ⟨fun _ => by rw [hw.1]; exact ENNReal.ofReal_lt_top,
       fun _ => by rw [hw.2]; exact ENNReal.ofReal_lt_top⟩
    rcases le_total 0 t with ht0 | ht0
    · have h1 := (rawFlow_add_and_exit M hne ht0 (by rw [hz.1]; exact ENNReal.ofReal_lt_top)).2.2
        s (hdom_all _ hzt s)
      rw [add_comm, h1.2]
    · -- Use `rawFlow_neg_eq_flip` to reduce to `-t ≥ 0`
      have hnt0 : 0 ≤ -t := neg_nonneg.mpr ht0
      have hfz : utFlip M z ∈ regGeodSet M := utFlip_mem_regGeodSet M |>.mpr hz
      have hraw_t : rawFlow M t z = utFlip M (rawFlow M (-t) (utFlip M z)) := by
        have := rawFlow_neg_eq_flip M hne (-t) z; rwa [neg_neg] at this
      have hraw_st : rawFlow M (s + t) z = utFlip M (rawFlow M (-(s + t)) (utFlip M z)) := by
        have := rawFlow_neg_eq_flip M hne (-(s + t)) z; rwa [neg_neg] at this
      have hraw_s : rawFlow M s (rawFlow M t z) =
          utFlip M (rawFlow M (-s) (rawFlow M (-t) (utFlip M z))) := by
        rw [hraw_t]
        have := rawFlow_neg_eq_flip M hne (-s) (utFlip M (rawFlow M (-t) (utFlip M z)))
        rwa [neg_neg, utFlip_utFlip] at this
      rw [hraw_st, hraw_s]
      congr 1
      have hfzt : rawFlow M (-t) (utFlip M z) ∈ regGeodSet M := by
        have := geodFlow_mem_regGeodSet M hne (-t) hfz
        simpa [geodFlow, hfz] using this
      have h1 := (rawFlow_add_and_exit M hne hnt0 (by rw [hfz.1]; exact ENNReal.ofReal_lt_top)).2.2
        (-s) (hdom_all _ hfzt (-s))
      rw [h1.2]; congr 1; ring
  · simp only [geodFlow, hz, ↓reduceIte]

private lemma geodFlow_flip (hne : FlatBounds M) (t : ℝ) (z : UnitTangent M) :
    geodFlow M (-t) z = utFlip M (geodFlow M t (utFlip M z)) := by
  by_cases hz : z ∈ regGeodSet M
  · have hfz : utFlip M z ∈ regGeodSet M := utFlip_mem_regGeodSet M |>.mpr hz
    simp only [geodFlow, hz, hfz, ↓reduceIte]
    exact rawFlow_neg_eq_flip M hne t z
  · have hfz : utFlip M z ∉ regGeodSet M := fun h => hz (utFlip_mem_regGeodSet M |>.mp h)
    simp only [geodFlow, hz, hfz, ↓reduceIte, utFlip_utFlip]

private lemma measurable_geodFlow (hne : FlatBounds M) (t : ℝ) :
    Measurable (geodFlow M t) := by
  have hnonneg : ∀ s : ℝ, 0 ≤ s → Measurable (geodFlow M s) := by
    intro s hs
    obtain ⟨hDs_open, hDs_cont, _⟩ := rawFlow_long_props M hne hs
    have hreg_sub : regGeodSet M ⊆ { z | ENNReal.ofReal s < exitPlus M z } :=
      fun z hz => by change ENNReal.ofReal s < exitPlus M z; rw [hz.1]; exact ENNReal.ofReal_lt_top
    have hcont_sub : Continuous (fun z : { z | ENNReal.ofReal s < exitPlus M z } => rawFlow M s z.1) :=
      continuousOn_iff_continuous_domRestrict.mp hDs_cont
    have hmeas_piece : Measurable (fun z : UnitTangent M =>
        if z ∈ regGeodSet M then rawFlow M s z else z) := by
      refine measurable_of_isOpen fun U hU => ?_
      have heq : (fun z : UnitTangent M => if z ∈ regGeodSet M then rawFlow M s z else z) ⁻¹' U =
          (regGeodSet M ∩ (Subtype.val '' ((fun z : { z | ENNReal.ofReal s < exitPlus M z } =>
            rawFlow M s z.1) ⁻¹' U))) ∪ ((regGeodSet M)ᶜ ∩ U) := by
        ext z
        by_cases hz : z ∈ regGeodSet M
        · simp only [Set.mem_preimage, hz, ↓reduceIte, Set.mem_union, Set.mem_inter_iff,
            Set.mem_compl_iff, not_true_eq_false, false_and, or_false, true_and, Set.mem_image,
            Subtype.exists]
          constructor
          · intro hmem; exact ⟨z, hreg_sub hz, hmem, rfl⟩
          · rintro ⟨w, _, hmem, rfl⟩; exact hmem
        · simp [hz]
      rw [heq]
      have hemb : MeasurableEmbedding
          (Subtype.val : { z | ENNReal.ofReal s < exitPlus M z } → UnitTangent M) :=
        MeasurableEmbedding.subtypeVal hDs_open.measurableSet
      exact ((regGeodSet_meas M hne).inter (hemb.measurableSet_image.mpr
        ((hU.preimage hcont_sub).measurableSet))).union
        ((regGeodSet_meas M hne).compl.inter hU.measurableSet)
    exact hmeas_piece
  rcases le_total 0 t with ht0 | ht0
  · exact hnonneg t ht0
  · have heq : geodFlow M t = utFlip M ∘ geodFlow M (-t) ∘ utFlip M := by
      ext z; have := geodFlow_flip M hne (-t) z; simpa [neg_neg] using this
    rw [heq]
    exact (continuous_utFlip M).measurable.comp
      ((hnonneg (-t) (neg_nonneg.mpr ht0)).comp (continuous_utFlip M).measurable)

private lemma measurePreserving_geodFlow (hne : FlatBounds M) (t : ℝ) :
    MeasurePreserving (geodFlow M t) (liouvilleProb M) (liouvilleProb M) := by
  have hle_nonneg : ∀ s : ℝ, 0 ≤ s → ∀ A : Set (UnitTangent M), MeasurableSet A →
      liouvilleProb M (geodFlow M s ⁻¹' A) ≤ liouvilleProb M A := by
    intro s hs A hA
    have hsub : geodFlow M s ⁻¹' A ⊆
        (regGeodSet M)ᶜ ∪ { z | ENNReal.ofReal s < exitPlus M z ∧ rawFlow M s z ∈ A } := by
      intro z hz
      by_cases hzr : z ∈ regGeodSet M
      · right
        refine ⟨by rw [hzr.1]; exact ENNReal.ofReal_lt_top, ?_⟩
        simpa [geodFlow, hzr] using hz
      · exact Or.inl hzr
    calc liouvilleProb M (geodFlow M s ⁻¹' A)
        ≤ liouvilleProb M ((regGeodSet M)ᶜ ∪
            { z | ENNReal.ofReal s < exitPlus M z ∧ rawFlow M s z ∈ A }) := measure_mono hsub
      _ ≤ liouvilleProb M (regGeodSet M)ᶜ +
            liouvilleProb M { z | ENNReal.ofReal s < exitPlus M z ∧ rawFlow M s z ∈ A } :=
          measure_union_le _ _
      _ = liouvilleProb M { z | ENNReal.ofReal s < exitPlus M z ∧ rawFlow M s z ∈ A } := by
          rw [liouvilleProb_regGeodSet_compl M hne, zero_add]
      _ ≤ liouvilleProb M A := liouvilleProb_rawFlow_le M hne hs hA
  have hle_all : ∀ s : ℝ, ∀ A : Set (UnitTangent M), MeasurableSet A →
      liouvilleProb M (geodFlow M s ⁻¹' A) ≤ liouvilleProb M A := by
    intro s A hA
    rcases le_total 0 s with hs0 | hs0
    · exact hle_nonneg s hs0 A hA
    · have hpre : geodFlow M s ⁻¹' A = utFlip M ⁻¹' (geodFlow M (-s) ⁻¹' (utFlip M ⁻¹' A)) := by
        ext z
        have h1 := geodFlow_flip M hne (-s) z
        simp only [neg_neg] at h1
        simp only [Set.mem_preimage, h1]
      rw [hpre]
      have hmeas1 : MeasurableSet (utFlip M ⁻¹' A) := hA.preimage (continuous_utFlip M).measurable
      have hmeas2 : MeasurableSet (geodFlow M (-s) ⁻¹' (utFlip M ⁻¹' A)) :=
        hmeas1.preimage (measurable_geodFlow M hne (-s))
      rw [(measurePreserving_utFlip M).measure_preimage hmeas2.nullMeasurableSet]
      calc liouvilleProb M (geodFlow M (-s) ⁻¹' (utFlip M ⁻¹' A))
          ≤ liouvilleProb M (utFlip M ⁻¹' A) := hle_nonneg (-s) (neg_nonneg.mpr hs0) _ hmeas1
        _ = liouvilleProb M A := (measurePreserving_utFlip M).measure_preimage hA.nullMeasurableSet
  refine ⟨measurable_geodFlow M hne t, ?_⟩
  ext A hA
  rw [Measure.map_apply (measurable_geodFlow M hne t) hA]
  apply le_antisymm (hle_all t A hA)
  have hpre_id : geodFlow M (-t) ⁻¹' (geodFlow M t ⁻¹' A) = A := by
    ext z
    simp only [Set.mem_preimage, ← geodFlow_add M hne t (-t) z, add_neg_cancel,
      geodFlow_zero M hne z]
  calc liouvilleProb M A = liouvilleProb M (geodFlow M (-t) ⁻¹' (geodFlow M t ⁻¹' A)) := by
        rw [hpre_id]
    _ ≤ liouvilleProb M (geodFlow M t ⁻¹' A) :=
        hle_all (-t) _ (hA.preimage (measurable_geodFlow M hne t))

private lemma stronglyContinuousKoopman_geodFlow (hne : FlatBounds M) :
    letI : IsProbabilityMeasure (liouvilleProb M) := isProbabilityMeasure_liouvilleProb M hne
    let Φ : MeasurePreservingFlow (UnitTangent M) (liouvilleProb M) :=
      { flow := geodFlow M
        measurable_flow := measurable_geodFlow M hne
        measurePreserving := measurePreserving_geodFlow M hne
        flow_zero := geodFlow_zero M hne
        flow_add := fun s t => .of_forall fun z => geodFlow_add M hne s t z }
    Φ.StronglyContinuousKoopman := by
  have : NeZero d := ⟨by omega⟩
  have : IsProbabilityMeasure (liouvilleProb M) := isProbabilityMeasure_liouvilleProb M hne
  let ν := liouvilleProb M
  let Φ : MeasurePreservingFlow (UnitTangent M) ν :=
    { flow := geodFlow M
      measurable_flow := measurable_geodFlow M hne
      measurePreserving := measurePreserving_geodFlow M hne
      flow_zero := geodFlow_zero M hne
      flow_add := fun s t => .of_forall fun z => geodFlow_add M hne s t z }
  -- Step 1: Submodule of functions continuous at `t = 0`
  let S : Submodule ℂ (Lp ℂ 2 ν) :=
    { carrier := { f | Tendsto (fun t : ℝ => Φ.koopmanOp t f) (𝓝 0) (𝓝 f) }
      zero_mem' := by simp
      add_mem' := fun {f g} hf hg => by
        change Tendsto (fun t : ℝ => Φ.koopmanOp t (f + g)) (𝓝 0) (𝓝 (f + g))
        simpa only [map_add] using hf.add hg
      smul_mem' := fun c {f} hf => by
        change Tendsto (fun t : ℝ => Φ.koopmanOp t (c • f)) (𝓝 0) (𝓝 (c • f))
        simpa only [map_smul] using (tendsto_const_nhds (x := c)).smul hf }
  have hS_closed : IsClosed (S : Set (Lp ℂ 2 ν)) := by
    rw [← isSeqClosed_iff_isClosed]
    intro u f hu huf
    change Tendsto (fun t : ℝ => Φ.koopmanOp t f) (𝓝 0) (𝓝 f)
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp huf (ε / 3) (by positivity)).exists
    have h1 : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), dist (Φ.koopmanOp t (u n)) (u n) < ε / 3 :=
      Metric.tendsto_nhds.mp (hu n) (ε / 3) (by positivity)
    filter_upwards [h1] with t ht
    have hisom : dist (Φ.koopmanOp t f) (Φ.koopmanOp t (u n)) = dist f (u n) := by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      exact (Φ.koopmanIsometry t).norm_map (f - u n)
    calc dist (Φ.koopmanOp t f) f
        ≤ dist (Φ.koopmanOp t f) (Φ.koopmanOp t (u n)) + dist (Φ.koopmanOp t (u n)) f :=
          dist_triangle _ _ _
      _ ≤ dist (Φ.koopmanOp t f) (Φ.koopmanOp t (u n)) +
            (dist (Φ.koopmanOp t (u n)) (u n) + dist (u n) f) :=
          add_le_add_right (dist_triangle _ _ _) _
      _ = dist (u n) f + dist (Φ.koopmanOp t (u n)) (u n) + dist (u n) f := by
          rw [hisom, dist_comm f (u n)]; ring
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  -- Step 2: Every bounded continuous function `g : UnitTangent M → ℂ` lies in `S`
  have hcont_mem_S : ∀ (g : UnitTangent M → ℂ) (hg : Continuous g) (C : ℝ) (hC : ∀ z, ‖g z‖ ≤ C),
      (MemLp.of_bound hg.aestronglyMeasurable C (.of_forall hC)).toLp g ∈ S := by
    intro g hg C hC
    let hg_mem : MemLp g 2 ν := MemLp.of_bound hg.aestronglyMeasurable C (.of_forall hC)
    let gLp : Lp ℂ 2 ν := hg_mem.toLp g
    change Tendsto (fun t : ℝ => Φ.koopmanOp t gLp) (𝓝 0) (𝓝 gLp)
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hnorm_sq : ∀ t : ℝ, ‖Φ.koopmanOp t gLp - gLp‖ ^ 2 = ∫ z, ‖g (Φ.flow t z) - g z‖ ^ 2 ∂ν := by
      intro t
      have hae : ((Φ.koopmanOp t gLp - gLp : Lp ℂ 2 ν) : UnitTangent M → ℂ) =ᵐ[ν]
          fun z => g (Φ.flow t z) - g z := by
        filter_upwards [Lp.coeFn_sub (Φ.koopmanOp t gLp) gLp,
          coeFn_koopmanOp Φ t gLp,
          (Φ.measurePreserving t).quasiMeasurePreserving.ae (MemLp.coeFn_toLp hg_mem),
          MemLp.coeFn_toLp hg_mem] with z h1 h2 h3 h4
        simp only [Pi.sub_apply] at h1
        rw [h1, h2, h3, h4]
      have hmem_sub : MemLp (fun z => g (Φ.flow t z) - g z) 2 ν :=
        (hg_mem.comp_measurePreserving (Φ.measurePreserving t)).sub hg_mem
      have hsq_eq : ‖Φ.koopmanOp t gLp - gLp‖ ^ 2 =
          (∫⁻ z, ‖((Φ.koopmanOp t gLp - gLp : Lp ℂ 2 ν) : UnitTangent M → ℂ) z‖ₑ ^ (2 : ℝ) ∂ν).toReal := by
        rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
          (Lp.aestronglyMeasurable _)]
        simp only [ENNReal.toReal_ofNat]
        rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
        norm_num
      rw [hsq_eq]
      have hlint_eq : ∫⁻ z, ‖((Φ.koopmanOp t gLp - gLp : Lp ℂ 2 ν) : UnitTangent M → ℂ) z‖ₑ ^ (2 : ℝ) ∂ν =
          ∫⁻ z, ENNReal.ofReal (‖g (Φ.flow t z) - g z‖ ^ 2) ∂ν := by
        refine lintegral_congr_ae ?_
        filter_upwards [hae] with z hz
        rw [hz, ← ofReal_norm, ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _)]
      rw [hlint_eq, ← integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => sq_nonneg _)
        (hmem_sub.aestronglyMeasurable.norm.pow 2)]
    have hC0 : 0 ≤ C := by
      obtain ⟨x₀, hx₀⟩ := M.core.isConnected_reg.nonempty
      obtain ⟨c, hc, hxc⟩ := M.oriented_atlas.1 x₀ hx₀
      let v₀ : Metric.sphere (0 : EuclideanVec d) 1 :=
        ⟨stdBasisVec ⟨0, by omega⟩, mem_sphere_zero_iff_norm.mpr (by
          have hsq : ‖stdBasisVec (N := d) ⟨0, by omega⟩‖ ^ 2 = 1 := by
            rw [← real_inner_self_eq_norm_sq]
            simp [stdBasisVec, EuclideanSpace.single]
          nlinarith [norm_nonneg (stdBasisVec (N := d) ⟨0, by omega⟩)])⟩
      exact (norm_nonneg (g (utMk M c hc ⟨x₀, hx₀⟩ hxc v₀))).trans (hC _)
    have htend_int : Tendsto (fun t : ℝ => ∫ z, ‖g (Φ.flow t z) - g z‖ ^ 2 ∂ν) (𝓝 0) (𝓝 0) := by
      have h0_int : (0 : ℝ) = ∫ _z : UnitTangent M, (0 : ℝ) ∂ν := by simp
      rw [h0_int]
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => (2 * C) ^ 2) ?_ ?_
        (integrable_const _) ?_
      · exact Filter.Eventually.of_forall fun t =>
          ((hg.measurable.comp (Φ.measurable_flow t)).sub hg.measurable).norm.pow_const 2
            |>.aestronglyMeasurable
      · exact Filter.Eventually.of_forall fun t => Filter.Eventually.of_forall fun z => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have h1 : ‖g (Φ.flow t z) - g z‖ ≤ 2 * C := by
            calc ‖g (Φ.flow t z) - g z‖ ≤ ‖g (Φ.flow t z)‖ + ‖g z‖ := norm_sub_le _ _
              _ ≤ C + C := add_le_add (hC _) (hC _)
              _ = 2 * C := by ring
          exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      · have hae_reg : ∀ᵐ z ∂ν, z ∈ regGeodSet M := by
          rw [ae_iff]; exact liouvilleProb_regGeodSet_compl M hne
        filter_upwards [hae_reg] with z hz
        have hcont_geod : ContinuousOn (fun t : ℝ => rawFlow M t z) (Set.Ioo (-1) 1) :=
          (rawFlow_isGeodesicOn_Ioo M hne (by norm_num) (by norm_num)
            (by rw [hz.2]; exact ENNReal.ofReal_lt_top)
            (by rw [hz.1]; exact ENNReal.ofReal_lt_top)).continuousOn
        have hcont0 : ContinuousAt (fun t : ℝ => Φ.flow t z) 0 := by
          have heq : (fun t : ℝ => Φ.flow t z) = fun t => rawFlow M t z := by
            ext t; simp [Φ, geodFlow, hz]
          rw [heq]
          exact hcont_geod.continuousAt (isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩)
        have htend_g : Tendsto (fun t : ℝ => g (Φ.flow t z)) (𝓝 0) (𝓝 (g z)) := by
          have h1 := (hg.continuousAt.comp hcont0).tendsto
          dsimp only [Function.comp_def] at h1
          rwa [Φ.flow_zero z] at h1
        simpa using (htend_g.sub (tendsto_const_nhds (x := g z))).norm.pow 2
    have hlt := Metric.tendsto_nhds.mp htend_int (ε ^ 2) (sq_pos_of_pos hε)
    filter_upwards [hlt] with t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at ht
    rw [dist_eq_norm]
    have hsq_lt : ‖Φ.koopmanOp t gLp - gLp‖ ^ 2 < ε ^ 2 := by rw [hnorm_sq t]; exact ht
    nlinarith [norm_nonneg (Φ.koopmanOp t gLp - gLp)]
  -- Helper: `‖indicatorConstLp 2 hA _ a‖ = (ν A).toReal ^ (1 / 2) * ‖a‖`
  have hnorm_ind : ∀ (A : Set (UnitTangent M)) (hA : MeasurableSet A) (a : ℂ),
      ‖indicatorConstLp 2 hA (measure_ne_top ν A) a‖ = (ν A).toReal ^ (1 / 2 : ℝ) * ‖a‖ := by
    intro A hA a
    rw [Lp.norm_def, eLpNorm_congr_ae indicatorConstLp_coeFn,
      eLpNorm_indicator_const hA.nullMeasurableSet (by norm_num) (by norm_num)]
    rw [ENNReal.toReal_mul, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg a),
      ENNReal.toReal_ofNat, ENNReal.toReal_rpow, mul_comm]
  -- Step 3: Every chart-supported indicator `indicatorConstLp 2 hB _ c` lies in `S`
  have hind_chart_mem_S : ∀ (c₀ : FlatChart M.core.Carrier M.core.Sigma d) (hc₀ : c₀ ∈ M.charts)
      (B : Set (UnitTangent M)) (hB : MeasurableSet B)
      (hB_sub : B ⊆ { z : UnitTangent M | (utProj M z).1 ∈ c₀.source }) (a : ℂ),
      indicatorConstLp 2 hB (measure_ne_top ν B) a ∈ S := by
    intro c₀ hc₀ B hB hB_sub a
    change indicatorConstLp 2 hB (measure_ne_top ν B) a ∈ (S : Set (Lp ℂ 2 ν))
    rw [← hS_closed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    by_cases ha0 : a = 0
    · refine ⟨0, S.zero_mem, ?_⟩
      subst ha0
      rw [dist_zero_right, hnorm_ind, norm_zero, mul_zero]; exact hε
    · have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
      have hvol_pos : 0 < (M.core.vol Set.univ).toReal :=
        ENNReal.toReal_pos (vol_univ_pos M).ne' (hne).1.ne
      set δ_real : ℝ := (ε / (2 * ‖a‖)) ^ 2 * (M.core.vol Set.univ).toReal / 4
      have hδ_pos : 0 < δ_real := by positivity
      set δ : ℝ≥0∞ := ENNReal.ofReal δ_real
      have hδ_ne0 : δ ≠ 0 := (ENNReal.ofReal_pos.mpr hδ_pos).ne'
      let μ := (volume : Measure (EuclideanVec d)).prod (sphereProbMeasure d)
      let liftC : c₀.target × Metric.sphere (0 : EuclideanVec d) 1 →
          EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 :=
        Prod.map (Subtype.val : c₀.target → EuclideanVec d) id
      have hliftC_emb : MeasurableEmbedding liftC :=
        (MeasurableEmbedding.subtypeVal c₀.isOpen_target.measurableSet).prodMap MeasurableEmbedding.id
      let B' := liftC '' (utCoordEmbed M c₀ hc₀ ⁻¹' B)
      have hB'_meas : MeasurableSet B' :=
        hliftC_emb.measurableSet_image.mpr ((utCoordEmbed_measurableEmbedding M c₀ hc₀).measurable hB)
      have hB'_sub : B' ⊆ c₀.target ×ˢ Set.univ := by
        rintro _ ⟨⟨⟨y, hy⟩, v⟩, _, rfl⟩; exact ⟨hy, trivial⟩
      have hB'_fin : μ B' ≠ ⊤ := by
        have h1 : liouvilleUnnorm M B = μ B' := by
          rw [liouvilleUnnorm_eq_chart M c₀ hc₀ hB hB_sub, utChartMeasure_apply M c₀ hc₀ hB]
        rw [← h1]
        have hle : liouvilleUnnorm M B ≤ liouvilleUnnorm M Set.univ := measure_mono (Set.subset_univ B)
        have huniv : liouvilleUnnorm M Set.univ = M.core.vol Set.univ := by
          have h2 := liouvilleUnnorm_preimage_proj M MeasurableSet.univ
          have h3 : { z : UnitTangent M | (utProj M z).1 ∈ Set.univ } = Set.univ := rfl
          rw [h3] at h2
          rw [h2, measure_sdiff_null M.core.vol_sigma_zero]
        exact (lt_of_le_of_lt hle (huniv ▸ (hne).1)).ne
      obtain ⟨K, hKB', hK_comp, hK_diff⟩ := hB'_meas.exists_isCompact_sdiff_lt hB'_fin hδ_ne0
      -- Obtain open `U ⊇ B'` with `U ⊆ c₀.target ×ˢ Set.univ` and `μ (U \ B') < δ`
      -- by exhausting `ℝ^d × S^{d-1}` with open balls `ball 0 (n+1) ×ˢ univ` (on which `μ` is finite & regular!)
      have hU_exists : ∃ U : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1),
          B' ⊆ U ∧ IsOpen U ∧ U ⊆ c₀.target ×ˢ Set.univ ∧ μ (U \ B') < δ := by
        let Bn : ℕ → Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1) :=
          fun n => Metric.ball (0 : EuclideanVec d) ((n : ℝ) + 1) ×ˢ Set.univ
        have hBn_open : ∀ n, IsOpen (Bn n) := fun n => Metric.isOpen_ball.prod isOpen_univ
        have hBn_fin : ∀ n, μ (Bn n) < ⊤ := fun n => by
          simp only [μ, Bn, Measure.prod_prod, measure_univ, mul_one]
          exact measure_ball_lt_top
        have hstep : ∀ n : ℕ, ∃ Un : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1),
            B' ∩ Bn n ⊆ Un ∧ IsOpen Un ∧ Un ⊆ Bn n ∧
            μ (Un \ (B' ∩ Bn n)) < δ / (2 ^ (n + 2) : ℝ≥0∞) := by
          intro n
          let μn : Measure (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1) := μ.restrict (Bn n)
          have : IsFiniteMeasure μn := ⟨by rw [Measure.restrict_apply_univ]; exact hBn_fin n⟩
          have hδn_ne0 : δ / (2 ^ (n + 2) : ℝ≥0∞) ≠ 0 := by
            refine (ENNReal.div_pos hδ_ne0 ?_).ne'
            exact ENNReal.pow_ne_top ENNReal.ofNat_ne_top
          obtain ⟨V, hBV, hV_open, hV_lt⟩ :=
            (B' ∩ Bn n).exists_isOpen_lt_add (measure_ne_top μn _) hδn_ne0
          refine ⟨V ∩ Bn n, Set.subset_inter hBV Set.inter_subset_right,
            hV_open.inter (hBn_open n), Set.inter_subset_right, ?_⟩
          have hsub_eq : (V ∩ Bn n) \ (B' ∩ Bn n) = (V \ (B' ∩ Bn n)) ∩ Bn n := by
            ext p; simp only [Set.mem_sdiff, Set.mem_inter_iff]; tauto
          rw [hsub_eq, ← Measure.restrict_apply ((hV_open.measurableSet.diff
            (hB'_meas.inter (hBn_open n).measurableSet)))]
          change μn (V \ (B' ∩ Bn n)) < δ / (2 ^ (n + 2) : ℝ≥0∞)
          have hadd : μn (V \ (B' ∩ Bn n)) + μn (B' ∩ Bn n) = μn V := by
            rw [← measure_union disjoint_sdiff_self_left (hB'_meas.inter (hBn_open n).measurableSet),
              Set.sdiff_union_of_subset hBV]
          by_contra hge; push Not at hge
          have hle : μn (B' ∩ Bn n) + δ / (2 ^ (n + 2) : ℝ≥0∞) ≤ μn V := by
            rw [← hadd, add_comm]; gcongr
          exact not_lt_of_ge hle hV_lt
        choose Un hBUn hUn_open hUn_sub hUn_lt using hstep
        refine ⟨(⋃ n, Un n) ∩ (c₀.target ×ˢ Set.univ), ?_,
          (isOpen_iUnion hUn_open).inter (c₀.isOpen_target.prod isOpen_univ),
          Set.inter_subset_right, ?_⟩
        · intro p hp
          refine ⟨?_, hB'_sub hp⟩
          obtain ⟨n, hn⟩ := exists_nat_gt ‖p.1‖
          have hpBn : p ∈ Bn n := by
            refine ⟨?_, trivial⟩
            rw [Metric.mem_ball, dist_zero_right]; linarith
          exact Set.mem_iUnion.mpr ⟨n, hBUn n ⟨hp, hpBn⟩⟩
        · have hdiff_sub : ((⋃ n, Un n) ∩ (c₀.target ×ˢ Set.univ)) \ B' ⊆
              ⋃ n, (Un n \ (B' ∩ Bn n)) := by
            rintro p ⟨⟨hpU, _⟩, hpB'⟩
            rcases Set.mem_iUnion.mp hpU with ⟨n, hpn⟩
            exact Set.mem_iUnion.mpr ⟨n, hpn, fun h => hpB' h.1⟩
          have hsum_le : ∑' n : ℕ, δ / (2 ^ (n + 2) : ℝ≥0∞) ≤ δ / 2 := by
            have hgeom : (∑' n : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ n) = 2 := by
              rw [ENNReal.tsum_geometric]
              have h1 : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
                rw [ENNReal.sub_eq_of_eq_add (ENNReal.inv_ne_top.mpr two_ne_zero)]
                rw [← two_mul, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]
              rw [h1, inv_inv]
            have hterm : ∀ n : ℕ, δ / (2 ^ (n + 2) : ℝ≥0∞) = (δ / 4) * ((2 : ℝ≥0∞)⁻¹) ^ n := fun n => by
              rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc, pow_add, ENNReal.mul_inv (Or.inl (by norm_num))
                (Or.inl (by norm_num)), ENNReal.inv_pow, mul_comm ((2 : ℝ≥0∞)⁻¹ ^ n)]
              norm_num
            simp_rw [hterm, ENNReal.tsum_mul_left, hgeom]
            have h4 : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
            rw [h4, div_eq_mul_inv, ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top),
              mul_assoc, mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
              mul_one, ← div_eq_mul_inv]
          have hlt_half : δ / 2 < δ := by
            have h1 : δ / 2 = ENNReal.ofReal (δ_real / 2) := by
              simp only [δ]
              rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
            rw [h1]
            exact (ENNReal.ofReal_lt_ofReal_iff hδ_pos).mpr (half_lt_self hδ_pos)
          calc μ (((⋃ n, Un n) ∩ (c₀.target ×ˢ Set.univ)) \ B')
              ≤ μ (⋃ n, (Un n \ (B' ∩ Bn n))) := measure_mono hdiff_sub
            _ ≤ ∑' n, μ (Un n \ (B' ∩ Bn n)) := measure_iUnion_le _
            _ ≤ ∑' n, δ / (2 ^ (n + 2) : ℝ≥0∞) := tsum_le_tsum (fun n => (hUn_lt n).le)
            _ ≤ δ / 2 := hsum_le
            _ < δ := hlt_half
      obtain ⟨U, hB'U, hU_open, hU_sub, hU_diff⟩ := hU_exists
      have hUK_lt : μ (U \ K) < 2 * δ := by
        have hsub_diff : U \ K ⊆ (U \ B') ∪ (B' \ K) := fun p ⟨hpU, hpK⟩ => by
          by_cases hpB' : p ∈ B'
          · exact Or.inr ⟨hpB', hpK⟩
          · exact Or.inl ⟨hpU, hpB'⟩
        calc μ (U \ K) ≤ μ ((U \ B') ∪ (B' \ K)) := measure_mono hsub_diff
          _ ≤ μ (U \ B') + μ (B' \ K) := measure_union_le _ _
          _ < δ + δ := ENNReal.add_lt_add hU_diff hK_diff
          _ = 2 * δ := by rw [two_mul]
      -- Handle `K = ∅` vs `K.Nonempty`
      by_cases hK_empty : K = ∅
      · refine ⟨0, S.zero_mem, ?_⟩
        rw [dist_zero_right, hnorm_ind]
        have hB_lt : μ B' < δ := by simpa [hK_empty] using hK_diff
        have hνB : ν B = (M.core.vol Set.univ)⁻¹ * μ B' := by
          dsimp only [ν]
          rw [liouvilleProb, smul_apply, smul_eq_mul,
            liouvilleUnnorm_eq_chart M c₀ hc₀ hB hB_sub, utChartMeasure_apply M c₀ hc₀ hB]
        rw [hνB]
        have htoReal : ((M.core.vol Set.univ)⁻¹ * μ B').toReal < (ε / (2 * ‖a‖)) ^ 2 := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_inv]
          have hμ_toReal : (μ B').toReal < δ_real := by
            rw [← ENNReal.toReal_ofReal hδ_pos.le]
            exact ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hB_lt
          calc (M.core.vol Set.univ).toReal⁻¹ * (μ B').toReal
              < (M.core.vol Set.univ).toReal⁻¹ * δ_real :=
                mul_lt_mul_of_pos_left hμ_toReal (inv_pos.mpr hvol_pos)
            _ = (ε / (2 * ‖a‖)) ^ 2 / 4 := by
                simp only [δ_real]; field_simp [hvol_pos.ne']
            _ < (ε / (2 * ‖a‖)) ^ 2 := by nlinarith [sq_pos_of_pos (div_pos hε (by positivity : 0 < 2 * ‖a‖))]
        have hrpow : (((M.core.vol Set.univ)⁻¹ * μ B').toReal) ^ (1 / 2 : ℝ) < ε / (2 * ‖a‖) := by
          rw [← Real.sqrt_eq_rpow]
          exact (Real.sqrt_lt' (by positivity)).mpr htoReal
        calc (((M.core.vol Set.univ)⁻¹ * μ B').toReal) ^ (1 / 2 : ℝ) * ‖a‖
            < (ε / (2 * ‖a‖)) * ‖a‖ := mul_lt_mul_of_pos_right hrpow ha_pos
          _ = ε / 2 := by field_simp [ha_pos.ne']
          _ < ε := half_lt_self hε
      · have hK_ne : K.Nonempty := Set.ne_empty_iff_nonempty.mp hK_empty
        -- Find `r > 0` such that `{ p | infDist p K ≤ r } ⊆ U` and is compact!
        have hball_cover : ∀ p ∈ K, ∃ r > 0, Metric.ball p (2 * r) ⊆ U := fun p hp => by
          obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hU_open p (hKB'.trans hB'U hp)
          exact ⟨R / 2, half_pos hR, by simpa [mul_div_cancel₀] using hball⟩
        choose r_p hr_p hball_p using fun p : K => hball_cover p.1 p.2
        obtain ⟨F, hF⟩ := hK_comp.elim_finite_subcover
          (fun p : K => Metric.ball p.1 (r_p p)) (fun _ => Metric.isOpen_ball)
          (fun p hp => Set.mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self (hr_p ⟨p, hp⟩)⟩)
        have hF_ne : F.Nonempty := by
          obtain ⟨p₀, hp₀⟩ := hK_ne
          have hmem := hF hp₀
          rcases Set.mem_iUnion₂.mp hmem with ⟨q, hqF, _⟩
          exact ⟨q, hqF⟩
        set r := (F.image r_p).min' (hF_ne.image r_p)
        have hr_pos : 0 < r := by
          rw [Finset.lt_min'_iff]
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨p, _, rfl⟩
          exact hr_p p
        let K' : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1) :=
          { p | Metric.infDist p K ≤ r / 2 }
        have hK'_sub : K' ⊆ U := by
          intro p hp
          have hlt : Metric.infDist p K < r := lt_of_le_of_lt hp (half_lt_self hr_pos)
          obtain ⟨q, hqK, hpq⟩ := (Metric.infDist_lt_iff hK_ne).mp hlt
          have hmem := hF hqK
          rcases Set.mem_iUnion₂.mp hmem with ⟨q₀, hq₀F, hq_ball⟩
          have hr_le : r ≤ r_p q₀ := Finset.min'_le _ _ (Finset.mem_image_of_mem r_p hq₀F)
          have hp_ball : p ∈ Metric.ball q₀.1 (2 * r_p q₀) := by
            rw [Metric.mem_ball] at hq_ball ⊢
            linarith [dist_triangle p q q₀.1]
          exact hball_p q₀ hp_ball
        have hK'_comp : IsCompact K' := by
          have hK'_closed : IsClosed K' :=
            isClosed_le (Metric.continuous_infDist_pt K) continuous_const
          have hK'_bdd : K' ⊆ ⋃ q₀ ∈ F, Metric.closedBall q₀.1 (2 * r_p q₀) := by
            intro p hp
            have hlt : Metric.infDist p K < r := lt_of_le_of_lt hp (half_lt_self hr_pos)
            obtain ⟨q, hqK, hpq⟩ := (Metric.infDist_lt_iff hK_ne).mp hlt
            rcases Set.mem_iUnion₂.mp (hF hqK) with ⟨q₀, hq₀F, hq_ball⟩
            have hr_le : r ≤ r_p q₀ := Finset.min'_le _ _ (Finset.mem_image_of_mem r_p hq₀F)
            refine Set.mem_biUnion hq₀F ?_
            rw [Metric.mem_closedBall]
            rw [Metric.mem_ball] at hq_ball
            linarith [dist_triangle p q q₀.1]
          have hbig_comp : IsCompact (⋃ q₀ ∈ F, Metric.closedBall q₀.1 (2 * r_p q₀)) :=
            F.isCompact_biUnion fun q₀ _ => isCompact_closedBall q₀.1 (2 * r_p q₀)
          exact hbig_comp.of_isClosed_subset hK'_closed hK'_bdd
        -- Explicit continuous cutoff `g₀` on `EuclideanVec d × S^{d-1}` supported in `K' ⊆ U`
        let g₀ : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 → ℝ :=
          fun p => max 0 (1 - (2 / r) * Metric.infDist p K)
        have hg₀_cont : Continuous g₀ :=
          continuous_const.max (continuous_const.sub
            (continuous_const.mul (Metric.continuous_infDist_pt K)))
        have hg₀_bounds : ∀ p, 0 ≤ g₀ p ∧ g₀ p ≤ 1 := fun p =>
          ⟨le_max_left _ _, max_le zero_le_one (by
            have : 0 ≤ (2 / r) * Metric.infDist p K :=
              mul_nonneg (by positivity) Metric.infDist_nonneg
            linarith)⟩
        have hg₀_K : ∀ p ∈ K, g₀ p = 1 := fun p hp => by
          simp only [g₀, Metric.infDist_zero_of_mem hp, mul_zero, sub_zero, max_eq_right zero_le_one]
        have hg₀_out : ∀ p, p ∉ K' → g₀ p = 0 := fun p hp => by
          have hgt : r / 2 < Metric.infDist p K := not_le.mp hp
          have h1 : 1 ≤ (2 / r) * Metric.infDist p K := by
            have := mul_lt_mul_of_pos_left hgt (show 0 < 2 / r by positivity)
            have hsimp : (2 / r) * (r / 2) = 1 := by field_simp [hr_pos.ne']
            linarith
          simp only [g₀, max_eq_left (by linarith : 1 - (2 / r) * Metric.infDist p K ≤ 0)]
        -- Extend `g₀ * a` by `0` to `UnitTangent M`
        let g : UnitTangent M → ℂ := fun z =>
          if hz : (utProj M z).1 ∈ c₀.source then
            ((g₀ (c₀.toFun (utProj M z).1, (utChartEquiv M c₀ hc₀ ⟨z, hz⟩).2) : ℝ) : ℂ) * a
          else 0
        have hg_bdd : ∀ z, ‖g z‖ ≤ ‖a‖ := fun z => by
          by_cases hz : (utProj M z).1 ∈ c₀.source
          · simp only [g, hz, ↓reduceDIte, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (hg₀_bounds _).1]
            calc g₀ _ * ‖a‖ ≤ 1 * ‖a‖ := mul_le_mul_of_nonneg_right (hg₀_bounds _).2 (norm_nonneg a)
              _ = ‖a‖ := one_mul _
          · simp only [g, hz, ↓reduceDIte, norm_zero, norm_nonneg]
        have hg_cont : Continuous g := by
          -- Cover `UnitTangent M` by two open sets: `W₁ = {utProj ∈ c₀.source}` and `W₂ = (emb '' K')ᶜ`
          let W₁ : Set (UnitTangent M) := { z | (utProj M z).1 ∈ c₀.source }
          let K'_ut : Set (UnitTangent M) :=
            utCoordEmbed M c₀ hc₀ '' (liftC ⁻¹' K')
          have hK'_pre_comp : IsCompact (liftC ⁻¹' K') := by
            have hK'_sub_tgt : K' ⊆ c₀.target ×ˢ Set.univ := hK'_sub.trans hU_sub
            have heq_im : liftC '' (liftC ⁻¹' K') = K' := by
              ext ⟨y, v⟩
              simp only [Set.mem_image, Set.mem_preimage, liftC, Prod.map_apply, id_eq, Prod.exists,
                Prod.mk.injEq]
              constructor
              · rintro ⟨⟨y', hy'⟩, v', hmem, rfl, rfl⟩; exact hmem
              · intro hmem; exact ⟨⟨y, (hK'_sub_tgt hmem).1⟩, v, hmem, rfl, rfl⟩
            have hopen_emb : Topology.IsOpenEmbedding liftC :=
              c₀.isOpen_target.isOpenEmbedding_subtypeVal.prodMap Topology.IsOpenEmbedding.id
            exact hopen_emb.isInducing.isCompact_preimage' hK'_comp
              (fun p hp => ⟨⟨⟨p.1, (hK'_sub_tgt hp).1⟩, p.2⟩, rfl⟩)
          have hK'_ut_closed : IsClosed K'_ut :=
            (hK'_pre_comp.image (utCoordEmbed_isOpenEmbedding M c₀ hc₀).continuous).isClosed
          rw [continuous_iff_continuousAt]
          intro z
          by_cases hz : z ∈ W₁
          · have hcont_W1 : ContinuousOn g W₁ := by
              rw [continuousOn_iff_continuous_domRestrict]
              let h1 : W₁ → ℂ := fun w =>
                ((g₀ (c₀.toFun (utProj M w.1).1, (utChartHomeomorph M c₀ hc₀ w).2) : ℝ) : ℂ) * a
              have hh1_cont : Continuous h1 := by
                have hpair : Continuous (fun w : W₁ =>
                    (c₀.toFun (utProj M w.1).1, (utChartHomeomorph M c₀ hc₀ w).2)) :=
                  ((flatChart_continuousOn_toFun c₀).comp_continuous
                    (continuous_subtypeVal.comp ((continuous_utProj M).comp continuous_subtypeVal))
                    (fun w => w.2)).prodMk (continuous_snd.comp (utChartHomeomorph M c₀ hc₀).continuous)
                exact (Complex.continuous_ofReal.comp (hg₀_cont.comp hpair)).mul continuous_const
              exact hh1_cont.congr fun w => by
                have hw2 : (utProj M w.1).1 ∈ c₀.source := w.2
                simp only [h1, Set.domRestrict_apply, g, hw2, ↓reduceDIte]; rfl
            exact hcont_W1.continuousAt ((isOpen_utChartDomain M c₀).mem_nhds hz)
          · have hz_not_K' : z ∉ K'_ut := by
              rintro ⟨p, _, rfl⟩; exact hz (c₀.invMapsTo p.1.2)
            have hev : g =ᶠ[𝓝 z] (fun _ => (0 : ℂ)) := by
              filter_upwards [hK'_ut_closed.isOpen_compl.mem_nhds hz_not_K'] with w hw
              by_cases hw1 : (utProj M w).1 ∈ c₀.source
              · simp only [g, hw1, ↓reduceDIte]
                have hnotK' : (c₀.toFun (utProj M w).1, (utChartEquiv M c₀ hc₀ ⟨w, hw1⟩).2) ∉ K' := by
                  intro hmem
                  apply hw
                  refine ⟨utFlatCoord M c₀ hc₀ ⟨w, hw1⟩, hmem, ?_⟩
                  change ((utFlatCoord M c₀ hc₀).symm (utFlatCoord M c₀ hc₀ ⟨w, hw1⟩)).1 = w; simp
                rw [hg₀_out _ hnotK', Complex.ofReal_zero, zero_mul]
              · simp only [g, hw1, ↓reduceDIte]
            exact continuousAt_const.congr hev.symm
        let hg_mem : MemLp g 2 ν := MemLp.of_bound hg_cont.aestronglyMeasurable ‖a‖ (.of_forall hg_bdd)
        let gLp : Lp ℂ 2 ν := hg_mem.toLp g
        refine ⟨gLp, hcont_mem_S g hg_cont ‖a‖ hg_bdd, ?_⟩
        -- Bound `dist (indicatorConstLp B a) gLp < ε`
        let U_K : Set (UnitTangent M) := utCoordEmbed M c₀ hc₀ '' (liftC ⁻¹' (U \ K))
        have hUK_meas : MeasurableSet U_K :=
          (utCoordEmbed_measurableEmbedding M c₀ hc₀).measurableSet_image.mpr
            ((hU_open.measurableSet.diff hK_comp.measurableSet).preimage hliftC_emb.measurable)
        have hUK_sub : U_K ⊆ { z : UnitTangent M | (utProj M z).1 ∈ c₀.source } := by
          rintro _ ⟨⟨⟨y, hy⟩, _⟩, _, rfl⟩; exact c₀.invMapsTo hy
        have hdiff_le : ∀ᵐ z ∂ν, ‖(indicatorConstLp 2 hB (measure_ne_top ν B) a : UnitTangent M → ℂ) z -
            (gLp : UnitTangent M → ℂ) z‖ ≤ ‖a‖ * (U_K.indicator (fun _ => (1 : ℝ)) z) := by
          filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := ν) (s := B) (hs := hB)
            (hμs := measure_ne_top ν B) (c := a), MemLp.coeFn_toLp hg_mem] with z h1 h2
          rw [h1, h2]
          by_cases hz_c : (utProj M z).1 ∈ c₀.source
          · set p : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 :=
              (c₀.toFun (utProj M z).1, (utChartEquiv M c₀ hc₀ ⟨z, hz_c⟩).2)
            have hz_embed : utCoordEmbed M c₀ hc₀ (utFlatCoord M c₀ hc₀ ⟨z, hz_c⟩) = z := by
              change ((utFlatCoord M c₀ hc₀).symm (utFlatCoord M c₀ hc₀ ⟨z, hz_c⟩)).1 = z; simp
            have hp_B' : p ∈ B' ↔ z ∈ B := by
              dsimp only [p]
              simp only [B', liftC, Set.mem_image, Set.mem_preimage, Prod.map_apply, id_eq,
                Prod.exists, Prod.mk.injEq]
              constructor
              · rintro ⟨⟨y, hy⟩, v, hmem, hy_eq, hv_eq⟩
                have hcoord : utFlatCoord M c₀ hc₀ ⟨z, hz_c⟩ = (⟨y, hy⟩, v) :=
                  Prod.ext (Subtype.ext hy_eq.symm) hv_eq.symm
                rw [← hz_embed, hcoord]; exact hmem
              · intro hzB
                refine ⟨(utFlatCoord M c₀ hc₀ ⟨z, hz_c⟩).1, (utFlatCoord M c₀ hc₀ ⟨z, hz_c⟩).2,
                  ?_, rfl, rfl⟩
                change utCoordEmbed M c₀ hc₀ (utFlatCoord M c₀ hc₀ ⟨z, hz_c⟩) ∈ B
                rwa [hz_embed]
            by_cases hpK : p ∈ K
            · have hzB : z ∈ B := hp_B'.mp (hKB' hpK)
              simp only [Set.indicator_of_mem hzB, g, hz_c, ↓reduceDIte]
              have : g₀ p = 1 := hg₀_K p hpK
              change ‖a - ((g₀ p : ℝ) : ℂ) * a‖ ≤ _
              rw [this, Complex.ofReal_one, one_mul, sub_self, norm_zero]
              exact mul_nonneg (norm_nonneg a) (Set.indicator_nonneg (fun _ _ => zero_le_one) z)
            · by_cases hpU : p ∈ U
              · have hz_UK : z ∈ U_K := ⟨utFlatCoord M c₀ hc₀ ⟨z, hz_c⟩, ⟨hpU, hpK⟩, hz_embed⟩
                rw [Set.indicator_of_mem hz_UK, mul_one]
                by_cases hzB : z ∈ B
                · simp only [Set.indicator_of_mem hzB, g, hz_c, ↓reduceDIte]
                  change ‖a - ((g₀ p : ℝ) : ℂ) * a‖ ≤ ‖a‖
                  have hfac : a - ((g₀ p : ℝ) : ℂ) * a = ((1 - g₀ p : ℝ) : ℂ) * a := by push_cast; ring
                  rw [hfac, norm_mul, Complex.norm_real,
                    Real.norm_of_nonneg (sub_nonneg.mpr (hg₀_bounds p).2)]
                  calc (1 - g₀ p) * ‖a‖ ≤ 1 * ‖a‖ :=
                        mul_le_mul_of_nonneg_right (by linarith [(hg₀_bounds p).1]) (norm_nonneg a)
                    _ = ‖a‖ := one_mul _
                · simp only [Set.indicator_of_notMem hzB, zero_sub, norm_neg]
                  exact hg_bdd z
              · have hzB : z ∉ B := fun h => hpU (hB'U (hp_B'.mpr h))
                have hpK' : p ∉ K' := fun h => hpU (hK'_sub h)
                simp only [Set.indicator_of_notMem hzB, g, hz_c, ↓reduceDIte]
                change ‖0 - ((g₀ p : ℝ) : ℂ) * a‖ ≤ _
                rw [hg₀_out p hpK', Complex.ofReal_zero, zero_mul, sub_zero, norm_zero]
                exact mul_nonneg (norm_nonneg a) (Set.indicator_nonneg (fun _ _ => zero_le_one) z)
          · have hzB : z ∉ B := fun h => hz_c (hB_sub h)
            simp only [Set.indicator_of_notMem hzB, g, hz_c, ↓reduceDIte, sub_self, norm_zero]
            exact mul_nonneg (norm_nonneg a) (Set.indicator_nonneg (fun _ _ => zero_le_one) z)
        have hdist_le : dist (indicatorConstLp 2 hB (measure_ne_top ν B) a) gLp ≤
            ‖a‖ * (ν U_K).toReal ^ (1 / 2 : ℝ) := by
          rw [dist_eq_norm, Lp.norm_def]
          have h1 : eLpNorm ((indicatorConstLp 2 hB (measure_ne_top ν B) a - gLp : Lp ℂ 2 ν) :
              UnitTangent M → ℂ) 2 ν ≤
              eLpNorm (fun z => ‖a‖ * U_K.indicator (fun _ => (1 : ℝ)) z) 2 ν := by
            have hmeas_rhs : Measurable (fun z => ‖a‖ * U_K.indicator (fun _ => (1 : ℝ)) z) :=
              measurable_const.mul (measurable_const.indicator hUK_meas)
            rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
                (Lp.aestronglyMeasurable _),
              eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
                hmeas_rhs.aestronglyMeasurable]
            simp only [ENNReal.toReal_ofNat]
            refine ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (by positivity)
            filter_upwards [Lp.coeFn_sub (indicatorConstLp 2 hB (measure_ne_top ν B) a) gLp,
              hdiff_le] with z hsub hle
            rw [hsub, Pi.sub_apply, ← ofReal_norm, ← ofReal_norm]
            refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) (by norm_num)
            rwa [Real.norm_of_nonneg
              (mul_nonneg (norm_nonneg a) (Set.indicator_nonneg (fun _ _ => zero_le_one) z))]
          have h2 : eLpNorm (fun z => ‖a‖ * U_K.indicator (fun _ => (1 : ℝ)) z) 2 ν =
              ENNReal.ofReal ‖a‖ * (ν U_K) ^ (1 / 2 : ℝ) := by
            have hsmul : (fun z => ‖a‖ * U_K.indicator (fun _ => (1 : ℝ)) z) =
                ‖a‖ • U_K.indicator (fun _ => (1 : ℝ)) := rfl
            rw [hsmul, eLpNorm_const_smul,
              eLpNorm_indicator_const hUK_meas.nullMeasurableSet (by norm_num) (by norm_num)]
            simp [ENNReal.toReal_ofNat, ← ofReal_norm]
          have hfin_rhs : ENNReal.ofReal ‖a‖ * (ν U_K) ^ (1 / 2 : ℝ) ≠ ⊤ :=
            ENNReal.mul_ne_top ENNReal.ofReal_ne_top
              (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top ν U_K))
          calc (eLpNorm _ 2 ν).toReal
              ≤ (ENNReal.ofReal ‖a‖ * (ν U_K) ^ (1 / 2 : ℝ)).toReal :=
                ENNReal.toReal_mono hfin_rhs (h1.trans_eq h2)
            _ = ‖a‖ * (ν U_K).toReal ^ (1 / 2 : ℝ) := by
                rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg a), ENNReal.toReal_rpow]
        have hνUK : ν U_K = (M.core.vol Set.univ)⁻¹ * μ (U \ K) := by
          dsimp only [ν]
          rw [liouvilleProb, smul_apply, smul_eq_mul,
            liouvilleUnnorm_eq_chart M c₀ hc₀ hUK_meas hUK_sub, utChartMeasure_apply M c₀ hc₀ hUK_meas]
          refine congrArg (fun S => (M.core.vol Set.univ)⁻¹ * μ S) ?_
          ext ⟨y, v⟩
          simp only [U_K, liftC, Set.mem_image, Set.mem_preimage]
          constructor
          · rintro ⟨⟨⟨y', hy'⟩, v'⟩, ⟨⟨⟨y'', hy''⟩, v''⟩, hmem, heq⟩, hpair⟩
            have h1 := (utCoordEmbed_isOpenEmbedding M c₀ hc₀).injective heq
            have hy_eq : y'' = y' := congrArg (fun q => q.1.1) h1
            have hv_eq : v'' = v' := congrArg Prod.snd h1
            have hy2 : y' = y := congrArg Prod.fst hpair
            have hv2 : v' = v := congrArg Prod.snd hpair
            rwa [← hy2, ← hv2, ← hy_eq, ← hv_eq]
          · intro hmem
            refine ⟨(⟨y, (hU_sub hmem.1).1⟩, v), ⟨(⟨y, (hU_sub hmem.1).1⟩, v), hmem, rfl⟩, rfl⟩
        have htoReal : (ν U_K).toReal < (ε / (2 * ‖a‖)) ^ 2 := by
          rw [hνUK, ENNReal.toReal_mul, ENNReal.toReal_inv]
          have hμ_lt : (μ (U \ K)).toReal < 2 * δ_real := by
            have h2δ : 2 * δ = ENNReal.ofReal (2 * δ_real) := by
              simp only [δ, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
            rw [← ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * δ_real), ← h2δ]
            exact ENNReal.toReal_strict_mono (by rw [h2δ]; exact ENNReal.ofReal_ne_top) hUK_lt
          calc (M.core.vol Set.univ).toReal⁻¹ * (μ (U \ K)).toReal
              < (M.core.vol Set.univ).toReal⁻¹ * (2 * δ_real) :=
                mul_lt_mul_of_pos_left hμ_lt (inv_pos.mpr hvol_pos)
            _ = (ε / (2 * ‖a‖)) ^ 2 / 2 := by
                simp only [δ_real]; field_simp [hvol_pos.ne']; ring
            _ < (ε / (2 * ‖a‖)) ^ 2 := half_lt_self (sq_pos_of_pos (div_pos hε (by positivity)))
        calc dist (indicatorConstLp 2 hB (measure_ne_top ν B) a) gLp
            ≤ ‖a‖ * (ν U_K).toReal ^ (1 / 2 : ℝ) := hdist_le
          _ < ‖a‖ * (ε / (2 * ‖a‖)) := by
              apply mul_lt_mul_of_pos_left _ ha_pos
              rw [← Real.sqrt_eq_rpow]
              exact (Real.sqrt_lt' (by positivity)).mpr htoReal
          _ = ε / 2 := by field_simp [ha_pos.ne']
          _ < ε := half_lt_self hε
  -- Step 4: Every measurable indicator `indicatorConstLp 2 hA _ a` lies in `S` via countable chart partition
  have hind_mem_S : ∀ (A : Set (UnitTangent M)) (hA : MeasurableSet A) (a : ℂ),
      indicatorConstLp 2 hA (measure_ne_top ν A) a ∈ S := by
    intro A hA a
    let An : ℕ → Set (UnitTangent M) := fun n => A ∩ { z | (utProj M z).1 ∈ liouvillePiece M n }
    have hAn_meas : ∀ n, MeasurableSet (An n) := fun n =>
      hA.inter ((liouvillePiece_meas M n).preimage
        (continuous_subtypeVal.comp (continuous_utProj M)).measurable)
    have hAn_disj : Pairwise (Function.onFun Disjoint An) := fun i j hij =>
      Set.disjoint_left.mpr fun z hzi hzj =>
        Set.disjoint_left.mp (liouvillePiece_disj M hij) hzi.2 hzj.2
    have hAn_union : (⋃ n, An n) = A := by
      ext z
      simp only [An, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨_, hz, _⟩; exact hz
      · intro hz
        have hreg : (utProj M z).1 ∈ M.core.Sigmaᶜ := (utProj M z).2
        rw [← liouvillePiece_union M] at hreg
        rcases Set.mem_iUnion.mp hreg with ⟨n, hzn⟩
        exact ⟨n, hz, hzn⟩
    let partialSum : ℕ → Lp ℂ 2 ν := fun N =>
      ∑ n ∈ Finset.range N, indicatorConstLp 2 (hAn_meas n) (measure_ne_top ν (An n)) a
    have hpart_mem : ∀ N, partialSum N ∈ S := fun N =>
      S.sum_mem fun n _ => hind_chart_mem_S (liouvilleCover M n).1 (liouvilleCover M n).2
        (An n) (hAn_meas n) (fun z hz => liouvillePiece_sub M n hz.2) a
    have htend : Tendsto partialSum atTop (𝓝 (indicatorConstLp 2 hA (measure_ne_top ν A) a)) := by
      let tail : ℕ → Set (UnitTangent M) := fun N => ⋃ n ≥ N, An n
      have htail_meas : ∀ N, MeasurableSet (tail N) := fun N =>
        MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => hAn_meas n
      have htail_anti : Antitone tail := fun m n hmn z hz => by
        rcases Set.mem_iUnion₂.mp hz with ⟨k, hk, hzk⟩
        exact Set.mem_iUnion₂.mpr ⟨k, le_trans hmn hk, hzk⟩
      have htail_inter : (⋂ N, tail N) = ∅ := by
        ext z
        simp only [tail, Set.mem_iInter, Set.mem_iUnion, Set.mem_empty_iff_false, iff_false,
          not_forall, not_exists]
        by_contra h
        push Not at h
        obtain ⟨n₀, _, hzn₀⟩ := h 0
        obtain ⟨n₁, hn₁, hzn₁⟩ := h (n₀ + 1)
        exact Set.disjoint_left.mp (hAn_disj (by omega : n₀ ≠ n₁)) hzn₀ hzn₁
      have htail_tend : Tendsto (fun N => ν (tail N)) atTop (𝓝 0) := by
        have h1 := tendsto_measure_iInter_atTop (fun N => (htail_meas N).nullMeasurableSet)
          htail_anti ⟨0, measure_ne_top ν (tail 0)⟩
        simpa [Function.comp_def, htail_inter] using h1
      have hsub_eq : ∀ N, indicatorConstLp 2 hA (measure_ne_top ν A) a - partialSum N =
          indicatorConstLp 2 (htail_meas N) (measure_ne_top ν (tail N)) a := fun N => by
        apply Lp.ext
        have hsum_ae : (partialSum N : UnitTangent M → ℂ) =ᵐ[ν]
            fun z => ∑ n ∈ Finset.range N, (An n).indicator (fun _ => a) z := by
          have haux : ∀ s : Finset ℕ,
              ((∑ n ∈ s, indicatorConstLp 2 (hAn_meas n) (measure_ne_top ν (An n)) a : Lp ℂ 2 ν) :
                UnitTangent M → ℂ) =ᵐ[ν]
                fun z => ∑ n ∈ s, (An n).indicator (fun _ => a) z := by
            intro s
            induction s using Finset.induction_on with
            | empty =>
              filter_upwards [Lp.coeFn_zero ℂ 2 ν] with z hz
              simp
            | insert k s hk ih =>
              rw [Finset.sum_insert hk]
              filter_upwards [Lp.coeFn_add (indicatorConstLp 2 (hAn_meas k) (measure_ne_top ν (An k)) a)
                (∑ n ∈ s, indicatorConstLp 2 (hAn_meas n) (measure_ne_top ν (An n)) a),
                indicatorConstLp_coeFn (p := 2) (μ := ν) (s := An k) (hs := hAn_meas k)
                  (hμs := measure_ne_top ν (An k)) (c := a), ih] with z h1 h2 h3
              rw [h1, Pi.add_apply, h2, h3, Finset.sum_insert hk]
          exact haux (Finset.range N)
        filter_upwards [Lp.coeFn_sub (indicatorConstLp 2 hA (measure_ne_top ν A) a) (partialSum N),
          indicatorConstLp_coeFn (p := 2) (μ := ν) (s := A) (hs := hA)
            (hμs := measure_ne_top ν A) (c := a), hsum_ae,
          indicatorConstLp_coeFn (p := 2) (μ := ν) (s := tail N) (hs := htail_meas N)
            (hμs := measure_ne_top ν (tail N)) (c := a)] with z h1 h2 h3 h4
        rw [h1, Pi.sub_apply, h2, h3, h4]
        by_cases hzA : z ∈ A
        · rw [← hAn_union] at hzA
          rcases Set.mem_iUnion.mp hzA with ⟨k, hzk⟩
          have hsum_val : (∑ n ∈ Finset.range N, (An n).indicator (fun _ => a) z) =
              if k < N then a else 0 := by
            have hite : ∀ n ∈ Finset.range N, (An n).indicator (fun _ => a) z = if n = k then a else 0 :=
              fun n _ => by
                by_cases hnk : n = k
                · subst hnk; simp [hzk]
                · have hnot : z ∉ An n := fun h => Set.disjoint_left.mp (hAn_disj hnk) h hzk
                  simp [hnk, hnot]
            rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq']
            simp [Finset.mem_range]
          rw [Set.indicator_of_mem (hAn_union ▸ Set.mem_iUnion.mpr ⟨k, hzk⟩), hsum_val]
          by_cases hkN : k < N
          · have hnot_tail : z ∉ tail N := by
              rintro h; rcases Set.mem_iUnion₂.mp h with ⟨m, hm, hzm⟩
              exact Set.disjoint_left.mp (hAn_disj (by omega : m ≠ k)) hzm hzk
            simp [hkN, hnot_tail]
          · have hin_tail : z ∈ tail N := Set.mem_iUnion₂.mpr ⟨k, not_lt.mp hkN, hzk⟩
            simp [hkN, hin_tail]
        · have hnot_n : ∀ n, z ∉ An n := fun n h => hzA h.1
          have hnot_tail : z ∉ tail N := fun h => by
            rcases Set.mem_iUnion₂.mp h with ⟨n, _, hzn⟩; exact hnot_n n hzn
          simp [hzA, hnot_n, hnot_tail]
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hnorm_tend : Tendsto (fun N => ‖indicatorConstLp 2 (htail_meas N) (measure_ne_top ν (tail N)) a‖)
          atTop (𝓝 0) := by
        have heq : (fun N => ‖indicatorConstLp 2 (htail_meas N) (measure_ne_top ν (tail N)) a‖) =
            fun N => (ν (tail N)).toReal ^ (1 / 2 : ℝ) * ‖a‖ := by
          ext N; exact hnorm_ind (tail N) (htail_meas N) a
        rw [heq]
        have h1 : Tendsto (fun N => (ν (tail N)).toReal) atTop (𝓝 0) := by
          simpa [Function.comp_def] using (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htail_tend
        have h2 : Tendsto (fun N => (ν (tail N)).toReal ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
          have hr : (0 : ℝ) < 1 / 2 := by norm_num
          simpa [Real.zero_rpow hr.ne'] using h1.rpow_const (Or.inr hr.le)
        simpa using h2.mul_const ‖a‖
      filter_upwards [Metric.tendsto_nhds.mp hnorm_tend ε hε] with N hN
      rw [dist_comm, dist_eq_norm, hsub_eq N]
      simpa [Real.dist_eq, norm_nonneg] using hN
    exact hS_closed.mem_of_tendsto htend (.of_forall hpart_mem)
  -- Step 5: `S = ⊤` by `Lp.simpleFunc.dense` + `Lp.simpleFunc.induction`
  have hS_top : S = ⊤ := by
    have hsf_le : ∀ g : Lp.simpleFunc ℂ 2 ν, (g : Lp ℂ 2 ν) ∈ S := by
      intro g
      induction g using Lp.simpleFunc.induction (by norm_num : (2 : ℝ≥0∞) ≠ ∞) with
      | @indicatorConst a s hs hμs =>
        rw [Lp.simpleFunc.coe_indicatorConst]
        exact hind_mem_S s hs a
      | add _ _ _ hf hg =>
        exact S.add_mem hf hg
    have hdense := MeasureTheory.Lp.simpleFunc.dense (E := ℂ) (p := 2) (μ := ν) (by norm_num)
    have hsub : (Lp.simpleFunc ℂ 2 ν : Set (Lp ℂ 2 ν)) ⊆ (S : Set _) :=
      fun x hx => hsf_le ⟨x, hx⟩
    have hcl := closure_mono hsub
    rw [hS_closed.closure_eq, hdense.closure_eq] at hcl
    rw [eq_top_iff]
    intro f _
    exact hcl (Set.mem_univ f)
  -- Step 6: Continuity at all `t₀ : ℝ`
  dsimp only
  intro f
  rw [continuous_iff_continuousAt]
  intro t₀
  have htend0 : Tendsto (fun h : ℝ => Φ.koopmanOp h f) (𝓝 0) (𝓝 f) := by
    have : f ∈ S := hS_top ▸ Submodule.mem_top
    exact this
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδ_spec⟩ := Metric.tendsto_nhds_nhds.mp htend0 ε hε
  refine ⟨δ, hδ, fun t ht => ?_⟩
  have hdiff : Φ.koopmanOp t f - Φ.koopmanOp t₀ f = Φ.koopmanOp t₀ (Φ.koopmanOp (t - t₀) f - f) := by
    rw [map_sub, ← haar_koopmanOp_add, sub_add_cancel]
  rw [dist_eq_norm, hdiff]
  change ‖(Φ.koopmanIsometry t₀) (Φ.koopmanOp (t - t₀) f - f)‖ < ε
  rw [(Φ.koopmanIsometry t₀).norm_map, ← dist_eq_norm]
  exact hδ_spec (by simpa [Real.dist_eq] using ht)

/-- **Existence of Liouville probability measure `ν` and full-measure geodesic flow `Ψ_t`
    (Section 1.1 & Lemma 2.3):**
    With the regular scale, constructs:
    - the normalized Liouville probability measure `ν` on `UnitTangent M` agreeing with
      `(Vol(M°)⁻¹ • volM) × σ` on every flat chart;
    - the full-measure, measure-preserving, strongly continuous geodesic flow `Φ : MeasurePreservingFlow`
      on `(UnitTangent M, ν)` whose trajectories on a `ν`-full-measure invariant set `ℛ` are
      complete unit-speed straight lines in every flat chart! -/
theorem exists_liouville_and_geodesic_flow (hne : FlatBounds M) :
    ∃ (ν : Measure (UnitTangent M)) (_ : IsProbabilityMeasure ν)
      (Φ : MeasurePreservingFlow (UnitTangent M) ν),
      -- (1) Chart product formula for `ν`
      (∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
        (A : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1)),
        MeasurableSet A → A ⊆ c.target ×ˢ Set.univ →
        ν { z | ∃ (hz : (utProj M z).1 ∈ c.source),
              (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } =
          (M.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure d)) A)) ∧
      -- (2) Strong continuity of the Koopman group `U_t` on `L²(SM°, ν)`
      Φ.StronglyContinuousKoopman ∧
      -- (3) Complete straight-line geodesics on a `ν`-full-measure invariant set `ℛ`
      --     and (4) singular-avoidance bad-set estimate (Lemma 2.3(a), eq. (2.1))
      (∃ ℛ : Set (UnitTangent M),
        MeasurableSet ℛ ∧ ν ℛᶜ = 0 ∧
        (∀ t : ℝ, Φ.flow t ⁻¹' ℛ = ℛ) ∧
        (∀ z ∈ ℛ, ∀ t₀ : ℝ, ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
          (h₀ : (utProj M (Φ.flow t₀ z)).1 ∈ c.source),
          ∃ δ > 0, ∀ t : ℝ, |t - t₀| < δ →
            ∃ (ht : (utProj M (Φ.flow t z)).1 ∈ c.source),
              let v₀ := (utChartEquiv M c hc ⟨Φ.flow t₀ z, h₀⟩).2
              c.toFun (utProj M (Φ.flow t z)).1 =
                c.toFun (utProj M (Φ.flow t₀ z)).1 + (t - t₀) • v₀.1 ∧
              (utChartEquiv M c hc ⟨Φ.flow t z, ht⟩).2 = v₀) ∧
        (∃ C_bad : ℝ, 0 < C_bad ∧ ∀ T > 0, ∀ Λ > 0, ∀ ε > 0,
          ν { z | z ∉ ℛ ∨ ∃ t ∈ Set.Icc 0 T, distToSigma M (utProj M (Φ.flow t z)) ≤ Λ * ε } ≤
            ENNReal.ofReal (C_bad * (Λ + 1) ^ 2 * (T * ε + ε ^ 2)))) := by
  have : IsProbabilityMeasure (liouvilleProb M) := isProbabilityMeasure_liouvilleProb M hne
  let Φ : MeasurePreservingFlow (UnitTangent M) (liouvilleProb M) :=
    { flow := geodFlow M
      measurable_flow := measurable_geodFlow M hne
      measurePreserving := measurePreserving_geodFlow M hne
      flow_zero := geodFlow_zero M hne
      flow_add := fun s t => .of_forall fun z => geodFlow_add M hne s t z }
  refine ⟨liouvilleProb M, inferInstance, Φ, ?_, stronglyContinuousKoopman_geodFlow M hne,
    regGeodSet M, regGeodSet_meas M hne, liouvilleProb_regGeodSet_compl M hne,
    geodFlow_preimage_regGeodSet M hne, ?_, ?_⟩
  · -- (1) Chart product formula for `ν`
    intro c hc A hA hA_sub
    rw [liouvilleProb, smul_apply, smul_eq_mul, liouvilleUnnorm_chart_prod M c hc A hA hA_sub]
  · -- (3) Complete straight-line geodesics on `ℛ`
    intro z hz t₀ c hc h₀
    set R := |t₀| + 1
    have hR_pos : 0 < R := by simp only [R]; positivity
    have hgeod := rawFlow_isGeodesicOn_Ioo M hne (a := -R) (b := R) (neg_lt_zero.mpr hR_pos)
      hR_pos (by rw [hz.2]; exact ENNReal.ofReal_lt_top) (by rw [hz.1]; exact ENNReal.ofReal_lt_top)
    have ht₀_mem : t₀ ∈ Set.Ioo (-R) R := abs_lt.mp (by simp only [R]; linarith)
    have h₀' : (utProj M (rawFlow M t₀ z)).1 ∈ c.source := by simpa [Φ, geodFlow, hz] using h₀
    obtain ⟨δ, hδ, _hsub, hline⟩ := hgeod t₀ ht₀_mem c hc h₀'
    refine ⟨δ, hδ, fun t ht => ?_⟩
    have ht_oo : t ∈ Set.Ioo (t₀ - δ) (t₀ + δ) := by
      have h1 := abs_lt.mp ht; exact ⟨by linarith, by linarith⟩
    obtain ⟨ht_c, hpos, hvel⟩ := hline t ht_oo
    have ht_c' : (utProj M (Φ.flow t z)).1 ∈ c.source := by simpa [Φ, geodFlow, hz] using ht_c
    refine ⟨ht_c', ?_, ?_⟩
    · simpa [Φ, geodFlow, hz] using hpos
    · simpa [Φ, geodFlow, hz] using hvel
  · -- (4) Bad-set estimate (Lemma 2.3(a))
    obtain ⟨C_bad, hC_pos, hvol⟩ := liouvilleProb_tube_le M hne
    have hr_meas : Measurable (fun z : UnitTangent M => distToSigma M (utProj M z)) :=
      ((continuous_regularScale_pt M.core.Sigma).comp
        (continuous_subtypeVal.comp (continuous_utProj M))).measurable
    refine ⟨C_bad, hC_pos, fun T hT Λ hΛ ε hε => ?_⟩
    have hsub : { z | z ∉ regGeodSet M ∨ ∃ t ∈ Set.Icc 0 T, distToSigma M (utProj M (Φ.flow t z)) ≤ Λ * ε } ⊆
        (regGeodSet M)ᶜ ∪ badSet (fun z => distToSigma M (utProj M z)) (exitPlus M) (rawFlow M) Λ ε T := by
      intro z hz
      by_cases hzr : z ∈ regGeodSet M
      · right
        rcases hz with hnot | ⟨t, ⟨ht0, htT⟩, hrt⟩
        · exact absurd hzr hnot
        · refine ⟨t, ht0, htT, by rw [hzr.1]; exact ENNReal.ofReal_lt_top, ?_⟩
          simpa [Φ, geodFlow, hzr] using hrt
      · exact Or.inl hzr
    calc liouvilleProb M { z | z ∉ regGeodSet M ∨
            ∃ t ∈ Set.Icc 0 T, distToSigma M (utProj M (Φ.flow t z)) ≤ Λ * ε }
        ≤ liouvilleProb M ((regGeodSet M)ᶜ ∪
            badSet (fun z => distToSigma M (utProj M z)) (exitPlus M) (rawFlow M) Λ ε T) :=
          measure_mono hsub
      _ ≤ liouvilleProb M (regGeodSet M)ᶜ +
            liouvilleProb M (badSet (fun z => distToSigma M (utProj M z)) (exitPlus M) (rawFlow M) Λ ε T) :=
          measure_union_le _ _
      _ = liouvilleProb M (badSet (fun z => distToSigma M (utProj M z)) (exitPlus M) (rawFlow M) Λ ε T) := by
          rw [liouvilleProb_regGeodSet_compl M hne, zero_add]
      _ ≤ ENNReal.ofReal (C_bad * (Λ + 1) ^ 2 * (T * ε + ε ^ 2)) :=
          badSet_measure_le (liouvilleProb M) (fun z => distToSigma M (utProj M z))
            (exitPlus M) (rawFlow M) C_bad hC_pos.le hr_meas
            (fun z s t hs0 ht0 hs ht => rawFlow_distToSigma_lip M hne z hs0 ht0 hs ht)
            hvol (fun s hs A hA => liouvilleProb_rawFlow_le M hne hs hA) hT hΛ hε

private lemma exists_radial_mollifier (d : ℕ) :
    ∃ ρ : EuclideanVec d → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ρ ∧
      (∀ z, 0 ≤ ρ z) ∧
      Function.support ρ ⊆ Metric.ball 0 1 ∧
      ∫ z, ρ z = 1 ∧
      ∀ (R : OrthGroup (EuclideanVec d)) (z : EuclideanVec d), ρ (orthApply R z) = ρ z := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let ρ₀ : EuclideanVec d → ℝ := fun z => b (‖z‖ ^ 2)
  have hρ₀_cd : ContDiff ℝ (⊤ : ℕ∞) ρ₀ := b.contDiff.comp (contDiff_norm_sq ℝ)
  have hρ₀_nn : ∀ z, 0 ≤ ρ₀ z := fun z => b.nonneg
  have hρ₀_supp : Function.support ρ₀ ⊆ Metric.ball 0 1 := by
    intro z hz
    have hmem : ‖z‖ ^ 2 ∈ Function.support b := hz
    rw [b.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hmem
    change ‖z‖ ^ 2 < 1 / 2 at hmem
    rw [Metric.mem_ball, dist_zero_right]
    nlinarith [norm_nonneg z]
  have hρ₀_csupp : HasCompactSupport ρ₀ := by
    rw [HasCompactSupport]
    exact (isCompact_closedBall (0 : EuclideanVec d) 1).of_isClosed_subset isClosed_closure
      (closure_minimal (hρ₀_supp.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall)
  have hρ₀_int : Integrable ρ₀ volume :=
    hρ₀_cd.continuous.integrable_of_hasCompactSupport hρ₀_csupp
  have hρ₀_pos : 0 < ∫ z, ρ₀ z := by
    have hball_le : ∀ z ∈ Metric.ball (0 : EuclideanVec d) (1 / 2), (1 : ℝ) ≤ ρ₀ z := by
      intro z hz
      rw [Metric.mem_ball, dist_zero_right] at hz
      have hmem : ‖z‖ ^ 2 ∈ Metric.closedBall (0 : ℝ) b.rIn := by
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
        change ‖z‖ ^ 2 ≤ 1 / 4
        nlinarith [norm_nonneg z]
      rw [show ρ₀ z = 1 from b.one_of_mem_closedBall hmem]
    have h1 : ∫ z in Metric.ball (0 : EuclideanVec d) (1 / 2), (1 : ℝ) ≤
        ∫ z in Metric.ball (0 : EuclideanVec d) (1 / 2), ρ₀ z := by
      refine setIntegral_mono_on (integrableOn_const (by exact measure_ball_lt_top.ne))
        hρ₀_int.integrableOn Metric.isOpen_ball.measurableSet hball_le
    have h2 : ∫ z in Metric.ball (0 : EuclideanVec d) (1 / 2), ρ₀ z ≤ ∫ z, ρ₀ z :=
      setIntegral_le_integral hρ₀_int (.of_forall hρ₀_nn)
    have hvol_pos : (0 : ℝ) < (volume (Metric.ball (0 : EuclideanVec d) (1 / 2))).toReal :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 (by norm_num)).ne' measure_ball_lt_top.ne
    have hconst : ∫ _z in Metric.ball (0 : EuclideanVec d) (1 / 2), (1 : ℝ) =
        (volume (Metric.ball (0 : EuclideanVec d) (1 / 2))).toReal := by
      simp [Measure.real]
    linarith
  let c : ℝ := (∫ z, ρ₀ z)⁻¹
  refine ⟨fun z => c * ρ₀ z, contDiff_const.mul hρ₀_cd,
    fun z => mul_nonneg (inv_nonneg.mpr hρ₀_pos.le) (hρ₀_nn z), ?_, ?_, ?_⟩
  · intro z hz
    exact hρ₀_supp (fun h0 => hz (by simp [h0]))
  · rw [integral_const_mul]
    exact inv_mul_cancel₀ hρ₀_pos.ne'
  · intro R z
    simp [ρ₀, haar_orthApply_norm]

private noncomputable def logCutoffAB (a b t : ℝ) : ℝ :=
  min 1 (max 0 (Real.log (t / a) / Real.log (b / a)))

private lemma logCutoffAB_bounds (a b t : ℝ) :
    0 ≤ logCutoffAB a b t ∧ logCutoffAB a b t ≤ 1 := by
  unfold logCutoffAB
  exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

private lemma logCutoffAB_eq_zero {a b t : ℝ} (ha : 0 < a) (hab : a < b)
    (ht0 : 0 ≤ t) (ht : t ≤ a) : logCutoffAB a b t = 0 := by
  have hlog_pos : 0 < Real.log (b / a) := Real.log_pos ((one_lt_div ha).mpr hab)
  have hlog_le : Real.log (t / a) ≤ 0 := by
    rcases eq_or_lt_of_le ht0 with rfl | _
    · simp
    · exact Real.log_nonpos (div_nonneg ht0 ha.le) ((div_le_one ha).mpr ht)
  have hdiv_le : Real.log (t / a) / Real.log (b / a) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hlog_le hlog_pos.le
  rw [logCutoffAB, max_eq_left hdiv_le, min_eq_right zero_le_one]

private lemma logCutoffAB_eq_one {a b t : ℝ} (ha : 0 < a) (hab : a < b) (ht : b ≤ t) :
    logCutoffAB a b t = 1 := by
  have hlog_pos : 0 < Real.log (b / a) := Real.log_pos ((one_lt_div ha).mpr hab)
  have hlog_ge : Real.log (b / a) ≤ Real.log (t / a) :=
    Real.log_le_log (div_pos (ha.trans hab) ha) (div_le_div_of_nonneg_right ht ha.le)
  have hdiv_ge : 1 ≤ Real.log (t / a) / Real.log (b / a) := (one_le_div hlog_pos).mpr hlog_ge
  rw [logCutoffAB, max_eq_right (zero_le_one.trans hdiv_ge), min_eq_left hdiv_ge]

private lemma logCutoffAB_eq_log {a b t : ℝ} (ha : 0 < a) (hab : a < b)
    (ht1 : a ≤ t) (ht2 : t ≤ b) :
    logCutoffAB a b t = Real.log (t / a) / Real.log (b / a) := by
  have hlog_pos : 0 < Real.log (b / a) := Real.log_pos ((one_lt_div ha).mpr hab)
  have hge0 : 0 ≤ Real.log (t / a) / Real.log (b / a) :=
    div_nonneg (Real.log_nonneg ((one_le_div ha).mpr ht1)) hlog_pos.le
  have hle1 : Real.log (t / a) / Real.log (b / a) ≤ 1 := by
    rw [div_le_one hlog_pos]
    exact Real.log_le_log (div_pos (ha.trans_le ht1) ha) (div_le_div_of_nonneg_right ht2 ha.le)
  rw [logCutoffAB, max_eq_right hge0, min_eq_right hle1]

private lemma abs_logCutoffAB_sub_le {a b m s t : ℝ} (ha : 0 < a) (hab : a < b)
    (hm : 0 < m) (hs : m ≤ s) (ht : m ≤ t) :
    |logCutoffAB a b t - logCutoffAB a b s| ≤ |t - s| / (m * Real.log (b / a)) := by
  have hlog_pos : 0 < Real.log (b / a) := Real.log_pos ((one_lt_div ha).mpr hab)
  by_cases hmb : b ≤ m
  · rw [logCutoffAB_eq_one ha hab (hmb.trans ht), logCutoffAB_eq_one ha hab (hmb.trans hs),
      sub_self, abs_zero]
    positivity
  · push Not at hmb
    let clamp : ℝ → ℝ := fun u => max a (min b u)
    have hclamp_mem : ∀ u, a ≤ clamp u ∧ clamp u ≤ b := fun u =>
      ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩
    have hclamp_ge : ∀ u, m ≤ u → m ≤ clamp u := fun u hu =>
      le_trans (le_min hmb.le hu) (le_max_right _ _)
    have hφ_clamp : ∀ u, 0 ≤ u → logCutoffAB a b u = logCutoffAB a b (clamp u) := fun u hu0 => by
      by_cases h1 : u ≤ a
      · have hc : clamp u = a := by
          simp only [clamp, min_eq_right (h1.trans hab.le), max_eq_left h1]
        rw [hc, logCutoffAB_eq_zero ha hab hu0 h1, logCutoffAB_eq_zero ha hab ha.le le_rfl]
      · push Not at h1
        by_cases h2 : b ≤ u
        · have hc : clamp u = b := by
            simp only [clamp, min_eq_left h2, max_eq_right hab.le]
          rw [hc, logCutoffAB_eq_one ha hab h2, logCutoffAB_eq_one ha hab le_rfl]
        · push Not at h2
          have hc : clamp u = u := by
            simp only [clamp, min_eq_right h2.le, max_eq_right h1.le]
          rw [hc]
    have hclamp_lip : |clamp t - clamp s| ≤ |t - s| := by
      have hmin_lip : |min b t - min b s| ≤ |t - s| := by
        simp only [min_def]
        split_ifs <;> rw [abs_le] <;> constructor <;>
          linarith [le_abs_self (t - s), neg_le_abs (t - s)]
      have hmax_lip : |max a (min b t) - max a (min b s)| ≤ |min b t - min b s| := by
        simp only [max_def]
        split_ifs <;> rw [abs_le] <;> constructor <;>
          linarith [le_abs_self (min b t - min b s), neg_le_abs (min b t - min b s)]
      exact hmax_lip.trans hmin_lip
    have hAux : ∀ u v : ℝ, a ≤ u → u ≤ v → v ≤ b → m ≤ u →
        |logCutoffAB a b v - logCutoffAB a b u| ≤ (v - u) / (m * Real.log (b / a)) := by
      intro u v hu1 huv hv2 hum
      have hu_pos : 0 < u := ha.trans_le hu1
      have hv_pos : 0 < v := hu_pos.trans_le huv
      rw [logCutoffAB_eq_log ha hab hu1 (huv.trans hv2),
        logCutoffAB_eq_log ha hab (hu1.trans huv) hv2]
      have hsub : Real.log (v / a) / Real.log (b / a) - Real.log (u / a) / Real.log (b / a) =
          Real.log (v / u) / Real.log (b / a) := by
        rw [← sub_div, ← Real.log_div (div_pos hv_pos ha).ne' (div_pos hu_pos ha).ne']
        congr 2; field_simp [ha.ne', hu_pos.ne']
      rw [hsub, abs_of_nonneg (div_nonneg (Real.log_nonneg ((one_le_div hu_pos).mpr huv)) hlog_pos.le)]
      have hlog_le : Real.log (v / u) ≤ (v - u) / u := by
        calc Real.log (v / u) ≤ v / u - 1 := Real.log_le_sub_one_of_pos (div_pos hv_pos hu_pos)
          _ = (v - u) / u := by field_simp [hu_pos.ne']
      calc Real.log (v / u) / Real.log (b / a)
          ≤ ((v - u) / u) / Real.log (b / a) := div_le_div_of_nonneg_right hlog_le hlog_pos.le
        _ = (v - u) / (u * Real.log (b / a)) := div_div _ _ _
        _ ≤ (v - u) / (m * Real.log (b / a)) :=
            div_le_div_of_nonneg_left (sub_nonneg.mpr huv) (mul_pos hm hlog_pos)
              (mul_le_mul_of_nonneg_right hum hlog_pos.le)
    rw [hφ_clamp t (hm.le.trans ht), hφ_clamp s (hm.le.trans hs)]
    rcases le_total (clamp s) (clamp t) with hst | hts
    · calc |logCutoffAB a b (clamp t) - logCutoffAB a b (clamp s)|
          ≤ (clamp t - clamp s) / (m * Real.log (b / a)) :=
            hAux (clamp s) (clamp t) (hclamp_mem s).1 hst (hclamp_mem t).2 (hclamp_ge s hs)
        _ ≤ |clamp t - clamp s| / (m * Real.log (b / a)) :=
            div_le_div_of_nonneg_right (le_abs_self _) (mul_pos hm hlog_pos).le
        _ ≤ |t - s| / (m * Real.log (b / a)) :=
            div_le_div_of_nonneg_right hclamp_lip (mul_pos hm hlog_pos).le
    · rw [abs_sub_comm]
      calc |logCutoffAB a b (clamp s) - logCutoffAB a b (clamp t)|
          ≤ (clamp s - clamp t) / (m * Real.log (b / a)) :=
            hAux (clamp t) (clamp s) (hclamp_mem t).1 hts (hclamp_mem s).2 (hclamp_ge t ht)
        _ ≤ |clamp t - clamp s| / (m * Real.log (b / a)) :=
            div_le_div_of_nonneg_right (by rw [abs_sub_comm]; exact le_abs_self _)
              (mul_pos hm hlog_pos).le
        _ ≤ |t - s| / (m * Real.log (b / a)) :=
            div_le_div_of_nonneg_right hclamp_lip (mul_pos hm hlog_pos).le

private lemma integral_comp_orthApply {d : ℕ} (R : OrthGroup (EuclideanVec d))
    (f : EuclideanVec d → ℝ) :
    ∫ z : EuclideanVec d, f (orthApply R z) = ∫ z : EuclideanVec d, f z := by
  let e := orthToLinearIsometryEquiv R
  exact e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding f

private lemma integral_comp_neg_orthApply {d : ℕ} (R : OrthGroup (EuclideanVec d))
    (f : EuclideanVec d → ℝ) :
    ∫ z : EuclideanVec d, f (-(orthApply R z)) = ∫ z : EuclideanVec d, f z := by
  have h1 := integral_comp_orthApply R (fun w => f (-w))
  simpa [integral_neg_eq_self] using h1

private lemma measurable_of_continuousOn_zero_compl {d : ℕ}
    {U : Set (EuclideanVec d)} {f : EuclideanVec d → ℝ}
    (hU : IsOpen U) (hcont : ContinuousOn f U) (hzero : ∀ u, u ∉ U → f u = 0) :
    Measurable f := by
  refine measurable_of_isOpen fun W hW => ?_
  have h1 : IsOpen (U ∩ f ⁻¹' W) := hcont.isOpen_inter_preimage hU hW
  by_cases h0W : (0 : ℝ) ∈ W
  · have heq : f ⁻¹' W = (U ∩ f ⁻¹' W) ∪ Uᶜ := by
      ext u; by_cases hu : u ∈ U <;> simp [hu, hzero, h0W]
    rw [heq]; exact h1.measurableSet.union hU.measurableSet.compl
  · have heq : f ⁻¹' W = U ∩ f ⁻¹' W := by
      ext u; by_cases hu : u ∈ U <;> simp [hu, hzero, h0W]
    rw [heq]; exact h1.measurableSet

private lemma ballPullback_measurable_bdd {x₀ : M.core.Carrier} {R₀ : ℝ}
    (φ₀ : Metric.ball x₀ R₀ ≃ Metric.ball (0 : EuclideanVec d) R₀)
    (hφ₀_isom : ∀ a b : Metric.ball x₀ R₀, dist a.1 b.1 = dist (φ₀ a).1 (φ₀ b).1)
    {g : M.core.Carrier → ℝ} (hg_cont : Continuous g) (hg_bdd : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    let f₀ : EuclideanVec d → ℝ := fun u =>
      if hu : u ∈ Metric.ball (0 : EuclideanVec d) R₀ then g (φ₀.symm ⟨u, hu⟩).1 else 0
    Measurable f₀ ∧ LocallyIntegrable f₀ volume ∧ ∀ u, ‖f₀ u‖ ≤ 1 := by
  intro f₀
  have hcont_on : ContinuousOn f₀ (Metric.ball (0 : EuclideanVec d) R₀) := by
    intro u hu
    rw [Metric.continuousWithinAt_iff]
    intro δ hδ
    obtain ⟨γ, hγ, hγ_spec⟩ := Metric.continuous_iff.mp hg_cont (φ₀.symm ⟨u, hu⟩).1 δ hδ
    refine ⟨γ, hγ, fun v hv hvu => ?_⟩
    simp only [f₀, hu, hv, ↓reduceDIte]
    apply hγ_spec
    have hisom := hφ₀_isom (φ₀.symm ⟨v, hv⟩) (φ₀.symm ⟨u, hu⟩)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hisom
    rw [hisom]; exact hvu
  have hmeas : Measurable f₀ :=
    measurable_of_continuousOn_zero_compl Metric.isOpen_ball hcont_on
      (fun u hu => by simp only [f₀, hu, ↓reduceDIte])
  have hbdd : ∀ u, ‖f₀ u‖ ≤ 1 := fun u => by
    by_cases hu : u ∈ Metric.ball (0 : EuclideanVec d) R₀
    · simp only [f₀, hu, ↓reduceDIte]
      rw [Real.norm_of_nonneg (hg_bdd _).1]; exact (hg_bdd _).2
    · simp only [f₀, hu, ↓reduceDIte, norm_zero, zero_le_one]
  have hind_int : Integrable (Set.indicator (Metric.ball (0 : EuclideanVec d) R₀) (fun _ => (1 : ℝ))) volume :=
    (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr
      (integrableOn_const measure_ball_lt_top.ne)
  have hint : Integrable f₀ volume := by
    refine hind_int.mono' hmeas.aestronglyMeasurable (.of_forall fun u => ?_)
    by_cases hu : u ∈ Metric.ball (0 : EuclideanVec d) R₀
    · rw [Set.indicator_of_mem hu]; exact hbdd u
    · simp only [f₀, hu, ↓reduceDIte, norm_zero, Set.indicator_of_notMem hu, le_rfl]
  exact ⟨hmeas, hint.locallyIntegrable, hbdd⟩

private lemma mollifierKernel_props {d : ℕ} {ρ : EuclideanVec d → ℝ}
    (hρ_smooth : ContDiff ℝ (⊤ : ℕ∞) ρ) (hρ_nn : ∀ z, 0 ≤ ρ z)
    (hρ_supp : Function.support ρ ⊆ Metric.ball 0 1) (hρ_int : ∫ z, ρ z = 1)
    (hρ_rad : ∀ (R : OrthGroup (EuclideanVec d)) (z : EuclideanVec d), ρ (orthApply R z) = ρ z)
    {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ (⊤ : ℕ∞) (mollifierKernel ρ ε) ∧
    (∀ z, 0 ≤ mollifierKernel ρ ε z) ∧
    Function.support (mollifierKernel ρ ε) ⊆ Metric.ball 0 ε ∧
    HasCompactSupport (mollifierKernel ρ ε) ∧
    ∫ z, mollifierKernel ρ ε z = 1 ∧
    Integrable (mollifierKernel ρ ε) volume ∧
    (∀ (R : OrthGroup (EuclideanVec d)) (z : EuclideanVec d),
      mollifierKernel ρ ε (orthApply R z) = mollifierKernel ρ ε z) ∧
    (∀ z : EuclideanVec d, mollifierKernel ρ ε (-z) = mollifierKernel ρ ε z) := by
  have hK_cd : ContDiff ℝ (⊤ : ℕ∞) (mollifierKernel ρ ε) :=
    contDiff_const.mul (hρ_smooth.comp (contDiff_id.const_smul ε⁻¹))
  have hK_nn : ∀ z, 0 ≤ mollifierKernel ρ ε z := fun z =>
    mul_nonneg (inv_nonneg.mpr (pow_nonneg hε.le d)) (hρ_nn _)
  have hK_supp : Function.support (mollifierKernel ρ ε) ⊆ Metric.ball 0 ε := by
    intro z hz
    simp only [Function.mem_support, mollifierKernel, mul_ne_zero_iff] at hz
    have hmem : ε⁻¹ • z ∈ Metric.ball (0 : EuclideanVec d) 1 := hρ_supp hz.2
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
      at hmem
    rw [Metric.mem_ball, dist_zero_right]
    have h1 := mul_lt_mul_of_pos_left hmem hε
    rwa [← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul, mul_one] at h1
  have hK_csupp : HasCompactSupport (mollifierKernel ρ ε) := by
    rw [HasCompactSupport]
    exact (isCompact_closedBall (0 : EuclideanVec d) ε).of_isClosed_subset isClosed_closure
      (closure_minimal (hK_supp.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall)
  have hK_int_eq : ∫ z, mollifierKernel ρ ε z = 1 := by
    simp only [mollifierKernel, integral_const_mul]
    rw [Measure.integral_comp_smul (μ := volume) ρ ε⁻¹, finrank_euclideanSpace_fin,
      inv_pow, inv_inv, abs_of_nonneg (pow_nonneg hε.le d), smul_eq_mul, hρ_int, mul_one]
    exact inv_mul_cancel₀ (pow_pos hε d).ne'
  have hK_int : Integrable (mollifierKernel ρ ε) volume :=
    hK_cd.continuous.integrable_of_hasCompactSupport hK_csupp
  have hK_rad : ∀ (R : OrthGroup (EuclideanVec d)) (z : EuclideanVec d),
      mollifierKernel ρ ε (orthApply R z) = mollifierKernel ρ ε z := fun R z => by
    simp only [mollifierKernel, ← orthApply_smul, hρ_rad]
  have hK_even : ∀ z : EuclideanVec d, mollifierKernel ρ ε (-z) = mollifierKernel ρ ε z := fun z => by
    have := hK_rad ⟨⟨-ContinuousLinearMap.id ℝ (EuclideanVec d),
      -ContinuousLinearMap.id ℝ (EuclideanVec d),
      ContinuousLinearMap.ext fun v => by simp,
      ContinuousLinearMap.ext fun v => by simp⟩, fun v => by simp⟩ z
    simpa [orthApply] using this
  exact ⟨hK_cd, hK_nn, hK_supp, hK_csupp, hK_int_eq, hK_int, hK_rad, hK_even⟩

private lemma norm_fderiv_spatialMollify_zero_le {d : ℕ} {ρ f₀ : EuclideanVec d → ℝ}
    {ε L : ℝ} (hε : 0 < ε) (hL : 0 ≤ L)
    (hK_cd : ContDiff ℝ (⊤ : ℕ∞) (mollifierKernel ρ ε))
    (hK_nn : ∀ z, 0 ≤ mollifierKernel ρ ε z)
    (hK_supp : Function.support (mollifierKernel ρ ε) ⊆ Metric.ball 0 ε)
    (hK_csupp : HasCompactSupport (mollifierKernel ρ ε))
    (hK_int_eq : ∫ z, mollifierKernel ρ ε z = 1)
    (hK_int : Integrable (mollifierKernel ρ ε) volume)
    (hf₀_meas : Measurable f₀) (hf₀_loc : LocallyIntegrable f₀ volume)
    (hf₀_bdd : ∀ u, ‖f₀ u‖ ≤ 1)
    (hf₀_lip : ∀ u w : EuclideanVec d, ‖u‖ < ε → w ∈ Metric.ball (0 : EuclideanVec d) ε →
      |f₀ (u - w) - f₀ (0 - w)| ≤ L * ‖u‖) :
    ‖fderiv ℝ (spatialMollify ρ ε f₀) 0‖ ≤ L := by
  have hS_cd : ContDiff ℝ (⊤ : ℕ∞) (spatialMollify ρ ε f₀) := by
    rw [spatialMollify_eq_convolution]
    exact hK_csupp.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ) hK_cd hf₀_loc
  refine ContinuousLinearMap.opNorm_le_bound _ hL fun v => ?_
  have hdiff0 : DifferentiableAt ℝ (spatialMollify ρ ε f₀) 0 :=
    (hS_cd.differentiable (by simp)) 0
  have hcurve : HasDerivAt (fun t : ℝ => spatialMollify ρ ε f₀ (t • v))
      ((fderiv ℝ (spatialMollify ρ ε f₀) 0) v) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    have h2 : HasFDerivAt (spatialMollify ρ ε f₀) (fderiv ℝ (spatialMollify ρ ε f₀) 0)
        ((0 : ℝ) • v) := by simpa using hdiff0.hasFDerivAt
    exact h2.comp_hasDerivAt 0 h1
  have htend_lhs : Tendsto (fun t : ℝ =>
      ‖(t⁻¹ : ℝ) • (spatialMollify ρ ε f₀ (t • v) - spatialMollify ρ ε f₀ 0)‖)
      (𝓝[>] 0) (𝓝 ‖(fderiv ℝ (spatialMollify ρ ε f₀) 0) v‖) := by
    simpa [slope_def_module, zero_smul] using hcurve.tendsto_slope_zero_right.norm
  have hint_shift : ∀ u₀ : EuclideanVec d,
      Integrable (fun w => mollifierKernel ρ ε w * f₀ (u₀ - w)) volume := fun u₀ => by
    have hmeas_s : Measurable (fun w => f₀ (u₀ - w)) :=
      hf₀_meas.comp (continuous_const.sub continuous_id).measurable
    refine hK_int.mono' (hK_cd.continuous.measurable.mul hmeas_s).aestronglyMeasurable
      (.of_forall fun w => ?_)
    rw [norm_mul, Real.norm_of_nonneg (hK_nn w)]
    calc mollifierKernel ρ ε w * ‖f₀ (u₀ - w)‖ ≤ mollifierKernel ρ ε w * 1 :=
          mul_le_mul_of_nonneg_left (hf₀_bdd _) (hK_nn w)
      _ = mollifierKernel ρ ε w := mul_one _
  have hev_le : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ‖(t⁻¹ : ℝ) • (spatialMollify ρ ε f₀ (t • v) - spatialMollify ρ ε f₀ 0)‖ ≤ L * ‖v‖ := by
    set δt : ℝ := ε / (‖v‖ + 1)
    have hδt : 0 < δt := by positivity
    filter_upwards [Ioo_mem_nhdsGT hδt] with t ⟨ht0, ht_lt⟩
    have htv_lt : ‖t • v‖ < ε := by
      rw [norm_smul, Real.norm_of_nonneg ht0.le]
      have h1 : t * (‖v‖ + 1) < ε := by
        have := mul_lt_mul_of_pos_right ht_lt (by positivity : 0 < ‖v‖ + 1)
        rwa [div_mul_cancel₀ _ (by positivity)] at this
      nlinarith
    have hdiff_eq : spatialMollify ρ ε f₀ (t • v) - spatialMollify ρ ε f₀ 0 =
        ∫ w, mollifierKernel ρ ε w * (f₀ (t • v - w) - f₀ (0 - w)) := by
      simp only [spatialMollify]
      rw [← integral_sub (hint_shift (t • v)) (hint_shift 0)]
      congr 1; ext w; ring
    have hpt_le : ∀ w : EuclideanVec d,
        ‖mollifierKernel ρ ε w * (f₀ (t • v - w) - f₀ (0 - w))‖ ≤
          (L * ‖t • v‖) * mollifierKernel ρ ε w := fun w => by
      by_cases hKw : mollifierKernel ρ ε w = 0
      · simp [hKw]
      · rw [norm_mul, Real.norm_of_nonneg (hK_nn w), Real.norm_eq_abs]
        calc mollifierKernel ρ ε w * |f₀ (t • v - w) - f₀ (0 - w)|
            ≤ mollifierKernel ρ ε w * (L * ‖t • v‖) :=
              mul_le_mul_of_nonneg_left (hf₀_lip (t • v) w htv_lt (hK_supp hKw)) (hK_nn w)
          _ = (L * ‖t • v‖) * mollifierKernel ρ ε w := mul_comm _ _
    have hint_le : ‖spatialMollify ρ ε f₀ (t • v) - spatialMollify ρ ε f₀ 0‖ ≤ L * ‖t • v‖ := by
      rw [hdiff_eq]
      calc ‖∫ w, mollifierKernel ρ ε w * (f₀ (t • v - w) - f₀ (0 - w))‖
          ≤ ∫ w, ‖mollifierKernel ρ ε w * (f₀ (t • v - w) - f₀ (0 - w))‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ w, (L * ‖t • v‖) * mollifierKernel ρ ε w :=
            integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
              (hK_int.const_mul _) (.of_forall hpt_le)
        _ = L * ‖t • v‖ := by rw [integral_const_mul, hK_int_eq, mul_one]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht0.le)]
    calc t⁻¹ * ‖spatialMollify ρ ε f₀ (t • v) - spatialMollify ρ ε f₀ 0‖
        ≤ t⁻¹ * (L * ‖t • v‖) := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr ht0.le)
      _ = t⁻¹ * (L * (t * ‖v‖)) := by rw [norm_smul, Real.norm_of_nonneg ht0.le]
      _ = L * ‖v‖ := by field_simp [ht0.ne']
  exact le_of_tendsto htend_lhs hev_le

/-- **Lemma 2.4 (Logarithmic capacity cutoffs near `Σ` on `M°`):**
    With the regular scale, there exist `η₀ ∈ (0, 1/4)` and `C₂ > 0` such that for every `η ∈ (0, η₀)`,
    there exists `ψ_η ∈ C_c^∞(M°)` with `0 ≤ ψ_η ≤ 1`, `ψ_η = 1` on `{r ≥ η}`,
    `ψ_η = 0` on `{r ≤ η² / 8}`, and `∫_{M°} ‖∇_x ψ_η‖² dVol ≤ C₂ / log(1/η)`. -/
theorem lemma_2_4_log_cutoff_mfd (hne : FlatBounds M) :
    ∃ (η₀ : ℝ) (C₂ : ℝ), 0 < η₀ ∧ η₀ < 1 / 4 ∧ 0 < C₂ ∧
      ∀ η : ℝ, 0 < η → η < η₀ →
        ∃ ψ : MReg M → ℝ,
          IsSmoothCompactOnM M ψ ∧
          (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧
          (∀ x, η ≤ distToSigma M x → ψ x = 1) ∧
          (∀ x, distToSigma M x ≤ η ^ 2 / 8 → ψ x = 0) ∧
          (∫⁻ x : MReg M, ENNReal.ofReal (spatialGradNormSqOnM M ψ x)
              ∂(Measure.comap Subtype.val M.core.vol) ≤
            ENNReal.ofReal (C₂ / Real.log (1 / η))) := by
  obtain ⟨_, ⟨C₁, hC₁_pos, hvol_tube⟩, ⟨c₀, hc₀_pos, hc₀_le, hballs⟩⟩ := id hne
  obtain ⟨ρ, hρ_smooth, hρ_nn, hρ_supp, hρ_int, hρ_rad⟩ := exists_radial_mollifier d
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨1 / 16, 128 * C₁ / Real.log 2, by norm_num, by norm_num, by positivity, ?_⟩
  intro η hη0 hη_lt
  have hη_lt4 : η < 1 / 4 := by linarith
  have hη_lt1 : η < 1 := by linarith
  set a : ℝ := 2 * η ^ 2
  set b : ℝ := η / 2
  have ha_pos : 0 < a := by positivity
  have hab : a < b := by simp only [a, b]; nlinarith
  set ε : ℝ := c₀ * η ^ 2 / 16
  have hε_pos : 0 < ε := by positivity
  have hε_le : ε ≤ η ^ 2 / 32 := by simp only [ε]; nlinarith
  have hlog_inv_pos : 0 < Real.log (1 / η) := Real.log_pos (one_lt_one_div hη0 hη_lt1)
  have hlog_ba_pos : 0 < Real.log (b / a) := Real.log_pos ((one_lt_div ha_pos).mpr hab)
  have hlog_ba_ge : Real.log (1 / η) / 2 ≤ Real.log (b / a) := by
    have hba_eq : b / a = 1 / (4 * η) := by simp only [a, b]; field_simp [hη0.ne']; ring
    have hsq : 1 / η ≤ (b / a) ^ 2 := by
      rw [hba_eq, one_div_pow, one_div_le_one_div hη0 (by positivity)]
      nlinarith
    have h1 := Real.log_le_log (by positivity) hsq
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith
  let ψtilde : M.core.Carrier → ℝ := fun x => logCutoffAB a b (regularScale x M.core.Sigma)
  have hψtilde_bounds : ∀ x, 0 ≤ ψtilde x ∧ ψtilde x ≤ 1 := fun x =>
    logCutoffAB_bounds a b _
  have hψtilde_cont : Continuous ψtilde := by
    have hinf_cont : Continuous (fun x : M.core.Carrier => regularScale x M.core.Sigma) :=
      continuous_regularScale_pt M.core.Sigma
    have hlog_c : ContinuousOn (fun t : ℝ => logCutoffAB a b t) (Set.Ici 0) := by
      intro t₀ ht₀_mem
      rw [Metric.continuousWithinAt_iff]
      intro δ hδ
      by_cases ht₀ : t₀ ≤ a / 2
      · refine ⟨a / 2, by positivity, fun t ht_mem ht => ?_⟩
        rw [Real.dist_eq] at ht
        have hta : t ≤ a := by linarith [abs_lt.mp ht]
        have ht0_a : t₀ ≤ a := by linarith
        rw [logCutoffAB_eq_zero ha_pos hab ht_mem hta, logCutoffAB_eq_zero ha_pos hab ht₀_mem ht0_a,
          dist_self]
        exact hδ
      · push Not at ht₀
        set m : ℝ := a / 4
        have hm : 0 < m := by positivity
        refine ⟨min (a / 4) (δ * (m * Real.log (b / a))), lt_min (by positivity) (by positivity),
          fun t _ht_mem ht => ?_⟩
        rw [Real.dist_eq] at ht ⊢
        have htm : m ≤ t := by
          have := (abs_lt.mp (lt_of_lt_of_le ht (min_le_left _ _))).1
          simp only [m]; linarith
        have ht0m : m ≤ t₀ := by simp only [m]; linarith
        have hlip := abs_logCutoffAB_sub_le ha_pos hab hm ht0m htm
        have hlt2 : |t - t₀| < δ * (m * Real.log (b / a)) := lt_of_lt_of_le ht (min_le_right _ _)
        calc |logCutoffAB a b t - logCutoffAB a b t₀|
            ≤ |t - t₀| / (m * Real.log (b / a)) := hlip
          _ < (δ * (m * Real.log (b / a))) / (m * Real.log (b / a)) :=
              div_lt_div_of_pos_right hlt2 (mul_pos hm hlog_ba_pos)
          _ = δ := mul_div_cancel_right₀ δ (mul_pos hm hlog_ba_pos).ne'
    exact hlog_c.comp_continuous hinf_cont (fun _ => regularScale_nonneg)
  obtain ⟨hK_cd, hK_nn, hK_supp, hK_csupp, hK_int_eq, hK_int, hK_rad, hK_even⟩ :=
    mollifierKernel_props hρ_smooth hρ_nn hρ_supp hρ_int hρ_rad hε_pos
  -- Choose canonical global Euclidean ball for each `x : MReg M`
  let getBall : ∀ x : MReg M,
      { φ : Metric.ball x.1 (c₀ * distToSigma M x) ≃
              Metric.ball (0 : EuclideanVec d) (c₀ * distToSigma M x) //
        φ ⟨x.1, Metric.mem_ball_self (mul_pos hc₀_pos (distToSigma_pos M hne x))⟩ =
          ⟨0, Metric.mem_ball_self (mul_pos hc₀_pos (distToSigma_pos M hne x))⟩ ∧
        ∀ a b : Metric.ball x.1 (c₀ * distToSigma M x), dist a.1 b.1 = dist (φ a).1 (φ b).1 } :=
    fun x =>
      let hb := (hballs x.1 x.2).2
      ⟨Classical.choose hb, Classical.choose_spec hb⟩
  -- Define `ψ : MReg M → ℝ` by radial mollification inside `getBall x`
  let ψ : MReg M → ℝ := fun x =>
    if h : ε < c₀ * distToSigma M x then
      let φx := (getBall x).1
      ∫ z : EuclideanVec d,
        mollifierKernel ρ ε z *
          if hz : z ∈ Metric.ball (0 : EuclideanVec d) (c₀ * distToSigma M x) then
            ψtilde (φx.symm ⟨z, hz⟩).1
          else 0
    else 0
  -- Key property 1: `0 ≤ ψ x ≤ 1`
  have hψ_bounds : ∀ x : MReg M, 0 ≤ ψ x ∧ ψ x ≤ 1 := by
    intro x
    by_cases h : ε < c₀ * distToSigma M x
    · simp only [ψ, h, ↓reduceDIte]
      refine ⟨integral_nonneg fun z => mul_nonneg (hK_nn z)
        (by split_ifs; exact (hψtilde_bounds _).1; exact le_rfl), ?_⟩
      calc ∫ z : EuclideanVec d, mollifierKernel ρ ε z *
              (if hz : z ∈ Metric.ball (0 : EuclideanVec d) (c₀ * distToSigma M x) then
                ψtilde ((getBall x).1.symm ⟨z, hz⟩).1 else 0)
          ≤ ∫ z : EuclideanVec d, mollifierKernel ρ ε z := by
            refine integral_mono_of_nonneg (.of_forall fun z => mul_nonneg (hK_nn z)
              (by split_ifs; exact (hψtilde_bounds _).1; exact le_rfl)) hK_int (.of_forall fun z => ?_)
            have hle1 : (if hz : z ∈ Metric.ball (0 : EuclideanVec d) (c₀ * distToSigma M x) then
                ψtilde ((getBall x).1.symm ⟨z, hz⟩).1 else 0) ≤ 1 := by
              split_ifs
              · exact (hψtilde_bounds _).2
              · exact zero_le_one
            calc mollifierKernel ρ ε z * _ ≤ mollifierKernel ρ ε z * 1 :=
                  mul_le_mul_of_nonneg_left hle1 (hK_nn z)
              _ = mollifierKernel ρ ε z := mul_one _
        _ = 1 := hK_int_eq
    · simp only [ψ, h, ↓reduceDIte]; exact ⟨le_rfl, zero_le_one⟩
  -- Key property 2: `ψ x = 0` whenever `distToSigma M x < η ^ 2`
  have hψ_zero_of_lt : ∀ x : MReg M, distToSigma M x < η ^ 2 → ψ x = 0 := by
    intro x hx
    by_cases h : ε < c₀ * distToSigma M x
    · simp only [ψ, h, ↓reduceDIte]
      refine integral_eq_zero_of_ae (.of_forall fun z => ?_)
      by_cases hKz : mollifierKernel ρ ε z = 0
      · simp [hKz]
      · have hz_ball : z ∈ Metric.ball (0 : EuclideanVec d) ε := hK_supp hKz
        have hz_R : z ∈ Metric.ball (0 : EuclideanVec d) (c₀ * distToSigma M x) :=
          Metric.ball_subset_ball h.le hz_ball
        simp only [hz_R, ↓reduceDIte]
        have hd : dist ((getBall x).1.symm ⟨z, hz_R⟩).1 x.1 < ε := by
          have h1 := (getBall x).2.2 ((getBall x).1.symm ⟨z, hz_R⟩)
            ⟨x.1, Metric.mem_ball_self (mul_pos hc₀_pos (distToSigma_pos M hne x))⟩
          rw [Equiv.apply_symm_apply, (getBall x).2.1] at h1
          rw [h1]
          exact Metric.mem_ball.mp hz_ball
        have hinf : regularScale ((getBall x).1.symm ⟨z, hz_R⟩).1 M.core.Sigma ≤ a := by
          have htri := regularScale_le_regularScale_add_dist (x := ((getBall x).1.symm ⟨z, hz_R⟩).1)
            (y := x.1) (s := M.core.Sigma)
          change regularScale x.1 M.core.Sigma < η ^ 2 at hx
          simp only [a]; linarith
        have h0 : ψtilde ((getBall x).1.symm ⟨z, hz_R⟩).1 = 0 :=
          logCutoffAB_eq_zero ha_pos hab regularScale_nonneg hinf
        rw [h0, mul_zero]; rfl
    · simp only [ψ, h, ↓reduceDIte]
  -- Key property 3: `ψ x = 1` whenever `b + ε < distToSigma M x` (in particular `η ≤ distToSigma M x`)
  have hψ_one_of_gt : ∀ x : MReg M, b + ε < distToSigma M x → ψ x = 1 := by
    intro x hx
    have hR : ε < c₀ * distToSigma M x := by
      have h1 : η ^ 2 < b := by simp only [b]; nlinarith
      simp only [ε]; nlinarith
    simp only [ψ, hR, ↓reduceDIte]
    rw [← hK_int_eq]
    refine integral_congr_ae (.of_forall fun z => ?_)
    by_cases hKz : mollifierKernel ρ ε z = 0
    · simp [hKz]
    · have hz_ball : z ∈ Metric.ball (0 : EuclideanVec d) ε := hK_supp hKz
      have hz_R : z ∈ Metric.ball (0 : EuclideanVec d) (c₀ * distToSigma M x) :=
        Metric.ball_subset_ball hR.le hz_ball
      simp only [hz_R, ↓reduceDIte]
      have hd : dist x.1 ((getBall x).1.symm ⟨z, hz_R⟩).1 < ε := by
        have h1 := (getBall x).2.2 ⟨x.1, Metric.mem_ball_self (mul_pos hc₀_pos (distToSigma_pos M hne x))⟩
          ((getBall x).1.symm ⟨z, hz_R⟩)
        rw [Equiv.apply_symm_apply, (getBall x).2.1] at h1
        rw [h1, dist_comm]
        exact Metric.mem_ball.mp hz_ball
      have hinf : b ≤ regularScale ((getBall x).1.symm ⟨z, hz_R⟩).1 M.core.Sigma := by
        have htri := regularScale_le_regularScale_add_dist (x := x.1)
          (y := ((getBall x).1.symm ⟨z, hz_R⟩).1) (s := M.core.Sigma)
        change b + ε < regularScale x.1 M.core.Sigma at hx
        linarith
      have h1 : ψtilde ((getBall x).1.symm ⟨z, hz_R⟩).1 = 1 :=
        logCutoffAB_eq_one ha_pos hab hinf
      rw [h1, mul_one]
  have hψ_one_of_ge : ∀ x : MReg M, η ≤ distToSigma M x → ψ x = 1 := fun x hx =>
    hψ_one_of_gt x (by simp only [b]; nlinarith)
  -- Key local representation in `getBall x₀` for any `x₀` with `η ^ 2 ≤ distToSigma M x₀`:
  have hlocal_moll : ∀ (x₀ : MReg M) (hx₀ : η ^ 2 ≤ distToSigma M x₀),
      let R₀ := c₀ * distToSigma M x₀
      let φ₀ := (getBall x₀).1
      let f₀ : EuclideanVec d → ℝ := fun u =>
        if hu : u ∈ Metric.ball (0 : EuclideanVec d) R₀ then ψtilde (φ₀.symm ⟨u, hu⟩).1 else 0
      (∀ x : MReg M, ∀ hx : x.1 ∈ Metric.ball x₀.1 ε,
        ψ x = spatialMollify ρ ε f₀ (φ₀ ⟨x.1, Metric.ball_subset_ball (by
          simp only [ε]; nlinarith) hx⟩).1) ∧
      ContDiff ℝ (⊤ : ℕ∞) (spatialMollify ρ ε f₀) := by
    intro x₀ hx₀
    dsimp only
    set R₀ : ℝ := c₀ * distToSigma M x₀
    have hR₀_ge : 16 * ε ≤ R₀ := by simp only [R₀, ε]; nlinarith
    let φ₀ := (getBall x₀).1
    let f₀ : EuclideanVec d → ℝ := fun u =>
      if hu : u ∈ Metric.ball (0 : EuclideanVec d) R₀ then ψtilde (φ₀.symm ⟨u, hu⟩).1 else 0
    have hf₀_loc : LocallyIntegrable f₀ volume :=
      (ballPullback_measurable_bdd M φ₀ (getBall x₀).2.2 hψtilde_cont hψtilde_bounds).2.1
    refine ⟨?_, ?_⟩
    · intro x hx
      have hdist_x : dist x.1 x₀.1 < ε := Metric.mem_ball.mp hx
      have hrx_ge : distToSigma M x₀ - ε ≤ distToSigma M x := by
        have htri := regularScale_le_regularScale_add_dist (x := x₀.1) (y := x.1) (s := M.core.Sigma)
        rw [dist_comm] at htri
        change regularScale x₀.1 M.core.Sigma - ε ≤ regularScale x.1 M.core.Sigma
        linarith
      have hRx_gt : 4 * ε < c₀ * distToSigma M x := by
        have h1 : η ^ 2 / 2 < distToSigma M x := by linarith
        simp only [ε]; nlinarith
      have hRx_eps : ε < c₀ * distToSigma M x := by linarith
      have hx_R₀ : x.1 ∈ Metric.ball x₀.1 R₀ := Metric.ball_subset_ball (by linarith) hx
      obtain ⟨Rx_orth, hRx_orth⟩ := globalBall_ball_transition M
        (_hR₀ := by linarith) (hRx := mul_pos hc₀_pos (distToSigma_pos M hne x))
        (r := ε) hε_pos hRx_eps.le (by linarith)
        φ₀ (getBall x₀).2.2 (getBall x).1 (getBall x).2.1 (getBall x).2.2
      simp only [ψ, hRx_eps, ↓reduceDIte, spatialMollify]
      have hchange :
          ∫ z : EuclideanVec d, mollifierKernel ρ ε z *
            (if hz : z ∈ Metric.ball (0 : EuclideanVec d) (c₀ * distToSigma M x) then
              ψtilde ((getBall x).1.symm ⟨z, hz⟩).1 else 0) =
          ∫ z : EuclideanVec d, mollifierKernel ρ ε (-(orthApply Rx_orth z)) *
            f₀ ((φ₀ ⟨x.1, hx_R₀⟩).1 - (-(orthApply Rx_orth z))) := by
        refine integral_congr_ae (.of_forall fun z => ?_)
        dsimp only
        rw [hK_even, hK_rad]
        by_cases hKz : mollifierKernel ρ ε z = 0
        · simp [hKz]
        · have hz_eps : z ∈ Metric.ball (0 : EuclideanVec d) ε := hK_supp hKz
          have hz_Rx : z ∈ Metric.ball (0 : EuclideanVec d) (c₀ * distToSigma M x) :=
            Metric.ball_subset_ball hRx_eps.le hz_eps
          have hpt_mem : ((getBall x).1.symm ⟨z, hz_Rx⟩).1 ∈ Metric.ball x₀.1 R₀ := by
            rw [Metric.mem_ball]
            have hd := (getBall x).2.2 ((getBall x).1.symm ⟨z, hz_Rx⟩)
              ⟨x.1, Metric.mem_ball_self (mul_pos hc₀_pos (distToSigma_pos M hne x))⟩
            rw [Equiv.apply_symm_apply, (getBall x).2.1] at hd
            have hzlt : dist z 0 < ε := Metric.mem_ball.mp hz_eps
            linarith [dist_triangle ((getBall x).1.symm ⟨z, hz_Rx⟩).1 x.1 x₀.1]
          have htrans := hRx_orth z hz_eps hz_Rx hpt_mem hx_R₀
          have hu_eq : (φ₀ ⟨x.1, hx_R₀⟩).1 - (-(orthApply Rx_orth z)) =
              (φ₀ ⟨((getBall x).1.symm ⟨z, hz_Rx⟩).1, hpt_mem⟩).1 := by
            rw [htrans]; abel
          have hu_mem : (φ₀ ⟨x.1, hx_R₀⟩).1 - (-(orthApply Rx_orth z)) ∈
              Metric.ball (0 : EuclideanVec d) R₀ := by
            rw [hu_eq]; exact (φ₀ ⟨((getBall x).1.symm ⟨z, hz_Rx⟩).1, hpt_mem⟩).2
          simp only [f₀, hz_Rx, hu_mem, ↓reduceDIte]
          congr 2
          have hsub_eq : (⟨(φ₀ ⟨x.1, hx_R₀⟩).1 - (-(orthApply Rx_orth z)), hu_mem⟩ :
              Metric.ball (0 : EuclideanVec d) R₀) =
              φ₀ ⟨((getBall x).1.symm ⟨z, hz_Rx⟩).1, hpt_mem⟩ := Subtype.ext hu_eq
          rw [hsub_eq, Equiv.symm_apply_apply]
      rw [hchange]
      exact integral_comp_neg_orthApply Rx_orth
        (fun w => mollifierKernel ρ ε w * f₀ ((φ₀ ⟨x.1, hx_R₀⟩).1 - w))
    · rw [spatialMollify_eq_convolution]
      exact hK_csupp.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ) hK_cd hf₀_loc
  -- Prove `IsSmoothCompactOnM M ψ`
  have hψ_smooth : IsSmoothCompactOnM M ψ := by
    refine ⟨⟨η ^ 2, sq_pos_of_pos hη0, fun x hx => hψ_zero_of_lt x hx⟩, ?_⟩
    intro c _hc y₀ hy₀
    let x₀ : MReg M := ⟨c.invFun y₀, Set.disjoint_left.mp c.disjoint_sigma (c.invMapsTo hy₀)⟩
    have hcont_inv : ContinuousAt c.invFun y₀ :=
      c.continuousOn_invFun.continuousAt (c.isOpen_target.mem_nhds hy₀)
    by_cases hx₀_lt : distToSigma M x₀ < η ^ 2
    · have hopen_lt : IsOpen { x : M.core.Carrier | regularScale x M.core.Sigma < η ^ 2 } :=
        isOpen_lt (continuous_regularScale_pt M.core.Sigma) continuous_const
      have hnhds : c.target ∩ (c.invFun ⁻¹' { x | regularScale x M.core.Sigma < η ^ 2 }) ∈ 𝓝 y₀ :=
        Filter.inter_mem (c.isOpen_target.mem_nhds hy₀)
          (hcont_inv.preimage_mem_nhds (hopen_lt.mem_nhds hx₀_lt))
      have hev : (fun y : EuclideanVec d =>
          if hy : y ∈ c.target then
            ψ ⟨c.invFun y, Set.disjoint_left.mp c.disjoint_sigma (c.invMapsTo hy)⟩
          else 0) =ᶠ[𝓝 y₀] (fun _ => (0 : ℝ)) := by
        filter_upwards [hnhds] with y ⟨hyt, hylt⟩
        simp only [hyt, ↓reduceDIte]
        exact hψ_zero_of_lt _ hylt
      exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
    · push Not at hx₀_lt
      have hR₀_ge : 16 * ε ≤ c₀ * distToSigma M x₀ := by simp only [ε]; nlinarith
      obtain ⟨hloc_eq, hloc_cd⟩ := hlocal_moll x₀ hx₀_lt
      have hx₀_mem : c.invFun y₀ ∈ Metric.ball x₀.1 (c₀ * distToSigma M x₀) :=
        Metric.mem_ball_self (by linarith)
      obtain ⟨δ₁, R_c, hδ₁, hδ₁_tgt, hδ₁_ball, hδ₁_eq⟩ := globalBall_chart_transition M
        (_hR₀ := by linarith) (getBall x₀).1 (getBall x₀).2.2 hy₀ hx₀_mem
      have hpre_eps : c.invFun ⁻¹' Metric.ball x₀.1 ε ∈ 𝓝 y₀ :=
        hcont_inv.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε_pos))
      have hnhds : Metric.ball y₀ δ₁ ∩ (c.invFun ⁻¹' Metric.ball x₀.1 ε) ∈ 𝓝 y₀ :=
        Filter.inter_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ₁)) hpre_eps
      let aff : EuclideanVec d → EuclideanVec d := fun y =>
        orthApply R_c (y - y₀) + ((getBall x₀).1 ⟨c.invFun y₀, hx₀_mem⟩).1
      have haff_cd : ContDiff ℝ (⊤ : ℕ∞) aff :=
        ((R_c.1.val.contDiff).comp (contDiff_id.sub contDiff_const)).add contDiff_const
      have hev : (fun y : EuclideanVec d =>
          if hy : y ∈ c.target then
            ψ ⟨c.invFun y, Set.disjoint_left.mp c.disjoint_sigma (c.invMapsTo hy)⟩
          else 0) =ᶠ[𝓝 y₀]
          (fun y => spatialMollify ρ ε
            (fun u => if hu : u ∈ Metric.ball (0 : EuclideanVec d) (c₀ * distToSigma M x₀) then
              ψtilde ((getBall x₀).1.symm ⟨u, hu⟩).1 else 0) (aff y)) := by
        filter_upwards [hnhds] with y ⟨hyδ, hyeps⟩
        have hyt : y ∈ c.target := hδ₁_tgt hyδ
        simp only [hyt, ↓reduceDIte]
        rw [hloc_eq ⟨c.invFun y, Set.disjoint_left.mp c.disjoint_sigma (c.invMapsTo hyt)⟩ hyeps]
        congr 1
        exact hδ₁_eq y hyδ _
      exact ((hloc_cd.comp haff_cd).contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt
  -- Pointwise gradient norm support & bound on `MReg M`
  have hgrad_supp : ∀ x : MReg M, spatialGradNormSqOnM M ψ x ≠ 0 →
      η ^ 2 ≤ distToSigma M x ∧ distToSigma M x ≤ η := by
    intro x hne_grad
    let c := Classical.choose (M.oriented_atlas.1 x.1 x.2)
    have hc_spec := Classical.choose_spec (M.oriented_atlas.1 x.1 x.2)
    have hx_src : x.1 ∈ c.source := hc_spec.2
    have hy₀ : c.toFun x.1 ∈ c.target := c.mapsTo hx_src
    have hcont_inv : ContinuousAt c.invFun (c.toFun x.1) :=
      c.continuousOn_invFun.continuousAt (c.isOpen_target.mem_nhds hy₀)
    have hleft : c.invFun (c.toFun x.1) = x.1 := c.left_inv x.1 hx_src
    constructor
    · by_contra hlt
      push Not at hlt
      have hopen_lt : IsOpen { w : M.core.Carrier | regularScale w M.core.Sigma < η ^ 2 } :=
        isOpen_lt (continuous_regularScale_pt M.core.Sigma) continuous_const
      have hnhds : c.target ∩ (c.invFun ⁻¹' { w | regularScale w M.core.Sigma < η ^ 2 }) ∈
          𝓝 (c.toFun x.1) :=
        Filter.inter_mem (c.isOpen_target.mem_nhds hy₀)
          (hcont_inv.preimage_mem_nhds (hopen_lt.mem_nhds (by rwa [hleft])))
      have hev : (fun y : EuclideanVec d =>
          if hy : y ∈ c.target then
            ψ ⟨c.invFun y, Set.disjoint_left.mp c.disjoint_sigma (c.invMapsTo hy)⟩
          else 0) =ᶠ[𝓝 (c.toFun x.1)] (fun _ => (0 : ℝ)) := by
        filter_upwards [hnhds] with y ⟨hyt, hylt⟩
        simp only [hyt, ↓reduceDIte]
        exact hψ_zero_of_lt _ hylt
      apply hne_grad
      change ‖fderiv ℝ _ (c.toFun x.1)‖ ^ 2 = 0
      rw [hev.fderiv_eq, fderiv_const_apply, norm_zero, zero_pow two_ne_zero]
    · by_contra hgt
      push Not at hgt
      have hopen_gt : IsOpen { w : M.core.Carrier | b + ε < regularScale w M.core.Sigma } :=
        isOpen_lt continuous_const (continuous_regularScale_pt M.core.Sigma)
      have hx_gt : b + ε < regularScale x.1 M.core.Sigma := by
        change η < regularScale x.1 M.core.Sigma at hgt
        simp only [b]; nlinarith
      have hnhds : c.target ∩ (c.invFun ⁻¹' { w | b + ε < regularScale w M.core.Sigma }) ∈
          𝓝 (c.toFun x.1) :=
        Filter.inter_mem (c.isOpen_target.mem_nhds hy₀)
          (hcont_inv.preimage_mem_nhds (hopen_gt.mem_nhds (by rwa [hleft])))
      have hev : (fun y : EuclideanVec d =>
          if hy : y ∈ c.target then
            ψ ⟨c.invFun y, Set.disjoint_left.mp c.disjoint_sigma (c.invMapsTo hy)⟩
          else 0) =ᶠ[𝓝 (c.toFun x.1)] (fun _ => (1 : ℝ)) := by
        filter_upwards [hnhds] with y ⟨hyt, hygt⟩
        simp only [hyt, ↓reduceDIte]
        exact hψ_one_of_gt _ hygt
      apply hne_grad
      change ‖fderiv ℝ _ (c.toFun x.1)‖ ^ 2 = 0
      rw [hev.fderiv_eq, fderiv_const_apply, norm_zero, zero_pow two_ne_zero]
  have hgrad_bound : ∀ x : MReg M,
      Real.sqrt (spatialGradNormSqOnM M ψ x) / 4 ≤ (distToSigma M x * Real.log (1 / η))⁻¹ := by
    intro x
    by_cases h0 : spatialGradNormSqOnM M ψ x = 0
    · rw [h0, Real.sqrt_zero, zero_div]
      exact inv_nonneg.mpr (mul_nonneg (distToSigma_pos M hne x).le hlog_inv_pos.le)
    · obtain ⟨hx1, _hx2⟩ := hgrad_supp x h0
      let c := Classical.choose (M.oriented_atlas.1 x.1 x.2)
      have hx_src : x.1 ∈ c.source := (Classical.choose_spec (M.oriented_atlas.1 x.1 x.2)).2
      have hy₀ : c.toFun x.1 ∈ c.target := c.mapsTo hx_src
      have hleft : c.invFun (c.toFun x.1) = x.1 := c.left_inv x.1 hx_src
      have hcont_inv : ContinuousAt c.invFun (c.toFun x.1) :=
        c.continuousOn_invFun.continuousAt (c.isOpen_target.mem_nhds hy₀)
      set R₀ : ℝ := c₀ * distToSigma M x
      have hR₀_ge : 16 * ε ≤ R₀ := by simp only [R₀, ε]; nlinarith
      obtain ⟨hloc_eq, hloc_cd⟩ := hlocal_moll x hx1
      let φ₀ := (getBall x).1
      let f₀ : EuclideanVec d → ℝ := fun u =>
        if hu : u ∈ Metric.ball (0 : EuclideanVec d) R₀ then ψtilde (φ₀.symm ⟨u, hu⟩).1 else 0
      obtain ⟨hf₀_meas, hf₀_loc, hf₀_bdd⟩ :=
        ballPullback_measurable_bdd M φ₀ (getBall x).2.2 hψtilde_cont hψtilde_bounds
      have hx_mem : c.invFun (c.toFun x.1) ∈ Metric.ball x.1 R₀ := by
        rw [hleft]; exact Metric.mem_ball_self (by linarith)
      obtain ⟨δ₁, R_c, hδ₁, hδ₁_tgt, _hδ₁_ball, hδ₁_eq⟩ := globalBall_chart_transition M
        (_hR₀ := by linarith) φ₀ (getBall x).2.2 hy₀ hx_mem
      have hφ₀_x : (φ₀ ⟨c.invFun (c.toFun x.1), hx_mem⟩).1 = 0 := by
        have hsub : (⟨c.invFun (c.toFun x.1), hx_mem⟩ : Metric.ball x.1 R₀) =
            ⟨x.1, Metric.mem_ball_self (by linarith)⟩ := Subtype.ext hleft
        rw [hsub, (getBall x).2.1]
      have hpre_eps : c.invFun ⁻¹' Metric.ball x.1 ε ∈ 𝓝 (c.toFun x.1) :=
        hcont_inv.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (by
          rw [hleft]; exact Metric.mem_ball_self hε_pos))
      have hnhds : Metric.ball (c.toFun x.1) δ₁ ∩ (c.invFun ⁻¹' Metric.ball x.1 ε) ∈
          𝓝 (c.toFun x.1) :=
        Filter.inter_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ₁)) hpre_eps
      let aff : EuclideanVec d → EuclideanVec d := fun y => orthApply R_c (y - c.toFun x.1)
      have hev : (fun y : EuclideanVec d =>
          if hy : y ∈ c.target then
            ψ ⟨c.invFun y, Set.disjoint_left.mp c.disjoint_sigma (c.invMapsTo hy)⟩
          else 0) =ᶠ[𝓝 (c.toFun x.1)] (fun y => spatialMollify ρ ε f₀ (aff y)) := by
        filter_upwards [hnhds] with y ⟨hyδ, hyeps⟩
        have hyt : y ∈ c.target := hδ₁_tgt hyδ
        simp only [hyt, ↓reduceDIte]
        rw [hloc_eq ⟨c.invFun y, Set.disjoint_left.mp c.disjoint_sigma (c.invMapsTo hyt)⟩ hyeps]
        congr 1
        have h1 := hδ₁_eq y hyδ (_hδ₁_ball y hyδ)
        rw [hφ₀_x, add_zero] at h1
        exact h1
      have hfd_comp : fderiv ℝ (fun y : EuclideanVec d =>
          if hy : y ∈ c.target then
            ψ ⟨c.invFun y, Set.disjoint_left.mp c.disjoint_sigma (c.invMapsTo hy)⟩
          else 0) (c.toFun x.1) =
          (fderiv ℝ (spatialMollify ρ ε f₀) 0).comp R_c.1.val := by
        rw [hev.fderiv_eq]
        have h1 : HasFDerivAt aff R_c.1.val (c.toFun x.1) := by
          have hlin : HasFDerivAt (fun y : EuclideanVec d => R_c.1.val y - R_c.1.val (c.toFun x.1))
              R_c.1.val (c.toFun x.1) :=
            R_c.1.val.hasFDerivAt.sub_const (R_c.1.val (c.toFun x.1))
          exact hlin.congr_of_eventuallyEq (.of_forall fun y => by
            simp only [aff, orthApply, map_sub])
        have h2 : HasFDerivAt (spatialMollify ρ ε f₀) (fderiv ℝ (spatialMollify ρ ε f₀) 0)
            (aff (c.toFun x.1)) := by
          have h0_eq : aff (c.toFun x.1) = 0 := by simp [aff]
          rw [h0_eq]
          exact ((hloc_cd.differentiable (by simp)) 0).hasFDerivAt
        exact (h2.comp (c.toFun x.1) h1).fderiv
      have hnorm_eq : ‖fderiv ℝ (fun y : EuclideanVec d =>
          if hy : y ∈ c.target then
            ψ ⟨c.invFun y, Set.disjoint_left.mp c.disjoint_sigma (c.invMapsTo hy)⟩
          else 0) (c.toFun x.1)‖ ≤ ‖fderiv ℝ (spatialMollify ρ ε f₀) 0‖ := by
        rw [hfd_comp]
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
        simp only [ContinuousLinearMap.comp_apply]
        calc ‖(fderiv ℝ (spatialMollify ρ ε f₀) 0) (R_c.1.val v)‖
            ≤ ‖fderiv ℝ (spatialMollify ρ ε f₀) 0‖ * ‖R_c.1.val v‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ = ‖fderiv ℝ (spatialMollify ρ ε f₀) 0‖ * ‖v‖ := by rw [R_c.2 v]
      have hrx_pos : 0 < distToSigma M x := distToSigma_pos M hne x
      set L : ℝ := 4 * (distToSigma M x * Real.log (1 / η))⁻¹
      have hL_nn : 0 ≤ L := by positivity
      have hf₀_lip : ∀ u w : EuclideanVec d, ‖u‖ < ε → w ∈ Metric.ball (0 : EuclideanVec d) ε →
          |f₀ (u - w) - f₀ (0 - w)| ≤ L * ‖u‖ := by
        intro u w hu_lt hw_eps
        have hw_norm : ‖w‖ < ε := by simpa [Metric.mem_ball] using hw_eps
        have hu1_mem : u - w ∈ Metric.ball (0 : EuclideanVec d) R₀ := by
          rw [Metric.mem_ball, dist_zero_right]
          calc ‖u - w‖ ≤ ‖u‖ + ‖w‖ := norm_sub_le _ _
            _ < ε + ε := add_lt_add hu_lt hw_norm
            _ ≤ R₀ := by linarith
        have hu2_mem : 0 - w ∈ Metric.ball (0 : EuclideanVec d) R₀ := by
          rw [Metric.mem_ball, dist_zero_right, zero_sub, norm_neg]; linarith
        set p₁ : M.core.Carrier := (φ₀.symm ⟨u - w, hu1_mem⟩).1
        set p₂ : M.core.Carrier := (φ₀.symm ⟨0 - w, hu2_mem⟩).1
        have hp1_dist : dist p₁ x.1 < 2 * ε := by
          have h1 := (getBall x).2.2 (φ₀.symm ⟨u - w, hu1_mem⟩) ⟨x.1, Metric.mem_ball_self (by linarith)⟩
          rw [Equiv.apply_symm_apply, (getBall x).2.1] at h1
          rw [h1, dist_zero_right]
          calc ‖u - w‖ ≤ ‖u‖ + ‖w‖ := norm_sub_le _ _
            _ < 2 * ε := by linarith
        have hp2_dist : dist p₂ x.1 < 2 * ε := by
          have h1 := (getBall x).2.2 (φ₀.symm ⟨0 - w, hu2_mem⟩) ⟨x.1, Metric.mem_ball_self (by linarith)⟩
          rw [Equiv.apply_symm_apply, (getBall x).2.1] at h1
          rw [h1, dist_zero_right]
          change ‖(0 : EuclideanVec d) - w‖ < 2 * ε
          rw [zero_sub, norm_neg]; linarith
        have hp12_dist : dist p₁ p₂ = ‖u‖ := by
          have h1 := (getBall x).2.2 (φ₀.symm ⟨u - w, hu1_mem⟩) (φ₀.symm ⟨0 - w, hu2_mem⟩)
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h1
          rw [h1, dist_eq_norm]
          have hsub_u : (u - w) - (0 - w) = u := by abel
          change ‖(u - w) - (0 - w)‖ = ‖u‖
          rw [hsub_u]
        have hm_pos : 0 < distToSigma M x / 2 := half_pos hrx_pos
        have hr1_ge : distToSigma M x / 2 ≤ regularScale p₁ M.core.Sigma := by
          have htri := regularScale_le_regularScale_add_dist (x := x.1) (y := p₁) (s := M.core.Sigma)
          rw [dist_comm] at htri
          have h2eps : 2 * ε ≤ distToSigma M x / 2 := by linarith
          change regularScale x.1 M.core.Sigma / 2 ≤ regularScale p₁ M.core.Sigma
          change 2 * ε ≤ regularScale x.1 M.core.Sigma / 2 at h2eps
          linarith
        have hr2_ge : distToSigma M x / 2 ≤ regularScale p₂ M.core.Sigma := by
          have htri := regularScale_le_regularScale_add_dist (x := x.1) (y := p₂) (s := M.core.Sigma)
          rw [dist_comm] at htri
          have h2eps : 2 * ε ≤ distToSigma M x / 2 := by linarith
          change regularScale x.1 M.core.Sigma / 2 ≤ regularScale p₂ M.core.Sigma
          change 2 * ε ≤ regularScale x.1 M.core.Sigma / 2 at h2eps
          linarith
        have hr_diff : |regularScale p₁ M.core.Sigma - regularScale p₂ M.core.Sigma| ≤ ‖u‖ := by
          rw [← hp12_dist, abs_sub_le_iff]
          have h1 := regularScale_le_regularScale_add_dist (x := p₁) (y := p₂) (s := M.core.Sigma)
          have h2 := regularScale_le_regularScale_add_dist (x := p₂) (y := p₁) (s := M.core.Sigma)
          rw [dist_comm p₂ p₁] at h2
          exact ⟨by linarith, by linarith⟩
        simp only [f₀, hu1_mem, hu2_mem, ↓reduceDIte]
        have h1 := abs_logCutoffAB_sub_le ha_pos hab hm_pos hr2_ge hr1_ge
        have hden_ge : distToSigma M x * Real.log (1 / η) / 4 ≤
            (distToSigma M x / 2) * Real.log (b / a) := by nlinarith
        calc |ψtilde p₁ - ψtilde p₂|
            ≤ |regularScale p₁ M.core.Sigma - regularScale p₂ M.core.Sigma| /
                ((distToSigma M x / 2) * Real.log (b / a)) := h1
          _ ≤ ‖u‖ / ((distToSigma M x / 2) * Real.log (b / a)) :=
              div_le_div_of_nonneg_right hr_diff (mul_pos hm_pos hlog_ba_pos).le
          _ ≤ ‖u‖ / (distToSigma M x * Real.log (1 / η) / 4) :=
              div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hden_ge
          _ = L * ‖u‖ := by
              simp only [L]; field_simp [hrx_pos.ne', hlog_inv_pos.ne']
      have hfd0_le : ‖fderiv ℝ (spatialMollify ρ ε f₀) 0‖ ≤ L :=
        norm_fderiv_spatialMollify_zero_le hε_pos hL_nn hK_cd hK_nn hK_supp hK_csupp hK_int_eq hK_int
          hf₀_meas hf₀_loc hf₀_bdd hf₀_lip
      have hsqrt_eq : Real.sqrt (spatialGradNormSqOnM M ψ x) =
          ‖fderiv ℝ (fun y : EuclideanVec d =>
            if hy : y ∈ c.target then
              ψ ⟨c.invFun y, Set.disjoint_left.mp c.disjoint_sigma (c.invMapsTo hy)⟩
            else 0) (c.toFun x.1)‖ := Real.sqrt_sq (norm_nonneg _)
      rw [hsqrt_eq]
      calc ‖fderiv ℝ _ (c.toFun x.1)‖ / 4
          ≤ ‖fderiv ℝ (spatialMollify ρ ε f₀) 0‖ / 4 := div_le_div_of_nonneg_right hnorm_eq (by norm_num)
        _ ≤ L / 4 := div_le_div_of_nonneg_right hfd0_le (by norm_num)
        _ = (distToSigma M x * Real.log (1 / η))⁻¹ := by simp only [L]; ring
  -- Apply `dyadic_shell_lintegral_bound`!
  refine ⟨ψ, hψ_smooth, hψ_bounds, hψ_one_of_ge,
    fun x hx => hψ_zero_of_lt x (by nlinarith), ?_⟩
  set volReg : Measure (MReg M) := Measure.comap Subtype.val M.core.vol
  have hemb : MeasurableEmbedding (Subtype.val : MReg M → M.core.Carrier) :=
    MeasurableEmbedding.subtypeVal M.core.isClosed_Sigma.isOpen_compl.measurableSet
  have hr_meas : Measurable (distToSigma M) :=
    (continuous_regularScale_pt M.core.Sigma).measurable.comp measurable_subtypeVal
  have hvol_reg : ∀ t : ℝ, 0 < t →
      volReg { x : MReg M | distToSigma M x ≤ t } ≤ ENNReal.ofReal (C₁ * t ^ 2) := by
    intro t ht
    have hms : MeasurableSet { x : MReg M | distToSigma M x ≤ t } :=
      measurableSet_le hr_meas measurable_const
    rw [hemb.comap_apply]
    have him_eq : Subtype.val '' { x : MReg M | distToSigma M x ≤ t } =
        { x : M.core.Carrier | x ∉ M.core.Sigma ∧ regularScale x M.core.Sigma ≤ t } := by
      ext x
      simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_right,
        exists_eq_right, distToSigma]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩
    rw [him_eq]
    exact hvol_tube t ht
  let g : MReg M → ℝ := fun x => Real.sqrt (spatialGradNormSqOnM M ψ x) / 4
  have hdyad := dyadic_shell_lintegral_bound volReg (distToSigma M) g C₁ η
    hC₁_pos.le hη0 hη_lt4 hr_meas hvol_reg
    (.of_forall fun x hgx => hgrad_supp x fun h0 => hgx (by simp [g, h0]))
    (.of_forall fun x => ⟨div_nonneg (Real.sqrt_nonneg _) (by norm_num), hgrad_bound x⟩)
  have hsq_eq : ∀ x : MReg M, spatialGradNormSqOnM M ψ x = 16 * (g x) ^ 2 := fun x => by
    have hnn : 0 ≤ spatialGradNormSqOnM M ψ x := sq_nonneg _
    simp only [g, div_pow, Real.sq_sqrt hnn]
    ring
  have hinv_gt_4 : (4 : ℝ) < 1 / η := by rw [lt_div_iff₀ hη0]; linarith
  have hlogb_gt_2 : (2 : ℝ) < Real.logb 2 (1 / η) := by
    rw [Real.lt_logb_iff_rpow_lt one_lt_two (by positivity)]
    have h2 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
    rw [h2]; exact hinv_gt_4
  have hceil_log : (⌈Real.logb 2 (1 / η)⌉₊ : ℝ) ≤ (2 / Real.log 2) * Real.log (1 / η) := by
    have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ Real.logb 2 (1 / η) by linarith)
    calc (⌈Real.logb 2 (1 / η)⌉₊ : ℝ) ≤ 2 * Real.logb 2 (1 / η) := by linarith
      _ = (2 / Real.log 2) * Real.log (1 / η) := by rw [Real.logb]; ring
  calc ∫⁻ x : MReg M, ENNReal.ofReal (spatialGradNormSqOnM M ψ x) ∂volReg
      = ∫⁻ x : MReg M, ENNReal.ofReal 16 * ENNReal.ofReal ((g x) ^ 2) ∂volReg := by
        refine lintegral_congr fun x => ?_
        rw [hsq_eq x, ENNReal.ofReal_mul (by norm_num)]
    _ = ENNReal.ofReal 16 * ∫⁻ x : MReg M, ENNReal.ofReal ((g x) ^ 2) ∂volReg :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal 16 *
          ENNReal.ofReal ((4 * C₁ * (⌈Real.logb 2 (1 / η)⌉₊ : ℝ)) / (Real.log (1 / η)) ^ 2) := by
        gcongr
    _ = ENNReal.ofReal (16 * ((4 * C₁ * (⌈Real.logb 2 (1 / η)⌉₊ : ℝ)) / (Real.log (1 / η)) ^ 2)) :=
        (ENNReal.ofReal_mul (by norm_num)).symm
    _ ≤ ENNReal.ofReal ((128 * C₁ / Real.log 2) / Real.log (1 / η)) := by
        apply ENNReal.ofReal_le_ofReal
        calc 16 * ((4 * C₁ * (⌈Real.logb 2 (1 / η)⌉₊ : ℝ)) / (Real.log (1 / η)) ^ 2)
            ≤ 16 * ((4 * C₁ * ((2 / Real.log 2) * Real.log (1 / η))) / (Real.log (1 / η)) ^ 2) := by
              apply mul_le_mul_of_nonneg_left _ (by norm_num)
              apply div_le_div_of_nonneg_right _ (sq_nonneg _)
              exact mul_le_mul_of_nonneg_left hceil_log (by positivity)
          _ = (128 * C₁ / Real.log 2) / Real.log (1 / η) := by
              field_simp [hlog_inv_pos.ne', hlog2_pos.ne']
              ring

end UnitTangentBundle

end PolyhedralBilliards

end
