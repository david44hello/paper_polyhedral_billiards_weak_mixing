-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.FlatMfdAtlas
public import PolyhedralBilliards.SpectralRigidity
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-!
# Harmonic Polynomial Bases, Global Density, Strong Continuity, and Fiberwise Projections on `SM°`

Builds on `FlatMfdAtlas`:
1. Finite orthonormal polynomial basis `harmBasisPoly d j : Fin (harmDim d j) → MvPolynomial (Fin d) ℂ`
   for `sphereHarmonicSubspace d j`, with exact finite-rank projection formula.
2. Chart harmonic tensors `chartTensorLp` and the master density theorem
   `dense_chartHarmTensorSpan` in `Lp ℂ 2 ν`.
3. Strong continuity of the Koopman group `Φ.StronglyContinuousKoopman` from `hν_chart` + `hflow_reg`.
4. Global spherical-harmonic subspaces `harmSubspace M ν j`, orthogonal projections
   `projHarmonic M ν j : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν`, mutual orthogonality, completeness/Parseval,
   chartwise evaluation formula, and pointwise `L^∞` mode bounds.
-/

@[expose] public section

namespace PolyhedralBilliards

open scoped BigOperators InnerProductSpace ENNReal Topology ComplexConjugate Classical
open MeasureTheory Set Metric Filter

/-! ## Section 1: Orthonormal Polynomial Basis of `sphereHarmonicSubspace d j` -/

section HarmPolyBasis

/-- Dimension of the degree-`j` spherical harmonic subspace `sphereHarmonicSubspace d j`. -/
noncomputable def harmDim (d j : ℕ) : ℕ :=
  Module.finrank ℂ (sphereHarmonicSubspace d j)

/-- Linear map sending a homogeneous harmonic polynomial `p ∈ homogHarmonicPoly d j`
    to `polyToSphereLp d p ∈ Lp ℂ 2 (sphereProbMeasure d)`. -/
noncomputable def polyToSphereLpLinear (d : ℕ) :
    MvPolynomial (Fin d) ℂ →ₗ[ℂ] Lp ℂ 2 (sphereProbMeasure d) where
  toFun := polyToSphereLp d
  map_add' p q := by
    have : IsFiniteMeasure (sphereProbMeasure d) := isFiniteMeasure_sphereProbMeasure d
    apply Lp.ext
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (sphereProbMeasure d) (polyToSphereC (p + q)),
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (sphereProbMeasure d) (polyToSphereC p),
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (sphereProbMeasure d) (polyToSphereC q),
      Lp.coeFn_add (polyToSphereLp d p) (polyToSphereLp d q)] with v h1 h2 h3 h4
    change (polyToSphereC (p + q)).toLp 2 (sphereProbMeasure d) ℂ v =
      (polyToSphereLp d p + polyToSphereLp d q : Lp ℂ 2 (sphereProbMeasure d)) v
    rw [h1, h4, Pi.add_apply]
    change (polyToSphereC (p + q)) v =
      (polyToSphereC p).toLp 2 (sphereProbMeasure d) ℂ v + (polyToSphereC q).toLp 2 (sphereProbMeasure d) ℂ v
    rw [h2, h3]
    simp [polyToSphereC, evalPolyVec, map_add]
  map_smul' c p := by
    have : IsFiniteMeasure (sphereProbMeasure d) := isFiniteMeasure_sphereProbMeasure d
    apply Lp.ext
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (sphereProbMeasure d) (polyToSphereC (c • p)),
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (sphereProbMeasure d) (polyToSphereC p),
      Lp.coeFn_smul c (polyToSphereLp d p)] with v h1 h2 h3
    change (polyToSphereC (c • p)).toLp 2 (sphereProbMeasure d) ℂ v =
      (c • polyToSphereLp d p : Lp ℂ 2 (sphereProbMeasure d)) v
    rw [h1, h3, Pi.smul_apply]
    change (polyToSphereC (c • p)) v = c • (polyToSphereC p).toLp 2 (sphereProbMeasure d) ℂ v
    rw [h2]
    simp [polyToSphereC, evalPolyVec, smul_eq_mul]

/-- Every element of `sphereHarmonicSubspace d j` is of the form `polyToSphereLp d p`
    for some `p ∈ homogHarmonicPoly d j`. -/
lemma exists_poly_of_mem_sphereHarmonicSubspace (d j : ℕ)
    {f : Lp ℂ 2 (sphereProbMeasure d)} (hf : f ∈ sphereHarmonicSubspace d j) :
    ∃ p ∈ homogHarmonicPoly d j, polyToSphereLp d p = f := by
  have hsub : sphereHarmonicSubspace d j ≤
      Submodule.map (polyToSphereLpLinear d) (homogHarmonicPoly d j) := by
    unfold sphereHarmonicSubspace
    rw [Submodule.span_le]
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨p, hp, rfl⟩
  exact hsub hf

/-- Orthonormal basis of `sphereHarmonicSubspace d j` indexed by `Fin (harmDim d j)`. -/
noncomputable def harmOrthonormalBasis (d j : ℕ) :
    OrthonormalBasis (Fin (harmDim d j)) ℂ (sphereHarmonicSubspace d j) :=
  haveI : FiniteDimensional ℂ (sphereHarmonicSubspace d j) :=
    finiteDimensional_sphereHarmonicSubspace d j
  stdOrthonormalBasis ℂ (sphereHarmonicSubspace d j)

/-- Orthonormal polynomial representatives `harmBasisPoly d j α ∈ homogHarmonicPoly d j`. -/
noncomputable def harmBasisPoly (d j : ℕ) (α : Fin (harmDim d j)) : MvPolynomial (Fin d) ℂ :=
  Classical.choose (exists_poly_of_mem_sphereHarmonicSubspace d j (harmOrthonormalBasis d j α).2)

lemma harmBasisPoly_mem (d j : ℕ) (α : Fin (harmDim d j)) :
    harmBasisPoly d j α ∈ homogHarmonicPoly d j :=
  (Classical.choose_spec (exists_poly_of_mem_sphereHarmonicSubspace d j
    (harmOrthonormalBasis d j α).2)).1

lemma polyToSphereLp_harmBasisPoly (d j : ℕ) (α : Fin (harmDim d j)) :
    polyToSphereLp d (harmBasisPoly d j α) = (harmOrthonormalBasis d j α).1 :=
  (Classical.choose_spec (exists_poly_of_mem_sphereHarmonicSubspace d j
    (harmOrthonormalBasis d j α).2)).2

lemma harmBasisPoly_orthonormal (d j : ℕ) :
    Orthonormal ℂ (fun α : Fin (harmDim d j) => polyToSphereLp d (harmBasisPoly d j α)) := by
  have h := (harmOrthonormalBasis d j).orthonormal
  rw [orthonormal_iff_ite] at h ⊢
  intro α β
  rw [polyToSphereLp_harmBasisPoly, polyToSphereLp_harmBasisPoly]
  exact h α β

/-- Exact finite-rank formula for `sphereHarmonicProj d j g` in terms of `harmBasisPoly d j`. -/
lemma sphereHarmonicProj_eq_sum (d j : ℕ) (g : Lp ℂ 2 (sphereProbMeasure d)) :
    sphereHarmonicProj d j g =
      ∑ α : Fin (harmDim d j),
        ⟪polyToSphereLp d (harmBasisPoly d j α), g⟫_ℂ • polyToSphereLp d (harmBasisPoly d j α) := by
  haveI : FiniteDimensional ℂ (sphereHarmonicSubspace d j) :=
    finiteDimensional_sphereHarmonicSubspace d j
  haveI : CompleteSpace (sphereHarmonicSubspace d j) :=
    (isClosed_sphereHarmonicSubspace d j).completeSpace_coe
  let b := harmOrthonormalBasis d j
  let u : sphereHarmonicSubspace d j := ⟨sphereHarmonicProj d j g,
    (sphereHarmonicSubspace d j).starProjection_apply_mem g⟩
  have hu_sum : u = ∑ α : Fin (harmDim d j), ⟪b α, u⟫_ℂ • b α := (b.sum_repr' u).symm
  have hcoe := congrArg Subtype.val hu_sum
  simp only [u, Submodule.coe_sum, SetLike.val_smul] at hcoe
  rw [hcoe]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [polyToSphereLp_harmBasisPoly]
  congr 1
  change ⟪(b α).1, sphereHarmonicProj d j g⟫_ℂ = ⟪(b α).1, g⟫_ℂ
  have hdiff : g - sphereHarmonicProj d j g ∈ (sphereHarmonicSubspace d j)ᗮ :=
    (sphereHarmonicSubspace d j).sub_starProjection_mem_orthogonal g
  have h0 : ⟪(b α).1, g - sphereHarmonicProj d j g⟫_ℂ = 0 := hdiff (b α).1 (b α).2
  rw [inner_sub_right] at h0
  exact (sub_eq_zero.mp h0).symm

/-- `sphereHarmonicProj d j` evaluates on `polyToSphereLp d p` as a continuous integral formula. -/
lemma inner_polyToSphereLp_eq_integral (d : ℕ) (p : MvPolynomial (Fin d) ℂ)
    (g : Lp ℂ 2 (sphereProbMeasure d)) :
    ⟪polyToSphereLp d p, g⟫_ℂ =
      ∫ v : Metric.sphere (0 : EuclideanVec d) 1,
        conj (evalPolyVec p v.1) * g v ∂(sphereProbMeasure d) := by
  have : IsFiniteMeasure (sphereProbMeasure d) := isFiniteMeasure_sphereProbMeasure d
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (sphereProbMeasure d) (polyToSphereC p)] with v hv
  change ⟪(polyToSphereC p).toLp 2 (sphereProbMeasure d) ℂ v, g v⟫_ℂ = _
  rw [hv]
  simp [polyToSphereC, mul_comm]

/-- `O(d)`-invariance of `sphereHarmonicSubspace d j`. -/
lemma orthSphereOp_mem_sphereHarmonicSubspace {d : ℕ} (hd : 2 ≤ d) (j : ℕ)
    (g : OrthGroup (EuclideanVec d)) {u : Lp ℂ 2 (sphereProbMeasure d)}
    (hu : u ∈ sphereHarmonicSubspace d j) :
    orthSphereOp g u ∈ sphereHarmonicSubspace d j := by
  haveI : CompleteSpace (sphereHarmonicSubspace d j) :=
    (isClosed_sphereHarmonicSubspace d j).completeSpace_coe
  have hproj : sphereHarmonicProj d j u = u :=
    Submodule.starProjection_eq_self_iff.mpr hu
  have hcomm := sphereHarmonicProj_orth hd j g⁻¹ u
  rw [hproj] at hcomm
  change orthSphereOp g u = sphereHarmonicProj d j (orthSphereOp g u) at hcomm
  rw [hcomm]
  exact (sphereHarmonicSubspace d j).starProjection_apply_mem _

/-- Every polynomial `evalPolyVec p` is bounded on the compact unit sphere `S^{d-1}`. -/
lemma exists_bound_evalPolyVec_sphere (d : ℕ) (p : MvPolynomial (Fin d) ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : Metric.sphere (0 : EuclideanVec d) 1, ‖evalPolyVec p v.1‖ ≤ C := by
  have hcont : Continuous (fun v : Metric.sphere (0 : EuclideanVec d) 1 => ‖evalPolyVec p v.1‖) :=
    (polyToSphereC p).continuous.norm
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max C 0, le_max_right C 0, fun v => ?_⟩
  have := hC v (Set.mem_univ v)
  rw [Real.norm_of_nonneg (norm_nonneg _)] at this
  exact this.trans (le_max_left C 0)

end HarmPolyBasis

/-! ## Section 2: Chart Harmonic Tensors & Master Density Theorem in `Lp ℂ 2 ν` -/

section ChartHarmonicTensors

variable {d : ℕ} {hd : 2 ≤ d} (M : FlatConeMfd d hd)

/-- Smooth compactly supported chart-localized tensor function `(x, v) ↦ φ(c(x)) * p(v_c)` on `SM°`. -/
noncomputable def chartTensorFn
    (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
    (φ : EuclideanVec d → ℂ) (p : MvPolynomial (Fin d) ℂ) (z : UnitTangent M) : ℂ :=
  if hz : (utProj M z).1 ∈ c.source then
    φ (c.toFun (utProj M z).1) * evalPolyVec p (utChartEquiv M c hc ⟨z, hz⟩).2.1
  else 0

lemma chartTensorFn_continuous
    (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
    {φ : EuclideanVec d → ℂ} (hφ_cont : Continuous φ)
    (hφ_supp : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ c.target)
    (p : MvPolynomial (Fin d) ℂ) :
    Continuous (chartTensorFn M c hc φ p) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : (utProj M z).1 ∈ c.source
  · have hopen : IsOpen (utChartDomain M c) := isOpen_utChartDomain M c
    let g : utChartDomain M c → ℂ := fun w =>
      φ ((utChartHomeomorph M c hc w).1.1) * evalPolyVec p ((utChartHomeomorph M c hc w).2.1)
    have hg_cont : Continuous g :=
      (hφ_cont.comp (continuous_subtypeVal.comp (continuous_fst.comp (utChartHomeomorph M c hc).continuous))).mul
        ((polyToSphereC p).continuous.comp (continuous_snd.comp (utChartHomeomorph M c hc).continuous))
    have hcont_at : ContinuousAt
        (fun w : UnitTangent M =>
          if hw : (utProj M w).1 ∈ c.source then g ⟨w, hw⟩ else 0) z := by
      have hwithin : ContinuousWithinAt
          (fun w : UnitTangent M => if hw : (utProj M w).1 ∈ c.source then g ⟨w, hw⟩ else 0)
          (utChartDomain M c) z := by
        have hcomp : ContinuousOn (fun w : UnitTangent M =>
            if hw : (utProj M w).1 ∈ c.source then g ⟨w, hw⟩ else 0) (utChartDomain M c) := by
          rw [continuousOn_iff_continuous_restrict]
          refine hg_cont.congr fun ⟨w, hw⟩ => ?_
          have hw' : (utProj M w).1 ∈ c.source := hw
          simp [Set.restrict, hw', g]
        exact hcomp z hz
      exact hwithin.continuousAt (hopen.mem_nhds hz)
    refine hcont_at.congr (Eventually.of_forall fun w => ?_)
    by_cases hw : (utProj M w).1 ∈ c.source
    · simp only [chartTensorFn, g, hw, ↓reduceDIte, utChartHomeomorph]
      rfl
    · simp [chartTensorFn, g, hw]
  · -- Outside `c.source`, hence outside closed compact `K := c.invFun '' tsupport φ`
    set K : Set M.core.Carrier := c.invFun '' tsupport φ
    have hK_compact : IsCompact K :=
      hφ_supp.image_of_continuousOn (c.continuousOn_invFun.mono hφ_sub)
    have hK_sub : K ⊆ c.source := by
      rintro _ ⟨y, hy, rfl⟩; exact c.invMapsTo (hφ_sub hy)
    have hz_notK : (utProj M z).1 ∉ K := fun h => hz (hK_sub h)
    have hopen : IsOpen { w : UnitTangent M | (utProj M w).1 ∉ K } :=
      hK_compact.isClosed.isOpen_compl.preimage (continuous_subtypeVal.comp (continuous_utProj M))
    have hev : chartTensorFn M c hc φ p =ᶠ[𝓝 z] (fun _ => (0 : ℂ)) := by
      filter_upwards [hopen.mem_nhds hz_notK] with w hw
      unfold chartTensorFn
      split_ifs with hws
      · have hnot : c.toFun (utProj M w).1 ∉ tsupport φ := fun hmem =>
          hw ⟨c.toFun (utProj M w).1, hmem, c.left_inv _ hws⟩
        have hφ0 : φ (c.toFun (utProj M w).1) = 0 :=
          image_eq_zero_of_notMem_tsupport hnot
        rw [hφ0, zero_mul]
      · rfl
    exact continuousAt_const.congr hev.symm

lemma chartTensorFn_memLp {ν : Measure (UnitTangent M)} [IsProbabilityMeasure ν]
    (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
    {φ : EuclideanVec d → ℂ} (hφ_cont : Continuous φ)
    (hφ_supp : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ c.target)
    (p : MvPolynomial (Fin d) ℂ) :
    MemLp (chartTensorFn M c hc φ p) 2 ν := by
  have hcont := chartTensorFn_continuous M c hc hφ_cont hφ_supp hφ_sub p
  obtain ⟨C₁, hC₁⟩ := hφ_cont.bounded_above_of_compact_support hφ_supp
  obtain ⟨C₂, hC₂_nn, hC₂⟩ := exists_bound_evalPolyVec_sphere d p
  refine MemLp.of_bound hcont.aestronglyMeasurable (max C₁ 0 * C₂) (Eventually.of_forall fun z => ?_)
  unfold chartTensorFn
  split_ifs with hz
  · rw [norm_mul]
    exact mul_le_mul ((hC₁ _).trans (le_max_left C₁ 0)) (hC₂ _) (norm_nonneg _) (le_max_right C₁ 0)
  · rw [norm_zero]; exact mul_nonneg (le_max_right C₁ 0) hC₂_nn

/-- `Lp ℂ 2 ν` element corresponding to `chartTensorFn M c hc φ p`. -/
noncomputable def chartTensorLp {ν : Measure (UnitTangent M)} [IsProbabilityMeasure ν]
    (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
    {φ : EuclideanVec d → ℂ} (hφ_cont : Continuous φ)
    (hφ_supp : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ c.target)
    (p : MvPolynomial (Fin d) ℂ) : Lp ℂ 2 ν :=
  (chartTensorFn_memLp M c hc hφ_cont hφ_supp hφ_sub p).toLp (chartTensorFn M c hc φ p)

/-- Inner product of `chartTensorLp` with any `u : Lp ℂ 2 ν` computed as a chart integral. -/
lemma inner_chartTensorLp_eq {ν : Measure (UnitTangent M)} [IsProbabilityMeasure ν]
    (hne : FlatBounds M)
    (hν_chart : ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
      (A : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1)),
      MeasurableSet A → A ⊆ c.target ×ˢ Set.univ →
      ν { z | ∃ (hz : (utProj M z).1 ∈ c.source),
            (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } =
        (M.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure d)) A))
    (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
    {φ : EuclideanVec d → ℂ} (hφ_cont : Continuous φ)
    (hφ_supp : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ c.target)
    (p : MvPolynomial (Fin d) ℂ) (u : Lp ℂ 2 ν) :
    ⟪chartTensorLp M (ν := ν) c hc hφ_cont hφ_supp hφ_sub p, u⟫_ℂ =
      (((M.core.vol Set.univ).toReal⁻¹ : ℝ) : ℂ) *
        ∫ q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1,
          (if hy : q.1 ∈ c.target then
            conj (φ q.1) * conj (evalPolyVec p q.2.1) * u (utChartInv M c hc q.1 hy q.2)
          else 0)
        ∂((volume.restrict c.target).prod (sphereProbMeasure d)) := by
  rw [L2.inner_def]
  have h1 : ∫ z, ⟪(chartTensorLp M (ν := ν) c hc hφ_cont hφ_supp hφ_sub p : UnitTangent M → ℂ) z, u z⟫_ℂ ∂ν =
      ∫ z, conj (chartTensorFn M c hc φ p z) * u z ∂ν := by
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp (chartTensorFn_memLp M (ν := ν) c hc hφ_cont hφ_supp hφ_sub p)] with z hz
    unfold chartTensorLp
    rw [hz, RCLike.inner_apply, mul_comm]
  rw [h1]
  have hsupp : ∀ z, (utProj M z).1 ∉ c.source → conj (chartTensorFn M c hc φ p z) * u z = 0 := by
    intro z hz; simp [chartTensorFn, hz]
  rw [integral_chart_domain M hne hν_chart c hc _ hsupp, Complex.real_smul]
  congr 1
  apply integral_congr_ae
  filter_upwards with q
  split_ifs with hy
  · simp only [chartTensorFn, utChartInv_mem_domain M c hc q.1 hy q.2, ↓reduceDIte]
    have hto : c.toFun (utProj M (utChartInv M c hc q.1 hy q.2)).1 = q.1 := c.right_inv q.1 hy
    have hvel : (utChartEquiv M c hc ⟨utChartInv M c hc q.1 hy q.2,
        utChartInv_mem_domain M c hc q.1 hy q.2⟩).2 = q.2 := by
      unfold utChartInv
      rw [utChartEquiv_utMk_self]
    rw [hto, hvel, map_mul]
  · rfl

/-- Submodule of `Lp ℂ 2 ν` spanned by smooth compactly supported chart harmonic tensors of degree `j`. -/
noncomputable def chartHarmSpan {ν : Measure (UnitTangent M)} [IsProbabilityMeasure ν] (j : ℕ) :
    Submodule ℂ (Lp ℂ 2 ν) :=
  Submodule.span ℂ
    { u | ∃ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
        (φ : EuclideanVec d → ℂ) (hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ)
        (hφ_supp : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ c.target)
        (p : MvPolynomial (Fin d) ℂ) (_ : p ∈ homogHarmonicPoly d j),
        u = chartTensorLp M c hc hφ_cd.continuous hφ_supp hφ_sub p }

/-- Chart pullback `u_c : ℝ^d × S^{d-1} → E` of `u : UnitTangent M → E`, extended by `0` outside `c.target`. -/
noncomputable def chartPullbackFn {E : Type*} [Zero E]
    (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
    (u : UnitTangent M → E) (q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1) : E :=
  if hy : q.1 ∈ c.target then u (utChartInv M c hc q.1 hy q.2) else 0

lemma measurable_chartPullbackFn {E : Type*} [MeasurableSpace E] [Zero E]
    (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
    {u : UnitTangent M → E} (hu : Measurable u) :
    Measurable (chartPullbackFn M c hc u) := by
  let invSub : { y : EuclideanVec d // y ∈ c.target } × Metric.sphere (0 : EuclideanVec d) 1 → UnitTangent M :=
    fun p => ((utChartHomeomorph M c hc).symm p).1
  have hinv_meas : Measurable invSub :=
    continuous_subtypeVal.measurable.comp (utChartHomeomorph M c hc).symm.continuous.measurable
  have hcomp : Measurable (u ∘ invSub) := hu.comp hinv_meas
  let emb : { y : EuclideanVec d // y ∈ c.target } × Metric.sphere (0 : EuclideanVec d) 1 →
      EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 := fun p => (p.1.1, p.2)
  have hemb : MeasurableEmbedding emb :=
    (MeasurableEmbedding.subtypeVal c.isOpen_target.measurableSet).prodMap MeasurableEmbedding.id
  intro s hs
  by_cases h0 : (0 : E) ∈ s
  · have heq : chartPullbackFn M c hc u ⁻¹' s =
        (c.target ×ˢ Set.univ)ᶜ ∪ emb '' ((u ∘ invSub) ⁻¹' s) := by
      ext ⟨y, v⟩
      by_cases hy : y ∈ c.target
      · simp only [Set.mem_preimage, chartPullbackFn, hy, ↓reduceDIte, Set.mem_union,
          Set.mem_compl_iff, Set.mem_prod, Set.mem_univ, and_true, not_true_eq_false, false_or,
          Set.mem_image]
        constructor
        · intro h
          exact ⟨(⟨y, hy⟩, v), h, rfl⟩
        · rintro ⟨⟨⟨y', hy'⟩, v'⟩, h', he⟩
          have h1 : y' = y := congrArg Prod.fst he
          have h2 : v' = v := congrArg Prod.snd he
          subst h1; subst h2; exact h'
      · simp only [Set.mem_preimage, chartPullbackFn, hy, ↓reduceDIte, h0, Set.mem_union,
          Set.mem_compl_iff, Set.mem_prod, Set.mem_univ, and_true, not_false_eq_true, true_or]
    rw [heq]
    exact (c.isOpen_target.measurableSet.prod MeasurableSet.univ).compl.union
      (hemb.measurableSet_image.mpr (hcomp hs))
  · have heq : chartPullbackFn M c hc u ⁻¹' s = emb '' ((u ∘ invSub) ⁻¹' s) := by
      ext ⟨y, v⟩
      by_cases hy : y ∈ c.target
      · simp only [Set.mem_preimage, chartPullbackFn, hy, ↓reduceDIte, Set.mem_image]
        constructor
        · intro h; exact ⟨(⟨y, hy⟩, v), h, rfl⟩
        · rintro ⟨⟨⟨y', hy'⟩, v'⟩, h', he⟩
          have h1 : y' = y := congrArg Prod.fst he
          have h2 : v' = v := congrArg Prod.snd he
          subst h1; subst h2; exact h'
      · simp only [Set.mem_preimage, chartPullbackFn, hy, ↓reduceDIte, h0, Set.mem_image,
          false_iff, not_exists]
        rintro ⟨⟨y', hy'⟩, v'⟩ ⟨_, he⟩
        have h1 : y' = y := congrArg Prod.fst he
        subst h1; exact hy hy'
    rw [heq]
    exact hemb.measurableSet_image.mpr (hcomp hs)

/-- `ν`-a.e. equality pulls back to `((volume.restrict c.target).prod (sphereProbMeasure d))`-a.e.
    equality under `chartPullbackFn`. -/
lemma chartPullbackFn_ae_eq {ν : Measure (UnitTangent M)}
    (hne : FlatBounds M)
    (hν_chart : ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
      (A : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1)),
      MeasurableSet A → A ⊆ c.target ×ˢ Set.univ →
      ν { z | ∃ (hz : (utProj M z).1 ∈ c.source),
            (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } =
        (M.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure d)) A))
    (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
    {E : Type*} [Zero E] {u v : UnitTangent M → E} (huv : u =ᵐ[ν] v) :
    chartPullbackFn M c hc u =ᵐ[(volume.restrict c.target).prod (sphereProbMeasure d)]
      chartPullbackFn M c hc v := by
  have : NeZero d := neZero_of_two_le hd
  set μc : Measure (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1) :=
    (volume.restrict c.target).prod (sphereProbMeasure d)
  rw [Filter.EventuallyEq, ae_iff] at huv ⊢
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null huv
  let fwd : utChartDomain M c → EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 :=
    fun z => (c.toFun (utProj M z.1).1, (utChartEquiv M c hc z).2)
  have hfwd_emb : MeasurableEmbedding fwd := by
    let hhomeo := utChartHomeomorph M c hc
    have hsub_emb : MeasurableEmbedding
        (fun p : { y : EuclideanVec d // y ∈ c.target } × Metric.sphere (0 : EuclideanVec d) 1 =>
          (p.1.1, p.2)) :=
      (MeasurableEmbedding.subtypeVal c.isOpen_target.measurableSet).prodMap MeasurableEmbedding.id
    have heq : fwd = (fun p : { y : EuclideanVec d // y ∈ c.target } × Metric.sphere (0 : EuclideanVec d) 1 =>
        (p.1.1, p.2)) ∘ hhomeo := funext fun ⟨_, _⟩ => rfl
    rw [heq]
    exact hsub_emb.comp hhomeo.measurableEmbedding
  set A : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1) :=
    fwd '' (Subtype.val ⁻¹' N)
  have hA_meas : MeasurableSet A :=
    hfwd_emb.measurableSet_image.mpr (hN_meas.preimage continuous_subtypeVal.measurable)
  have hA_sub : A ⊆ c.target ×ˢ Set.univ := by
    rintro _ ⟨z, _, rfl⟩
    exact ⟨c.mapsTo z.2, Set.mem_univ _⟩
  have hA_zero : μc A = 0 := by
    have hpre_sub : { z | ∃ (hz : (utProj M z).1 ∈ c.source),
        (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } ⊆ N := by
      rintro z ⟨hz, w, hwN, hw_eq⟩
      have hzw : (⟨w.1, w.2⟩ : utChartDomain M c) = ⟨z, hz⟩ := hfwd_emb.injective hw_eq
      have h1 : w.1 = z := congrArg Subtype.val hzw
      exact h1 ▸ hwN
    have hνA : ν { z | ∃ (hz : (utProj M z).1 ∈ c.source),
        (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } = 0 :=
      measure_mono_null hpre_sub hN_zero
    rw [hν_chart c hc A hA_meas hA_sub] at hνA
    have hinv_ne : (M.core.vol Set.univ)⁻¹ ≠ 0 := (ENNReal.inv_pos.mpr (vol_univ_ne_top M hne)).ne'
    have hprod0 : (volume.prod (sphereProbMeasure d)) A = 0 :=
      (mul_eq_zero.mp hνA).resolve_left hinv_ne
    have hμc_eq : μc A = (volume.prod (sphereProbMeasure d)) A := by
      dsimp only [μc]
      rw [← Measure.restrict_univ (μ := sphereProbMeasure d), Measure.prod_restrict,
        Measure.restrict_apply hA_meas, Set.inter_eq_left.mpr hA_sub, Measure.restrict_univ]
    rw [hμc_eq, hprod0]
  refine measure_mono_null ?_ hA_zero
  intro q hq
  simp only [Set.mem_ofPred_eq, chartPullbackFn] at hq
  by_cases hy : q.1 ∈ c.target
  · simp only [hy, ↓reduceDIte] at hq
    have hmemN : utChartInv M c hc q.1 hy q.2 ∈ N := hN_sub hq
    refine ⟨⟨utChartInv M c hc q.1 hy q.2, utChartInv_mem_domain M c hc q.1 hy q.2⟩, hmemN, ?_⟩
    exact utChartFwd_utChartInv M c hc q.1 hy q.2
  · simp only [hy, ↓reduceDIte, not_true_eq_false] at hq

lemma chartPullbackFn_memLp {ν : Measure (UnitTangent M)}
    (hne : FlatBounds M)
    (hν_chart : ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
      (A : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1)),
      MeasurableSet A → A ⊆ c.target ×ˢ Set.univ →
      ν { z | ∃ (hz : (utProj M z).1 ∈ c.source),
            (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } =
        (M.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure d)) A))
    (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    (u : Lp E 2 ν) :
    MemLp (chartPullbackFn M c hc u) 2 ((volume.restrict c.target).prod (sphereProbMeasure d)) := by
  have : NeZero d := neZero_of_two_le hd
  set μc : Measure (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1) :=
    (volume.restrict c.target).prod (sphereProbMeasure d)
  set u₀ : UnitTangent M → E := (Lp.aestronglyMeasurable u).mk u
  have hu₀_meas : Measurable u₀ := (Lp.aestronglyMeasurable u).stronglyMeasurable_mk.measurable
  have hu_eq : (u : UnitTangent M → E) =ᵐ[ν] u₀ := (Lp.aestronglyMeasurable u).ae_eq_mk
  have hpb_meas : Measurable (chartPullbackFn M c hc u₀) :=
    measurable_chartPullbackFn M c hc hu₀_meas
  have hpb_ae : chartPullbackFn M c hc u =ᵐ[μc] chartPullbackFn M c hc u₀ :=
    chartPullbackFn_ae_eq M hne hν_chart c hc hu_eq
  rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num)]
  rw [eLpNorm_congr_ae hpb_ae, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
    hpb_meas.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
  have hlint := lintegral_chart_domain M hν_chart c hc
    (fun q => ‖chartPullbackFn M c hc u₀ q‖ₑ ^ (2 : ℝ))
    (hpb_meas.eNorm.pow_const (2 : ℝ))
  have hlhs_le :
      ∫⁻ z in utChartDomain M c,
        (if hz : (utProj M z).1 ∈ c.source then
          ‖chartPullbackFn M c hc u₀ (utChartFwd M c hc z hz)‖ₑ ^ (2 : ℝ) else 0) ∂ν ≤
      ∫⁻ z, ‖u₀ z‖ₑ ^ (2 : ℝ) ∂ν := by
    calc ∫⁻ z in utChartDomain M c,
          (if hz : (utProj M z).1 ∈ c.source then
            ‖chartPullbackFn M c hc u₀ (utChartFwd M c hc z hz)‖ₑ ^ (2 : ℝ) else 0) ∂ν
        = ∫⁻ z in utChartDomain M c, ‖u₀ z‖ₑ ^ (2 : ℝ) ∂ν := by
          refine setLIntegral_congr_fun (isOpen_utChartDomain M c).measurableSet fun z hz => ?_
          have hz' : (utProj M z).1 ∈ c.source := hz
          have hmt : (utChartFwd M c hc z hz').1 ∈ c.target := c.mapsTo hz'
          simp only [hz', ↓reduceDIte, chartPullbackFn, hmt]
          exact congrArg (fun w => ‖u₀ w‖ₑ ^ (2 : ℝ)) (utChartInv_utChartFwd M c hc z hz')
      _ ≤ ∫⁻ z, ‖u₀ z‖ₑ ^ (2 : ℝ) ∂ν := setLIntegral_le_lintegral _ _
  have hu₀_fin : ∫⁻ z, ‖u₀ z‖ₑ ^ (2 : ℝ) ∂ν < ⊤ := by
    have hmem : MemLp u₀ 2 ν := (Lp.memLp u).ae_eq hu_eq
    have hlt := hmem.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
      hu₀_meas.aestronglyMeasurable] at hlt
    simp only [ENNReal.toReal_ofNat] at hlt
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hlt
    exact lt_irrefl ⊤ hlt
  have hinv_ne : (M.core.vol Set.univ)⁻¹ ≠ 0 := (ENNReal.inv_pos.mpr (vol_univ_ne_top M hne)).ne'
  have hmul_lt : (M.core.vol Set.univ)⁻¹ * ∫⁻ q, ‖chartPullbackFn M c hc u₀ q‖ₑ ^ (2 : ℝ) ∂μc < ⊤ :=
    lt_of_le_of_lt (hlint ▸ hlhs_le) hu₀_fin
  by_contra htop
  rw [htop, ENNReal.mul_top hinv_ne] at hmul_lt
  exact lt_irrefl ⊤ hmul_lt

/-- **Euclidean Chart-Tensor Orthogonality Lemma:** If `F ∈ L²(U × S^{d-1})` (`U ⊆ ℝ^d` open)
    is orthogonal to every `φ(y) p(v)` (`φ ∈ C_c^∞(U)`, `p = harmBasisPoly d j α`), then `F = 0` a.e.! -/
lemma ae_zero_on_open_of_orthogonal_tensors (hd : 2 ≤ d)
    {U : Set (EuclideanVec d)} (hU : IsOpen U)
    {F : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 → ℂ}
    (hF : MemLp F 2 ((volume.restrict U).prod (sphereProbMeasure d)))
    (horth : ∀ (φ : EuclideanVec d → ℂ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∀ (j : ℕ) (α : Fin (harmDim d j)),
        ∫ q, conj (φ q.1) * conj (evalPolyVec (harmBasisPoly d j α) q.2.1) * F q
          ∂((volume.restrict U).prod (sphereProbMeasure d)) = 0) :
    F =ᵐ[(volume.restrict U).prod (sphereProbMeasure d)] 0 := by
  have : NeZero d := neZero_of_two_le hd
  set μU : Measure (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1) :=
    (volume.restrict U).prod (sphereProbMeasure d)
  set F₀ := hF.aestronglyMeasurable.mk F
  have hF₀_meas : Measurable F₀ := hF.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hF_eq : F =ᵐ[μU] F₀ := hF.aestronglyMeasurable.ae_eq_mk
  have hF₀_mem : MemLp F₀ 2 μU := hF.ae_eq hF_eq
  -- Step 1: For each `(j, α)`, the fiber inner product vanishes a.e. on `U`
  have hslice_zero : ∀ (j : ℕ) (α : Fin (harmDim d j)),
      ∀ᵐ y ∂(volume.restrict U),
        ∫ v : Metric.sphere (0 : EuclideanVec d) 1,
          conj (evalPolyVec (harmBasisPoly d j α) v.1) * F₀ (y, v) ∂(sphereProbMeasure d) = 0 := by
    intro j α
    set p := harmBasisPoly d j α
    obtain ⟨Cp, hCp_nn, hCp⟩ := exists_bound_evalPolyVec_sphere d p
    let G : EuclideanVec d → ℂ := fun y =>
      if y ∈ U then
        ∫ v : Metric.sphere (0 : EuclideanVec d) 1,
          conj (evalPolyVec p v.1) * F₀ (y, v) ∂(sphereProbMeasure d)
      else 0
    have hG_mem : MemLp G 2 volume := by
      have hprod_mem : MemLp (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
          conj (evalPolyVec p q.2.1) * F₀ q) 2 μU := by
        refine (hF₀_mem.const_smul Cp).of_le ?_ (Eventually.of_forall fun q => ?_)
        · exact ((Complex.continuous_conj.comp (polyToSphereC p).continuous).comp continuous_snd).aestronglyMeasurable.mul
            hF₀_meas.aestronglyMeasurable
        · rw [norm_mul, Complex.norm_conj, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hCp_nn]
          exact mul_le_mul_of_nonneg_right (hCp q.2) (norm_nonneg _)
      have hG_sm : StronglyMeasurable G := by
        have h1 : StronglyMeasurable (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
            conj (evalPolyVec p q.2.1) * F₀ q) :=
          ((Complex.continuous_conj.comp (polyToSphereC p).continuous).comp continuous_snd).stronglyMeasurable.mul
            hF₀_meas.stronglyMeasurable
        exact h1.integral_prod_right.piecewise hU.measurableSet stronglyMeasurable_const
      rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num)]
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hG_sm.aestronglyMeasurable]
      simp only [ENNReal.toReal_ofNat]
      refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
      have hpt : ∀ y : EuclideanVec d, ‖G y‖ₑ ^ (2 : ℝ) ≤
          U.indicator (fun y => ∫⁻ v, ‖conj (evalPolyVec p v.1) * F₀ (y, v)‖ₑ ^ (2 : ℝ) ∂(sphereProbMeasure d)) y := by
        intro y
        by_cases hy : y ∈ U
        · rw [Set.indicator_of_mem hy]; dsimp only [G]; rw [if_pos hy]
          have hcs : ‖∫ v, conj (evalPolyVec p v.1) * F₀ (y, v) ∂(sphereProbMeasure d)‖ₑ ≤
              (∫⁻ v, ‖conj (evalPolyVec p v.1) * F₀ (y, v)‖ₑ ^ (2 : ℝ) ∂(sphereProbMeasure d)) ^ (1 / 2 : ℝ) := by
            calc ‖∫ v, conj (evalPolyVec p v.1) * F₀ (y, v) ∂(sphereProbMeasure d)‖ₑ
                ≤ ∫⁻ v, ‖conj (evalPolyVec p v.1) * F₀ (y, v)‖ₑ ∂(sphereProbMeasure d) :=
                  eNorm_integral_le_lintegral_eNorm _
              _ ≤ (∫⁻ v, (1 : ℝ≥0∞) ^ (2 : ℝ) ∂(sphereProbMeasure d)) ^ (1 / 2 : ℝ) *
                  (∫⁻ v, ‖conj (evalPolyVec p v.1) * F₀ (y, v)‖ₑ ^ (2 : ℝ) ∂(sphereProbMeasure d)) ^ (1 / 2 : ℝ) := by
                  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq (sphereProbMeasure d)
                    Real.HolderConjugate.two_two
                    (f := fun _ => (1 : ℝ≥0∞))
                    (g := fun v => ‖conj (evalPolyVec p v.1) * F₀ (y, v)‖ₑ)
                    aemeasurable_const
                    (((Complex.continuous_conj.comp (polyToSphereC p).continuous).measurable.mul
                      (hF₀_meas.comp (measurable_const.prodMk measurable_id))).eNorm.aemeasurable)
                  simpa only [Pi.mul_apply, one_mul, ENNReal.one_rpow] using hH
              _ = (∫⁻ v, ‖conj (evalPolyVec p v.1) * F₀ (y, v)‖ₑ ^ (2 : ℝ) ∂(sphereProbMeasure d)) ^ (1 / 2 : ℝ) := by
                  simp [measure_univ]
          calc _ ≤ ((∫⁻ v, ‖conj (evalPolyVec p v.1) * F₀ (y, v)‖ₑ ^ (2 : ℝ) ∂(sphereProbMeasure d)) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) :=
                ENNReal.rpow_le_rpow hcs (by norm_num)
            _ = ∫⁻ v, ‖conj (evalPolyVec p v.1) * F₀ (y, v)‖ₑ ^ (2 : ℝ) ∂(sphereProbMeasure d) := by
                rw [← ENNReal.rpow_mul]; norm_num
        · rw [Set.indicator_of_notMem hy]; dsimp only [G]; rw [if_neg hy]; simp
      refine ne_of_lt ?_
      calc ∫⁻ y, ‖G y‖ₑ ^ (2 : ℝ) ∂volume
          ≤ ∫⁻ y, U.indicator (fun y =>
              ∫⁻ v, ‖conj (evalPolyVec p v.1) * F₀ (y, v)‖ₑ ^ (2 : ℝ) ∂(sphereProbMeasure d)) y ∂volume :=
            lintegral_mono hpt
        _ = ∫⁻ y in U, ∫⁻ v, ‖conj (evalPolyVec p v.1) * F₀ (y, v)‖ₑ ^ (2 : ℝ) ∂(sphereProbMeasure d) ∂volume :=
            lintegral_indicator hU.measurableSet _
        _ = ∫⁻ q, ‖conj (evalPolyVec p q.2.1) * F₀ q‖ₑ ^ (2 : ℝ) ∂μU :=
            (lintegral_prod _ ((((Complex.continuous_conj.comp (polyToSphereC p).continuous).comp continuous_snd).measurable.mul
              hF₀_meas).eNorm.pow_const (2 : ℝ)).aemeasurable).symm
        _ < ⊤ := by
            have hlt := hprod_mem.eLpNorm_lt_top
            rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hprod_mem.aestronglyMeasurable] at hlt
            simp only [ENNReal.toReal_ofNat] at hlt
            by_contra htop; rw [not_lt, top_le_iff] at htop
            rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hlt; exact lt_irrefl ⊤ hlt
    have hball_zero : ∀ (y₀ : EuclideanVec d) (r : ℝ), 0 < r → Metric.closedBall y₀ r ⊆ U →
        ∀ᵐ y ∂(volume.restrict (Metric.ball y₀ (r / 2))), G y = 0 := by
      intro y₀ r hr hcb
      let b : ContDiffBump y₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
      let bG : EuclideanVec d → ℂ := fun y => (b y : ℂ) * G y
      have hbG_mem : MemLp bG 2 volume := by
        refine hG_mem.of_le ((Complex.continuous_ofReal.comp b.continuous).aestronglyMeasurable.mul
          hG_mem.aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg b.nonneg]
        exact mul_le_of_le_one_left (norm_nonneg _) b.le_one
      have hbG_orth : ∀ (g : EuclideanVec d → ℂ), ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g →
          ∫ y, conj (g y) * bG y ∂volume = 0 := by
        intro g hg_cd hg_supp
        let φ : EuclideanVec d → ℂ := fun y => (b y : ℂ) * g y
        have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ :=
          (Complex.ofRealCLM.contDiff.comp b.contDiff).mul hg_cd
        have hφ_supp : HasCompactSupport φ := hg_supp.mul_left
        have hφ_sub : tsupport φ ⊆ U := by
          have hsub1 : tsupport φ ⊆ tsupport (fun y => (b y : ℂ)) := tsupport_mul_subset_left
          have hsub2 : tsupport (fun y => (b y : ℂ)) ⊆ Metric.closedBall y₀ r :=
            (tsupport_comp_subset Complex.ofReal_zero _).trans (b.tsupport_eq ▸ subset_rfl)
          exact hsub1.trans (hsub2.trans hcb)
        have hint0 := horth φ hφ_cd hφ_supp hφ_sub j α
        have hcongr_F : ∫ q, conj (φ q.1) * conj (evalPolyVec p q.2.1) * F q ∂μU =
            ∫ q, conj (φ q.1) * (conj (evalPolyVec p q.2.1) * F₀ q) ∂μU := by
          apply integral_congr_ae
          filter_upwards [hF_eq] with q hq
          rw [hq]; ring
        rw [hcongr_F] at hint0
        have hint_prod : Integrable (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
            conj (φ q.1) * (conj (evalPolyVec p q.2.1) * F₀ q)) μU := by
          obtain ⟨Cφ, hCφ⟩ := hφ_cd.continuous.bounded_above_of_compact_support hφ_supp
          have h1 : MemLp (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 => conj (φ q.1)) 2 μU := by
            have hfin : volume (tsupport φ) < ⊤ := hφ_supp.measure_lt_top
            have hm : MeasurableSet (tsupport φ ×ˢ (Set.univ : Set (Metric.sphere (0 : EuclideanVec d) 1))) :=
              (isClosed_tsupport φ).measurableSet.prod MeasurableSet.univ
            refine MemLp.of_le (g := (tsupport φ ×ˢ Set.univ).indicator (fun _ => ((max Cφ 0 : ℝ) : ℂ))) ?_
              ((Complex.continuous_conj.comp hφ_cd.continuous).comp continuous_fst).aestronglyMeasurable
              (Eventually.of_forall fun q => ?_)
            · rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num),
                eLpNorm_indicator_const hm.nullMeasurableSet (by norm_num) ENNReal.ofNat_ne_top]
              have hle : μU (tsupport φ ×ˢ Set.univ) ≤ volume (tsupport φ) * sphereProbMeasure d Set.univ := by
                dsimp only [μU]; rw [Measure.prod_prod]
                exact mul_le_mul_of_nonneg_right (Measure.restrict_apply_le _ _) zero_le
              rw [measure_univ, mul_one] at hle
              exact ENNReal.mul_lt_top (by simp) (ENNReal.rpow_lt_top_of_nonneg (by norm_num)
                (ne_of_lt (lt_of_le_of_lt hle hfin)))
            · by_cases hq : q.1 ∈ tsupport φ
              · have hmem : q ∈ tsupport φ ×ˢ (Set.univ : Set (Metric.sphere (0 : EuclideanVec d) 1)) := ⟨hq, Set.mem_univ _⟩
                rw [Set.indicator_of_mem hmem, Complex.norm_conj,
                  Complex.norm_real, Real.norm_of_nonneg (le_max_right Cφ 0)]
                exact (hCφ q.1).trans (le_max_left Cφ 0)
              · rw [Set.indicator_of_notMem (by simp [hq]), image_eq_zero_of_notMem_tsupport hq, map_zero, norm_zero]
          have h2 : MemLp (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
              conj (evalPolyVec p q.2.1) * F₀ q) 2 μU := by
            refine (hF₀_mem.const_smul Cp).of_le
              (((Complex.continuous_conj.comp (polyToSphereC p).continuous).comp continuous_snd).aestronglyMeasurable.mul
                hF₀_meas.aestronglyMeasurable) (Eventually.of_forall fun q => ?_)
            rw [norm_mul, Complex.norm_conj, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hCp_nn]
            exact mul_le_mul_of_nonneg_right (hCp q.2) (norm_nonneg _)
          exact h1.integrable_mul h2
        rw [integral_prod _ hint_prod] at hint0
        have heq_vol : ∫ y, conj (g y) * bG y ∂volume =
            ∫ y in U, ∫ v, conj (φ y) * (conj (evalPolyVec p v.1) * F₀ (y, v)) ∂(sphereProbMeasure d) ∂volume := by
          rw [← integral_indicator hU.measurableSet]
          refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          by_cases hy : y ∈ U
          · rw [Set.indicator_of_mem hy, integral_const_mul]
            simp only [bG, G, hy, ↓reduceIte, φ, map_mul, Complex.conj_ofReal]; ring
          · rw [Set.indicator_of_notMem hy]; simp [bG, G, hy]
        rw [heq_vol, hint0]
      have hbG_zero : bG =ᵐ[volume] 0 := by
        suffices hnorm0 : eLpNorm bG 2 volume = 0 by
          exact (eLpNorm_eq_zero_iff (by norm_num)).mp hnorm0
        by_contra hne0
        set L : ℝ := (eLpNorm bG 2 volume).toReal
        have hL_pos : 0 < L := ENNReal.toReal_pos hne0 hbG_mem.eLpNorm_ne_top
        obtain ⟨g, hg_supp, hg_cd, hg_approx⟩ :=
          hbG_mem.exist_eLpNorm_sub_le (by norm_num) (by norm_num) (half_pos hL_pos)
        have hg_mem : MemLp g 2 volume := hg_cd.continuous.memLp_of_hasCompactSupport hg_supp
        set bGLp : Lp ℂ 2 volume := hbG_mem.toLp bG
        set gLp : Lp ℂ 2 volume := hg_mem.toLp g
        have hinner_g : ⟪gLp, bGLp⟫_ℂ = 0 := by
          rw [L2.inner_def]
          have h1 : ∫ y, ⟪(gLp : EuclideanVec d → ℂ) y, (bGLp : EuclideanVec d → ℂ) y⟫_ℂ ∂volume =
              ∫ y, conj (g y) * bG y ∂volume := by
            apply integral_congr_ae
            filter_upwards [MemLp.coeFn_toLp hg_mem, MemLp.coeFn_toLp hbG_mem] with y h1 h2
            rw [h1, h2, RCLike.inner_apply, mul_comm]
          rw [h1, hbG_orth g hg_cd hg_supp]
        have hnorm_bG : ‖bGLp‖ = L := by rw [Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp hbG_mem)]
        have hnorm_sub : ‖bGLp - gLp‖ ≤ L / 2 := by
          rw [Lp.norm_def]
          have hae : ((bGLp - gLp : Lp ℂ 2 volume) : EuclideanVec d → ℂ) =ᵐ[volume] fun y => bG y - g y := by
            filter_upwards [Lp.coeFn_sub bGLp gLp, MemLp.coeFn_toLp hbG_mem, MemLp.coeFn_toLp hg_mem] with y h1 h2 h3
            rw [h1, Pi.sub_apply, h2, h3]
          rw [eLpNorm_congr_ae hae]
          exact ENNReal.toReal_le_of_le_ofReal (half_pos hL_pos).le hg_approx
        have hsq : L ^ 2 ≤ (L / 2) * L := by
          have h1 : ((L ^ 2 : ℝ) : ℂ) = ⟪bGLp - gLp, bGLp⟫_ℂ := by
            rw [inner_sub_left, hinner_g, sub_zero, inner_self_eq_norm_sq_to_K, hnorm_bG, Complex.ofReal_pow]; rfl
          have h2 : L ^ 2 = ‖⟪bGLp - gLp, bGLp⟫_ℂ‖ := by
            rw [← h1, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg L)]
          rw [h2]
          calc ‖⟪bGLp - gLp, bGLp⟫_ℂ‖ ≤ ‖bGLp - gLp‖ * ‖bGLp‖ := norm_inner_le_norm _ _
            _ ≤ (L / 2) * L := by rw [hnorm_bG]; exact mul_le_mul_of_nonneg_right hnorm_sub hL_pos.le
        nlinarith
      filter_upwards [ae_restrict_of_ae hbG_zero, ae_restrict_mem Metric.isOpen_ball.measurableSet] with y hy0 hyb
      have hb1 : b y = 1 := b.one_of_mem_closedBall (Metric.ball_subset_closedBall hyb)
      simpa [bG, hb1] using hy0
    let S : Set (Set (EuclideanVec d)) :=
      { V | ∃ (y₀ : EuclideanVec d) (r : ℝ), 0 < r ∧ Metric.closedBall y₀ r ⊆ U ∧ V = Metric.ball y₀ (r / 2) }
    obtain ⟨T, hTcount, hTS, hTeq⟩ := TopologicalSpace.isOpen_sUnion_countable S (by
      rintro _ ⟨_, _, _, _, rfl⟩; exact Metric.isOpen_ball)
    have hcov : U ⊆ ⋃₀ T := by
      rw [hTeq]; intro y hy
      obtain ⟨R, hR, hsub⟩ := Metric.isOpen_iff.mp hU y hy
      exact ⟨Metric.ball y ((R / 2) / 2),
        ⟨y, R / 2, half_pos hR, (Metric.closedBall_subset_ball (half_lt_self hR)).trans hsub, rfl⟩,
        Metric.mem_ball_self (half_pos (half_pos hR))⟩
    have hG_ae : ∀ᵐ y ∂(volume.restrict U), G y = 0 := by
      rw [ae_iff, Measure.restrict_apply' hU.measurableSet]
      have hsub : { y | ¬ G y = 0 } ∩ U ⊆ ⋃ V ∈ T, ({ y | ¬ G y = 0 } ∩ V) := by
        intro y ⟨hyG, hyU⟩
        rcases hcov hyU with ⟨V, hVT, hyV⟩
        exact Set.mem_biUnion hVT ⟨hyG, hyV⟩
      refine measure_mono_null hsub ((measure_biUnion_null_iff hTcount).mpr fun V hVT => ?_)
      obtain ⟨y₀, r, hr, hcb, rfl⟩ := hTS hVT
      have hnull := hball_zero y₀ r hr hcb
      rw [ae_iff, Measure.restrict_apply' Metric.isOpen_ball.measurableSet] at hnull
      exact hnull
    filter_upwards [hG_ae, ae_restrict_mem hU.measurableSet] with y hyG hyU
    simpa [G, hyU] using hyG
  -- Step 2: Density of spherical harmonics gives `F₀(y, ·) = 0` a.e. for a.e. `y ∈ U`
  have hslice_mem : ∀ᵐ y ∂(volume.restrict U),
      MemLp (fun v : Metric.sphere (0 : EuclideanVec d) 1 => F₀ (y, v)) 2 (sphereProbMeasure d) := by
    have hint2 : Integrable (fun q => ‖F₀ q‖ ^ 2) μU := hF₀_mem.integrable_norm_pow (by norm_num)
    filter_upwards [hint2.prod_right_ae] with y hy
    have hmeas_y : Measurable (fun v => F₀ (y, v)) := hF₀_meas.comp (measurable_const.prodMk measurable_id)
    rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num)]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hmeas_y.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat]
    refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_of_lt (lt_of_le_of_lt ?_ hy.2))
    refine lintegral_mono fun v => ?_
    rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      Real.eNorm_eq_ofReal (sq_nonneg _)]
  have hall_F : ∀ᵐ y ∂(volume.restrict U), ∀ (j : ℕ) (α : Fin (harmDim d j)),
      ∫ v, conj (evalPolyVec (harmBasisPoly d j α) v.1) * F₀ (y, v) ∂(sphereProbMeasure d) = 0 := by
    rw [ae_all_iff]; intro j; rw [ae_all_iff]; exact hslice_zero j
  have hF₀_zero_slice : ∀ᵐ y ∂(volume.restrict U), ∀ᵐ v ∂(sphereProbMeasure d), F₀ (y, v) = 0 := by
    filter_upwards [hslice_mem, hall_F] with y hy_mem hy_orth
    set gy : Lp ℂ 2 (sphereProbMeasure d) := hy_mem.toLp (fun v => F₀ (y, v))
    have hgy_j : ∀ j : ℕ, gy ∈ (sphereHarmonicSubspace d j)ᗮ := by
      intro j
      haveI : CompleteSpace (sphereHarmonicSubspace d j) :=
        (isClosed_sphereHarmonicSubspace d j).completeSpace_coe
      have hproj0 : sphereHarmonicProj d j gy = 0 := by
        rw [sphereHarmonicProj_eq_sum]
        refine Finset.sum_eq_zero fun α _ => ?_
        rw [inner_polyToSphereLp_eq_integral]
        have hcongr : ∫ v, conj (evalPolyVec (harmBasisPoly d j α) v.1) * gy v ∂(sphereProbMeasure d) =
            ∫ v, conj (evalPolyVec (harmBasisPoly d j α) v.1) * F₀ (y, v) ∂(sphereProbMeasure d) := by
          apply integral_congr_ae
          filter_upwards [MemLp.coeFn_toLp hy_mem] with v hv; rw [hv]
        rw [hcongr, hy_orth j α, zero_smul]
      have hmem_orth := (sphereHarmonicSubspace d j).sub_starProjection_mem_orthogonal gy
      have : gy - sphereHarmonicProj d j gy = gy := by rw [hproj0, sub_zero]
      rwa [← this]
    have hgy_sup : gy ∈ (⨆ j : ℕ, sphereHarmonicSubspace d j)ᗮ := by
      have hle : (⨆ j : ℕ, sphereHarmonicSubspace d j) ≤ (Submodule.span ℂ {gy})ᗮ := by
        rw [iSup_le_iff]; intro j u hu
        rw [Submodule.mem_orthogonal]
        intro w hw
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
        · rintro _ rfl
          have := hgy_j j u hu
          rw [← inner_conj_symm, this, map_zero]
        · simp
        · intro a b _ _ ha hb; rw [inner_add_left, ha, hb, add_zero]
        · intro c a _ ha; rw [inner_smul_left, ha, mul_zero]
      rw [Submodule.mem_orthogonal]
      intro w hw
      have := hle hw gy (Submodule.subset_span rfl)
      rw [← inner_conj_symm, this, map_zero]
    have hgy_top : gy ∈ (⊤ : Submodule ℂ (Lp ℂ 2 (sphereProbMeasure d)))ᗮ := by
      rw [← sphereHarmonicSubspace_iSup_closure hd]
      have hsub : (⨆ j : ℕ, sphereHarmonicSubspace d j) ≤ (Submodule.span ℂ {gy})ᗮ := by
        intro w hw
        rw [Submodule.mem_orthogonal]
        intro z hz
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
        · rintro _ rfl; have := hgy_sup w hw; rw [← inner_conj_symm, this, map_zero]
        · simp
        · intro a b _ _ ha hb; rw [inner_add_left, ha, hb, add_zero]
        · intro c a _ ha; rw [inner_smul_left, ha, mul_zero]
      have hcl := Submodule.topologicalClosure_minimal (s := ⨆ j : ℕ, sphereHarmonicSubspace d j)
        hsub (Submodule.isClosed_orthogonal _)
      rw [Submodule.mem_orthogonal]
      intro w hw
      have := hcl hw gy (Submodule.subset_span rfl)
      rw [← inner_conj_symm, this, map_zero]
    have hgy0 : gy = 0 := inner_self_eq_zero.mp (hgy_top gy Submodule.mem_top)
    filter_upwards [MemLp.coeFn_toLp hy_mem, Lp.coeFn_zero ℂ 2 (sphereProbMeasure d)] with v h1 h2
    have hgy_v : (gy : Metric.sphere (0 : EuclideanVec d) 1 → ℂ) v = 0 := by rw [hgy0, h2]; rfl
    exact h1.symm.trans hgy_v
  have hF₀_zero : F₀ =ᵐ[μU] 0 := by
    rw [Filter.EventuallyEq, ae_iff]
    have hm : MeasurableSet { q | ¬ F₀ q = 0 } := isOpen_ne.measurableSet.preimage hF₀_meas
    change μU { q | ¬ F₀ q = 0 } = 0
    dsimp only [μU]
    rw [Measure.prod_apply hm]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [hF₀_zero_slice] with y hy
    exact ae_iff.mp hy
  exact hF_eq.trans hF₀_zero

/-- **Master Density Theorem:** Finite linear combinations of smooth compactly supported chart
    harmonic tensors `φ(c(x)) p(v_c)` (`c ∈ M.charts`, `φ ∈ C_c^∞(c.target)`, `p ∈ homogHarmonicPoly d j`)
    are dense in `Lp ℂ 2 ν`! -/
theorem dense_chartHarmTensorSpan {ν : Measure (UnitTangent M)} [IsProbabilityMeasure ν]
    (hne : FlatBounds M)
    (hν_chart : ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
      (A : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1)),
      MeasurableSet A → A ⊆ c.target ×ˢ Set.univ →
      ν { z | ∃ (hz : (utProj M z).1 ∈ c.source),
            (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } =
        (M.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure d)) A)) :
    (⨆ j : ℕ, chartHarmSpan M (ν := ν) j).topologicalClosure = ⊤ := by
  have : NeZero d := neZero_of_two_le hd
  rw [← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]
  intro u hu_orth
  rw [Submodule.mem_bot]
  set u₀ : UnitTangent M → ℂ := (Lp.aestronglyMeasurable u).mk u
  have hu₀_meas : Measurable u₀ := (Lp.aestronglyMeasurable u).stronglyMeasurable_mk.measurable
  have hu_eq : (u : UnitTangent M → ℂ) =ᵐ[ν] u₀ := (Lp.aestronglyMeasurable u).ae_eq_mk
  have hchart_zero : ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts),
      ∀ᵐ z ∂(ν.restrict (utChartDomain M c)), u₀ z = 0 := by
    intro c hc
    set μc : Measure (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1) :=
      (volume.restrict c.target).prod (sphereProbMeasure d)
    set uc := chartPullbackFn M c hc u₀
    have huc_meas : Measurable uc := measurable_chartPullbackFn M c hc hu₀_meas
    have huc_mem : MemLp uc 2 μc :=
      (chartPullbackFn_memLp M hne hν_chart c hc u).ae_eq (chartPullbackFn_ae_eq M hne hν_chart c hc hu_eq)
    have huc_zero : uc =ᵐ[μc] 0 := by
      refine ae_zero_on_open_of_orthogonal_tensors hd c.isOpen_target huc_mem fun φ hφ_cd hφ_supp hφ_sub j α => ?_
      have hmem_span : chartTensorLp M (ν := ν) c hc hφ_cd.continuous hφ_supp hφ_sub (harmBasisPoly d j α) ∈
          (⨆ k : ℕ, chartHarmSpan M (ν := ν) k).topologicalClosure :=
        Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem j (Submodule.subset_span
          ⟨c, hc, φ, hφ_cd, hφ_supp, hφ_sub, harmBasisPoly d j α, harmBasisPoly_mem d j α, rfl⟩))
      have hinner0 : ⟪chartTensorLp M (ν := ν) c hc hφ_cd.continuous hφ_supp hφ_sub (harmBasisPoly d j α), u⟫_ℂ = 0 :=
        hu_orth _ hmem_span
      rw [inner_chartTensorLp_eq M hne hν_chart c hc hφ_cd.continuous hφ_supp hφ_sub (harmBasisPoly d j α) u] at hinner0
      have hvol_ne : (((M.core.vol Set.univ).toReal⁻¹ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (inv_ne_zero (vol_univ_toReal_pos M hne).ne')
      have hint0 := (mul_eq_zero.mp hinner0).resolve_left hvol_ne
      rw [← hint0]
      apply integral_congr_ae
      filter_upwards [chartPullbackFn_ae_eq M hne hν_chart c hc hu_eq] with q hq
      dsimp only [uc]
      rw [← hq]
      by_cases hy : q.1 ∈ c.target
      · simp [chartPullbackFn, hy]
      · simp [chartPullbackFn, hy]
    rw [ae_iff]
    have huc_ne_meas : MeasurableSet { q | uc q ≠ 0 } := isOpen_ne.measurableSet.preimage huc_meas
    have hlint := lintegral_chart_domain M hν_chart c hc
      (({ q' | uc q' ≠ 0 }).indicator (fun _ => (1 : ℝ≥0∞)))
      (measurable_const.indicator huc_ne_meas)
    rw [lintegral_indicator huc_ne_meas, lintegral_const, one_mul, Measure.restrict_apply_univ] at hlint
    have huc_null : μc { q | uc q ≠ 0 } = 0 := ae_iff.mp huc_zero
    rw [huc_null, mul_zero] at hlint
    have hlhs_eq :
        ∫⁻ z in utChartDomain M c,
          (if hz : (utProj M z).1 ∈ c.source then
            ({ q | uc q ≠ 0 }).indicator (fun _ => (1 : ℝ≥0∞)) (utChartFwd M c hc z hz) else 0) ∂ν =
        (ν.restrict (utChartDomain M c)) { z | u₀ z ≠ 0 } := by
      have hm_u₀ : MeasurableSet { z : UnitTangent M | u₀ z ≠ 0 } :=
        isOpen_ne.measurableSet.preimage hu₀_meas
      rw [← lintegral_indicator_one hm_u₀]
      refine setLIntegral_congr_fun (isOpen_utChartDomain M c).measurableSet fun z hz => ?_
      have hz' : (utProj M z).1 ∈ c.source := hz
      have hmt : (utChartFwd M c hc z hz').1 ∈ c.target := c.mapsTo hz'
      simp only [hz', ↓reduceDIte, Set.indicator, Set.mem_ofPred_eq, uc, chartPullbackFn,
        hmt, utChartInv_utChartFwd M c hc z hz', Pi.one_apply]
    rw [← hlhs_eq, hlint]
  have hu₀_zero : u₀ =ᵐ[ν] 0 := by
    rw [Filter.EventuallyEq, ae_iff]
    have hsub : { z : UnitTangent M | ¬ u₀ z = 0 } ⊆
        ⋃ n : ℕ, ({ z | ¬ u₀ z = 0 } ∩ utChartDomain M (atlasSeq M n)) := by
      intro z hz
      obtain ⟨n, hn⟩ := atlasSeq_cover M (utProj M z)
      exact Set.mem_iUnion.mpr ⟨n, hz, hn⟩
    refine measure_mono_null hsub (measure_iUnion_null fun n => ?_)
    have hcn := hchart_zero (atlasSeq M n) (atlasSeq_mem M n)
    rw [ae_iff, Measure.restrict_apply' (isOpen_utChartDomain M (atlasSeq M n)).measurableSet] at hcn
    exact hcn
  apply Lp.ext
  exact hu_eq.trans (hu₀_zero.trans (Lp.coeFn_zero ℂ 2 ν).symm)

end ChartHarmonicTensors

/-! ## Section 3: Strong Continuity of the Geodesic Koopman Group from `hν_chart` + `hflow_reg` -/

section StrongContinuity

variable {d : ℕ} {hd : 2 ≤ d} (M : FlatConeMfd d hd)

/-- Strong continuity `Φ.StronglyContinuousKoopman` follows directly from `hν_chart` and
    `hflow_reg` (straight-line trajectories on the full-measure set `ℛ`). -/
theorem stronglyContinuousKoopman_of_hflow_reg
    (hne : FlatBounds M)
    {ν : Measure (UnitTangent M)} [IsProbabilityMeasure ν]
    (Φ : MeasurePreservingFlow (UnitTangent M) ν)
    (hν_chart : ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
      (A : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1)),
      MeasurableSet A → A ⊆ c.target ×ˢ Set.univ →
      ν { z | ∃ (hz : (utProj M z).1 ∈ c.source),
            (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } =
        (M.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure d)) A))
    (hflow_reg : ∃ ℛ : Set (UnitTangent M),
      MeasurableSet ℛ ∧ ν ℛᶜ = 0 ∧ (∀ t : ℝ, Φ.flow t ⁻¹' ℛ = ℛ) ∧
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
          ENNReal.ofReal (C_bad * (Λ + 1) ^ 2 * (T * ε + ε ^ 2)))) :
    Φ.StronglyContinuousKoopman := by
  rcases hflow_reg with ⟨ℛ, _, hℛ_compl, _, hstraight, _⟩
  -- Step 1: Show continuity at `t = 0` for every generator `chartTensorLp c φ p`
  have hgen_zero : ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
      (φ : EuclideanVec d → ℂ) (hφ_cont : Continuous φ)
      (hφ_supp : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ c.target)
      (p : MvPolynomial (Fin d) ℂ),
      Tendsto (fun t : ℝ => Φ.koopmanOp t (chartTensorLp M c hc hφ_cont hφ_supp hφ_sub p))
        (𝓝 0) (𝓝 (chartTensorLp M c hc hφ_cont hφ_supp hφ_sub p)) := by
    intro c hc φ hφ_cont hφ_supp hφ_sub p
    set g : UnitTangent M → ℂ := chartTensorFn M c hc φ p
    set gLp : Lp ℂ 2 ν := chartTensorLp M c hc hφ_cont hφ_supp hφ_sub p
    have hg_cont : Continuous g := chartTensorFn_continuous M c hc hφ_cont hφ_supp hφ_sub p
    obtain ⟨C₁, hC₁⟩ := hφ_cont.bounded_above_of_compact_support hφ_supp
    obtain ⟨C₂, hC₂_nn, hC₂⟩ := exists_bound_evalPolyVec_sphere d p
    set C : ℝ := max C₁ 0 * C₂
    have hg_bound : ∀ z, ‖g z‖ ≤ C := fun z => by
      dsimp only [g, chartTensorFn]
      split_ifs with hz
      · rw [norm_mul]
        exact mul_le_mul ((hC₁ _).trans (le_max_left C₁ 0)) (hC₂ _) (norm_nonneg _) (le_max_right C₁ 0)
      · rw [norm_zero]; exact mul_nonneg (le_max_right C₁ 0) hC₂_nn
    -- For every `z ∈ ℛ`, `t ↦ g (Φ.flow t z)` is continuous at `0`!
    have hpt_cont : ∀ z ∈ ℛ, ContinuousAt (fun t : ℝ => g (Φ.flow t z)) 0 := by
      intro z hzℛ
      obtain ⟨c', hc', hzc'⟩ := M.oriented_atlas.1 (utProj M z).1 (utProj M z).2
      have h0 : (utProj M (Φ.flow 0 z)).1 ∈ c'.source := by rw [Φ.flow_zero]; exact hzc'
      obtain ⟨δ, hδ, hline⟩ := hstraight z hzℛ 0 c' hc' h0
      set v₀ := (utChartEquiv M c' hc' ⟨Φ.flow 0 z, h0⟩).2
      set y₀ := c'.toFun (utProj M (Φ.flow 0 z)).1
      -- On `(-δ, δ)`, `Φ.flow t z = utChartInv c' (y₀ + t • v₀) v₀`
      have hflow_cont : ContinuousAt (fun t : ℝ => Φ.flow t z) 0 := by
        have hev : (fun t : ℝ => Φ.flow t z) =ᶠ[𝓝 (0 : ℝ)]
            (fun t : ℝ => if ht : y₀ + t • v₀.1 ∈ c'.target then
              utChartInv M c' hc' (y₀ + t • v₀.1) ht v₀ else z) := by
          filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
          have htabs : |t - 0| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using ht
          obtain ⟨htc, hpos, hvel⟩ := hline t htabs
          simp only [sub_zero] at hpos
          have hmem : y₀ + t • v₀.1 ∈ c'.target := by
            rw [← hpos]; exact c'.mapsTo htc
          simp only [hmem, ↓reduceDIte]
          have h1 := utChartInv_utChartFwd M c' hc' (Φ.flow t z) htc
          unfold utChartFwd at h1
          have h2 : utChartInv M c' hc' (y₀ + t • v₀.1) hmem v₀ =
              utChartInv M c' hc' (c'.toFun (utProj M (Φ.flow t z)).1) (c'.mapsTo htc)
                (utChartEquiv M c' hc' ⟨Φ.flow t z, htc⟩).2 := by
            simp only [hpos, hvel]
          rw [h2, h1]
        -- Continuity of the chart curve at `t = 0`
        have hmem0 : y₀ + (0 : ℝ) • v₀.1 ∈ c'.target := by
          simp only [zero_smul, add_zero, y₀]; exact c'.mapsTo h0
        have hopen_t : IsOpen { t : ℝ | y₀ + t • v₀.1 ∈ c'.target } :=
          c'.isOpen_target.preimage (continuous_const.add (continuous_id.smul continuous_const))
        have hcont_rhs : ContinuousAt
            (fun t : ℝ => if ht : y₀ + t • v₀.1 ∈ c'.target then
              utChartInv M c' hc' (y₀ + t • v₀.1) ht v₀ else z) 0 := by
          let curve : { t : ℝ // y₀ + t • v₀.1 ∈ c'.target } → UnitTangent M :=
            fun t => ((utChartHomeomorph M c' hc').symm (⟨y₀ + t.1 • v₀.1, t.2⟩, v₀)).1
          have hcurve : Continuous curve :=
            continuous_subtypeVal.comp ((utChartHomeomorph M c' hc').symm.continuous.comp
              ((Continuous.subtype_mk (continuous_const.add (continuous_subtypeVal.smul continuous_const)) _).prodMk
                continuous_const))
          have hwithin : ContinuousWithinAt
              (fun t : ℝ => if ht : y₀ + t • v₀.1 ∈ c'.target then
                utChartInv M c' hc' (y₀ + t • v₀.1) ht v₀ else z)
              { t : ℝ | y₀ + t • v₀.1 ∈ c'.target } 0 := by
            rw [ContinuousWithinAt]
            have hco : ContinuousOn (fun t : ℝ => if ht : y₀ + t • v₀.1 ∈ c'.target then
                utChartInv M c' hc' (y₀ + t • v₀.1) ht v₀ else z)
                { t : ℝ | y₀ + t • v₀.1 ∈ c'.target } := by
              rw [continuousOn_iff_continuous_restrict]
              exact hcurve.congr fun ⟨t, ht⟩ => by simp [Set.restrict, ht, curve, utChartHomeomorph]
            exact hco 0 hmem0
          exact hwithin.continuousAt (hopen_t.mem_nhds hmem0)
        exact hcont_rhs.congr hev.symm
      exact (hg_cont.continuousAt).comp hflow_cont
    -- Use sequential characterization / Dominated Convergence to get `‖U_t gLp - gLp‖ → 0`
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_sq : ∀ t : ℝ, ‖Φ.koopmanOp t gLp - gLp‖ ^ 2 =
        ∫ z, ‖g (Φ.flow t z) - g z‖ ^ 2 ∂ν := by
      intro t
      have h1 : ‖Φ.koopmanOp t gLp - gLp‖ ^ 2 =
          ∫ z, ‖(Φ.koopmanOp t gLp - gLp : Lp ℂ 2 ν) z‖ ^ 2 ∂ν := by
        rw [← Complex.ofReal_inj]
        have hi := L2.inner_def (𝕜 := ℂ) (Φ.koopmanOp t gLp - gLp) (Φ.koopmanOp t gLp - gLp)
        have hs : ⟪Φ.koopmanOp t gLp - gLp, Φ.koopmanOp t gLp - gLp⟫_ℂ =
            ((‖Φ.koopmanOp t gLp - gLp‖ ^ 2 : ℝ) : ℂ) := by
          rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
        rw [← hs, hi]
        have h3 : (fun z => ⟪(Φ.koopmanOp t gLp - gLp : Lp ℂ 2 ν) z,
            (Φ.koopmanOp t gLp - gLp : Lp ℂ 2 ν) z⟫_ℂ) =
            fun z => ((‖(Φ.koopmanOp t gLp - gLp : Lp ℂ 2 ν) z‖ ^ 2 : ℝ) : ℂ) := by
          ext z; rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
        rw [h3]
        exact Complex.ofRealCLM.integral_comp_comm
          ((Lp.memLp (Φ.koopmanOp t gLp - gLp)).integrable_norm_pow (by norm_num))
      rw [h1]
      apply integral_congr_ae
      have hg_coe := MemLp.coeFn_toLp (chartTensorFn_memLp M (ν := ν) c hc hφ_cont hφ_supp hφ_sub p)
      filter_upwards [Lp.coeFn_sub (Φ.koopmanOp t gLp) gLp,
        Lp.coeFn_compMeasurePreserving gLp (Φ.measurePreserving t),
        (Φ.measurePreserving t).quasiMeasurePreserving.ae hg_coe, hg_coe] with z hsub hcomp h1' h2'
      rw [hsub, Pi.sub_apply]
      change ‖(Lp.compMeasurePreserving (Φ.flow t) (Φ.measurePreserving t) gLp) z - gLp z‖ ^ 2 = _
      rw [hcomp, Function.comp_apply]
      dsimp only [gLp, chartTensorLp]
      rw [h1', h2']
    have hsq_tendsto : Tendsto (fun t : ℝ => ‖Φ.koopmanOp t gLp - gLp‖ ^ 2) (𝓝 0) (𝓝 0) := by
      simp_rw [hnorm_sq]
      have hdom : Integrable (fun _ : UnitTangent M => (2 * C) ^ 2) ν := integrable_const _
      have hmeas : ∀ᶠ t : ℝ in 𝓝 0, AEStronglyMeasurable (fun z => ‖g (Φ.flow t z) - g z‖ ^ 2) ν :=
        Eventually.of_forall fun t =>
          (((hg_cont.measurable.comp (Φ.measurable_flow t)).sub hg_cont.measurable).norm.pow_const 2).aestronglyMeasurable
      have hbound : ∀ᶠ t : ℝ in 𝓝 0, ∀ᵐ z ∂ν, ‖‖g (Φ.flow t z) - g z‖ ^ 2‖ ≤ (2 * C) ^ 2 :=
        Eventually.of_forall fun t => Eventually.of_forall fun z => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have h1 : ‖g (Φ.flow t z) - g z‖ ≤ 2 * C := by
            calc ‖g (Φ.flow t z) - g z‖ ≤ ‖g (Φ.flow t z)‖ + ‖g z‖ := norm_sub_le _ _
              _ ≤ C + C := add_le_add (hg_bound _) (hg_bound _)
              _ = 2 * C := by ring
          exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hlim : ∀ᵐ z ∂ν, Tendsto (fun t : ℝ => ‖g (Φ.flow t z) - g z‖ ^ 2) (𝓝 0) (𝓝 0) := by
        have hℛ_ae : ∀ᵐ z ∂ν, z ∈ ℛ := by rw [ae_iff]; exact hℛ_compl
        filter_upwards [hℛ_ae] with z hzℛ
        have hc0 := (hpt_cont z hzℛ).tendsto
        rw [Φ.flow_zero] at hc0
        have hsub0 : Tendsto (fun t : ℝ => g (Φ.flow t z) - g z) (𝓝 0) (𝓝 (g z - g z)) :=
          hc0.sub tendsto_const_nhds
        rw [sub_self] at hsub0
        simpa using (hsub0.norm.pow 2)
      simpa using tendsto_integral_filter_of_dominated_convergence (fun _ => (2 * C) ^ 2)
        hmeas hbound hdom hlim
    have hrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tendsto
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hrt
  -- Step 2: By linearity + density (`dense_chartHarmTensorSpan`) + isometry `‖U_t‖ = 1`,
  -- `U_t f → f` as `t → 0` for EVERY `f : Lp ℂ 2 ν`!
  have hzero_all : ∀ f : Lp ℂ 2 ν, Tendsto (fun t : ℝ => Φ.koopmanOp t f) (𝓝 0) (𝓝 f) := by
    let S : Submodule ℂ (Lp ℂ 2 ν) :=
      { carrier := { f | Tendsto (fun t : ℝ => Φ.koopmanOp t f) (𝓝 0) (𝓝 f) }
        zero_mem' := by simp
        add_mem' := fun {a b} ha hb => by
          change Tendsto (fun t : ℝ => Φ.koopmanOp t (a + b)) (𝓝 0) (𝓝 (a + b))
          simpa only [map_add] using ha.add hb
        smul_mem' := fun c {a} ha => by
          change Tendsto (fun t : ℝ => Φ.koopmanOp t (c • a)) (𝓝 0) (𝓝 (c • a))
          simpa only [map_smul] using ha.const_smul c }
    have hS_closed : IsClosed (S : Set (Lp ℂ 2 ν)) := by
      rw [← isSeqClosed_iff_isClosed]
      intro u f hu huf
      change Tendsto (fun t : ℝ => Φ.koopmanOp t f) (𝓝 0) (𝓝 f)
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp huf (ε / 3) (by positivity)
      have hUN : dist (u N) f < ε / 3 := hN N le_rfl
      have huN_t : Tendsto (fun t : ℝ => Φ.koopmanOp t (u N)) (𝓝 0) (𝓝 (u N)) := hu N
      filter_upwards [Metric.tendsto_nhds.mp huN_t (ε / 3) (by positivity)] with t ht
      have hisom_t : ‖Φ.koopmanOp t (f - u N)‖ = ‖f - u N‖ := (Φ.koopmanIsometry t).norm_map (f - u N)
      calc dist (Φ.koopmanOp t f) f
          ≤ dist (Φ.koopmanOp t f) (Φ.koopmanOp t (u N)) + dist (Φ.koopmanOp t (u N)) f :=
            dist_triangle _ _ _
        _ ≤ dist (Φ.koopmanOp t f) (Φ.koopmanOp t (u N)) +
            (dist (Φ.koopmanOp t (u N)) (u N) + dist (u N) f) :=
            add_le_add le_rfl (dist_triangle _ _ _)
        _ = dist f (u N) + (dist (Φ.koopmanOp t (u N)) (u N) + dist (u N) f) := by
            rw [dist_eq_norm, ← map_sub, hisom_t, ← dist_eq_norm]
        _ < ε / 3 + (ε / 3 + ε / 3) := by
            rw [dist_comm f (u N)]; linarith
        _ = ε := by ring
    have hspan_le : (⨆ j : ℕ, chartHarmSpan M (ν := ν) j) ≤ S := by
      rw [iSup_le_iff]
      intro j
      unfold chartHarmSpan
      rw [Submodule.span_le]
      rintro _ ⟨c, hc, φ, hφ_cd, hφ_supp, hφ_sub, p, _, rfl⟩
      exact hgen_zero c hc φ hφ_cd.continuous hφ_supp hφ_sub p
    have htop : S = ⊤ := by
      have hcl := Submodule.topologicalClosure_minimal (s := ⨆ j : ℕ, chartHarmSpan M (ν := ν) j) hspan_le hS_closed
      rw [dense_chartHarmTensorSpan M hne hν_chart] at hcl
      exact top_le_iff.mp hcl
    intro f
    have : f ∈ S := htop ▸ Submodule.mem_top
    exact this
  intro f
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have heq : (fun t : ℝ => ‖Φ.koopmanOp t f - Φ.koopmanOp t₀ f‖) =
      fun t : ℝ => ‖Φ.koopmanOp (t - t₀) f - f‖ := by
    ext t
    have h1 : Φ.koopmanOp t f = Φ.koopmanOp t₀ (Φ.koopmanOp (t - t₀) f) := by
      rw [koopmanOp_add, add_sub_cancel]
    rw [h1, ← map_sub]
    exact (Φ.koopmanIsometry t₀).norm_map _
  rw [heq]
  have hsub : Tendsto (fun t : ℝ => t - t₀) (𝓝 t₀) (𝓝 0) := by
    have h : Tendsto (fun t : ℝ => t - t₀) (𝓝 t₀) (𝓝 (t₀ - t₀)) :=
      (tendsto_id (x := 𝓝 t₀)).sub (tendsto_const_nhds (x := t₀))
    rwa [sub_self] at h
  exact (tendsto_iff_norm_sub_tendsto_zero.mp (hzero_all f)).comp hsub

end StrongContinuity

/-! ## Section 4: Global Spherical-Harmonic Subspaces, Projections, Parseval, and Chart Formula -/

section GlobalHarmonicProjections

variable {d : ℕ} {hd : 2 ≤ d} (M : FlatConeMfd d hd)

/-- Closed subspace of `Lp ℂ 2 ν` consisting of fiberwise spherical harmonics of degree `j`. -/
noncomputable def harmSubspace {ν : Measure (UnitTangent M)} [IsProbabilityMeasure ν] (j : ℕ) :
    Submodule ℂ (Lp ℂ 2 ν) :=
  (chartHarmSpan M (ν := ν) j).topologicalClosure

lemma isClosed_harmSubspace {ν : Measure (UnitTangent M)} [IsProbabilityMeasure ν] (j : ℕ) :
    IsClosed (harmSubspace M (ν := ν) j : Set (Lp ℂ 2 ν)) :=
  Submodule.isClosed_topologicalClosure _

/-- Global fiberwise spherical-harmonic orthogonal projection `P_j : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν`. -/
noncomputable def projHarmonic {ν : Measure (UnitTangent M)} [IsProbabilityMeasure ν] (j : ℕ) :
    Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν :=
  haveI : CompleteSpace (harmSubspace M (ν := ν) j) :=
    (isClosed_harmSubspace M j).completeSpace_coe
  (harmSubspace M (ν := ν) j).starProjection

/-- Mutual orthogonality of distinct spherical-harmonic subspaces `harmSubspace M j ⊥ harmSubspace M k` (`j ≠ k`). -/
theorem harmSubspace_orthogonal {ν : Measure (UnitTangent M)} [IsProbabilityMeasure ν]
    (hne : FlatBounds M)
    (hν_chart : ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
      (A : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1)),
      MeasurableSet A → A ⊆ c.target ×ˢ Set.univ →
      ν { z | ∃ (hz : (utProj M z).1 ∈ c.source),
            (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } =
        (M.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure d)) A))
    {j k : ℕ} (hjk : j ≠ k)
    {u w : Lp ℂ 2 ν} (hu : u ∈ harmSubspace M (ν := ν) j) (hw : w ∈ harmSubspace M (ν := ν) k) :
    ⟪u, w⟫_ℂ = 0 := by
  have : NeZero d := neZero_of_two_le hd
  -- First prove on generators `chartTensorLp c₁ φ₁ p₁` and `chartTensorLp c₂ φ₂ p₂`
  have hgen : ∀ (c₁ : FlatChart M.core.Carrier M.core.Sigma d) (hc₁ : c₁ ∈ M.charts)
      (φ₁ : EuclideanVec d → ℂ) (hφ₁_cd : ContDiff ℝ (⊤ : ℕ∞) φ₁)
      (hφ₁_supp : HasCompactSupport φ₁) (hφ₁_sub : tsupport φ₁ ⊆ c₁.target)
      (p₁ : MvPolynomial (Fin d) ℂ) (_ : p₁ ∈ homogHarmonicPoly d j)
      (c₂ : FlatChart M.core.Carrier M.core.Sigma d) (hc₂ : c₂ ∈ M.charts)
      (φ₂ : EuclideanVec d → ℂ) (hφ₂_cd : ContDiff ℝ (⊤ : ℕ∞) φ₂)
      (hφ₂_supp : HasCompactSupport φ₂) (hφ₂_sub : tsupport φ₂ ⊆ c₂.target)
      (p₂ : MvPolynomial (Fin d) ℂ) (_ : p₂ ∈ homogHarmonicPoly d k),
      ⟪chartTensorLp M (ν := ν) c₁ hc₁ hφ₁_cd.continuous hφ₁_supp hφ₁_sub p₁,
       chartTensorLp M (ν := ν) c₂ hc₂ hφ₂_cd.continuous hφ₂_supp hφ₂_sub p₂⟫_ℂ = 0 := by
    intro c₁ hc₁ φ₁ hφ₁_cd hφ₁_supp hφ₁_sub p₁ hp₁ c₂ hc₂ φ₂ hφ₂_cd hφ₂_supp hφ₂_sub p₂ hp₂
    rw [inner_chartTensorLp_eq M hne hν_chart c₁ hc₁ hφ₁_cd.continuous hφ₁_supp hφ₁_sub p₁]
    set μ₁ : Measure (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1) :=
      (volume.restrict c₁.target).prod (sphereProbMeasure d)
    have hcongr : ∫ q, (if hy : q.1 ∈ c₁.target then
          conj (φ₁ q.1) * conj (evalPolyVec p₁ q.2.1) *
            (chartTensorLp M (ν := ν) c₂ hc₂ hφ₂_cd.continuous hφ₂_supp hφ₂_sub p₂)
              (utChartInv M c₁ hc₁ q.1 hy q.2)
        else 0) ∂μ₁ =
        ∫ q, (if hy : q.1 ∈ c₁.target then
          conj (φ₁ q.1) * conj (evalPolyVec p₁ q.2.1) *
            chartTensorFn M c₂ hc₂ φ₂ p₂ (utChartInv M c₁ hc₁ q.1 hy q.2)
        else 0) ∂μ₁ := by
      apply integral_congr_ae
      have hcoe := MemLp.coeFn_toLp (chartTensorFn_memLp M (ν := ν) c₂ hc₂ hφ₂_cd.continuous hφ₂_supp hφ₂_sub p₂)
      filter_upwards [chartPullbackFn_ae_eq M hne hν_chart c₁ hc₁ hcoe] with q hq
      by_cases hy : q.1 ∈ c₁.target
      · simp only [chartPullbackFn, hy, ↓reduceDIte] at hq ⊢
        unfold chartTensorLp
        rw [hq]
      · simp only [hy, ↓reduceDIte]
    rw [hcongr]
    have hint_fub : Integrable (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
        if hy : q.1 ∈ c₁.target then
          conj (φ₁ q.1) * conj (evalPolyVec p₁ q.2.1) *
            chartTensorFn M c₂ hc₂ φ₂ p₂ (utChartInv M c₁ hc₁ q.1 hy q.2)
        else 0) μ₁ := by
      have h1 := chartPullbackFn_memLp M hne hν_chart c₁ hc₁
        (chartTensorLp M (ν := ν) c₁ hc₁ hφ₁_cd.continuous hφ₁_supp hφ₁_sub p₁)
      have h2 := chartPullbackFn_memLp M hne hν_chart c₁ hc₁
        (chartTensorLp M (ν := ν) c₂ hc₂ hφ₂_cd.continuous hφ₂_supp hφ₂_sub p₂)
      have h1' : MemLp (fun q => conj (chartPullbackFn M c₁ hc₁
          (chartTensorFn M c₁ hc₁ φ₁ p₁) q)) 2 μ₁ := by
        have hcoe1 := MemLp.coeFn_toLp (chartTensorFn_memLp M (ν := ν) c₁ hc₁ hφ₁_cd.continuous hφ₁_supp hφ₁_sub p₁)
        have hae1 := chartPullbackFn_ae_eq M hne hν_chart c₁ hc₁ hcoe1
        have h1m := h1.ae_eq hae1
        refine h1m.of_le (Complex.continuous_conj.comp_aestronglyMeasurable h1m.aestronglyMeasurable)
          (Eventually.of_forall fun q => by simp)
      have h2' : MemLp (chartPullbackFn M c₁ hc₁ (chartTensorFn M c₂ hc₂ φ₂ p₂)) 2 μ₁ := by
        have hcoe2 := MemLp.coeFn_toLp (chartTensorFn_memLp M (ν := ν) c₂ hc₂ hφ₂_cd.continuous hφ₂_supp hφ₂_sub p₂)
        exact h2.ae_eq (chartPullbackFn_ae_eq M hne hν_chart c₁ hc₁ hcoe2)
      refine (h1'.integrable_mul h2').congr (Eventually.of_forall fun q => ?_)
      simp only [Pi.mul_apply]
      by_cases hy : q.1 ∈ c₁.target
      · have hto : c₁.toFun (utProj M (utChartInv M c₁ hc₁ q.1 hy q.2)).1 = q.1 := c₁.right_inv q.1 hy
        have hvel : (utChartEquiv M c₁ hc₁ ⟨utChartInv M c₁ hc₁ q.1 hy q.2,
            utChartInv_mem_domain M c₁ hc₁ q.1 hy q.2⟩).2 = q.2 := by
          unfold utChartInv; rw [utChartEquiv_utMk_self]
        simp only [chartPullbackFn, hy, ↓reduceDIte, chartTensorFn,
          utChartInv_mem_domain M c₁ hc₁ q.1 hy q.2, hto, hvel, map_mul]
      · simp only [chartPullbackFn, hy, ↓reduceDIte, map_zero, zero_mul]
    rw [integral_prod _ hint_fub]
    have hzero_y : ∀ y : EuclideanVec d,
        ∫ v : Metric.sphere (0 : EuclideanVec d) 1,
          (if hy : y ∈ c₁.target then
            conj (φ₁ y) * conj (evalPolyVec p₁ v.1) *
              chartTensorFn M c₂ hc₂ φ₂ p₂ (utChartInv M c₁ hc₁ y hy v)
          else 0) ∂(sphereProbMeasure d) = 0 := by
      intro y
      by_cases hy : y ∈ c₁.target
      · simp only [hy, ↓reduceDIte]
        set x : MReg M := ⟨c₁.invFun y, Set.disjoint_left.mp c₁.disjoint_sigma (c₁.invMapsTo hy)⟩
        by_cases hx₂ : x.1 ∈ c₂.source
        · set R : OrthGroup (EuclideanVec d) := chartRot M c₁ c₂ x.1
          have hval : ∀ v : Metric.sphere (0 : EuclideanVec d) 1,
              conj (φ₁ y) * conj (evalPolyVec p₁ v.1) *
                chartTensorFn M c₂ hc₂ φ₂ p₂ (utChartInv M c₁ hc₁ y hy v) =
              (conj (φ₁ y) * φ₂ (c₂.toFun x.1)) *
                (conj (evalPolyVec p₁ v.1) * evalPolyVec p₂ (orthSphereMap R v).1) := by
            intro v
            have htr := utChartEquiv_utMk_change_chart M c₁ c₂ hc₁ hc₂ x (c₁.invMapsTo hy) hx₂ v
            have heq_inv : utChartInv M c₁ hc₁ y hy v = utMk M c₁ hc₁ x (c₁.invMapsTo hy) v := rfl
            rw [heq_inv]
            unfold chartTensorFn
            simp only [utProj_utMk, hx₂, ↓reduceDIte, htr]
            ring
          simp_rw [hval, integral_const_mul]
          have horth_sph : ∫ v : Metric.sphere (0 : EuclideanVec d) 1,
              conj (evalPolyVec p₁ v.1) * evalPolyVec p₂ (orthSphereMap R v).1 ∂(sphereProbMeasure d) = 0 := by
            have h1 : ⟪polyToSphereLp d p₁, orthSphereOp R⁻¹ (polyToSphereLp d p₂)⟫_ℂ = 0 := by
              refine sphereHarmonicSubspace_orthogonal hd hjk _
                (Submodule.subset_span ⟨p₁, hp₁, rfl⟩) _
                (orthSphereOp_mem_sphereHarmonicSubspace hd k R⁻¹
                  (Submodule.subset_span ⟨p₂, hp₂, rfl⟩))
            rw [inner_polyToSphereLp_eq_integral] at h1
            rw [← h1]
            apply integral_congr_ae
            have : IsFiniteMeasure (sphereProbMeasure d) := isFiniteMeasure_sphereProbMeasure d
            filter_upwards [coeFn_orthSphereOp R⁻¹ (polyToSphereLp d p₂),
              (haar_measurePreserving_orthSphereMap R).quasiMeasurePreserving.ae
                (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (sphereProbMeasure d) (polyToSphereC p₂))] with v hv1 hv2
            rw [hv1, inv_inv]
            change conj (evalPolyVec p₁ v.1) * evalPolyVec p₂ (orthSphereMap R v).1 =
              conj (evalPolyVec p₁ v.1) * (polyToSphereC p₂).toLp 2 (sphereProbMeasure d) ℂ (orthSphereMap R v)
            rw [hv2]; rfl
          rw [horth_sph, mul_zero]
        · have h0 : ∀ v, chartTensorFn M c₂ hc₂ φ₂ p₂ (utChartInv M c₁ hc₁ y hy v) = 0 := by
            intro v
            have heq_inv : utChartInv M c₁ hc₁ y hy v = utMk M c₁ hc₁ x (c₁.invMapsTo hy) v := rfl
            rw [heq_inv]
            unfold chartTensorFn
            simp [utProj_utMk, hx₂]
          simp [h0]
      · simp [hy]
    simp [hzero_y]
  -- Extend from generators to spans, then to topological closures!
  have hspan : ∀ a ∈ chartHarmSpan M (ν := ν) j, ∀ b ∈ chartHarmSpan M (ν := ν) k, ⟪a, b⟫_ℂ = 0 := by
    intro a ha
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨c₁, hc₁, φ₁, hφ₁_cd, hφ₁_supp, hφ₁_sub, p₁, hp₁, rfl⟩ b hb
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
      · rintro _ ⟨c₂, hc₂, φ₂, hφ₂_cd, hφ₂_supp, hφ₂_sub, p₂, hp₂, rfl⟩
        exact hgen c₁ hc₁ φ₁ hφ₁_cd hφ₁_supp hφ₁_sub p₁ hp₁ c₂ hc₂ φ₂ hφ₂_cd hφ₂_supp hφ₂_sub p₂ hp₂
      · simp
      · intro x y _ _ hx hy; rw [inner_add_right, hx, hy, add_zero]
      · intro r x _ hx; rw [inner_smul_right, hx, mul_zero]
    · intro b _; simp
    · intro x y _ _ hx hy b hb; rw [inner_add_left, hx b hb, hy b hb, add_zero]
    · intro r x _ hx b hb; rw [inner_smul_left, hx b hb, mul_zero]
  -- Pass to topological closures
  have hu_orth_k : u ∈ (chartHarmSpan M (ν := ν) k)ᗮ := by
    have hsub : chartHarmSpan M (ν := ν) j ≤ (chartHarmSpan M (ν := ν) k)ᗮ := by
      intro a ha b hb
      have := hspan a ha b hb
      rw [← inner_conj_symm, this, map_zero]
    exact Submodule.topologicalClosure_minimal (s := chartHarmSpan M (ν := ν) j) hsub
      (Submodule.isClosed_orthogonal _) hu
  have hu_orth_cl : u ∈ (harmSubspace M (ν := ν) k)ᗮ := by
    have hsub : chartHarmSpan M (ν := ν) k ≤ (Submodule.span ℂ {u})ᗮ := by
      intro b hb
      rw [Submodule.mem_orthogonal]
      intro z hz
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ rfl; have := hu_orth_k b hb; rw [← inner_conj_symm, this, map_zero]
      · simp
      · intro a₁ a₂ _ _ h1 h2; rw [inner_add_left, h1, h2, add_zero]
      · intro c a _ h1; rw [inner_smul_left, h1, mul_zero]
    have hcl := Submodule.topologicalClosure_minimal (s := chartHarmSpan M (ν := ν) k) hsub
      (Submodule.isClosed_orthogonal _)
    rw [Submodule.mem_orthogonal]
    intro b hb
    have := hcl hb u (Submodule.subset_span rfl)
    rw [← inner_conj_symm, this, map_zero]
  have := hu_orth_cl w hw
  rw [← inner_conj_symm, this, map_zero]

/-- Completeness of the global spherical-harmonic decomposition on `Lp ℂ 2 ν`. -/
theorem harmSubspace_iSup_closure {ν : Measure (UnitTangent M)} [IsProbabilityMeasure ν]
    (hne : FlatBounds M)
    (hν_chart : ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
      (A : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1)),
      MeasurableSet A → A ⊆ c.target ×ˢ Set.univ →
      ν { z | ∃ (hz : (utProj M z).1 ∈ c.source),
            (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } =
        (M.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure d)) A)) :
    (⨆ j : ℕ, harmSubspace M (ν := ν) j).topologicalClosure = ⊤ := by
  rw [eq_top_iff, ← dense_chartHarmTensorSpan M hne hν_chart]
  refine Submodule.topologicalClosure_mono (iSup_mono fun j => Submodule.le_topologicalClosure _)

/-- Orthogonality of `projHarmonic M j u` and `projHarmonic M k w` for `j ≠ k`. -/
lemma projHarmonic_orthogonal {ν : Measure (UnitTangent M)} [IsProbabilityMeasure ν]
    (hne : FlatBounds M)
    (hν_chart : ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
      (A : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1)),
      MeasurableSet A → A ⊆ c.target ×ˢ Set.univ →
      ν { z | ∃ (hz : (utProj M z).1 ∈ c.source),
            (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } =
        (M.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure d)) A))
    {j k : ℕ} (hjk : j ≠ k) (u w : Lp ℂ 2 ν) :
    ⟪projHarmonic M j u, projHarmonic M k w⟫_ℂ = 0 := by
  haveI : CompleteSpace (harmSubspace M (ν := ν) j) := (isClosed_harmSubspace M j).completeSpace_coe
  haveI : CompleteSpace (harmSubspace M (ν := ν) k) := (isClosed_harmSubspace M k).completeSpace_coe
  exact harmSubspace_orthogonal M hne hν_chart hjk
    ((harmSubspace M (ν := ν) j).starProjection_apply_mem u)
    ((harmSubspace M (ν := ν) k).starProjection_apply_mem w)

lemma projHarmonic_mem {ν : Measure (UnitTangent M)} [IsProbabilityMeasure ν]
    (j : ℕ) (u : Lp ℂ 2 ν) :
    projHarmonic M j u ∈ harmSubspace M (ν := ν) j := by
  haveI : CompleteSpace (harmSubspace M (ν := ν) j) := (isClosed_harmSubspace M j).completeSpace_coe
  exact (harmSubspace M (ν := ν) j).starProjection_apply_mem u

lemma projHarmonic_self_adjoint {ν : Measure (UnitTangent M)} [IsProbabilityMeasure ν]
    (j : ℕ) (u w : Lp ℂ 2 ν) :
    ⟪projHarmonic M j u, w⟫_ℂ = ⟪u, projHarmonic M j w⟫_ℂ := by
  haveI : CompleteSpace (harmSubspace M (ν := ν) j) := (isClosed_harmSubspace M j).completeSpace_coe
  exact Submodule.inner_starProjection_left_eq_right (harmSubspace M (ν := ν) j) u w

lemma projHarmonic_idempotent {ν : Measure (UnitTangent M)} [IsProbabilityMeasure ν]
    (j : ℕ) (u : Lp ℂ 2 ν) :
    projHarmonic M j (projHarmonic M j u) = projHarmonic M j u := by
  haveI : CompleteSpace (harmSubspace M (ν := ν) j) := (isClosed_harmSubspace M j).completeSpace_coe
  exact Submodule.starProjection_eq_self_iff.mpr (projHarmonic_mem M j u)

lemma projHarmonic_norm_le {ν : Measure (UnitTangent M)} [IsProbabilityMeasure ν]
    (j : ℕ) (u : Lp ℂ 2 ν) :
    ‖projHarmonic M j u‖ ≤ ‖u‖ := by
  haveI : CompleteSpace (harmSubspace M (ν := ν) j) := (isClosed_harmSubspace M j).completeSpace_coe
  exact Submodule.norm_starProjection_apply_le (harmSubspace M (ν := ν) j) u

/-- **Parseval's Identity & Strong Expansion** for `u = ∑'_j projHarmonic M j u` in `Lp ℂ 2 ν`! -/
theorem projHarmonic_parseval {ν : Measure (UnitTangent M)} [IsProbabilityMeasure ν]
    (hne : FlatBounds M)
    (hν_chart : ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
      (A : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1)),
      MeasurableSet A → A ⊆ c.target ×ˢ Set.univ →
      ν { z | ∃ (hz : (utProj M z).1 ∈ c.source),
            (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } =
        (M.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure d)) A))
    (u : Lp ℂ 2 ν) :
    Summable (fun j : ℕ => ‖projHarmonic M j u‖ ^ 2) ∧
    (∑' j : ℕ, ‖projHarmonic M j u‖ ^ 2 = ‖u‖ ^ 2) ∧
    HasSum (fun j : ℕ => projHarmonic M j u) u := by
  -- Bessel's inequality for partial sums
  have hbessel : ∀ s : Finset ℕ,
      ‖u - ∑ j ∈ s, projHarmonic M j u‖ ^ 2 + ∑ j ∈ s, ‖projHarmonic M j u‖ ^ 2 = ‖u‖ ^ 2 := by
    intro s
    have hsum_orth : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → ⟪projHarmonic M j u, projHarmonic M k u⟫_ℂ = 0 :=
      fun j _ k _ hjk => projHarmonic_orthogonal M hne hν_chart hjk u u
    have hof_sq : ∀ x : Lp ℂ 2 ν, ((‖x‖ ^ 2 : ℝ) : ℂ) = ⟪x, x⟫_ℂ := fun x => by
      rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
    have hsum_sq : ‖∑ j ∈ s, projHarmonic M j u‖ ^ 2 = ∑ j ∈ s, ‖projHarmonic M j u‖ ^ 2 := by
      rw [← Complex.ofReal_inj, hof_sq, sum_inner]
      simp_rw [inner_sum]
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.sum_eq_single j (fun k hk hkj => hsum_orth j hj k hk hkj.symm)
        (fun h => absurd hj h), ← hof_sq]
    have hcross : ⟪u - ∑ j ∈ s, projHarmonic M j u, ∑ j ∈ s, projHarmonic M j u⟫_ℂ = 0 := by
      rw [inner_sum]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [inner_sub_left, sum_inner, Finset.sum_eq_single j
        (fun k hk hkj => hsum_orth k hk j hj hkj) (fun h => absurd hj h)]
      have hpp : ⟪projHarmonic M j u, projHarmonic M j u⟫_ℂ = ⟪u, projHarmonic M j u⟫_ℂ := by
        rw [projHarmonic_self_adjoint, projHarmonic_idempotent]
      rw [hpp, sub_self]
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
      (u - ∑ j ∈ s, projHarmonic M j u) (∑ j ∈ s, projHarmonic M j u) hcross
    simp_rw [← sq] at hpyth
    rw [sub_add_cancel, hsum_sq] at hpyth
    exact hpyth.symm
  have hsum_norm : Summable (fun j : ℕ => ‖projHarmonic M j u‖ ^ 2) := by
    refine summable_of_sum_le (c := ‖u‖ ^ 2) (fun j => sq_nonneg _) fun s => ?_
    linarith [hbessel s, sq_nonneg ‖u - ∑ j ∈ s, projHarmonic M j u‖]
  have hhasSum : HasSum (fun j : ℕ => projHarmonic M j u) u := by
    rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
    intro ε hε
    have hmem_cl : u ∈ (⨆ j : ℕ, harmSubspace M (ν := ν) j).topologicalClosure := by
      rw [harmSubspace_iSup_closure M hne hν_chart]; exact Submodule.mem_top
    obtain ⟨v, hv_sup, hv_dist⟩ := Metric.mem_closure_iff.mp hmem_cl ε hε
    have hex_N : ∃ N : ℕ, v ∈ ⨆ j ∈ Finset.range N, harmSubspace M (ν := ν) j := by
      have hsup_eq : (⨆ j : ℕ, harmSubspace M (ν := ν) j) =
          ⨆ N : ℕ, ⨆ j ∈ Finset.range N, harmSubspace M (ν := ν) j := by
        apply le_antisymm
        · rw [iSup_le_iff]; intro j
          exact le_iSup_of_le (j + 1) (le_iSup₂_of_le j (Finset.mem_range.mpr (Nat.lt_succ_self j)) le_rfl)
        · rw [iSup_le_iff]; intro N
          rw [iSup₂_le_iff]; intro j _
          exact le_iSup_of_le j le_rfl
      rw [hsup_eq] at hv_sup
      have hdir : Directed (· ≤ ·) (fun N : ℕ => ⨆ j ∈ Finset.range N, harmSubspace M (ν := ν) j) := by
        intro a b
        refine ⟨max a b, ?_, ?_⟩
        · exact iSup₂_mono' fun j hj => ⟨j, Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hj) (le_max_left _ _)), le_rfl⟩
        · exact iSup₂_mono' fun j hj => ⟨j, Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hj) (le_max_right _ _)), le_rfl⟩
      exact (Submodule.mem_iSup_of_directed _ hdir).mp hv_sup
    obtain ⟨N, hvN⟩ := hex_N
    refine ⟨Finset.range N, fun s hs => ?_⟩
    have hvs : v ∈ ⨆ j ∈ s, harmSubspace M (ν := ν) j := by
      have hle : (⨆ j ∈ Finset.range N, harmSubspace M (ν := ν) j) ≤
          ⨆ j ∈ s, harmSubspace M (ν := ν) j :=
        iSup₂_mono' fun j hj => ⟨j, hs hj, le_rfl⟩
      exact hle hvN
    have hsum_mem : ∑ j ∈ s, projHarmonic M j u ∈ ⨆ j ∈ s, harmSubspace M (ν := ν) j :=
      Submodule.sum_mem _ fun j hj =>
        le_iSup₂ (f := fun j (_ : j ∈ s) => harmSubspace M (ν := ν) j) j hj (projHarmonic_mem M j u)
    have hdiff_mem : ∑ j ∈ s, projHarmonic M j u - v ∈ ⨆ j ∈ s, harmSubspace M (ν := ν) j :=
      Submodule.sub_mem _ hsum_mem hvs
    have horth_s : u - ∑ j ∈ s, projHarmonic M j u ∈ (⨆ j ∈ s, harmSubspace M (ν := ν) j)ᗮ := by
      have hle : (⨆ j ∈ s, harmSubspace M (ν := ν) j) ≤ (Submodule.span ℂ {u - ∑ j ∈ s, projHarmonic M j u})ᗮ := by
        rw [iSup₂_le_iff]
        intro j hj w hw
        rw [Submodule.mem_orthogonal]
        intro z hz
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
        · rintro _ rfl
          rw [inner_sub_left, sum_inner, Finset.sum_eq_single j
            (fun k hk hkj => harmSubspace_orthogonal M hne hν_chart hkj (projHarmonic_mem M k u) hw)
            (fun h => absurd hj h)]
          rw [projHarmonic_self_adjoint M j u w]
          haveI : CompleteSpace (harmSubspace M (ν := ν) j) := (isClosed_harmSubspace M j).completeSpace_coe
          have hpw : projHarmonic M j w = w := Submodule.starProjection_eq_self_iff.mpr hw
          rw [hpw, sub_self]
        · simp
        · intro a₁ a₂ _ _ h1 h2; rw [inner_add_left, h1, h2, add_zero]
        · intro c a _ h1; rw [inner_smul_left, h1, mul_zero]
      rw [Submodule.mem_orthogonal]
      intro w hw
      have := hle hw _ (Submodule.subset_span rfl)
      rw [← inner_conj_symm, this, map_zero]
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ)
      (u - ∑ j ∈ s, projHarmonic M j u) (∑ j ∈ s, projHarmonic M j u - v)
      (by have := horth_s _ hdiff_mem; rw [← inner_conj_symm, this, map_zero])
    simp_rw [← sq] at hpyth
    have hsum_eq : (u - ∑ j ∈ s, projHarmonic M j u) + (∑ j ∈ s, projHarmonic M j u - v) = u - v := by abel
    rw [hsum_eq] at hpyth
    rw [dist_comm, dist_eq_norm]
    have hle : ‖u - ∑ j ∈ s, projHarmonic M j u‖ ≤ ‖u - v‖ := by
      nlinarith [norm_nonneg (u - ∑ j ∈ s, projHarmonic M j u), norm_nonneg (u - v),
        sq_nonneg ‖∑ j ∈ s, projHarmonic M j u - v‖]
    rw [dist_eq_norm] at hv_dist
    exact lt_of_le_of_lt hle hv_dist
  refine ⟨hsum_norm, ?_, hhasSum⟩
  have h1 : Tendsto (fun s : Finset ℕ => ‖u - ∑ j ∈ s, projHarmonic M j u‖ ^ 2 +
      ∑ j ∈ s, ‖projHarmonic M j u‖ ^ 2) atTop (𝓝 (0 + ∑' j : ℕ, ‖projHarmonic M j u‖ ^ 2)) := by
    have ha : Tendsto (fun s : Finset ℕ => ‖u - ∑ j ∈ s, projHarmonic M j u‖ ^ 2) atTop (𝓝 0) := by
      have hh : Tendsto (fun s : Finset ℕ => ∑ j ∈ s, projHarmonic M j u) atTop (𝓝 u) := by
        rwa [HasSum, SummationFilter.unconditional_filter] at hhasSum
      have hsub : Tendsto (fun s : Finset ℕ => u - ∑ j ∈ s, projHarmonic M j u) atTop (𝓝 (u - u)) :=
        tendsto_const_nhds.sub hh
      rw [sub_self] at hsub
      simpa using (hsub.norm.pow 2)
    have hb : Tendsto (fun s : Finset ℕ => ∑ j ∈ s, ‖projHarmonic M j u‖ ^ 2) atTop
        (𝓝 (∑' j : ℕ, ‖projHarmonic M j u‖ ^ 2)) := by
      have := hsum_norm.hasSum
      rwa [HasSum, SummationFilter.unconditional_filter] at this
    exact ha.add hb
  rw [zero_add] at h1
  have h2 : Tendsto (fun _ : Finset ℕ => ‖u‖ ^ 2) atTop (𝓝 (‖u‖ ^ 2)) := tendsto_const_nhds
  exact tendsto_nhds_unique (h1.congr hbessel) h2

/-- Chartwise explicit formula for `projHarmonic M j u` via the orthonormal polynomial basis
    `harmBasisPoly d j`! -/
theorem projHarmonic_chart_formula {ν : Measure (UnitTangent M)} [IsProbabilityMeasure ν]
    (hne : FlatBounds M)
    (hν_chart : ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
      (A : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1)),
      MeasurableSet A → A ⊆ c.target ×ˢ Set.univ →
      ν { z | ∃ (hz : (utProj M z).1 ∈ c.source),
            (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } =
        (M.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure d)) A))
    (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
    (j : ℕ) (u : Lp ℂ 2 ν) :
    chartPullbackFn M c hc (projHarmonic M j u) =ᵐ[(volume.restrict c.target).prod (sphereProbMeasure d)]
      fun q => ∑ α : Fin (harmDim d j),
        (∫ w : Metric.sphere (0 : EuclideanVec d) 1,
          conj (evalPolyVec (harmBasisPoly d j α) w.1) * chartPullbackFn M c hc u (q.1, w)
          ∂(sphereProbMeasure d)) * evalPolyVec (harmBasisPoly d j α) q.2.1 := by
  have : NeZero d := neZero_of_two_le hd
  set μc : Measure (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1) :=
    (volume.restrict c.target).prod (sphereProbMeasure d)
  -- First replace `u` by a measurable representative `u₀`
  set u₀ : UnitTangent M → ℂ := (Lp.aestronglyMeasurable u).mk u
  have hu₀_meas : Measurable u₀ := (Lp.aestronglyMeasurable u).stronglyMeasurable_mk.measurable
  have hu_eq : (u : UnitTangent M → ℂ) =ᵐ[ν] u₀ := (Lp.aestronglyMeasurable u).ae_eq_mk
  set uc : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 → ℂ := chartPullbackFn M c hc u₀
  have huc_meas : Measurable uc := measurable_chartPullbackFn M c hc hu₀_meas
  have huc_mem : MemLp uc 2 μc :=
    (chartPullbackFn_memLp M hne hν_chart c hc u).ae_eq (chartPullbackFn_ae_eq M hne hν_chart c hc hu_eq)
  let rhs : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 → ℂ := fun q =>
    ∑ α : Fin (harmDim d j),
      (∫ w : Metric.sphere (0 : EuclideanVec d) 1,
        conj (evalPolyVec (harmBasisPoly d j α) w.1) * uc (q.1, w) ∂(sphereProbMeasure d)) *
        evalPolyVec (harmBasisPoly d j α) q.2.1
  -- Show `rhs` equals the target a.e. (since `chartPullbackFn u =ᵐ[μc] uc`, so slices match for a.e. `y`)
  have hrhs_ae : rhs =ᵐ[μc] fun q => ∑ α : Fin (harmDim d j),
      (∫ w : Metric.sphere (0 : EuclideanVec d) 1,
        conj (evalPolyVec (harmBasisPoly d j α) w.1) * chartPullbackFn M c hc u (q.1, w)
        ∂(sphereProbMeasure d)) * evalPolyVec (harmBasisPoly d j α) q.2.1 := by
    have hslice := Measure.ae_ae_of_ae_prod (chartPullbackFn_ae_eq M hne hν_chart c hc hu_eq)
    have hfst := Measure.quasiMeasurePreserving_fst (μ := volume.restrict c.target) (ν := sphereProbMeasure d)
      |>.ae hslice
    filter_upwards [hfst] with q hq
    dsimp only [rhs]
    refine Finset.sum_congr rfl fun α _ => ?_
    congr 1
    apply integral_congr_ae
    filter_upwards [hq] with w hw
    rw [hw]
  refine (?_ : chartPullbackFn M c hc (projHarmonic M j u) =ᵐ[μc] rhs).trans hrhs_ae
  -- Show `rhs ∈ MemLp 2 μc`
  have hrhs_mem : MemLp rhs 2 μc := by
    have hterm_mem : ∀ α : Fin (harmDim d j), MemLp (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
        (∫ w : Metric.sphere (0 : EuclideanVec d) 1,
          conj (evalPolyVec (harmBasisPoly d j α) w.1) * uc (q.1, w) ∂(sphereProbMeasure d)) *
          evalPolyVec (harmBasisPoly d j α) q.2.1) 2 μc := by
      intro α
      set p := harmBasisPoly d j α
      obtain ⟨Cp, hCp_nn, hCp⟩ := exists_bound_evalPolyVec_sphere d p
      have hcoeff_sm : StronglyMeasurable (fun y : EuclideanVec d =>
          ∫ w : Metric.sphere (0 : EuclideanVec d) 1,
            conj (evalPolyVec p w.1) * uc (y, w) ∂(sphereProbMeasure d)) :=
        (((Complex.continuous_conj.comp (polyToSphereC p).continuous).comp continuous_snd).stronglyMeasurable.mul
          huc_meas.stronglyMeasurable).integral_prod_right
      have hterm_sm : StronglyMeasurable (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
          (∫ w, conj (evalPolyVec p w.1) * uc (q.1, w) ∂(sphereProbMeasure d)) * evalPolyVec p q.2.1) :=
        (hcoeff_sm.comp_measurable measurable_fst).mul
          ((polyToSphereC p).continuous.comp continuous_snd).stronglyMeasurable
      rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num)]
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hterm_sm.aestronglyMeasurable]
      simp only [ENNReal.toReal_ofNat]
      refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
      have hpt : ∀ q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1,
          ‖(∫ w, conj (evalPolyVec p w.1) * uc (q.1, w) ∂(sphereProbMeasure d)) * evalPolyVec p q.2.1‖ₑ ^ (2 : ℝ) ≤
          ENNReal.ofReal (Cp ^ 4) * ∫⁻ w, ‖uc (q.1, w)‖ₑ ^ (2 : ℝ) ∂(sphereProbMeasure d) := by
        intro q
        have h1 : ‖(∫ w, conj (evalPolyVec p w.1) * uc (q.1, w) ∂(sphereProbMeasure d)) * evalPolyVec p q.2.1‖ₑ ≤
            ENNReal.ofReal (Cp ^ 2) * (∫⁻ w, ‖uc (q.1, w)‖ₑ ^ (2 : ℝ) ∂(sphereProbMeasure d)) ^ (1 / 2 : ℝ) := by
          rw [eNorm_mul]
          have he1 : ‖evalPolyVec p q.2.1‖ₑ ≤ ENNReal.ofReal Cp := by
            rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hCp q.2)
          have he2 : ‖∫ w, conj (evalPolyVec p w.1) * uc (q.1, w) ∂(sphereProbMeasure d)‖ₑ ≤
              ENNReal.ofReal Cp * (∫⁻ w, ‖uc (q.1, w)‖ₑ ^ (2 : ℝ) ∂(sphereProbMeasure d)) ^ (1 / 2 : ℝ) := by
            calc ‖∫ w, conj (evalPolyVec p w.1) * uc (q.1, w) ∂(sphereProbMeasure d)‖ₑ
                ≤ ∫⁻ w, ‖conj (evalPolyVec p w.1) * uc (q.1, w)‖ₑ ∂(sphereProbMeasure d) :=
                  eNorm_integral_le_lintegral_eNorm _
              _ ≤ ∫⁻ w, ENNReal.ofReal Cp * ‖uc (q.1, w)‖ₑ ∂(sphereProbMeasure d) := by
                  refine lintegral_mono fun w => ?_
                  rw [eNorm_mul, ← ofReal_norm, Complex.norm_conj]
                  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hCp w)) zero_le
              _ = ENNReal.ofReal Cp * ∫⁻ w, ‖uc (q.1, w)‖ₑ ∂(sphereProbMeasure d) :=
                  lintegral_const_mul'' _ (huc_meas.comp (measurable_const.prodMk measurable_id)).eNorm.aemeasurable
              _ ≤ ENNReal.ofReal Cp * (∫⁻ w, ‖uc (q.1, w)‖ₑ ^ (2 : ℝ) ∂(sphereProbMeasure d)) ^ (1 / 2 : ℝ) := by
                  gcongr
                  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq (sphereProbMeasure d)
                    Real.HolderConjugate.two_two
                    (f := fun _ => (1 : ℝ≥0∞))
                    (g := fun w => ‖uc (q.1, w)‖ₑ)
                    aemeasurable_const
                    (huc_meas.comp (measurable_const.prodMk measurable_id)).eNorm.aemeasurable
                  simpa only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const, measure_univ] using hH
          calc ‖∫ w, conj (evalPolyVec p w.1) * uc (q.1, w) ∂(sphereProbMeasure d)‖ₑ * ‖evalPolyVec p q.2.1‖ₑ
              ≤ (ENNReal.ofReal Cp * (∫⁻ w, ‖uc (q.1, w)‖ₑ ^ (2 : ℝ) ∂(sphereProbMeasure d)) ^ (1 / 2 : ℝ)) *
                  ENNReal.ofReal Cp := mul_le_mul' he2 he1
            _ = ENNReal.ofReal (Cp ^ 2) * (∫⁻ w, ‖uc (q.1, w)‖ₑ ^ (2 : ℝ) ∂(sphereProbMeasure d)) ^ (1 / 2 : ℝ) := by
                rw [sq, ENNReal.ofReal_mul hCp_nn]; ring
        calc _ ≤ (ENNReal.ofReal (Cp ^ 2) * (∫⁻ w, ‖uc (q.1, w)‖ₑ ^ (2 : ℝ) ∂(sphereProbMeasure d)) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) :=
              ENNReal.rpow_le_rpow h1 (by norm_num)
          _ = ENNReal.ofReal (Cp ^ 4) * ∫⁻ w, ‖uc (q.1, w)‖ₑ ^ (2 : ℝ) ∂(sphereProbMeasure d) := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
                ENNReal.rpow_two, ← ENNReal.ofReal_pow (sq_nonneg Cp),
                show (Cp ^ 2) ^ 2 = Cp ^ 4 by ring]
              norm_num
      have hint_uc : ∫⁻ q, ‖uc q‖ₑ ^ (2 : ℝ) ∂μc < ⊤ := by
        have hlt := huc_mem.eLpNorm_lt_top
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top huc_meas.aestronglyMeasurable] at hlt
        simp only [ENNReal.toReal_ofNat] at hlt
        by_contra htop; rw [not_lt, top_le_iff] at htop
        rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hlt; exact lt_irrefl ⊤ hlt
      refine ne_of_lt ?_
      calc ∫⁻ q, ‖(∫ w, conj (evalPolyVec p w.1) * uc (q.1, w) ∂(sphereProbMeasure d)) * evalPolyVec p q.2.1‖ₑ ^ (2 : ℝ) ∂μc
          ≤ ∫⁻ q, ENNReal.ofReal (Cp ^ 4) * ∫⁻ w, ‖uc (q.1, w)‖ₑ ^ (2 : ℝ) ∂(sphereProbMeasure d) ∂μc :=
            lintegral_mono hpt
        _ = ENNReal.ofReal (Cp ^ 4) * ∫⁻ y in c.target, ∫⁻ w, ‖uc (y, w)‖ₑ ^ (2 : ℝ) ∂(sphereProbMeasure d) ∂volume := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_prod]
            · simp [measure_univ]
            · exact ((huc_meas.eNorm.pow_const (2 : ℝ)).aemeasurable.lintegral_prod_right').comp_fst
        _ = ENNReal.ofReal (Cp ^ 4) * ∫⁻ q, ‖uc q‖ₑ ^ (2 : ℝ) ∂μc := by
            rw [← lintegral_prod _ (huc_meas.eNorm.pow_const (2 : ℝ)).aemeasurable]
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hint_uc
    have hsum_mem : ∀ (t : Finset (Fin (harmDim d j))), MemLp (fun q => ∑ α ∈ t,
        (∫ w : Metric.sphere (0 : EuclideanVec d) 1,
          conj (evalPolyVec (harmBasisPoly d j α) w.1) * uc (q.1, w) ∂(sphereProbMeasure d)) *
          evalPolyVec (harmBasisPoly d j α) q.2.1) 2 μc := by
      intro t
      induction t using Finset.induction_on with
      | empty => simpa using memLp_zero 2 μc
      | insert a s ha ih =>
        have hadd := (hterm_mem a).add ih
        refine hadd.ae_eq (Eventually.of_forall fun q => ?_)
        simp [Finset.sum_insert ha]
    exact hsum_mem Finset.univ
  set Δ : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 → ℂ :=
    fun q => chartPullbackFn M c hc (projHarmonic M j u) q - rhs q
  have hΔ_mem : MemLp Δ 2 μc := (chartPullbackFn_memLp M hne hν_chart c hc (projHarmonic M j u)).sub hrhs_mem
  have hΔ_zero : Δ =ᵐ[μc] 0 := by
    refine ae_zero_on_open_of_orthogonal_tensors hd c.isOpen_target hΔ_mem fun φ hφ_cd hφ_supp hφ_sub k β => ?_
    set q_poly := harmBasisPoly d k β
    obtain ⟨Cq, hCq_nn, hCq⟩ := exists_bound_evalPolyVec_sphere d q_poly
    obtain ⟨Cφ, hCφ⟩ := hφ_cd.continuous.bounded_above_of_compact_support hφ_supp
    have htest_mem : MemLp (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
        conj (φ q.1) * conj (evalPolyVec q_poly q.2.1)) 2 μc := by
      have hfin : volume (tsupport φ) < ⊤ := hφ_supp.measure_lt_top
      have hm : MeasurableSet (tsupport φ ×ˢ (Set.univ : Set (Metric.sphere (0 : EuclideanVec d) 1))) :=
        (isClosed_tsupport φ).measurableSet.prod MeasurableSet.univ
      refine MemLp.of_le (g := (tsupport φ ×ˢ Set.univ).indicator (fun _ => ((max Cφ 0 * Cq : ℝ) : ℂ))) ?_
        (((Complex.continuous_conj.comp hφ_cd.continuous).comp continuous_fst).mul
          ((Complex.continuous_conj.comp (polyToSphereC q_poly).continuous).comp continuous_snd)).aestronglyMeasurable
        (Eventually.of_forall fun q => ?_)
      · rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num),
          eLpNorm_indicator_const hm.nullMeasurableSet (by norm_num) ENNReal.ofNat_ne_top]
        have hle : μc (tsupport φ ×ˢ Set.univ) ≤ volume (tsupport φ) * sphereProbMeasure d Set.univ := by
          dsimp only [μc]; rw [Measure.prod_prod]
          exact mul_le_mul_of_nonneg_right (Measure.restrict_apply_le _ _) zero_le
        rw [measure_univ, mul_one] at hle
        exact ENNReal.mul_lt_top (by simp [ENNReal.mul_lt_top]) (ENNReal.rpow_lt_top_of_nonneg (by norm_num)
          (ne_of_lt (lt_of_le_of_lt hle hfin)))
      · by_cases hq : q.1 ∈ tsupport φ
        · have hmem : q ∈ tsupport φ ×ˢ (Set.univ : Set (Metric.sphere (0 : EuclideanVec d) 1)) := ⟨hq, Set.mem_univ _⟩
          rw [Set.indicator_of_mem hmem, norm_mul, Complex.norm_conj, Complex.norm_conj,
            Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (le_max_right Cφ 0) hCq_nn)]
          exact mul_le_mul ((hCφ q.1).trans (le_max_left Cφ 0)) (hCq q.2) (norm_nonneg _) (le_max_right Cφ 0)
        · rw [Set.indicator_of_notMem (by simp [hq]), image_eq_zero_of_notMem_tsupport hq, map_zero, zero_mul, norm_zero]
    have hint1 : Integrable (fun q => conj (φ q.1) * conj (evalPolyVec q_poly q.2.1) *
        chartPullbackFn M c hc (projHarmonic M j u) q) μc :=
      htest_mem.integrable_mul (chartPullbackFn_memLp M hne hν_chart c hc (projHarmonic M j u))
    have hint2 : Integrable (fun q => conj (φ q.1) * conj (evalPolyVec q_poly q.2.1) * rhs q) μc :=
      htest_mem.integrable_mul hrhs_mem
    have hsplit : (fun q => conj (φ q.1) * conj (evalPolyVec q_poly q.2.1) * Δ q) =
        fun q => conj (φ q.1) * conj (evalPolyVec q_poly q.2.1) * chartPullbackFn M c hc (projHarmonic M j u) q -
                 conj (φ q.1) * conj (evalPolyVec q_poly q.2.1) * rhs q := by
      ext q; dsimp only [Δ]; ring
    rw [hsplit, integral_sub hint1 hint2, sub_eq_zero]
    have hvol_cancel : ((M.core.vol Set.univ).toReal : ℂ) * (((M.core.vol Set.univ).toReal⁻¹ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ (vol_univ_toReal_pos M hne).ne', Complex.ofReal_one]
    have hlhs : ∫ q, conj (φ q.1) * conj (evalPolyVec q_poly q.2.1) *
        chartPullbackFn M c hc (projHarmonic M j u) q ∂μc =
        ((M.core.vol Set.univ).toReal : ℂ) *
          ⟪chartTensorLp M (ν := ν) c hc hφ_cd.continuous hφ_supp hφ_sub q_poly, projHarmonic M j u⟫_ℂ := by
      rw [inner_chartTensorLp_eq M hne hν_chart c hc hφ_cd.continuous hφ_supp hφ_sub q_poly]
      rw [← mul_assoc, hvol_cancel, one_mul]
      apply integral_congr_ae
      filter_upwards with q
      by_cases hy : q.1 ∈ c.target <;> simp [chartPullbackFn, hy]
    rw [hlhs, integral_prod _ hint2]
    have hfib : ∀ y : EuclideanVec d,
        ∫ v : Metric.sphere (0 : EuclideanVec d) 1,
          conj (φ y) * conj (evalPolyVec q_poly v.1) * rhs (y, v) ∂(sphereProbMeasure d) =
        if hkj : k = j then
          conj (φ y) * ∫ w : Metric.sphere (0 : EuclideanVec d) 1,
            conj (evalPolyVec q_poly w.1) * uc (y, w) ∂(sphereProbMeasure d)
        else 0 := by
      intro y
      have : IsFiniteMeasure (sphereProbMeasure d) := isFiniteMeasure_sphereProbMeasure d
      have hexp : ∀ v : Metric.sphere (0 : EuclideanVec d) 1,
          conj (φ y) * conj (evalPolyVec q_poly v.1) * rhs (y, v) =
          ∑ α : Fin (harmDim d j),
            (conj (φ y) * ∫ w, conj (evalPolyVec (harmBasisPoly d j α) w.1) * uc (y, w) ∂(sphereProbMeasure d)) *
              (conj (evalPolyVec q_poly v.1) * evalPolyVec (harmBasisPoly d j α) v.1) := by
        intro v; dsimp only [rhs]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => by ring
      simp_rw [hexp]
      have hsum_int : ∀ (t : Finset (Fin (harmDim d j))),
          ∫ v, (∑ α ∈ t,
            (conj (φ y) * ∫ w, conj (evalPolyVec (harmBasisPoly d j α) w.1) * uc (y, w) ∂(sphereProbMeasure d)) *
              (conj (evalPolyVec q_poly v.1) * evalPolyVec (harmBasisPoly d j α) v.1)) ∂(sphereProbMeasure d) =
          ∑ α ∈ t, ∫ v,
            (conj (φ y) * ∫ w, conj (evalPolyVec (harmBasisPoly d j α) w.1) * uc (y, w) ∂(sphereProbMeasure d)) *
              (conj (evalPolyVec q_poly v.1) * evalPolyVec (harmBasisPoly d j α) v.1) ∂(sphereProbMeasure d) := by
        intro t
        have hint_a : ∀ α : Fin (harmDim d j), Integrable (fun v : Metric.sphere (0 : EuclideanVec d) 1 =>
            (conj (φ y) * ∫ w, conj (evalPolyVec (harmBasisPoly d j α) w.1) * uc (y, w) ∂(sphereProbMeasure d)) *
              (conj (evalPolyVec q_poly v.1) * evalPolyVec (harmBasisPoly d j α) v.1)) (sphereProbMeasure d) := fun α =>
          Integrable.const_mul (((Complex.continuous_conj.comp (polyToSphereC q_poly).continuous).mul
            (polyToSphereC (harmBasisPoly d j α)).continuous).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)) _
        have hint_sum : ∀ (s : Finset (Fin (harmDim d j))),
            Integrable (fun v : Metric.sphere (0 : EuclideanVec d) 1 => ∑ α ∈ s,
              (conj (φ y) * ∫ w, conj (evalPolyVec (harmBasisPoly d j α) w.1) * uc (y, w) ∂(sphereProbMeasure d)) *
                (conj (evalPolyVec q_poly v.1) * evalPolyVec (harmBasisPoly d j α) v.1)) (sphereProbMeasure d) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simpa using integrable_zero _ _ _
          | insert a s' ha ihs =>
            have hadd := (hint_a a).add ihs
            refine hadd.congr (Eventually.of_forall fun v => ?_)
            simp [Finset.sum_insert ha]
        induction t using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          rw [integral_add (hint_a a) (hint_sum s), ih]
      rw [hsum_int Finset.univ]
      have hterm : ∀ α : Fin (harmDim d j),
          ∫ v, (conj (φ y) * ∫ w, conj (evalPolyVec (harmBasisPoly d j α) w.1) * uc (y, w) ∂(sphereProbMeasure d)) *
            (conj (evalPolyVec q_poly v.1) * evalPolyVec (harmBasisPoly d j α) v.1) ∂(sphereProbMeasure d) =
          (conj (φ y) * ∫ w, conj (evalPolyVec (harmBasisPoly d j α) w.1) * uc (y, w) ∂(sphereProbMeasure d)) *
            ⟪polyToSphereLp d q_poly, polyToSphereLp d (harmBasisPoly d j α)⟫_ℂ := by
        intro α
        rw [integral_const_mul, inner_polyToSphereLp_eq_integral]
        congr 1
        apply integral_congr_ae
        filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (sphereProbMeasure d) (polyToSphereC (harmBasisPoly d j α))] with v hv
        change _ = conj (evalPolyVec q_poly v.1) * (polyToSphereC (harmBasisPoly d j α)).toLp 2 (sphereProbMeasure d) ℂ v
        rw [hv]; rfl
      simp_rw [hterm]
      by_cases hkj : k = j
      · subst hkj
        simp only [↓reduceDIte]
        have horth := harmBasisPoly_orthonormal d k
        rw [orthonormal_iff_ite] at horth
        simp_rw [q_poly, horth]
        rw [Finset.sum_eq_single β (fun α _ hαβ => by simp [Ne.symm hαβ]) (fun h => absurd (Finset.mem_univ β) h)]
        simp
      · simp only [hkj, ↓reduceDIte]
        refine Finset.sum_eq_zero fun α _ => ?_
        have h0 := sphereHarmonicSubspace_orthogonal hd hkj _
          (Submodule.subset_span ⟨q_poly, harmBasisPoly_mem d k β, rfl⟩) _
          (Submodule.subset_span ⟨harmBasisPoly d j α, harmBasisPoly_mem d j α, rfl⟩)
        rw [h0, mul_zero]
    simp_rw [hfib]
    by_cases hkj : k = j
    · subst hkj
      simp only [↓reduceDIte]
      have hmem_k : chartTensorLp M (ν := ν) c hc hφ_cd.continuous hφ_supp hφ_sub q_poly ∈ harmSubspace M (ν := ν) k :=
        Submodule.le_topologicalClosure _ (Submodule.subset_span
          ⟨c, hc, φ, hφ_cd, hφ_supp, hφ_sub, q_poly, harmBasisPoly_mem d k β, rfl⟩)
      have hPk : projHarmonic M k (chartTensorLp M (ν := ν) c hc hφ_cd.continuous hφ_supp hφ_sub q_poly) =
          chartTensorLp M (ν := ν) c hc hφ_cd.continuous hφ_supp hφ_sub q_poly := by
        haveI : CompleteSpace (harmSubspace M (ν := ν) k) := (isClosed_harmSubspace M k).completeSpace_coe
        exact Submodule.starProjection_eq_self_iff.mpr hmem_k
      rw [← projHarmonic_self_adjoint, hPk, inner_chartTensorLp_eq M hne hν_chart c hc hφ_cd.continuous hφ_supp hφ_sub]
      rw [← mul_assoc, hvol_cancel, one_mul]
      have hint_u : Integrable (fun q => conj (φ q.1) * conj (evalPolyVec q_poly q.2.1) * uc q) μc :=
        htest_mem.integrable_mul huc_mem
      have hcongr_u : ∫ q, (if hy : q.1 ∈ c.target then
          conj (φ q.1) * conj (evalPolyVec q_poly q.2.1) * u (utChartInv M c hc q.1 hy q.2) else 0) ∂μc =
          ∫ q, conj (φ q.1) * conj (evalPolyVec q_poly q.2.1) * uc q ∂μc := by
        apply integral_congr_ae
        filter_upwards [chartPullbackFn_ae_eq M hne hν_chart c hc hu_eq] with q hq
        dsimp only [uc]; rw [← hq]
        by_cases hy : q.1 ∈ c.target <;> simp [chartPullbackFn, hy]
      rw [hcongr_u, integral_prod _ hint_u]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun w => by ring)
    · simp only [hkj, ↓reduceDIte, integral_zero]
      have hmem_k : chartTensorLp M c hc hφ_cd.continuous hφ_supp hφ_sub q_poly ∈ harmSubspace M (ν := ν) k :=
        Submodule.le_topologicalClosure _ (Submodule.subset_span
          ⟨c, hc, φ, hφ_cd, hφ_supp, hφ_sub, q_poly, harmBasisPoly_mem d k β, rfl⟩)
      have h0 := harmSubspace_orthogonal M hne hν_chart hkj hmem_k (projHarmonic_mem M j u)
      rw [h0, mul_zero]
  filter_upwards [hΔ_zero] with q hq
  exact sub_eq_zero.mp hq

/-- **Pointwise a.e. `L^∞` bound on every individual spherical-harmonic mode `P_j u`:**
    For every `j : ℕ`, there exists `C_j ≥ 0` (depending only on `d` and `j`) such that
    whenever `‖u z‖ ≤ H` a.e. (`H ≥ 0`), `‖(projHarmonic M j u) z‖ ≤ C_j * H` a.e.! -/
theorem projHarmonic_ae_bound {ν : Measure (UnitTangent M)} [IsProbabilityMeasure ν]
    (hne : FlatBounds M)
    (hν_chart : ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
      (A : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1)),
      MeasurableSet A → A ⊆ c.target ×ˢ Set.univ →
      ν { z | ∃ (hz : (utProj M z).1 ∈ c.source),
            (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } =
        (M.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure d)) A))
    (j : ℕ) :
    ∃ C_j : ℝ, 0 ≤ C_j ∧ ∀ (H : ℝ), 0 ≤ H → ∀ (u : Lp ℂ 2 ν),
      (∀ᵐ z ∂ν, ‖u z‖ ≤ H) → ∀ᵐ z ∂ν, ‖(projHarmonic M j u) z‖ ≤ C_j * H := by
  have : NeZero d := neZero_of_two_le hd
  have hB : ∀ α : Fin (harmDim d j), ∃ C : ℝ, 0 ≤ C ∧
      ∀ v : Metric.sphere (0 : EuclideanVec d) 1, ‖evalPolyVec (harmBasisPoly d j α) v.1‖ ≤ C :=
    fun α => exists_bound_evalPolyVec_sphere d (harmBasisPoly d j α)
  let B : Fin (harmDim d j) → ℝ := fun α => Classical.choose (hB α)
  have hB_nn : ∀ α, 0 ≤ B α := fun α => (Classical.choose_spec (hB α)).1
  have hB_le : ∀ α (v : Metric.sphere (0 : EuclideanVec d) 1), ‖evalPolyVec (harmBasisPoly d j α) v.1‖ ≤ B α :=
    fun α => (Classical.choose_spec (hB α)).2
  set C_j : ℝ := ∑ α : Fin (harmDim d j), (B α) ^ 2
  refine ⟨C_j, Finset.sum_nonneg fun α _ => sq_nonneg (B α), fun H hH u hu => ?_⟩
  -- Verify chart-by-chart using `projHarmonic_chart_formula` and `atlasSeq`
  have hchart_bound : ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts),
      ∀ᵐ z ∂(ν.restrict (utChartDomain M c)), ‖(projHarmonic M j u) z‖ ≤ C_j * H := by
    intro c hc
    set μc : Measure (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1) :=
      (volume.restrict c.target).prod (sphereProbMeasure d)
    have hu_pb : ∀ᵐ q ∂μc, ‖chartPullbackFn M c hc u q‖ ≤ H := by
      have hzero_ν : (fun z : UnitTangent M => if ‖u z‖ ≤ H then (0 : ℝ) else 1) =ᵐ[ν] 0 := by
        filter_upwards [hu] with z hz; simp [hz]
      filter_upwards [chartPullbackFn_ae_eq M hne hν_chart c hc hzero_ν] with q hq
      by_cases hy : q.1 ∈ c.target
      · simp only [chartPullbackFn, hy, ↓reduceDIte] at hq ⊢
        by_contra hgt; simp [hgt] at hq
      · simp [chartPullbackFn, hy, hH]
    have hu_slice := Measure.quasiMeasurePreserving_fst (μ := volume.restrict c.target)
      (ν := sphereProbMeasure d) |>.ae (Measure.ae_ae_of_ae_prod hu_pb)
    have hpb_bound : ∀ᵐ q ∂μc, ‖chartPullbackFn M c hc (projHarmonic M j u) q‖ ≤ C_j * H := by
      filter_upwards [projHarmonic_chart_formula M hne hν_chart c hc j u, hu_slice] with q hform hslice
      rw [hform]
      calc ‖∑ α : Fin (harmDim d j),
              (∫ w, conj (evalPolyVec (harmBasisPoly d j α) w.1) * chartPullbackFn M c hc u (q.1, w)
                ∂(sphereProbMeasure d)) * evalPolyVec (harmBasisPoly d j α) q.2.1‖
          ≤ ∑ α : Fin (harmDim d j),
              ‖(∫ w, conj (evalPolyVec (harmBasisPoly d j α) w.1) * chartPullbackFn M c hc u (q.1, w)
                ∂(sphereProbMeasure d)) * evalPolyVec (harmBasisPoly d j α) q.2.1‖ :=
            norm_sum_le _ _
        _ ≤ ∑ α : Fin (harmDim d j), (B α) ^ 2 * H := by
            refine Finset.sum_le_sum fun α _ => ?_
            rw [norm_mul]
            have hint_le : ‖∫ w, conj (evalPolyVec (harmBasisPoly d j α) w.1) *
                chartPullbackFn M c hc u (q.1, w) ∂(sphereProbMeasure d)‖ ≤ B α * H := by
              calc ‖∫ w, conj (evalPolyVec (harmBasisPoly d j α) w.1) *
                    chartPullbackFn M c hc u (q.1, w) ∂(sphereProbMeasure d)‖
                  ≤ ∫ w, ‖conj (evalPolyVec (harmBasisPoly d j α) w.1) *
                    chartPullbackFn M c hc u (q.1, w)‖ ∂(sphereProbMeasure d) :=
                    norm_integral_le_integral_norm _
                _ ≤ ∫ _w, B α * H ∂(sphereProbMeasure d) := by
                    by_cases hint_w : Integrable (fun w => ‖conj (evalPolyVec (harmBasisPoly d j α) w.1) *
                        chartPullbackFn M c hc u (q.1, w)‖) (sphereProbMeasure d)
                    · refine integral_mono_ae hint_w (integrable_const _) ?_
                      filter_upwards [hslice] with w hw
                      rw [norm_mul, Complex.norm_conj]
                      exact mul_le_mul (hB_le α w) hw (norm_nonneg _) (hB_nn α)
                    · rw [integral_undef hint_w, integral_const, smul_eq_mul, Measure.real_def, measure_univ]
                      simp [mul_nonneg (hB_nn α) hH]
                _ = B α * H := by rw [integral_const, smul_eq_mul, Measure.real_def, measure_univ]; simp
            calc _ ≤ (B α * H) * B α :=
                  mul_le_mul hint_le (hB_le α q.2) (norm_nonneg _) (mul_nonneg (hB_nn α) hH)
              _ = (B α) ^ 2 * H := by ring
        _ = C_j * H := by rw [← Finset.sum_mul]
    set w₀ := (Lp.aestronglyMeasurable (projHarmonic M j u)).mk (projHarmonic M j u)
    have hw₀_meas : Measurable w₀ := (Lp.aestronglyMeasurable _).stronglyMeasurable_mk.measurable
    have hw_eq : (projHarmonic M j u : UnitTangent M → ℂ) =ᵐ[ν] w₀ := (Lp.aestronglyMeasurable _).ae_eq_mk
    have hpb_w₀ : ∀ᵐ q ∂μc, ‖chartPullbackFn M c hc w₀ q‖ ≤ C_j * H := by
      filter_upwards [hpb_bound, chartPullbackFn_ae_eq M hne hν_chart c hc hw_eq] with q h1 h2
      rwa [← h2]
    have hnull_ν : ∀ᵐ z ∂(ν.restrict (utChartDomain M c)), ‖w₀ z‖ ≤ C_j * H := by
      rw [ae_iff]
      have hset_m : MeasurableSet { q | ¬ ‖chartPullbackFn M c hc w₀ q‖ ≤ C_j * H } :=
        (measurableSet_le (measurable_chartPullbackFn M c hc hw₀_meas).norm measurable_const).compl
      have hlint := lintegral_chart_domain M hν_chart c hc
        (({ q | ¬ ‖chartPullbackFn M c hc w₀ q‖ ≤ C_j * H }).indicator (fun _ => (1 : ℝ≥0∞)))
        (measurable_const.indicator hset_m)
      rw [lintegral_indicator hset_m, lintegral_const, one_mul, Measure.restrict_apply_univ] at hlint
      have hw₀_null : μc { q | ¬ ‖chartPullbackFn M c hc w₀ q‖ ≤ C_j * H } = 0 := ae_iff.mp hpb_w₀
      rw [hw₀_null, mul_zero] at hlint
      have hlhs_eq :
          ∫⁻ z in utChartDomain M c,
            (if hz : (utProj M z).1 ∈ c.source then
              ({ q | ¬ ‖chartPullbackFn M c hc w₀ q‖ ≤ C_j * H }).indicator (fun _ => (1 : ℝ≥0∞))
                (utChartFwd M c hc z hz) else 0) ∂ν =
          (ν.restrict (utChartDomain M c)) { z | ¬ ‖w₀ z‖ ≤ C_j * H } := by
        have hm_w₀ : MeasurableSet { z : UnitTangent M | ¬ ‖w₀ z‖ ≤ C_j * H } :=
          (measurableSet_le hw₀_meas.norm measurable_const).compl
        rw [← lintegral_indicator_one hm_w₀]
        refine setLIntegral_congr_fun (isOpen_utChartDomain M c).measurableSet fun z hz => ?_
        have hz' : (utProj M z).1 ∈ c.source := hz
        have hmt : (utChartFwd M c hc z hz').1 ∈ c.target := c.mapsTo hz'
        simp only [hz', ↓reduceDIte, Set.indicator, Set.mem_ofPred_eq, chartPullbackFn,
          hmt, utChartInv_utChartFwd M c hc z hz', Pi.one_apply]
      rw [← hlhs_eq, hlint]
    filter_upwards [hnull_ν, ae_restrict_of_ae hw_eq] with z hz1 hz2
    rwa [hz2]
  rw [ae_iff]
  have hsub : { z : UnitTangent M | ¬ ‖(projHarmonic M j u) z‖ ≤ C_j * H } ⊆
      ⋃ n : ℕ, ({ z | ¬ ‖(projHarmonic M j u) z‖ ≤ C_j * H } ∩ utChartDomain M (atlasSeq M n)) := by
    intro z hz
    obtain ⟨n, hn⟩ := atlasSeq_cover M (utProj M z)
    exact Set.mem_iUnion.mpr ⟨n, hz, hn⟩
  refine measure_mono_null hsub (measure_iUnion_null fun n => ?_)
  have hcn := hchart_bound (atlasSeq M n) (atlasSeq_mem M n)
  rw [ae_iff, Measure.restrict_apply' (isOpen_utChartDomain M (atlasSeq M n)).measurableSet] at hcn
  exact hcn

end GlobalHarmonicProjections

end PolyhedralBilliards

end
