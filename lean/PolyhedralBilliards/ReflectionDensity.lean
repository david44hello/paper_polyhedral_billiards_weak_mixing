-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.Defs
public import PolyhedralBilliards.LieAlgebraClosed
public import PolyhedralBilliards.LieDensity
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Algebra.Group.Units

/-!
# Theorem 5.3: Density Criterion for Hyperplane-Reflection Subgroups of `O(E)`

Complete self-contained unconditional proof (no external hypotheses) of
Theorem 5.3 (`thm:reflection-density`, Section 5.2):

Let `E` be a finite-dimensional real inner product space with `dim E ≥ 2`, `S ⊆ S(E)` a set of
unit vectors, and `Γ = ⟨r_u : u ∈ S⟩ ≤ O(E)`. Then `Γ` is dense in `O(E)` if and only if `Γ` is
infinite and acts irreducibly on `E`.
-/

@[expose] public section

namespace PolyhedralBilliards

open scoped BigOperators InnerProductSpace
open Filter Topology Set

section OrthGroupProps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Operator norm of any `g ∈ O(E)` is at most `1`. -/
lemma orthGroup_opNorm_le_one (g : OrthGroup E) : ‖g.1.val‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  exact le_of_eq (g.2 x)

/-- Continuous linear map of `a ∧ b : w ↦ ⟨b, w⟩ a - ⟨a, w⟩ b`. -/
noncomputable def wedgeCLM (a b : E) : E →L[ℝ] E :=
  (innerSL ℝ b).smulRight a - (innerSL ℝ a).smulRight b

@[simp] lemma wedgeCLM_apply (a b w : E) :
    wedgeCLM a b w = ⟪b, w⟫_ℝ • a - ⟪a, w⟫_ℝ • b := by
  simp [wedgeCLM]

lemma wedgeCLM_toLinearMap (a b : E) :
    (wedgeCLM a b).toLinearMap = PolyhedralBilliards.LieDensity.wedge a b := by
  ext w; simp

/-- Every `g : OrthGroup E` preserves the inner product. -/
lemma orthGroup_inner_map (g : OrthGroup E) (x y : E) :
    ⟪orthApply g x, orthApply g y⟫_ℝ = ⟪x, y⟫_ℝ :=
  (orthToLinearIsometryEquiv g).inner_map_map x y

/-- `OrthGroup E` is compact when `E` is finite-dimensional. -/
theorem compactSpace_orthGroup [FiniteDimensional ℝ E] : CompactSpace (OrthGroup E) := by
  let unopHomeo : (E →L[ℝ] E)ᵐᵒᵖ ≃ₜ (E →L[ℝ] E) :=
    { toEquiv := MulOpposite.opEquiv.symm
      continuous_toFun := MulOpposite.continuous_unop
      continuous_invFun := MulOpposite.continuous_op }
  let unopProd : (E →L[ℝ] E) × (E →L[ℝ] E)ᵐᵒᵖ ≃ₜ (E →L[ℝ] E) × (E →L[ℝ] E) :=
    (Homeomorph.refl _).prodCongr unopHomeo
  let f : OrthGroup E → (E →L[ℝ] E) × (E →L[ℝ] E) :=
    fun g => (g.1.val, g.1⁻¹.val)
  have hf_eq : f = ⇑unopProd ∘ ⇑(Units.embedProduct (E →L[ℝ] E)) ∘ Subtype.val := by
    funext g; rfl
  have hf_ind : Topology.IsInducing f := by
    rw [hf_eq]
    exact unopProd.isInducing.comp
      ((Units.isInducing_embedProduct (M := E →L[ℝ] E)).comp Topology.IsInducing.subtypeVal)
  have hB : IsCompact (Metric.closedBall (0 : E →L[ℝ] E) 1 ×ˢ Metric.closedBall (0 : E →L[ℝ] E) 1) :=
    (isCompact_closedBall (0 : E →L[ℝ] E) 1).prod (isCompact_closedBall (0 : E →L[ℝ] E) 1)
  have hsub : Set.range f ⊆ Metric.closedBall (0 : E →L[ℝ] E) 1 ×ˢ Metric.closedBall (0 : E →L[ℝ] E) 1 := by
    rintro _ ⟨g, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]; exact orthGroup_opNorm_le_one g
    · rw [Metric.mem_closedBall, dist_zero_right]; exact orthGroup_opNorm_le_one g⁻¹
  have hclosed : IsClosed (Set.range f) := by
    have hEq : Set.range f =
        { p : (E →L[ℝ] E) × (E →L[ℝ] E) | p.1 * p.2 = 1 } ∩
        ({ p : (E →L[ℝ] E) × (E →L[ℝ] E) | p.2 * p.1 = 1 } ∩
         { p : (E →L[ℝ] E) × (E →L[ℝ] E) | ∀ x : E, ‖p.1 x‖ = ‖x‖ }) := by
      ext ⟨A, B⟩
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨g, hg⟩
        have hA : g.1.val = A := congrArg Prod.fst hg
        have hB : g.1⁻¹.val = B := congrArg Prod.snd hg
        refine ⟨?_, ?_, ?_⟩
        · rw [← hA, ← hB]; exact g.1.val_inv
        · rw [← hA, ← hB]; exact g.1.inv_val
        · intro x; rw [← hA]; exact g.2 x
      · rintro ⟨hAB, hBA, hnorm⟩
        exact ⟨⟨⟨A, B, hAB, hBA⟩, hnorm⟩, rfl⟩
    rw [hEq]
    refine (isClosed_eq (continuous_fst.mul continuous_snd) continuous_const).inter
      ((isClosed_eq (continuous_snd.mul continuous_fst) continuous_const).inter ?_)
    have hI : { p : (E →L[ℝ] E) × (E →L[ℝ] E) | ∀ x : E, ‖p.1 x‖ = ‖x‖ } =
        ⋂ x : E, { p : (E →L[ℝ] E) × (E →L[ℝ] E) | ‖p.1 x‖ = ‖x‖ } := by
      ext p; simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    rw [hI]
    refine isClosed_iInter fun x => isClosed_eq ?_ continuous_const
    exact continuous_norm.comp ((ContinuousLinearMap.apply ℝ E x).continuous.comp continuous_fst)
  have hcomp_range : IsCompact (Set.range f) := hB.of_isClosed_subset hclosed hsub
  rw [← isCompact_univ_iff]
  exact hf_ind.isCompact_iff.mpr (by simpa [Set.image_univ] using hcomp_range)

/-- For orthonormal `e₁, e₂ ∈ E`, the planar rotation `R(θ) = exp(θ • (e₁ ∧ e₂))`. -/
noncomputable def planarRotCLM (e₁ e₂ : E) (θ : ℝ) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E
    + (Real.cos θ - 1) • ((innerSL ℝ e₁).smulRight e₁ + (innerSL ℝ e₂).smulRight e₂)
    + Real.sin θ • wedgeCLM e₁ e₂

lemma planarRotCLM_apply (e₁ e₂ : E) (θ : ℝ) (w : E) :
    planarRotCLM e₁ e₂ θ w =
      w + (Real.cos θ - 1) • (⟪e₁, w⟫_ℝ • e₁ + ⟪e₂, w⟫_ℝ • e₂)
        + Real.sin θ • (⟪e₂, w⟫_ℝ • e₁ - ⟪e₁, w⟫_ℝ • e₂) := by
  simp [planarRotCLM, wedgeCLM]

lemma planarRotCLM_zero (e₁ e₂ : E) : planarRotCLM e₁ e₂ 0 = 1 := by
  ext w; simp [planarRotCLM_apply]

lemma planarRotCLM_hasDerivAt {e₁ e₂ : E} (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1)
    (h12 : ⟪e₁, e₂⟫_ℝ = 0) (θ : ℝ) :
    HasDerivAt (planarRotCLM e₁ e₂) (wedgeCLM e₁ e₂ * planarRotCLM e₁ e₂ θ) θ := by
  let P : E →L[ℝ] E := (innerSL ℝ e₁).smulRight e₁ + (innerSL ℝ e₂).smulRight e₂
  let J : E →L[ℝ] E := wedgeCLM e₁ e₂
  have hR : planarRotCLM e₁ e₂ = fun t =>
      ContinuousLinearMap.id ℝ E + (Real.cos t - 1) • P + Real.sin t • J := rfl
  have hd : HasDerivAt (fun t : ℝ => ContinuousLinearMap.id ℝ E + (Real.cos t - 1) • P + Real.sin t • J)
      ((0 + (-Real.sin θ) • P) + Real.cos θ • J) θ := by
    refine ((hasDerivAt_const θ _).add ?_).add ?_
    · exact ((Real.hasDerivAt_cos θ).sub_const 1).smul_const P
    · exact (Real.hasDerivAt_sin θ).smul_const J
  have h11 : ⟪e₁, e₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, h1]; norm_num
  have h22 : ⟪e₂, e₂⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, h2]; norm_num
  have h21 : ⟪e₂, e₁⟫_ℝ = 0 := by rw [real_inner_comm]; exact h12
  have hmul : wedgeCLM e₁ e₂ * planarRotCLM e₁ e₂ θ = (0 + (-Real.sin θ) • P) + Real.cos θ • J := by
    ext w
    change wedgeCLM e₁ e₂ (planarRotCLM e₁ e₂ θ w) =
      ((0 : E →L[ℝ] E) + (-Real.sin θ) • P + Real.cos θ • J) w
    simp [J, P, planarRotCLM_apply, wedgeCLM_apply,
      inner_add_right, inner_sub_right, inner_smul_right, h1, h2, h12, h21]
    module
  rw [hmul]
  exact hd

/-- Exact exponential identity: `NormedSpace.exp (θ • wedgeCLM e₁ e₂) = planarRotCLM e₁ e₂ θ`. -/
theorem exp_wedgeCLM_eq_planarRot [CompleteSpace E] {e₁ e₂ : E} (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1)
    (h12 : ⟪e₁, e₂⟫_ℝ = 0) (θ : ℝ) :
    NormedSpace.exp (θ • wedgeCLM e₁ e₂) = planarRotCLM e₁ e₂ θ := by
  let _ : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.ratOfReal (E →L[ℝ] E)
  let J : E →L[ℝ] E := wedgeCLM e₁ e₂
  let φ : ℝ → (E →L[ℝ] E) := fun t => NormedSpace.exp (t • (-J)) * planarRotCLM e₁ e₂ t
  have hderiv : ∀ t : ℝ, HasDerivAt φ 0 t := by
    intro t
    have h1d : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • (-J)))
        (NormedSpace.exp (t • (-J)) * (-J)) t := by
      exact hasDerivAt_exp_smul_const (𝕂 := ℝ) (-J) t
    have h2d := planarRotCLM_hasDerivAt h1 h2 h12 t
    have hprod := h1d.mul h2d
    convert hprod using 1
    simp only [J, mul_neg, neg_mul, mul_assoc, neg_add_cancel]
  have hconst : φ θ = φ 0 := is_const_of_deriv_eq_zero (fun t => (hderiv t).differentiableAt)
    (fun t => (hderiv t).deriv) θ 0
  have hφ0 : φ 0 = 1 := by simp [φ, planarRotCLM_zero]
  rw [hφ0] at hconst
  have hinv : NormedSpace.exp (θ • J) * NormedSpace.exp (θ • (-J)) = 1 := by
    rw [← NormedSpace.exp_add_of_commute]
    · simp [smul_neg]
    · exact ((Commute.refl J).smul_left θ).neg_right.smul_right θ
  calc NormedSpace.exp (θ • J)
      = NormedSpace.exp (θ • J) * 1 := (mul_one _).symm
    _ = NormedSpace.exp (θ • J) * (NormedSpace.exp (θ • (-J)) * planarRotCLM e₁ e₂ θ) := by
          rw [← hconst]
    _ = (NormedSpace.exp (θ • J) * NormedSpace.exp (θ • (-J))) * planarRotCLM e₁ e₂ θ := by
          rw [mul_assoc]
    _ = planarRotCLM e₁ e₂ θ := by rw [hinv, one_mul]

/-- Every product of two hyperplane reflections `r_u ∘ r_v` (`‖u‖ = ‖v‖ = 1`) equals
    `NormedSpace.exp X` for a skew-adjoint `X : E →L[ℝ] E`. -/
theorem refl_mul_refl_eq_exp_skew [CompleteSpace E] {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∃ X : E →L[ℝ] E, PolyhedralBilliards.LieDensity.isSkew X.toLinearMap ∧
      (reflOrth u hu * reflOrth v hv).1.val = NormedSpace.exp X := by
  let c : ℝ := ⟪u, v⟫_ℝ
  let v_perp : E := v - c • u
  have huu : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have hvv : ⟪v, v⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  have huvp : ⟪u, v_perp⟫_ℝ = 0 := by
    simp only [v_perp, c, inner_sub_right, inner_smul_right, huu, mul_one, sub_self]
  by_cases hvp : v_perp = 0
  · have hv_eq : v = c • u := sub_eq_zero.mp hvp
    have hc2 : c ^ 2 = 1 := by
      have : ‖c • u‖ = 1 := hv_eq ▸ hv
      rw [norm_smul, hu, mul_one, Real.norm_eq_abs] at this
      nlinarith [sq_abs c]
    refine ⟨0, fun _ _ => by simp, ?_⟩
    rw [NormedSpace.exp_zero]
    ext w
    change reflCLM u (reflCLM v w) = w
    rw [hv_eq]
    simp only [reflCLM_apply, inner_smul_left, RCLike.conj_to_real, huu, map_sub, map_smul]
    have hflip : u - (2 * (1 : ℝ)) • u = -u := by module
    rw [hflip, smul_neg, smul_neg, sub_neg_eq_add, smul_smul]
    have hcoeff : (2 * (c * ⟪u, w⟫_ℝ)) * c = 2 * ⟪u, w⟫_ℝ := by
      calc (2 * (c * ⟪u, w⟫_ℝ)) * c = 2 * ⟪u, w⟫_ℝ * c ^ 2 := by ring
        _ = 2 * ⟪u, w⟫_ℝ := by rw [hc2, mul_one]
    rw [hcoeff]
    abel
  · have hs_pos : 0 < ‖v_perp‖ := norm_pos_iff.mpr hvp
    let s : ℝ := ‖v_perp‖
    let e₂ : E := s⁻¹ • v_perp
    have he₂ : ‖e₂‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs_pos), inv_mul_cancel₀ hs_pos.ne']
    have he₁₂ : ⟪u, e₂⟫_ℝ = 0 := by
      simp [e₂, inner_smul_right, huvp]
    have hcs : c ^ 2 + s ^ 2 = 1 := by
      have h1 : s ^ 2 = ⟪v_perp, v_perp⟫_ℝ := (real_inner_self_eq_norm_sq v_perp).symm
      rw [h1]
      simp only [v_perp, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, huu, hvv, real_inner_comm v u, c]
      ring
    have hc_le : |c| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg s]
    let α : ℝ := Real.arccos c
    have hcosα : Real.cos α = c := Real.cos_arccos (abs_le.mp hc_le).1 (abs_le.mp hc_le).2
    have hsinα : Real.sin α = s := by
      rw [Real.sin_arccos]
      have : 1 - c ^ 2 = s ^ 2 := by linarith
      rw [this, Real.sqrt_sq hs_pos.le]
    have hv_decomp : v = c • u + s • e₂ := by
      change v = c • u + s • (s⁻¹ • v_perp)
      rw [smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]
      change v = c • u + (v - c • u)
      abel
    let θ : ℝ := 2 * α
    refine ⟨θ • wedgeCLM u e₂, ?_, ?_⟩
    · intro x y
      have hw := PolyhedralBilliards.LieDensity.wedge_isSkew u e₂ x y
      change ⟪θ • wedgeCLM u e₂ x, y⟫_ℝ = -⟪x, θ • wedgeCLM u e₂ y⟫_ℝ
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      have h1 : ⟪wedgeCLM u e₂ x, y⟫_ℝ = -⟪x, wedgeCLM u e₂ y⟫_ℝ := hw
      rw [h1]
      ring
    · rw [exp_wedgeCLM_eq_planarRot hu he₂ he₁₂ θ]
      ext w
      change reflCLM u (reflCLM v w) = planarRotCLM u e₂ (2 * α) w
      have hcos2 : Real.cos (2 * α) - 1 = 2 * c ^ 2 - 2 := by
        rw [Real.cos_two_mul, hcosα]; ring
      have hsin2 : Real.sin (2 * α) = 2 * s * c := by
        rw [Real.sin_two_mul, hsinα, hcosα]
      rw [hv_decomp, planarRotCLM_apply, hcos2, hsin2]
      simp only [reflCLM_apply, inner_add_left, inner_smul_left, inner_sub_right,
        inner_add_right, inner_smul_right, RCLike.conj_to_real, huu, he₁₂]
      -- Simplify difference to a multiple of `(c^2 + s^2 - 1) • e₂ = 0`.
      have hdiff :
          w - (2 * (c * ⟪u, w⟫_ℝ + s * ⟪e₂, w⟫_ℝ)) • (c • u + s • e₂) -
            (2 * (⟪u, w⟫_ℝ - 2 * (c * ⟪u, w⟫_ℝ + s * ⟪e₂, w⟫_ℝ) * (c * 1 + s * 0))) • u -
          (w + (2 * c ^ 2 - 2) • (⟪u, w⟫_ℝ • u + ⟪e₂, w⟫_ℝ • e₂) +
            (2 * s * c) • (⟪e₂, w⟫_ℝ • u - ⟪u, w⟫_ℝ • e₂)) =
          (-(2 * (c ^ 2 + s ^ 2 - 1) * ⟪e₂, w⟫_ℝ)) • e₂ := by
        module
      apply sub_eq_zero.mp
      rw [hdiff, hcs]
      simp

/-- Every `X` whose one-parameter group `expUnit (t • X)` stays in `O(E)` is skew-adjoint. -/
lemma isSkew_of_mem_orthLieAlgebra [CompleteSpace E] {X : E →L[ℝ] E}
    (hX : ∀ t : ℝ, NormedSpace.expUnit (t • X) ∈ OrthGroup E) :
    PolyhedralBilliards.LieDensity.isSkew X.toLinearMap := by
  let _ : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.ratOfReal (E →L[ℝ] E)
  intro x y
  have hconst : ∀ t : ℝ, ⟪NormedSpace.exp (t • X) x, NormedSpace.exp (t • X) y⟫_ℝ = ⟪x, y⟫_ℝ := by
    intro t
    let g : OrthGroup E := ⟨NormedSpace.expUnit (t • X), hX t⟩
    have hg : ∀ z, orthApply g z = NormedSpace.exp (t • X) z := by
      intro z
      change (NormedSpace.expUnit (t • X) : E →L[ℝ] E) z = NormedSpace.exp (t • X) z
      rw [NormedSpace.val_expUnit]
    simpa [hg] using orthGroup_inner_map g x y
  have hdx : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X) x) (X x) 0 := by
    have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0
    have h2 := h1.clm_apply (hasDerivAt_const (0 : ℝ) x)
    simpa [zero_smul, NormedSpace.exp_zero] using h2
  have hdy : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X) y) (X y) 0 := by
    have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0
    have h2 := h1.clm_apply (hasDerivAt_const (0 : ℝ) y)
    simpa [zero_smul, NormedSpace.exp_zero] using h2
  have hd_inner : HasDerivAt (fun t : ℝ => ⟪NormedSpace.exp (t • X) x, NormedSpace.exp (t • X) y⟫_ℝ)
      (⟪NormedSpace.exp ((0 : ℝ) • X) x, X y⟫_ℝ + ⟪X x, NormedSpace.exp ((0 : ℝ) • X) y⟫_ℝ) 0 :=
    hdx.inner ℝ hdy
  have hd_zero : HasDerivAt (fun t : ℝ => ⟪NormedSpace.exp (t • X) x, NormedSpace.exp (t • X) y⟫_ℝ) 0 0 := by
    have heq : (fun t : ℝ => ⟪NormedSpace.exp (t • X) x, NormedSpace.exp (t • X) y⟫_ℝ) = fun _ => ⟪x, y⟫_ℝ :=
      funext hconst
    rw [heq]
    exact hasDerivAt_const 0 _
  have hsum0 := hd_inner.unique hd_zero
  simp only [zero_smul, NormedSpace.exp_zero] at hsum0
  have h1 : ∀ z : E, (1 : E →L[ℝ] E) z = z := fun _ => rfl
  rw [h1, h1] at hsum0
  change ⟪X x, y⟫_ℝ = -⟪x, X y⟫_ℝ
  linarith

/-- Determinant of a hyperplane reflection `reflOrth u hu` is `-1`. -/
theorem orthDet_reflOrth [FiniteDimensional ℝ E] {u : E} (hu : ‖u‖ = 1) :
    orthDet (reflOrth u hu) = -1 := by
  have hu_ne : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; norm_num at hu
  let K : Submodule ℝ E := (ℝ ∙ u)ᗮ
  have hrefl_eq : (reflOrth u hu).1.val.toLinearMap =
      K.reflection.toLinearMap := by
    ext w
    change reflCLM u w = K.reflection w
    rw [reflCLM_apply]
    have hproj : (ℝ ∙ u).starProjection w = ⟪u, w⟫_ℝ • u := by
      have := Submodule.starProjection_singleton (𝕜 := ℝ) (v := u) w
      rw [hu] at this
      simpa using this
    have hKproj : K.starProjection w = w - ⟪u, w⟫_ℝ • u := by
      have hsum := Submodule.starProjection_add_starProjection_orthogonal (K := ℝ ∙ u) w
      have : K.starProjection w = (ℝ ∙ u)ᗮ.starProjection w := rfl
      rw [this, ← hproj]
      exact eq_sub_of_add_eq' hsum
    rw [Submodule.reflection_apply, hKproj]
    module
  change LinearMap.det (reflOrth u hu).1.val.toLinearMap = -1
  rw [hrefl_eq]
  have hfin : Module.finrank ℝ Kᗮ = 1 := by
    rw [Submodule.orthogonal_orthogonal]
    exact finrank_span_singleton hu_ne
  have hdet := K.det_reflection
  rw [hfin] at hdet
  simpa using hdet

/-- Every `g ∈ OrthGroup E` has `orthDet g = 1` or `orthDet g = -1`. -/
theorem orthDet_eq_pos_or_neg_one [FiniteDimensional ℝ E] (g : OrthGroup E) :
    orthDet g = 1 ∨ orthDet g = -1 := by
  let b := stdOrthonormalBasis ℝ E
  let f : E →ₗ[ℝ] E := g.1.val.toLinearMap
  let A := LinearMap.toMatrix b.toBasis b.toBasis f
  have hAtA : A.transpose * A = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hcoeff : ∀ k r, A k r = ⟪b k, f (b r)⟫_ℝ := by
      intro k r
      change (LinearMap.toMatrix b.toBasis b.toBasis f) k r = ⟪b k, f (b r)⟫_ℝ
      rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
        OrthonormalBasis.coe_toBasis_repr_apply, b.repr_apply_apply]
    simp only [Matrix.transpose_apply, hcoeff]
    have hsum : ∑ k, ⟪b k, f (b i)⟫_ℝ * ⟪b k, f (b j)⟫_ℝ = ⟪f (b i), f (b j)⟫_ℝ := by
      have hi := (b.sum_repr' (f (b i))).symm
      have h1 : ⟪f (b i), f (b j)⟫_ℝ = ⟪∑ k, ⟪b k, f (b i)⟫_ℝ • b k, f (b j)⟫_ℝ := by
        rw [← hi]
      rw [h1, sum_inner]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [inner_smul_left, RCLike.conj_to_real]
    rw [hsum]
    have hisom : ⟪f (b i), f (b j)⟫_ℝ = ⟪b i, b j⟫_ℝ := orthGroup_inner_map g (b i) (b j)
    rw [hisom]
    by_cases hij : i = j
    · subst hij; simp [b.orthonormal.1 i]
    · simp [hij, b.orthonormal.2 hij]
  have hdetA : A.det = orthDet g := by
    change (LinearMap.toMatrix b.toBasis b.toBasis f).det = LinearMap.det f
    exact LinearMap.det_toMatrix b.toBasis f
  have hsq : (orthDet g) ^ 2 = 1 := by
    have h1 : (A.transpose * A).det = 1 := by rw [hAtA, Matrix.det_one]
    rw [Matrix.det_mul, Matrix.det_transpose, hdetA] at h1
    nlinarith
  exact sq_eq_one_iff.mp hsq

/-- Conjugation identity: `r_{g e} * g = g * r_e` for `g ∈ O(E)` and `‖e‖ = 1`. -/
lemma reflOrth_conj_eq (g : OrthGroup E) {e : E} (he : ‖e‖ = 1) :
    reflOrth (orthApply g e) (by rw [← he]; exact g.2 e) * g = g * reflOrth e he := by
  apply Subtype.ext; apply Units.ext; ext w
  change reflCLM (orthApply g e) (orthApply g w) = orthApply g (reflCLM e w)
  simp only [reflCLM_apply, orthGroup_inner_map g e w]
  change orthApply g w - (2 * ⟪e, w⟫_ℝ) • orthApply g e =
    g.1.val (w - (2 * ⟪e, w⟫_ℝ) • e)
  rw [map_sub, map_smul]
  rfl

/-- `reflOrth u hu * reflOrth u hu = 1`. -/
lemma reflOrth_mul_self {u : E} (hu : ‖u‖ = 1) :
    reflOrth u hu * reflOrth u hu = 1 := by
  apply Subtype.ext; apply Units.ext; exact reflCLM_comp_self hu

/-- Every `h ∈ SpecialOrthGroup E` lies in any closed subgroup `G_cl ≤ O(E)` containing
    `expUnit X` for all skew-adjoint `X`. -/
theorem specialOrthGroup_le_of_exp_skew [FiniteDimensional ℝ E]
    (G_cl : ClosedSubgroup (E →L[ℝ] E)ˣ)
    (hexp : ∀ X : E →L[ℝ] E, PolyhedralBilliards.LieDensity.isSkew X.toLinearMap → NormedSpace.expUnit X ∈ G_cl) :
    ∀ h : OrthGroup E, h ∈ SpecialOrthGroup E → h.1 ∈ G_cl := by
  let _ : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.ratOfReal (E →L[ℝ] E)
  have hpair : ∀ (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1),
      (reflOrth u hu * reflOrth v hv).1 ∈ G_cl := by
    intro u v hu hv
    obtain ⟨X, hXskew, hXeq⟩ := refl_mul_refl_eq_exp_skew hu hv
    have heq : (reflOrth u hu * reflOrth v hv).1 = NormedSpace.expUnit X := by
      apply Units.ext
      rw [NormedSpace.val_expUnit, hXeq]
    rw [heq]
    exact hexp X hXskew
  let toOrth : (E ≃ₗᵢ[ℝ] E) →* OrthGroup E :=
    { toFun := fun f =>
        ⟨⟨f.toContinuousLinearMap, f.symm.toContinuousLinearMap,
          by ext x; simp, by ext x; simp⟩, f.norm_map⟩
      map_one' := by apply Subtype.ext; apply Units.ext; ext x; rfl
      map_mul' := fun f g => by apply Subtype.ext; apply Units.ext; ext x; rfl }
  have hind : ∀ f : E ≃ₗᵢ[ℝ] E,
      (orthDet (toOrth f) = 1 → (toOrth f).1 ∈ G_cl) ∧
      (orthDet (toOrth f) = -1 → ∀ (u : E) (hu : ‖u‖ = 1), (toOrth f * reflOrth u hu).1 ∈ G_cl) := by
    intro f
    have hmem : f ∈ Subgroup.closure (Set.range fun v : E => (ℝ ∙ v)ᗮ.reflection) := by
      rw [LinearIsometryEquiv.reflections_generate]; trivial
    refine Subgroup.closure_induction
      (p := fun f _ =>
        (orthDet (toOrth f) = 1 → (toOrth f).1 ∈ G_cl) ∧
        (orthDet (toOrth f) = -1 → ∀ (u : E) (hu : ‖u‖ = 1), (toOrth f * reflOrth u hu).1 ∈ G_cl))
      ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨v, rfl⟩
      by_cases hv0 : v = 0
      · have h1 : toOrth (ℝ ∙ v)ᗮ.reflection = 1 := by
          apply Subtype.ext; apply Units.ext; ext w
          change (ℝ ∙ v)ᗮ.reflection w = w
          rw [hv0, Submodule.reflection_apply]
          have hp : (ℝ ∙ (0 : E))ᗮ.starProjection w = w :=
            Submodule.starProjection_eq_self_iff.mpr (by simp)
          rw [hp]
          module
        rw [h1]
        refine ⟨fun _ => G_cl.one_mem, fun h => by simp [orthDet] at h; norm_num at h⟩
      · let u : E := ‖v‖⁻¹ • v
        have hu : ‖u‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv0)),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
        have heq_refl : toOrth (ℝ ∙ v)ᗮ.reflection = reflOrth u hu := by
          apply Subtype.ext; apply Units.ext; ext w
          change (ℝ ∙ v)ᗮ.reflection w = reflCLM u w
          rw [reflCLM_apply]
          have href_eq : (ℝ ∙ v)ᗮ.reflection w = (ℝ ∙ u)ᗮ.reflection w := by
            rw [Submodule.reflection_apply, Submodule.reflection_apply]
            have hp : (ℝ ∙ v)ᗮ.starProjection w = (ℝ ∙ u)ᗮ.starProjection w := by
              have h1 := Submodule.starProjection_add_starProjection_orthogonal (K := ℝ ∙ v) w
              have h2 := Submodule.starProjection_add_starProjection_orthogonal (K := ℝ ∙ u) w
              have hpv : (ℝ ∙ v).starProjection w = (ℝ ∙ u).starProjection w := by
                have hv_proj := Submodule.starProjection_singleton (𝕜 := ℝ) (v := v) w
                have hu_proj := Submodule.starProjection_singleton (𝕜 := ℝ) (v := u) w
                rw [hv_proj, hu_proj, hu]
                have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
                simp only [u, inner_smul_left, RCLike.conj_to_real, RCLike.ofReal_real_eq_id,
                  id_eq, one_pow, div_one, smul_smul]
                congr 1
                field_simp [hvn]
              rw [hpv] at h1
              have hsub1 : (ℝ ∙ v)ᗮ.starProjection w = w - (ℝ ∙ u).starProjection w := eq_sub_of_add_eq' h1
              have hsub2 : (ℝ ∙ u)ᗮ.starProjection w = w - (ℝ ∙ u).starProjection w := eq_sub_of_add_eq' h2
              rw [hsub1, hsub2]
            rw [hp]
          rw [href_eq]
          have hproj : (ℝ ∙ u).starProjection w = ⟪u, w⟫_ℝ • u := by
            have := Submodule.starProjection_singleton (𝕜 := ℝ) (v := u) w
            rw [hu] at this
            simpa using this
          have hKproj : (ℝ ∙ u)ᗮ.starProjection w = w - ⟪u, w⟫_ℝ • u := by
            have hsum := Submodule.starProjection_add_starProjection_orthogonal (K := ℝ ∙ u) w
            rw [hproj] at hsum
            exact eq_sub_of_add_eq' hsum
          rw [Submodule.reflection_apply, hKproj]
          module
        rw [heq_refl]
        refine ⟨fun h => by rw [orthDet_reflOrth hu] at h; norm_num at h, fun _ w hw => hpair u w hu hw⟩
    · refine ⟨fun _ => by simp, fun h => by simp [orthDet] at h; norm_num at h⟩
    · intro x y _ _ ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
      have hdet_mul : orthDet (toOrth (x * y)) = orthDet (toOrth x) * orthDet (toOrth y) := by
        rw [map_mul]
        exact LinearMap.det_comp _ _
      constructor
      · intro hxy1
        rw [hdet_mul] at hxy1
        rcases orthDet_eq_pos_or_neg_one (toOrth x) with hx | hx <;>
        rcases orthDet_eq_pos_or_neg_one (toOrth y) with hy | hy
        · rw [map_mul]; exact G_cl.mul_mem (hx1 hx) (hy1 hy)
        · rw [hx, hy] at hxy1; norm_num at hxy1
        · rw [hx, hy] at hxy1; norm_num at hxy1
        · have hnt : Nontrivial E := by
            by_contra hsub
            rw [not_nontrivial_iff_subsingleton] at hsub
            have : toOrth x = 1 := by apply Subtype.ext; apply Units.ext; ext w; exact Subsingleton.elim _ _
            rw [this] at hx; simp [orthDet] at hx; norm_num at hx
          obtain ⟨e₀, he₀⟩ := exists_ne (0 : E)
          let e : E := ‖e₀‖⁻¹ • e₀
          have he : ‖e‖ = 1 := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr he₀)),
              inv_mul_cancel₀ (norm_ne_zero_iff.mpr he₀)]
          let ye : E := orthApply (toOrth y) e
          have hye : ‖ye‖ = 1 := by rw [← he]; exact (toOrth y).2 e
          have hconj := reflOrth_conj_eq (toOrth y) he
          have hxy_eq : toOrth (x * y) = (toOrth x * reflOrth ye hye) * (toOrth y * reflOrth e he) := by
            rw [map_mul, ← hconj, mul_assoc, ← mul_assoc (reflOrth ye hye), reflOrth_mul_self hye, one_mul]
          rw [hxy_eq]
          exact G_cl.mul_mem (hx2 hx ye hye) (hy2 hy e he)
      · intro hxy2 u hu
        rw [hdet_mul] at hxy2
        rcases orthDet_eq_pos_or_neg_one (toOrth x) with hx | hx <;>
        rcases orthDet_eq_pos_or_neg_one (toOrth y) with hy | hy
        · rw [hx, hy] at hxy2; norm_num at hxy2
        · rw [map_mul, mul_assoc]
          exact G_cl.mul_mem (hx1 hx) (hy2 hy u hu)
        · let yu : E := orthApply (toOrth y) u
          have hyu : ‖yu‖ = 1 := by rw [← hu]; exact (toOrth y).2 u
          have hconj := reflOrth_conj_eq (toOrth y) hu
          have heq : toOrth (x * y) * reflOrth u hu = (toOrth x * reflOrth yu hyu) * toOrth y := by
            rw [map_mul, mul_assoc, ← hconj, mul_assoc]
          rw [heq]
          exact G_cl.mul_mem (hx2 hx yu hyu) (hy1 hy)
        · rw [hx, hy] at hxy2; norm_num at hxy2
    · intro x _ ⟨hx1, hx2⟩
      have hdet_inv : orthDet (toOrth x⁻¹) = orthDet (toOrth x) := by
        have hmul : orthDet (toOrth x) * orthDet (toOrth x⁻¹) = 1 := by
          change LinearMap.det (toOrth x).1.val.toLinearMap * LinearMap.det (toOrth x⁻¹).1.val.toLinearMap = 1
          rw [← LinearMap.det_comp]
          have hcomp : (toOrth x).1.val.toLinearMap.comp (toOrth x⁻¹).1.val.toLinearMap = LinearMap.id := by
            ext w; change (toOrth x * toOrth x⁻¹).1.val w = w; rw [← map_mul, mul_inv_cancel, map_one]; rfl
          rw [hcomp, LinearMap.det_id]
        rcases orthDet_eq_pos_or_neg_one (toOrth x) with hx | hx <;>
        rcases orthDet_eq_pos_or_neg_one (toOrth x⁻¹) with hi | hi <;>
        nlinarith
      constructor
      · intro hi1
        rw [hdet_inv] at hi1
        rw [map_inv]
        exact G_cl.inv_mem (hx1 hi1)
      · intro hi2 u hu
        rw [hdet_inv] at hi2
        -- `x⁻¹ * r_u = (r_u * x)⁻¹ = (x * r_{x⁻¹ u})⁻¹`!
        let xu : E := orthApply (toOrth x⁻¹) u
        have hxu : ‖xu‖ = 1 := by rw [← hu]; exact (toOrth x⁻¹).2 u
        have hconj := reflOrth_conj_eq (toOrth x) hxu
        have hxx : orthApply (toOrth x) xu = u := by
          change (toOrth x * toOrth x⁻¹).1.val u = u
          rw [← map_mul, mul_inv_cancel, map_one]; rfl
        have hconj' : reflOrth u hu * toOrth x = toOrth x * reflOrth xu hxu := by
          have : reflOrth (orthApply (toOrth x) xu) (by rw [← hxu]; exact (toOrth x).2 xu) = reflOrth u hu := by
            apply Subtype.ext; apply Units.ext; simp [hxx]
          rwa [this] at hconj
        have heq : toOrth x⁻¹ * reflOrth u hu = (toOrth x * reflOrth xu hxu)⁻¹ := by
          rw [← hconj', mul_inv_rev, map_inv]
          have hru_inv : (reflOrth u hu)⁻¹ = reflOrth u hu := by
            rw [inv_eq_iff_mul_eq_one]; exact reflOrth_mul_self hu
          rw [hru_inv]
        rw [heq]
        exact G_cl.inv_mem (hx2 hi2 xu hxu)
  intro h hh
  have h1 := (hind (orthToLinearIsometryEquiv h)).1
  have heq : toOrth (orthToLinearIsometryEquiv h) = h := by
    apply Subtype.ext; apply Units.ext; ext x; rfl
  rw [heq] at h1
  exact h1 hh

/-- Every infinite closed subgroup `G_cl ≤ O(E)` (for finite-dimensional `E`) has a nonzero
    element in its Lie algebra `G_cl.lieAlgebra`. -/
theorem exists_nonzero_mem_lieAlgebra_of_infinite [FiniteDimensional ℝ E]
    (G_cl : ClosedSubgroup (E →L[ℝ] E)ˣ)
    (hG_le : G_cl ≤ OrthGroup E)
    (hinf : Set.Infinite (G_cl : Set (E →L[ℝ] E)ˣ)) :
    ∃ X ∈ G_cl.lieAlgebra, X ≠ 0 := by
  let _ : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.ratOfReal (E →L[ℝ] E)
  have : CompactSpace (OrthGroup E) := compactSpace_orthGroup
  have : FirstCountableTopology (E →L[ℝ] E)ˣ :=
    (Units.isInducing_embedProduct (M := E →L[ℝ] E)).firstCountableTopology
  -- Lift `G_cl` into the compact metrizable space `OrthGroup E` to extract a sequence `g_n → 1`, `g_n ≠ 1`.
  have hG_comp : IsCompact (G_cl : Set (E →L[ℝ] E)ˣ) := by
    have hO_comp : IsCompact (OrthGroup E : Set (E →L[ℝ] E)ˣ) := by
      simpa using isCompact_range (continuous_subtypeVal : Continuous (Subtype.val : OrthGroup E → (E →L[ℝ] E)ˣ))
    exact hO_comp.of_isClosed_subset G_cl.isClosed' hG_le
  -- Extract a sequence of pairwise distinct points `x_n ∈ G_cl` converging to some `x ∈ G_cl`.
  have : Infinite (G_cl : Set (E →L[ℝ] E)ˣ) := hinf.to_subtype
  let emb := Infinite.natEmbedding (G_cl : Set (E →L[ℝ] E)ˣ)
  let f : ℕ → (E →L[ℝ] E)ˣ := fun n => (emb n).1
  have hf_inj : Function.Injective f := fun m n h => emb.injective (Subtype.ext h)
  have hf_mem : ∀ n, f n ∈ G_cl := fun n => (emb n).2
  obtain ⟨x, hxG, φ, hφ_mono, hx_tendsto⟩ := hG_comp.tendsto_subseq (fun n => hf_mem n)
  let g : ℕ → (E →L[ℝ] E)ˣ := fun n => (f (φ n))⁻¹ * f (φ (n + 1))
  have hg_mem : ∀ n, g n ∈ G_cl := fun n => G_cl.mul_mem (G_cl.inv_mem (hf_mem _)) (hf_mem _)
  have hg_ne : ∀ n, g n ≠ 1 := by
    intro n h1
    have heq : f (φ n) = f (φ (n + 1)) := by
      have := congrArg (fun u => f (φ n) * u) h1
      simpa [g, mul_assoc] using this.symm
    have hφeq : φ n = φ (n + 1) := hf_inj heq
    exact absurd hφeq (Nat.ne_of_lt (hφ_mono (Nat.lt_succ_self n)))
  have hg_tendsto : Tendsto g atTop (𝓝 1) := by
    have h1 : Tendsto (fun n => (f (φ n))⁻¹) atTop (𝓝 x⁻¹) := hx_tendsto.inv
    have h2 : Tendsto (fun n => f (φ (n + 1))) atTop (𝓝 x) :=
      hx_tendsto.comp (tendsto_add_atTop_nat 1)
    simpa [g] using h1.mul h2
  -- Local inverse of `NormedSpace.exp` near `1` via `NormedSpace.exists_hasFDerivAt_exp_eq`.
  obtain ⟨logMap, hlog1, hlog_deriv, hlog_exp⟩ :=
    NormedSpace.exists_hasFDerivAt_exp_eq (γ := (id : (E →L[ℝ] E) → (E →L[ℝ] E)))
      (γ' := ContinuousLinearMap.id ℝ (E →L[ℝ] E)) (a := (1 : E →L[ℝ] E)) rfl (hasFDerivAt_id 1)
  have hval_tendsto : Tendsto (fun n => (g n : E →L[ℝ] E)) atTop (𝓝 1) :=
    (Units.continuous_val.tendsto 1).comp hg_tendsto
  let A : ℕ → (E →L[ℝ] E) := fun n => logMap (g n : E →L[ℝ] E)
  have hA_exp : ∀ᶠ n in atTop, NormedSpace.expUnit (A n) = g n := by
    filter_upwards [hval_tendsto.eventually hlog_exp] with n hn
    apply Units.ext
    rw [NormedSpace.val_expUnit]
    exact hn
  have hA_tendsto : Tendsto A atTop (𝓝 0) := by
    rw [← hlog1]
    exact hlog_deriv.continuousAt.tendsto.comp hval_tendsto
  have hA_ne : ∀ᶠ n in atTop, A n ≠ 0 := by
    filter_upwards [hA_exp] with n hn h0
    rw [h0, NormedSpace.expUnit_zero] at hn
    exact hg_ne n hn.symm
  -- Extract normalized subsequence `‖A n‖⁻¹ • A n` on the compact unit sphere of `E →L[ℝ] E`.
  let Yseq : ℕ → (E →L[ℝ] E) := fun n => ‖A n‖⁻¹ • A n
  have hS_comp : IsCompact (Metric.sphere (0 : E →L[ℝ] E) 1) := isCompact_sphere 0 1
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hA_ne.and hA_exp)
  have hY_mem : ∀ k : ℕ, Yseq (N₀ + k) ∈ Metric.sphere (0 : E →L[ℝ] E) 1 := by
    intro k
    have hne : A (N₀ + k) ≠ 0 := (hN₀ (N₀ + k) (Nat.le_add_right N₀ k)).1
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hne)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
  obtain ⟨Y, hY_sphere, ψ, hψ_mono, hY_tendsto⟩ := hS_comp.tendsto_subseq hY_mem
  have hY_ne : Y ≠ 0 := by
    intro h0
    rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hY_sphere
    norm_num at hY_sphere
  refine ⟨Y, ?_, hY_ne⟩
  -- Apply von Neumann's lemma `ClosedSubgroup.mem_lieAlgebra_of_tendsto`!
  refine ClosedSubgroup.mem_lieAlgebra_of_tendsto (l := atTop)
    (A := fun k => A (N₀ + ψ k))
    (c := fun k => ‖A (N₀ + ψ k)‖⁻¹)
    (hA_tendsto.comp (((tendsto_add_atTop_nat N₀).comp hψ_mono.tendsto_atTop).congr (fun k => Nat.add_comm _ _)))
    hY_tendsto ?_
  refine Eventually.of_forall fun k => ?_
  rw [(hN₀ (N₀ + ψ k) (Nat.le_add_right N₀ (ψ k))).2]
  exact hg_mem (N₀ + ψ k)

/-- **Theorem 5.3 (`thm:reflection-density`, Section 5.2):**
    For any finite-dimensional real inner product space `E` with `dim E ≥ 2` and any subset of
    unit vectors `S ⊆ S(E)`, the reflection subgroup `Γ = ⟨r_u : u ∈ S⟩ ≤ O(E)` is dense in `O(E)`
    if and only if `Γ` is infinite and acts irreducibly on `E`. -/
theorem theorem_5_3_reflection_density [FiniteDimensional ℝ E]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (S : Set E) (hS : ∀ u ∈ S, ‖u‖ = 1) :
    Dense (reflectionSubgroup S hS : Set (OrthGroup E)) ↔
      Set.Infinite (reflectionSubgroup S hS : Set (OrthGroup E)) ∧
      ActsIrreducibly (reflectionSubgroup S hS) := by
  let _ : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.ratOfReal (E →L[ℝ] E)
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  set Γ := reflectionSubgroup S hS
  constructor
  · -- Forward direction: Dense ⇒ Infinite ∧ Irreducible.
    intro hdense
    constructor
    · -- `O(E)` is infinite (contains `planarRotCLM e₁ e₂ θ` for `θ ∈ [0, π)`), and `O(E)` is T2.
      by_contra hfin
      rw [Set.not_infinite] at hfin
      have hclosed : IsClosed (Γ : Set (OrthGroup E)) := hfin.isClosed
      have huniv : (Γ : Set (OrthGroup E)) = Set.univ := by
        rw [← hclosed.closure_eq, hdense.closure_eq]
      have hO_fin : Finite (OrthGroup E) := Set.finite_univ_iff.mp (huniv ▸ hfin)
      -- Construct infinitely many planar rotations in `O(E)` using orthonormal `e₁, e₂`.
      let b := stdOrthonormalBasis ℝ E
      let e₁ : E := b ⟨0, by omega⟩
      let e₂ : E := b ⟨1, by omega⟩
      have he₁ : ‖e₁‖ = 1 := b.orthonormal.1 _
      have he₂ : ‖e₂‖ = 1 := b.orthonormal.1 _
      have he₁₂ : ⟪e₁, e₂⟫_ℝ = 0 := b.orthonormal.2 (by simp [Fin.ext_iff])
      have hrot_orth : ∀ θ : ℝ, NormedSpace.expUnit (θ • wedgeCLM e₁ e₂) ∈ OrthGroup E := by
        intro θ w
        change ‖(NormedSpace.expUnit (θ • wedgeCLM e₁ e₂) : E →L[ℝ] E) w‖ = ‖w‖
        rw [NormedSpace.val_expUnit, exp_wedgeCLM_eq_planarRot he₁ he₂ he₁₂ θ]
        have hsq : ‖planarRotCLM e₁ e₂ θ w‖ ^ 2 = ‖w‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, planarRotCLM_apply]
          have h11 : ⟪e₁, e₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₁]; norm_num
          have h22 : ⟪e₂, e₂⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₂]; norm_num
          have h21 : ⟪e₂, e₁⟫_ℝ = 0 := by rw [real_inner_comm]; exact he₁₂
          simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
            inner_smul_left, inner_smul_right, RCLike.conj_to_real, h11, h22, he₁₂, h21,
            real_inner_comm w e₁, real_inner_comm w e₂]
          have hcs := Real.sin_sq_add_cos_sq θ
          nlinarith
        nlinarith [norm_nonneg (planarRotCLM e₁ e₂ θ w), norm_nonneg w]
      let rot : ℕ → OrthGroup E := fun n =>
        ⟨NormedSpace.expUnit (((1 : ℝ) / ((n : ℝ) + 1)) • wedgeCLM e₁ e₂), hrot_orth _⟩
      have hrot_inj : Function.Injective rot := by
        intro m n hmn
        have hval := congrArg (fun g : OrthGroup E => ⟪e₁, orthApply g e₁⟫_ℝ) hmn
        have heval : ∀ k : ℕ, ⟪e₁, orthApply (rot k) e₁⟫_ℝ = Real.cos (1 / ((k : ℝ) + 1)) := by
          intro k
          change ⟪e₁, (NormedSpace.expUnit (((1 : ℝ) / ((k : ℝ) + 1)) • wedgeCLM e₁ e₂) : E →L[ℝ] E) e₁⟫_ℝ = _
          rw [NormedSpace.val_expUnit, exp_wedgeCLM_eq_planarRot he₁ he₂ he₁₂]
          have h11 : ⟪e₁, e₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₁]; norm_num
          have h21 : ⟪e₂, e₁⟫_ℝ = 0 := by rw [real_inner_comm]; exact he₁₂
          simp only [planarRotCLM_apply, inner_add_right, inner_sub_right, inner_smul_right,
            h11, he₁₂, h21]
          ring
        rw [heval m, heval n] at hval
        have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
        have hm_mem : 1 / ((m : ℝ) + 1) ∈ Set.Icc (0 : ℝ) Real.pi := by
          constructor
          · positivity
          · exact (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity)).trans hpi
        have hn_mem : 1 / ((n : ℝ) + 1) ∈ Set.Icc (0 : ℝ) Real.pi := by
          constructor
          · positivity
          · exact (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)).trans hpi
        have heq := Real.injOn_cos hm_mem hn_mem hval
        have hpos_m : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hpos_n : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hcast : (m : ℝ) = (n : ℝ) := by
          field_simp [hpos_m.ne', hpos_n.ne'] at heq
          linarith
        exact Nat.cast_injective hcast
      exact not_finite_iff_infinite.mpr (Infinite.of_injective rot hrot_inj) hO_fin
    · -- Irreducibility from density in `O(E)`.
      intro W hW
      by_cases hbot : W = ⊥
      · left; exact hbot
      · right
        obtain ⟨x, hxW, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
        -- By continuity and closedness of finite-dimensional `W`, every `g ∈ O(E)` preserves `W`.
        have hW_all : ∀ g : OrthGroup E, orthApply g x ∈ W := by
          intro g
          have hclosedW : IsClosed (W : Set E) := Submodule.isClosed_of_finiteDimensional W
          have hcont : Continuous (fun h : OrthGroup E => orthApply h x) :=
            (ContinuousLinearMap.apply ℝ E x).continuous.comp
              (Units.continuous_val.comp continuous_subtypeVal)
          have hpre : IsClosed { h : OrthGroup E | orthApply h x ∈ W } := hclosedW.preimage hcont
          have hsub : (Γ : Set (OrthGroup E)) ⊆ { h : OrthGroup E | orthApply h x ∈ W } :=
            fun h hh => hW h hh x hxW
          have hclos := closure_minimal hsub hpre
          rw [hdense.closure_eq] at hclos
          exact hclos trivial
        rw [eq_top_iff]
        intro y _
        by_cases hy0 : y = 0
        · rw [hy0]; exact W.zero_mem
        · -- Scale `y` to `y' := (‖x‖ / ‖y‖) • y` with `‖y'‖ = ‖x‖`, reflect `x ↦ y'`.
          let y' : E := (‖x‖ / ‖y‖) • y
          have hy'_norm : ‖y'‖ = ‖x‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (norm_pos_iff.mpr hx0) (norm_pos_iff.mpr hy0)),
              div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hy0)]
          have hy'_mem : y' ∈ W := by
            by_cases hxy : x = y'
            · rw [← hxy]; exact hxW
            · let u : E := ‖x - y'‖⁻¹ • (x - y')
              have hxy_ne : x - y' ≠ 0 := sub_ne_zero.mpr hxy
              have hu : ‖u‖ = 1 := by
                rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hxy_ne)),
                  inv_mul_cancel₀ (norm_ne_zero_iff.mpr hxy_ne)]
              have hmap : orthApply (reflOrth u hu) x = y' := by
                change reflCLM u x = y'
                rw [reflCLM_apply]
                have hinner : 2 * ⟪x - y', x⟫_ℝ = ‖x - y'‖ ^ 2 := by
                  rw [← real_inner_self_eq_norm_sq]
                  simp only [inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq,
                    hy'_norm, real_inner_comm y' x]
                  ring
                have h2u : 2 * ⟪u, x⟫_ℝ = ‖x - y'‖ := by
                  simp only [u, inner_smul_left, RCLike.conj_to_real]
                  have hne : ‖x - y'‖ ≠ 0 := norm_ne_zero_iff.mpr hxy_ne
                  calc 2 * (‖x - y'‖⁻¹ * ⟪x - y', x⟫_ℝ)
                      = ‖x - y'‖⁻¹ * (2 * ⟪x - y', x⟫_ℝ) := by ring
                    _ = ‖x - y'‖⁻¹ * ‖x - y'‖ ^ 2 := by rw [hinner]
                    _ = ‖x - y'‖ := by field_simp [hne]
                rw [h2u]
                simp only [u, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hxy_ne), one_smul]
                abel
              rw [← hmap]
              exact hW_all (reflOrth u hu)
          have hy_eq : y = (‖y‖ / ‖x‖) • y' := by
            simp only [y', smul_smul]
            have hx_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
            have hy_ne : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy0
            rw [show ‖y‖ / ‖x‖ * (‖x‖ / ‖y‖) = 1 by field_simp [hx_ne, hy_ne], one_smul]
          rw [hy_eq]
          exact W.smul_mem _ hy'_mem
  · -- Backward direction: Infinite ∧ Irreducible ⇒ Dense.
    rintro ⟨hinf, hirred⟩
    -- Embed `Γ` into `(E →L[ℝ] E)ˣ` and take its closed subgroup closure `G_cl`.
    let Γ_units : Subgroup (E →L[ℝ] E)ˣ := Γ.map (OrthGroup E).toSubgroup.subtype
    let G_cl : ClosedSubgroup (E →L[ℝ] E)ˣ :=
      ⟨Γ_units.topologicalClosure, Γ_units.isClosed_topologicalClosure⟩
    have hΓ_le_O : (Γ_units : Set (E →L[ℝ] E)ˣ) ⊆ (OrthGroup E : Set (E →L[ℝ] E)ˣ) := by
      rintro _ ⟨g, _, rfl⟩; exact g.2
    have hG_le : G_cl ≤ OrthGroup E := by
      intro u hu
      exact closure_minimal hΓ_le_O (OrthGroup E).isClosed' hu
    have hG_inf : Set.Infinite (G_cl : Set (E →L[ℝ] E)ˣ) := by
      have hsub : (Γ_units : Set (E →L[ℝ] E)ˣ) ⊆ (G_cl : Set (E →L[ℝ] E)ˣ) :=
        Subgroup.le_topologicalClosure Γ_units
      have hΓu_inf : Set.Infinite (Γ_units : Set (E →L[ℝ] E)ˣ) :=
        hinf.image (fun a _ b _ h => Subtype.ext h)
      exact hΓu_inf.mono hsub
    -- Step A: `G_cl.lieAlgebra` has a nonzero element.
    obtain ⟨X₀, hX₀_mem, hX₀_ne⟩ := exists_nonzero_mem_lieAlgebra_of_infinite G_cl hG_le hG_inf
    -- Step B & C: Apply `PolyhedralBilliards.LieDensity.lie_density_reflection_subgroup` to `g := G_cl.lieAlgebra` mapped into `E →ₗ[ℝ] E`.
    let toLin : (E →L[ℝ] E) →ₗ[ℝ] (E →ₗ[ℝ] E) :=
      { toFun := ContinuousLinearMap.toLinearMap
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let g : Submodule ℝ (E →ₗ[ℝ] E) := G_cl.lieAlgebra.map toLin
    have hskew : ∀ X ∈ g, PolyhedralBilliards.LieDensity.isSkew X := by
      rintro _ ⟨X, hX, rfl⟩
      exact isSkew_of_mem_orthLieAlgebra fun t => hG_le (hX t)
    have hlie : ∀ X ∈ g, ∀ Y ∈ g, X.comp Y - Y.comp X ∈ g := by
      rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩
      exact ⟨X * Y - Y * X, ClosedSubgroup.commutator_mem_lieAlgebra hX hY, rfl⟩
    have had : ∀ u ∈ S, ∀ X ∈ g,
        (PolyhedralBilliards.LieDensity.refl u).comp (X.comp (PolyhedralBilliards.LieDensity.refl u)) ∈ g := by
      rintro u hu _ ⟨X, hX, rfl⟩
      let ru : (E →L[ℝ] E)ˣ := (reflOrth u (hS u hu)).1
      have hru_mem : ru ∈ G_cl := by
        have h1 : reflOrth u (hS u hu) ∈ Γ := Subgroup.subset_closure ⟨u, hu, rfl⟩
        have h2 : ru ∈ Γ_units := ⟨reflOrth u (hS u hu), h1, rfl⟩
        exact Subgroup.le_topologicalClosure Γ_units h2
      have hconj : ((ru : E →L[ℝ] E) * X * (↑ru⁻¹ : E →L[ℝ] E)) ∈ G_cl.lieAlgebra :=
        ClosedSubgroup.units_conj_mem_lieAlgebra hru_mem hX
      refine ⟨(ru : E →L[ℝ] E) * X * (↑ru⁻¹ : E →L[ℝ] E), hconj, ?_⟩
      ext w
      have hval : (ru : E →L[ℝ] E) = reflCLM u := rfl
      have hinv : (↑ru⁻¹ : E →L[ℝ] E) = reflCLM u := rfl
      change (((ru : E →L[ℝ] E) * X * (↑ru⁻¹ : E →L[ℝ] E)) w) =
        PolyhedralBilliards.LieDensity.refl u (X (PolyhedralBilliards.LieDensity.refl u w))
      rw [hval, hinv]
      change reflCLM u (X (reflCLM u w)) = PolyhedralBilliards.LieDensity.refl u (X (PolyhedralBilliards.LieDensity.refl u w))
      simp [reflCLM_apply, PolyhedralBilliards.LieDensity.refl_apply]
    have hirred_S : ∀ W : Submodule ℝ E,
        (∀ u ∈ S, ∀ w ∈ W, PolyhedralBilliards.LieDensity.refl u w ∈ W) → W = ⊥ ∨ W = ⊤ := by
      intro W hW
      apply hirred W
      intro h hh
      refine Subgroup.closure_induction
        (p := fun h _ => ∀ w ∈ W, orthApply h w ∈ W)
        ?_ ?_ ?_ ?_ hh
      · rintro _ ⟨u, hu, rfl⟩ w hw
        simpa [orthApply, reflOrth, reflCLM_apply, PolyhedralBilliards.LieDensity.refl_apply] using hW u hu w hw
      · intro w hw; exact hw
      · intro a b _ _ ha hb w hw; exact ha _ (hb w hw)
      · intro a _ ha w hw
        -- Since `W` is finite-dimensional and `a` is an injective linear map preserving `W`, `a⁻¹` preserves `W`.
        let fa : W →ₗ[ℝ] W :=
          { toFun := fun v => ⟨orthApply a v.1, ha v.1 v.2⟩
            map_add' := fun u v => Subtype.ext (a.1.val.map_add u.1 v.1)
            map_smul' := fun c v => Subtype.ext (a.1.val.map_smul c v.1) }
        have hinj : Function.Injective fa := by
          intro u v huv
          have h1 : orthApply a u.1 = orthApply a v.1 := congrArg Subtype.val huv
          have h2 : orthApply a⁻¹ (orthApply a u.1) = orthApply a⁻¹ (orthApply a v.1) :=
            congrArg (orthApply a⁻¹) h1
          have hcancel : ∀ z, orthApply a⁻¹ (orthApply a z) = z := fun z => by
            change (a.1⁻¹ * a.1).val z = z; simp
          rw [hcancel, hcancel] at h2
          exact Subtype.ext h2
        have hsurj : Function.Surjective fa := LinearMap.injective_iff_surjective.mp hinj
        obtain ⟨v, hv⟩ := hsurj ⟨w, hw⟩
        have hv' : orthApply a v.1 = w := congrArg Subtype.val hv
        have : orthApply a⁻¹ w = v.1 := by
          rw [← hv']; change (a.1⁻¹ * a.1).val v.1 = v.1; simp
        rw [this]
        exact v.2
    have hne_g : ∃ X ∈ g, X ≠ 0 :=
      ⟨X₀.toLinearMap, ⟨X₀, hX₀_mem, rfl⟩, fun h => hX₀_ne (ContinuousLinearMap.ext fun w => LinearMap.congr_fun h w)⟩
    have h_all_skew : ∀ X : E →L[ℝ] E, PolyhedralBilliards.LieDensity.isSkew X.toLinearMap → X ∈ G_cl.lieAlgebra := by
      intro X hXskew
      have hmem := PolyhedralBilliards.LieDensity.lie_density_reflection_subgroup hdim S hS hirred_S g hskew hlie had hne_g X.toLinearMap hXskew
      obtain ⟨Y, hY, hYX⟩ := hmem
      have heq : Y = X := ContinuousLinearMap.ext fun w => LinearMap.congr_fun hYX w
      exact heq ▸ hY
    -- Step D: `SO(E) ≤ G_cl`.
    have hSO_le : ∀ h : OrthGroup E, h ∈ SpecialOrthGroup E → h.1 ∈ G_cl :=
      specialOrthGroup_le_of_exp_skew G_cl fun X hX =>
        ClosedSubgroup.expUnit_mem_of_mem_lieAlgebra (h_all_skew X hX)
    -- Step E: `S` is nonempty (from irreducibility + `dim E ≥ 2`), so `G_cl` contains a reflection (det `-1`), hence `O(E) ≤ G_cl`!
    have hS_ne : S.Nonempty := by
      by_contra hSe
      rw [Set.not_nonempty_iff_eq_empty] at hSe
      let b := stdOrthonormalBasis ℝ E
      let v : E := b ⟨0, by omega⟩
      have hv_ne : v ≠ 0 := by
        intro h0; have h1 := b.orthonormal.1 ⟨0, by omega⟩; change ‖v‖ = 1 at h1; rw [h0, norm_zero] at h1; norm_num at h1
      rcases hirred_S (ℝ ∙ v) (fun u hu => by rw [hSe] at hu; exact hu.elim) with hbot | htop
      · have hv_bot : v ∈ (⊥ : Submodule ℝ E) := hbot ▸ Submodule.subset_span (Set.mem_singleton v)
        rw [Submodule.mem_bot] at hv_bot
        exact hv_ne hv_bot
      · have hfr : Module.finrank ℝ (ℝ ∙ v) = 1 := finrank_span_singleton hv_ne
        rw [htop, finrank_top] at hfr; omega
    obtain ⟨u₀, hu₀S⟩ := hS_ne
    have hru₀_mem : (reflOrth u₀ (hS u₀ hu₀S)).1 ∈ G_cl :=
      Subgroup.le_topologicalClosure Γ_units ⟨reflOrth u₀ (hS u₀ hu₀S), Subgroup.subset_closure ⟨u₀, hu₀S, rfl⟩, rfl⟩
    have hO_le : ∀ h : OrthGroup E, h.1 ∈ G_cl := by
      intro h
      rcases orthDet_eq_pos_or_neg_one h with h1 | hm1
      · exact hSO_le h h1
      · have hdet_prod : orthDet (reflOrth u₀ (hS u₀ hu₀S) * h) = 1 := by
          change LinearMap.det ((reflOrth u₀ (hS u₀ hu₀S)).1.val.toLinearMap.comp h.1.val.toLinearMap) = 1
          rw [LinearMap.det_comp]
          have hd1 : LinearMap.det (reflOrth u₀ (hS u₀ hu₀S)).1.val.toLinearMap = -1 := orthDet_reflOrth (hS u₀ hu₀S)
          have hd2 : LinearMap.det h.1.val.toLinearMap = -1 := hm1
          rw [hd1, hd2]; norm_num
        have hprod_mem : (reflOrth u₀ (hS u₀ hu₀S) * h).1 ∈ G_cl := hSO_le _ hdet_prod
        have heq : h = reflOrth u₀ (hS u₀ hu₀S) * (reflOrth u₀ (hS u₀ hu₀S) * h) := by
          rw [← mul_assoc, reflOrth_mul_self (hS u₀ hu₀S), one_mul]
        rw [heq]
        exact G_cl.mul_mem hru₀_mem hprod_mem
    -- Finally transfer `hO_le` to `Dense (Γ : Set (OrthGroup E))`!
    intro h
    have hcl_u : h.1 ∈ closure (Γ_units : Set (E →L[ℝ] E)ˣ) := hO_le h
    have hsub_ind : Topology.IsInducing (Subtype.val : OrthGroup E → (E →L[ℝ] E)ˣ) :=
      Topology.IsInducing.subtypeVal
    rw [hsub_ind.closure_eq_preimage_closure_image]
    have himg : (Subtype.val '' (Γ : Set (OrthGroup E))) = (Γ_units : Set (E →L[ℝ] E)ˣ) := by
      ext u
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩
      · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩
    change h.1 ∈ closure (Subtype.val '' (Γ : Set (OrthGroup E)))
    rw [himg]
    exact hcl_u

end OrthGroupProps

end PolyhedralBilliards

end
