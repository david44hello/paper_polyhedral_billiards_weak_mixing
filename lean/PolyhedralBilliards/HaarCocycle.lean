-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.Defs
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Section 5.1: Haar Cocycle Rigidity (Lemma 5.1) & Spectral Weak-Mixing Criterion (Lemma 5.2)

This file formalizes Section 5.1:
* Probability and rotation-invariance of `sphereProbMeasure d`.
* Compactness of `OrthGroup (EuclideanVec d)` and closed subgroups `G ≤ O(ℝ^d)`.
* The affine Euclidean group `AffOrth d` (`O(ℝ^d) ⋉ ℝ^d`).
* `lemma_5_1_haar_cocycle` (Lemma 5.1): Haar averaging cocycle rigidity on `O(ℝ^d) ⋉ ℝ^d`.
* `lemma_5_2_wm_spectral` (Lemma 5.2): Spectral characterization of weak mixing for
  strongly continuous measure-preserving flows.
-/

@[expose] public section

namespace PolyhedralBilliards

open scoped BigOperators InnerProductSpace ENNReal NNReal ComplexConjugate Topology Pointwise
open MeasureTheory Set Metric Filter

/-! ## Part 1: Sphere Measure, Rotation Invariance, Compactness of `O(ℝ^d)`, and Lemma 5.1 -/

section BasicOrthLemmas

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

@[simp]
lemma haar_orthApply_one (x : E) : orthApply (1 : OrthGroup E) x = x := rfl

@[simp]
lemma haar_orthApply_mul (g h : OrthGroup E) (x : E) :
    orthApply (g * h) x = orthApply g (orthApply h x) := rfl

@[simp]
lemma haar_orthApply_inv_apply (g : OrthGroup E) (x : E) :
    orthApply g⁻¹ (orthApply g x) = x := by
  change (g.1⁻¹ * g.1).val x = x
  simp

@[simp]
lemma haar_orthApply_apply_inv (g : OrthGroup E) (x : E) :
    orthApply g (orthApply g⁻¹ x) = x := by
  change (g.1 * g.1⁻¹).val x = x
  simp

@[simp]
lemma orthApply_add (g : OrthGroup E) (x y : E) :
    orthApply g (x + y) = orthApply g x + orthApply g y :=
  g.1.val.map_add x y

@[simp]
lemma orthApply_sub (g : OrthGroup E) (x y : E) :
    orthApply g (x - y) = orthApply g x - orthApply g y :=
  g.1.val.map_sub x y

@[simp]
lemma orthApply_neg (g : OrthGroup E) (x : E) :
    orthApply g (-x) = -orthApply g x :=
  g.1.val.map_neg x

@[simp]
lemma orthApply_zero (g : OrthGroup E) :
    orthApply g 0 = 0 :=
  g.1.val.map_zero

@[simp]
lemma orthApply_smul (g : OrthGroup E) (r : ℝ) (x : E) :
    orthApply g (r • x) = r • orthApply g x :=
  g.1.val.map_smul r x

@[simp]
lemma haar_orthApply_norm (g : OrthGroup E) (x : E) :
    ‖orthApply g x‖ = ‖x‖ :=
  g.2 x

lemma haar_orthApply_inner (g : OrthGroup E) (x y : E) :
    ⟪orthApply g x, orthApply g y⟫_ℝ = ⟪x, y⟫_ℝ :=
  (orthToLinearIsometryEquiv g).inner_map_map x y

lemma orthApply_inner_left (g : OrthGroup E) (x y : E) :
    ⟪orthApply g x, y⟫_ℝ = ⟪x, orthApply g⁻¹ y⟫_ℝ := by
  rw [← haar_orthApply_inner g x (orthApply g⁻¹ y), haar_orthApply_apply_inv]

lemma orthApply_inner_right (g : OrthGroup E) (x y : E) :
    ⟪x, orthApply g y⟫_ℝ = ⟪orthApply g⁻¹ x, y⟫_ℝ := by
  rw [← haar_orthApply_inner g (orthApply g⁻¹ x) y, haar_orthApply_apply_inv]

@[simp]
lemma orthSphereMap_one (v : Metric.sphere (0 : E) 1) :
    orthSphereMap (1 : OrthGroup E) v = v := by
  ext; exact haar_orthApply_one v.1

@[simp]
lemma orthSphereMap_mul (g h : OrthGroup E) (v : Metric.sphere (0 : E) 1) :
    orthSphereMap (g * h) v = orthSphereMap g (orthSphereMap h v) := by
  ext; exact haar_orthApply_mul g h v.1

@[simp]
lemma orthSphereMap_inv_apply (g : OrthGroup E) (v : Metric.sphere (0 : E) 1) :
    orthSphereMap g⁻¹ (orthSphereMap g v) = v := by
  ext; exact haar_orthApply_inv_apply g v.1

@[simp]
lemma orthSphereMap_apply_inv (g : OrthGroup E) (v : Metric.sphere (0 : E) 1) :
    orthSphereMap g (orthSphereMap g⁻¹ v) = v := by
  ext; exact haar_orthApply_apply_inv g v.1

lemma continuous_orthApply :
    Continuous (fun p : OrthGroup E × E => orthApply p.1 p.2) := by
  have h1 : Continuous (fun g : OrthGroup E => g.1.val) :=
    Units.continuous_val.comp continuous_subtypeVal
  exact isBoundedBilinearMap_apply.continuous.comp (h1.prodMap continuous_id)

lemma continuous_orthSphereMap_uncurry :
    Continuous (fun p : OrthGroup E × Metric.sphere (0 : E) 1 => orthSphereMap p.1 p.2) := by
  refine Continuous.subtype_mk ?_ _
  exact continuous_orthApply.comp (continuous_id.prodMap continuous_subtypeVal)

lemma haar_continuous_orthSphereMap (g : OrthGroup E) : Continuous (orthSphereMap g) :=
  continuous_orthSphereMap_uncurry.comp (continuous_const.prodMk continuous_id)

/-- `orthSphereMap g` bundled as a homeomorphism of the unit sphere. -/
noncomputable def orthSphereHomeomorph (g : OrthGroup E) :
    Metric.sphere (0 : E) 1 ≃ₜ Metric.sphere (0 : E) 1 where
  toFun := orthSphereMap g
  invFun := orthSphereMap g⁻¹
  left_inv := orthSphereMap_inv_apply g
  right_inv := orthSphereMap_apply_inv g
  continuous_toFun := haar_continuous_orthSphereMap g
  continuous_invFun := haar_continuous_orthSphereMap g⁻¹

/-- `O(E)` acts transitively on the unit sphere `S(E)`. -/
lemma orthGroup_actsTransitivelyOnSphere :
    ActsTransitivelyOnSphere (⊤ : Subgroup (OrthGroup E)) := by
  intro v w
  by_cases hvw : v.1 = w.1
  · exact ⟨1, trivial, by simp [hvw]⟩
  · have hsub : v.1 - w.1 ≠ 0 := sub_ne_zero.mpr hvw
    have hnorm_pos : 0 < ‖v.1 - w.1‖ := norm_pos_iff.mpr hsub
    set u : E := ‖v.1 - w.1‖⁻¹ • (v.1 - w.1)
    have hu : ‖u‖ = 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
    refine ⟨reflOrth u hu, trivial, ?_⟩
    change reflCLM u v.1 = w.1
    rw [reflCLM_apply]
    have hv1 : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
    have hw1 : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
    have hinner : 2 * ⟪v.1 - w.1, v.1⟫_ℝ = ‖v.1 - w.1‖ ^ 2 := by
      rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq, hv1, hw1]
      rw [real_inner_comm w.1 v.1]
      ring
    have h2u : 2 * ⟪u, v.1⟫_ℝ = ‖v.1 - w.1‖ := by
      rw [show u = ‖v.1 - w.1‖⁻¹ • (v.1 - w.1) from rfl, inner_smul_left]
      simp only [RCLike.conj_to_real]
      have : 2 * (‖v.1 - w.1‖⁻¹ * ⟪v.1 - w.1, v.1⟫_ℝ) =
          ‖v.1 - w.1‖⁻¹ * (2 * ⟪v.1 - w.1, v.1⟫_ℝ) := by ring
      rw [this, hinner, sq, inv_mul_cancel_left₀ hnorm_pos.ne']
    rw [h2u]
    simp only [u, smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul, sub_sub_cancel]

end BasicOrthLemmas

/-! ### 1.1 Probability Measure and Rotation Invariance of `sphereProbMeasure d` -/

instance nontrivial_euclideanVec (d : ℕ) [NeZero d] : Nontrivial (EuclideanVec d) := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  refine ⟨⟨stdBasisVec ⟨0, hd⟩, 0, ?_⟩⟩
  intro h
  have h1 : (stdBasisVec ⟨0, hd⟩ : EuclideanVec d) ⟨0, hd⟩ = 1 := by
    simp [stdBasisVec]
  rw [h] at h1
  simp at h1

instance sphereProbMeasure_isProbability (d : ℕ) [NeZero d] :
    IsProbabilityMeasure (sphereProbMeasure d) := by
  refine ⟨?_⟩
  rw [sphereProbMeasure, smul_apply, smul_eq_mul]
  have hne0 : (volume : Measure (EuclideanVec d)).toSphere Set.univ ≠ 0 := by
    rw [Measure.measure_univ_ne_zero]
    exact Measure.toSphere_ne_zero (μ := (volume : Measure (EuclideanVec d)))
  have hnetop : (volume : Measure (EuclideanVec d)).toSphere Set.univ ≠ ⊤ :=
    measure_ne_top _ _
  exact ENNReal.inv_mul_cancel hne0 hnetop

lemma measurePreserving_orthSphereMap_toSphere {d : ℕ} (g : OrthGroup (EuclideanVec d)) :
    MeasurePreserving (orthSphereMap g)
      (volume : Measure (EuclideanVec d)).toSphere
      (volume : Measure (EuclideanVec d)).toSphere := by
  refine ⟨(haar_continuous_orthSphereMap g).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (haar_continuous_orthSphereMap g).measurable hs]
  rw [Measure.toSphere_apply' _ ((haar_continuous_orthSphereMap g).measurable hs)]
  rw [Measure.toSphere_apply' _ hs]
  congr 1
  have hset :
      Ioo (0 : ℝ) 1 • (Subtype.val '' (orthSphereMap g ⁻¹' s)) =
      (orthToLinearIsometryEquiv g) ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
    ext x
    simp only [Set.mem_smul, Set.mem_image, Set.mem_preimage, Set.mem_Ioo, Subtype.exists]
    constructor
    · rintro ⟨r, hr, y, ⟨v, hv1, hv2, rfl⟩, rfl⟩
      refine ⟨r, hr, (orthSphereMap g ⟨v, hv1⟩).1, ⟨_, (orthSphereMap g ⟨v, hv1⟩).2, hv2, rfl⟩, ?_⟩
      change r • orthApply g v = orthApply g (r • v)
      rw [orthApply_smul]
    · rintro ⟨r, hr, y, ⟨w, hw1, hw2, rfl⟩, hxy⟩
      refine ⟨r, hr, (orthSphereMap g⁻¹ ⟨w, hw1⟩).1,
        ⟨_, (orthSphereMap g⁻¹ ⟨w, hw1⟩).2, ?_, rfl⟩, ?_⟩
      · change orthSphereMap g (orthSphereMap g⁻¹ ⟨w, hw1⟩) ∈ s
        rwa [orthSphereMap_apply_inv]
      · change r • orthApply g⁻¹ w = x
        have hxy' : r • w = orthApply g x := hxy
        have := congrArg (orthApply g⁻¹) hxy'
        simp only [orthApply_smul, haar_orthApply_inv_apply] at this
        exact this
  rw [hset]
  exact (orthToLinearIsometryEquiv g).measurePreserving.measure_preimage_emb
    (orthToLinearIsometryEquiv g).toHomeomorph.measurableEmbedding _

theorem haar_measurePreserving_orthSphereMap {d : ℕ} (g : OrthGroup (EuclideanVec d)) :
    MeasurePreserving (orthSphereMap g) (sphereProbMeasure d) (sphereProbMeasure d) := by
  refine ⟨(haar_continuous_orthSphereMap g).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (haar_continuous_orthSphereMap g).measurable hs,
    sphereProbMeasure, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    (measurePreserving_orthSphereMap_toSphere g).measure_preimage hs.nullMeasurableSet]

/-! ### 1.2 Topological Group, Second Countability, and Compactness of `OrthGroup (EuclideanVec d)` -/

instance isTopologicalGroup_orthGroup (d : ℕ) :
    IsTopologicalGroup (OrthGroup (EuclideanVec d)) :=
  inferInstanceAs (IsTopologicalGroup (OrthGroup (EuclideanVec d)).toSubgroup)

instance secondCountableTopology_orthGroup (d : ℕ) :
    SecondCountableTopology (OrthGroup (EuclideanVec d)) := by
  let E := EuclideanVec d
  let emb : OrthGroup E → (E →L[ℝ] E) × (E →L[ℝ] E)ᵐᵒᵖ :=
    fun g => Units.embedProduct (E →L[ℝ] E) g.1
  have hemb : Topology.IsInducing emb :=
    (Units.isEmbedding_embedProduct (M := E →L[ℝ] E)).isInducing.comp
      Topology.IsInducing.subtypeVal
  exact hemb.secondCountableTopology

instance haar_compactSpace_orthGroup (d : ℕ) :
    CompactSpace (OrthGroup (EuclideanVec d)) := by
  let E := EuclideanVec d
  let emb : OrthGroup E → (E →L[ℝ] E) × (E →L[ℝ] E)ᵐᵒᵖ :=
    fun g => Units.embedProduct (E →L[ℝ] E) g.1
  have hemb : Topology.IsInducing emb :=
    (Units.isEmbedding_embedProduct (M := E →L[ℝ] E)).isInducing.comp
      Topology.IsInducing.subtypeVal
  rw [← isCompact_univ_iff, hemb.isCompact_iff, Set.image_univ]
  have hclosed : IsClosed (Set.range emb) := by
    have hEq : Set.range emb =
        { p : (E →L[ℝ] E) × (E →L[ℝ] E)ᵐᵒᵖ | p.1 * MulOpposite.unop p.2 = 1 } ∩
        ({ p : (E →L[ℝ] E) × (E →L[ℝ] E)ᵐᵒᵖ | MulOpposite.unop p.2 * p.1 = 1 } ∩
          ⋂ x : E, { p : (E →L[ℝ] E) × (E →L[ℝ] E)ᵐᵒᵖ | ‖p.1 x‖ = ‖x‖ }) := by
      ext ⟨A, B⟩
      simp only [Set.mem_range, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
        emb, Units.embedProduct_apply]
      constructor
      · rintro ⟨g, h⟩
        have h1 : g.1.val = A := congrArg Prod.fst h
        have h2 : MulOpposite.op g.1.inv = B := congrArg Prod.snd h
        have h2' : g.1.inv = MulOpposite.unop B := by rw [← h2]; rfl
        refine ⟨?_, ?_, ?_⟩
        · rw [← h1, ← h2']; exact g.1.val_inv
        · rw [← h1, ← h2']; exact g.1.inv_val
        · intro x; rw [← h1]; exact g.2 x
      · rintro ⟨hAB, hBA, hnorm⟩
        refine ⟨⟨⟨A, MulOpposite.unop B, hAB, hBA⟩, hnorm⟩, ?_⟩
        ext <;> simp
    rw [hEq]
    refine (isClosed_eq (continuous_fst.mul (MulOpposite.continuous_unop.comp continuous_snd))
      continuous_const).inter ?_
    refine (isClosed_eq ((MulOpposite.continuous_unop.comp continuous_snd).mul continuous_fst)
      continuous_const).inter ?_
    refine isClosed_iInter fun x => isClosed_eq ?_ continuous_const
    exact continuous_norm.comp ((ContinuousLinearMap.apply ℝ E x).continuous.comp continuous_fst)
  have hbounded : Bornology.IsBounded (Set.range emb) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, ?_⟩
    rintro _ ⟨g, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    change max ‖g.1.val‖ ‖MulOpposite.op g.1.inv‖ ≤ 1
    rw [max_le_iff]
    constructor
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
      rw [one_mul]; exact (g.2 x).le
    · rw [MulOpposite.norm_op]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
      rw [one_mul]
      exact (g⁻¹.2 x).le
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbounded

lemma compactSpace_closedSubgroup_orthGroup {d : ℕ}
    (G : Subgroup (OrthGroup (EuclideanVec d))) (hG : IsClosed (G : Set (OrthGroup (EuclideanVec d)))) :
    CompactSpace G :=
  isCompact_iff_compactSpace.mp hG.isCompact

/-! ### 1.3 Strong Continuity of the Orthogonal Action on `L^2(S^{d-1}, σ)` -/

/-- Orthogonal rotation operator `(T_g f)(v) = f(g⁻¹ v)` on `L^2(S^{d-1}, σ)`. -/
noncomputable def orthSphereOp {d : ℕ} (g : OrthGroup (EuclideanVec d)) :
    Lp ℂ 2 (sphereProbMeasure d) →ₗᵢ[ℂ] Lp ℂ 2 (sphereProbMeasure d) where
  toFun := Lp.compMeasurePreserving (orthSphereMap g⁻¹) (haar_measurePreserving_orthSphereMap g⁻¹)
  map_add' f₁ f₂ :=
    (Lp.compMeasurePreserving (orthSphereMap g⁻¹) (haar_measurePreserving_orthSphereMap g⁻¹)).map_add f₁ f₂
  map_smul' a f := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (a • f) (haar_measurePreserving_orthSphereMap g⁻¹),
      Lp.coeFn_smul a (Lp.compMeasurePreserving (orthSphereMap g⁻¹) (haar_measurePreserving_orthSphereMap g⁻¹) f),
      (haar_measurePreserving_orthSphereMap g⁻¹).quasiMeasurePreserving.ae (Lp.coeFn_smul a f),
      Lp.coeFn_compMeasurePreserving f (haar_measurePreserving_orthSphereMap g⁻¹)] with v h1 h2 h3 h4
    simp only [RingHom.id_apply, Pi.smul_apply, Function.comp_apply] at h1 h2 h3 h4 ⊢
    rw [h1, h2, h3, h4]
  norm_map' f := Lp.norm_compMeasurePreserving f (haar_measurePreserving_orthSphereMap g⁻¹)

lemma coeFn_orthSphereOp {d : ℕ} (g : OrthGroup (EuclideanVec d))
    (f : Lp ℂ 2 (sphereProbMeasure d)) :
    (orthSphereOp g f : Metric.sphere (0 : EuclideanVec d) 1 → ℂ) =ᵐ[sphereProbMeasure d]
      fun v => f (orthSphereMap g⁻¹ v) :=
  Lp.coeFn_compMeasurePreserving f (haar_measurePreserving_orthSphereMap g⁻¹)

lemma orthSphereOp_one {d : ℕ} (f : Lp ℂ 2 (sphereProbMeasure d)) :
    orthSphereOp (1 : OrthGroup (EuclideanVec d)) f = f := by
  apply Lp.ext
  filter_upwards [coeFn_orthSphereOp 1 f] with v hv
  simpa using hv

lemma orthSphereOp_mul {d : ℕ} (g h : OrthGroup (EuclideanVec d))
    (f : Lp ℂ 2 (sphereProbMeasure d)) :
    orthSphereOp (g * h) f = orthSphereOp g (orthSphereOp h f) := by
  apply Lp.ext
  filter_upwards [coeFn_orthSphereOp (g * h) f,
    coeFn_orthSphereOp g (orthSphereOp h f),
    (haar_measurePreserving_orthSphereMap g⁻¹).quasiMeasurePreserving.ae (coeFn_orthSphereOp h f)] with v h1 h2 h3
  rw [h1, h2, h3]
  simp [mul_inv_rev, orthSphereMap_mul]

/-- Strong continuity: for any `f ∈ L^2(S^{d-1}, σ)`, `g ↦ orthSphereOp g f` is continuous on `O(ℝ^d)`. -/
lemma continuous_orthSphereOp {d : ℕ} [NeZero d] (f : Lp ℂ 2 (sphereProbMeasure d)) :
    Continuous (fun g : OrthGroup (EuclideanVec d) => orthSphereOp g f) := by
  let S := Metric.sphere (0 : EuclideanVec d) 1
  let mapC : OrthGroup (EuclideanVec d) → C(S, S) :=
    fun g => ⟨orthSphereMap g⁻¹, haar_continuous_orthSphereMap g⁻¹⟩
  have hmapC : Continuous mapC :=
    ContinuousMap.continuous_of_continuous_uncurry mapC
      (continuous_orthSphereMap_uncurry.comp (continuous_inv.prodMap continuous_id))
  exact (continuous_const (y := f)).compMeasurePreservingLp hmapC
    (fun g => haar_measurePreserving_orthSphereMap g⁻¹) (by norm_num)

/-! ### 1.4 Affine Euclidean Group `AffOrth d` (`O(ℝ^d) ⋉ ℝ^d`) -/

/-- The affine Euclidean group `O(ℝ^d) ⋉ ℝ^d` acting on `ℝ^d` by `x ↦ R x + t`. -/
@[ext]
structure AffOrth (d : ℕ) where
  rot : OrthGroup (EuclideanVec d)
  trans : EuclideanVec d

noncomputable instance (d : ℕ) : Group (AffOrth d) where
  one := ⟨1, 0⟩
  mul a b := ⟨a.rot * b.rot, orthApply a.rot b.trans + a.trans⟩
  inv a := ⟨a.rot⁻¹, -(orthApply a.rot⁻¹ a.trans)⟩
  mul_assoc a b c := by
    apply AffOrth.ext
    · exact mul_assoc a.rot b.rot c.rot
    · change orthApply (a.rot * b.rot) c.trans + (orthApply a.rot b.trans + a.trans) =
        orthApply a.rot (orthApply b.rot c.trans + b.trans) + a.trans
      simp only [haar_orthApply_mul, orthApply_add]
      abel
  one_mul a := by
    apply AffOrth.ext
    · exact one_mul a.rot
    · change orthApply 1 a.trans + 0 = a.trans
      simp
  mul_one a := by
    apply AffOrth.ext
    · exact mul_one a.rot
    · change orthApply a.rot 0 + a.trans = a.trans
      simp
  inv_mul_cancel a := by
    apply AffOrth.ext
    · exact inv_mul_cancel a.rot
    · change orthApply a.rot⁻¹ a.trans + -(orthApply a.rot⁻¹ a.trans) = 0
      simp

/-- Linear part projection `O(ℝ^d) ⋉ ℝ^d →* O(ℝ^d)`. -/
def AffOrth.linearProj (d : ℕ) : AffOrth d →* OrthGroup (EuclideanVec d) where
  toFun := AffOrth.rot
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Linear projection subgroup `Γ ≤ O(ℝ^d)` of an affine subgroup `Γ̃ ⊆ O(ℝ^d) × ℝ^d`. -/
def affineLinearProj {d : ℕ}
    (Γtilde : Set (OrthGroup (EuclideanVec d) × EuclideanVec d))
    (h_one : ((1 : OrthGroup (EuclideanVec d)), (0 : EuclideanVec d)) ∈ Γtilde)
    (h_mul : ∀ p ∈ Γtilde, ∀ q ∈ Γtilde,
      (p.1 * q.1, orthApply p.1 q.2 + p.2) ∈ Γtilde)
    (h_inv : ∀ p ∈ Γtilde,
      (p.1⁻¹, -(orthApply p.1⁻¹ p.2)) ∈ Γtilde) :
    Subgroup (OrthGroup (EuclideanVec d)) where
  carrier := { R | ∃ t : EuclideanVec d, (R, t) ∈ Γtilde }
  one_mem' := ⟨0, h_one⟩
  mul_mem' := fun {a _b} ⟨ta, ha⟩ ⟨tb, hb⟩ => ⟨orthApply a tb + ta, h_mul _ ha _ hb⟩
  inv_mem' := fun {a} ⟨ta, ha⟩ => ⟨-(orthApply a⁻¹ ta), h_inv _ ha⟩

/-! ### 1.5 Coordinate Pushforward Absolute Continuity and `ψ_E` Estimates -/

/-- For `d ≥ 2`, the pushforward of `sphereProbMeasure d` along the first coordinate
    `w ↦ w.1 0` is absolutely continuous with respect to Lebesgue measure on `ℝ`. -/
lemma sphereProbMeasure_map_coord0_absolutelyContinuous {d : ℕ} (hd : 2 ≤ d) :
    Measure.map (fun w : Metric.sphere (0 : EuclideanVec d) 1 => w.1 ⟨0, by omega⟩)
      (sphereProbMeasure d) ≪ (volume : Measure ℝ) := by
  have : NeZero d := ⟨by omega⟩
  set i0 : Fin d := ⟨0, by omega⟩
  have hmeas_coord : Measurable (fun w : Metric.sphere (0 : EuclideanVec d) 1 => w.1 i0) :=
    (EuclideanSpace.proj i0).continuous.measurable.comp continuous_subtypeVal.measurable
  refine Measure.AbsolutelyContinuous.mk fun N hNm hN0 => ?_
  rw [Measure.map_apply hmeas_coord hNm, sphereProbMeasure, smul_apply, smul_eq_mul]
  suffices h0 : (volume : Measure (EuclideanVec d)).toSphere
      ((fun w : Metric.sphere (0 : EuclideanVec d) 1 => w.1 i0) ⁻¹' N) = 0 by
    simp [h0]
  rw [Measure.toSphere_apply' _ (hmeas_coord hNm)]
  suffices hv : (volume : Measure (EuclideanVec d))
      (Ioo (0 : ℝ) 1 • (Subtype.val '' ((fun w : Metric.sphere (0 : EuclideanVec d) 1 => w.1 i0) ⁻¹' N))) = 0 by
    simp [hv]
  set S : Set (EuclideanVec d) := { x | x ≠ 0 ∧ x i0 / ‖x‖ ∈ N }
  have hsub :
      Ioo (0 : ℝ) 1 • (Subtype.val '' ((fun w : Metric.sphere (0 : EuclideanVec d) 1 => w.1 i0) ⁻¹' N)) ⊆ S := by
    rintro x ⟨r, hr, y, ⟨w, hwN, rfl⟩, rfl⟩
    have hw1 : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
    have hrpos : 0 < r := hr.1
    refine ⟨?_, ?_⟩
    · intro h0
      dsimp only at h0
      have : ‖r • w.1‖ = 0 := by rw [h0, norm_zero]
      rw [norm_smul, Real.norm_of_nonneg hrpos.le, hw1, mul_one] at this
      linarith
    · simp only [PiLp.smul_apply, smul_eq_mul, norm_smul, Real.norm_of_nonneg hrpos.le, hw1,
        mul_one, mul_div_cancel_left₀ _ hrpos.ne']
      exact hwN
  refine measure_mono_null hsub ?_
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = m + 1 := ⟨d - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  let e1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1))
  let e2 := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (0 : Fin (m + 1))
  let Φ := (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0)
  have hcomp : MeasurePreserving Φ
      (volume : Measure (EuclideanVec (m + 1)))
      ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) :=
    e2.comp e1
  have hS_meas : MeasurableSet S := by
    have h1 : MeasurableSet ({ x : EuclideanVec (m + 1) | x ≠ 0 }) :=
      (isClosed_singleton (x := (0 : EuclideanVec (m + 1)))).isOpen_compl.measurableSet
    have h2 : Measurable (fun x : EuclideanVec (m + 1) => x (⟨0, by omega⟩ : Fin (m + 1)) / ‖x‖) :=
      ((EuclideanSpace.proj (⟨0, by omega⟩ : Fin (m + 1))).continuous.measurable).div
        continuous_norm.measurable
    exact h1.inter (h2 hNm)
  have hvol_eq : (volume : Measure (EuclideanVec (m + 1))) S =
      ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) (Φ.symm ⁻¹' S) := by
    rw [hcomp.symm.measure_preimage hS_meas.nullMeasurableSet]
  rw [hvol_eq, Measure.prod_apply_symm (Φ.symm.measurable hS_meas)]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  have hne0_ae : ∀ᵐ y : Fin m → ℝ ∂volume, y ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [hne0_ae] with y hy
  set a : ℝ := Real.sqrt (∑ j : Fin m, (y j) ^ 2)
  have ha_pos : 0 < a := by
    have hsum_pos : 0 < ∑ j : Fin m, (y j) ^ 2 := by
      have : ∃ j : Fin m, y j ≠ 0 := Function.ne_iff.mp hy
      obtain ⟨j₀, hj₀⟩ := this
      exact Finset.sum_pos' (fun j _ => sq_nonneg (y j)) ⟨j₀, Finset.mem_univ _, by positivity⟩
    exact Real.sqrt_pos.mpr hsum_pos
  set ψ : ℝ → ℝ := fun s => a * s / Real.sqrt (1 - s ^ 2)
  have hslice_sub : ((fun t : ℝ => (t, y)) ⁻¹' (Φ.symm ⁻¹' S)) ⊆ ψ '' (N ∩ Ioo (-1 : ℝ) 1) := by
    intro t ht
    have hnorm_sq : ‖Φ.symm (t, y)‖ ^ 2 = t ^ 2 + a ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have h0 : (Φ.symm (t, y)) (0 : Fin (m + 1)) = t := by
        simp [Φ, MeasurableEquiv.piFinSuccAbove]
      have hsuc : ∀ j : Fin m, (Φ.symm (t, y)) j.succ = y j := by
        intro j
        simp [Φ, MeasurableEquiv.piFinSuccAbove]
      rw [Fin.sum_univ_succ]
      simp only [h0, hsuc, Real.norm_eq_abs, sq_abs]
      congr 1
      rw [Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg (y j))]
    have hnorm_pos : 0 < ‖Φ.symm (t, y)‖ := by
      have : 0 < ‖Φ.symm (t, y)‖ ^ 2 := by rw [hnorm_sq]; positivity
      nlinarith [norm_nonneg (Φ.symm (t, y))]
    have hcoord0 : (Φ.symm (t, y)) ⟨0, by omega⟩ = t := by
      simp [Φ, MeasurableEquiv.piFinSuccAbove]
    set s : ℝ := t / ‖Φ.symm (t, y)‖
    have hsN : s ∈ N := by
      have := ht.2
      rwa [hcoord0] at this
    have hs_sq_lt : s ^ 2 < 1 := by
      rw [div_pow, div_lt_one (by positivity), hnorm_sq]
      linarith [sq_pos_of_pos ha_pos]
    have hs_Ioo : s ∈ Ioo (-1 : ℝ) 1 := by
      rw [mem_Ioo]
      constructor <;> nlinarith
    refine ⟨s, ⟨hsN, hs_Ioo⟩, ?_⟩
    have h1ms : 1 - s ^ 2 = (a / ‖Φ.symm (t, y)‖) ^ 2 := by
      have hne : ‖Φ.symm (t, y)‖ ≠ 0 := hnorm_pos.ne'
      rw [div_pow, div_pow]
      field_simp [hne]
      linarith [hnorm_sq]
    have hsqrt : Real.sqrt (1 - s ^ 2) = a / ‖Φ.symm (t, y)‖ := by
      rw [h1ms, Real.sqrt_sq (div_nonneg ha_pos.le hnorm_pos.le)]
    simp only [ψ, hsqrt, s]
    field_simp [ha_pos.ne', hnorm_pos.ne']
  refine measure_mono_null hslice_sub ?_
  have hdiff : DifferentiableOn ℝ ψ (N ∩ Ioo (-1 : ℝ) 1) := by
    refine (DifferentiableOn.mono ?_ Set.inter_subset_right)
    intro s hs
    have h1ms_pos : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    have hnum : DifferentiableAt ℝ (fun u : ℝ => a * u) s :=
      (differentiableAt_const a).mul differentiableAt_id
    have hden : DifferentiableAt ℝ (fun u : ℝ => Real.sqrt (1 - u ^ 2)) s := by
      have hinner : DifferentiableAt ℝ (fun u : ℝ => 1 - u ^ 2) s :=
        (differentiableAt_const 1).sub (differentiableAt_id.pow 2)
      simp_rw [Real.sqrt_eq_rpow]
      exact hinner.rpow_const (Or.inl h1ms_pos.ne')
    exact (hnum.div hden (Real.sqrt_pos.mpr h1ms_pos).ne').differentiableWithinAt
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hdiff
    (measure_mono_null Set.inter_subset_left hN0)

/-- For `d ≥ 2` and `y ≠ 0`, the union of hyperplane slices `{ v ∈ S^{d-1} | ⟨y, v⟩ ∈ 2π ℤ }`
    has `sphereProbMeasure d`-measure zero. -/
lemma sphereProbMeasure_inner_two_pi_int_eq_zero {d : ℕ} (hd : 2 ≤ d)
    {y : EuclideanVec d} (hy : y ≠ 0) :
    sphereProbMeasure d { v : Metric.sphere (0 : EuclideanVec d) 1 |
      ∃ k : ℤ, ⟪y, v.1⟫_ℝ = 2 * Real.pi * (k : ℝ) } = 0 := by
  have : NeZero d := ⟨by omega⟩
  set i0 : Fin d := ⟨0, by omega⟩
  set e0 : Metric.sphere (0 : EuclideanVec d) 1 :=
    ⟨stdBasisVec i0, by simp [stdBasisVec]⟩
  have hy_norm : 0 < ‖y‖ := norm_pos_iff.mpr hy
  set u : Metric.sphere (0 : EuclideanVec d) 1 :=
    ⟨‖y‖⁻¹ • y, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_norm.le),
        inv_mul_cancel₀ hy_norm.ne']⟩
  obtain ⟨R, -, hR⟩ := orthGroup_actsTransitivelyOnSphere e0 u
  set N : Set ℝ := Set.range (fun k : ℤ => 2 * Real.pi * (k : ℝ) / ‖y‖)
  have hN_meas : MeasurableSet N := (Set.countable_range _).measurableSet
  have hN_zero : (volume : Measure ℝ) N = 0 := (Set.countable_range _).measure_zero volume
  have hpush := sphereProbMeasure_map_coord0_absolutelyContinuous hd hN_zero
  have hmeas_coord : Measurable (fun w : Metric.sphere (0 : EuclideanVec d) 1 => w.1 i0) :=
    (EuclideanSpace.proj i0).continuous.measurable.comp continuous_subtypeVal.measurable
  rw [Measure.map_apply hmeas_coord hN_meas] at hpush
  have hpre_eq :
      { v : Metric.sphere (0 : EuclideanVec d) 1 | ∃ k : ℤ, ⟪y, v.1⟫_ℝ = 2 * Real.pi * (k : ℝ) } =
      orthSphereMap R⁻¹ ⁻¹' ((fun w : Metric.sphere (0 : EuclideanVec d) 1 => w.1 i0) ⁻¹' N) := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_range, N]
    have hinner : ⟪y, v.1⟫_ℝ = ‖y‖ * (orthSphereMap R⁻¹ v).1 i0 := by
      have hy_eq : y = ‖y‖ • orthApply R (stdBasisVec i0) := by
        rw [show orthApply R (stdBasisVec i0) = u.1 from hR]
        simp [u, smul_smul, mul_inv_cancel₀ hy_norm.ne']
      conv_lhs => rw [hy_eq]
      rw [inner_smul_left, orthApply_inner_left]
      simp only [RCLike.conj_to_real]
      congr 1
      change ⟪stdBasisVec i0, (orthSphereMap R⁻¹ v).1⟫_ℝ = (orthSphereMap R⁻¹ v).1 i0
      rw [real_inner_comm]
      simp [stdBasisVec, EuclideanSpace.inner_single_right]
    rw [hinner]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k, by rw [← hk, mul_div_cancel_left₀ _ hy_norm.ne']⟩
    · rintro ⟨k, hk⟩
      exact ⟨k, by rw [← hk, mul_div_cancel₀ _ hy_norm.ne']⟩
  rw [hpre_eq, (haar_measurePreserving_orthSphereMap R⁻¹).measure_preimage (hmeas_coord hN_meas).nullMeasurableSet]
  exact hpush

/-- The energy functional `ψ_E(y) = ∫_{v ∈ E} ‖e^{i ⟨y, v⟩} - 1‖² dσ(v)`. -/
noncomputable def psiE {d : ℕ} (E : Set (Metric.sphere (0 : EuclideanVec d) 1))
    (y : EuclideanVec d) : ℝ :=
  ∫ v in E, ‖Complex.exp (Complex.I * (⟪y, v.1⟫_ℝ : ℂ)) - 1‖ ^ 2 ∂(sphereProbMeasure d)

lemma norm_exp_I_sub_one_sq (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ^ 2 =
      2 - 2 * (Complex.exp (Complex.I * (θ : ℂ))).re := by
  have hexp : Complex.exp (Complex.I * (θ : ℂ)) =
      ⟨Real.cos θ, Real.sin θ⟩ := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero]
      ring
    · simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_one, mul_zero, add_zero, zero_add]
  rw [hexp]
  have hsub : (⟨Real.cos θ, Real.sin θ⟩ : ℂ) - 1 = ⟨Real.cos θ - 1, Real.sin θ⟩ := by
    apply Complex.ext <;> simp
  rw [hsub, Complex.sq_norm, Complex.normSq_mk]
  have hsc := Real.sin_sq_add_cos_sq θ
  nlinarith

lemma norm_exp_I_sub_one_sq_le_four (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ^ 2 ≤ 4 := by
  have h1 : ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ 2 := by
    calc ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖
        ≤ ‖Complex.exp (Complex.I * (θ : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 1 + 1 := by
          rw [mul_comm, Complex.norm_exp_ofReal_mul_I, norm_one]
      _ = 2 := by norm_num
  nlinarith [norm_nonneg (Complex.exp (Complex.I * (θ : ℂ)) - 1)]

lemma continuous_psiE {d : ℕ} [NeZero d] (E : Set (Metric.sphere (0 : EuclideanVec d) 1)) :
    Continuous (psiE E) := by
  refine continuous_of_dominated (μ := (sphereProbMeasure d).restrict E)
    (bound := fun _ => (4 : ℝ)) ?_ ?_ (integrable_const (4 : ℝ)) ?_
  · intro y
    refine Continuous.aestronglyMeasurable ?_
    have h1 : Continuous (fun v : Metric.sphere (0 : EuclideanVec d) 1 =>
        (⟪y, v.1⟫_ℝ : ℂ)) :=
      Complex.continuous_ofReal.comp ((innerSL ℝ y).continuous.comp continuous_subtypeVal)
    exact ((Complex.continuous_exp.comp (continuous_const.mul h1)).sub continuous_const).norm.pow 2
  · intro y
    filter_upwards with v
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact norm_exp_I_sub_one_sq_le_four _
  · filter_upwards with v
    have h1 : Continuous (fun y : EuclideanVec d => (⟪y, v.1⟫_ℝ : ℂ)) :=
      Complex.continuous_ofReal.comp (Continuous.inner continuous_id continuous_const)
    exact ((Complex.continuous_exp.comp (continuous_const.mul h1)).sub continuous_const).norm.pow 2

lemma psiE_nonneg {d : ℕ} (E : Set (Metric.sphere (0 : EuclideanVec d) 1)) (y : EuclideanVec d) :
    0 ≤ psiE E y :=
  integral_nonneg fun _ => sq_nonneg _

lemma psiE_pos_of_ne_zero {d : ℕ} (hd : 2 ≤ d)
    {E : Set (Metric.sphere (0 : EuclideanVec d) 1)} (hEm : MeasurableSet E)
    (hEpos : sphereProbMeasure d E ≠ 0) {y : EuclideanVec d} (hy : y ≠ 0) :
    0 < psiE E y := by
  have : NeZero d := ⟨by omega⟩
  refine lt_of_le_of_ne (psiE_nonneg E y) ?_
  intro hzero
  have hint : Integrable
      (fun v : Metric.sphere (0 : EuclideanVec d) 1 =>
        ‖Complex.exp (Complex.I * (⟪y, v.1⟫_ℝ : ℂ)) - 1‖ ^ 2)
      ((sphereProbMeasure d).restrict E) := by
    refine Integrable.of_bound ?_ 4 (ae_of_all _ fun v => ?_)
    · refine Continuous.aestronglyMeasurable ?_
      have h1 : Continuous (fun v : Metric.sphere (0 : EuclideanVec d) 1 => (⟪y, v.1⟫_ℝ : ℂ)) :=
        Complex.continuous_ofReal.comp ((innerSL ℝ y).continuous.comp continuous_subtypeVal)
      exact ((Complex.continuous_exp.comp (continuous_const.mul h1)).sub continuous_const).norm.pow 2
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact norm_exp_I_sub_one_sq_le_four _
  have hae0 :
      (fun v : Metric.sphere (0 : EuclideanVec d) 1 =>
        ‖Complex.exp (Complex.I * (⟪y, v.1⟫_ℝ : ℂ)) - 1‖ ^ 2) =ᵐ[(sphereProbMeasure d).restrict E] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) hint).mp hzero.symm
  have hae_slice : ∀ᵐ v ∂((sphereProbMeasure d).restrict E),
      ∃ k : ℤ, ⟪y, v.1⟫_ℝ = 2 * Real.pi * (k : ℝ) := by
    filter_upwards [hae0] with v hv
    have hsq0 : ‖Complex.exp (Complex.I * (⟪y, v.1⟫_ℝ : ℂ)) - 1‖ = 0 :=
      sq_eq_zero_iff.mp hv
    have hexp1 : Complex.exp (Complex.I * (⟪y, v.1⟫_ℝ : ℂ)) = 1 :=
      sub_eq_zero.mp (norm_eq_zero.mp hsq0)
    rw [Complex.exp_eq_one_iff] at hexp1
    obtain ⟨k, hk⟩ := hexp1
    refine ⟨k, ?_⟩
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hk' : (⟪y, v.1⟫_ℝ : ℂ) = (2 * Real.pi * (k : ℝ) : ℂ) := by
      have : Complex.I * (⟪y, v.1⟫_ℝ : ℂ) = Complex.I * ((k : ℂ) * (2 * Real.pi)) := by
        rw [hk]; ring
      have := mul_left_cancel₀ hI this
      push_cast
      rw [this]; ring
    exact_mod_cast hk'
  have hnull : sphereProbMeasure d { v : Metric.sphere (0 : EuclideanVec d) 1 |
      ∃ k : ℤ, ⟪y, v.1⟫_ℝ = 2 * Real.pi * (k : ℝ) } = 0 :=
    sphereProbMeasure_inner_two_pi_int_eq_zero hd hy
  have hE_le : sphereProbMeasure d E ≤
      sphereProbMeasure d { v | ∃ k : ℤ, ⟪y, v.1⟫_ℝ = 2 * Real.pi * (k : ℝ) } := by
    rw [ae_restrict_iff' hEm] at hae_slice
    calc sphereProbMeasure d E
        = sphereProbMeasure d (E ∩ { v | ∃ k : ℤ, ⟪y, v.1⟫_ℝ = 2 * Real.pi * (k : ℝ) }) := by
          refine measure_congr ?_
          filter_upwards [hae_slice] with v hv
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, iff_self_and]
          exact hv
      _ ≤ sphereProbMeasure d { v | ∃ k : ℤ, ⟪y, v.1⟫_ℝ = 2 * Real.pi * (k : ℝ) } :=
          measure_mono Set.inter_subset_right
  exact hEpos (le_antisymm (hE_le.trans_eq hnull) bot_le)

/-- 1D Riemann-Lebesgue lemma for the first coordinate pushforward of `σ.restrict F`. -/
lemma tendsto_sphere_coord0_fourier {d : ℕ} (hd : 2 ≤ d)
    {F : Set (Metric.sphere (0 : EuclideanVec d) 1)} (_hFm : MeasurableSet F) :
    Tendsto (fun r : ℝ =>
        ∫ w in F, Complex.exp (Complex.I * (r : ℂ) * (w.1 ⟨0, by omega⟩ : ℂ)) ∂(sphereProbMeasure d))
      atTop (𝓝 0) := by
  have : NeZero d := ⟨by omega⟩
  set i0 : Fin d := ⟨0, by omega⟩
  set π : Metric.sphere (0 : EuclideanVec d) 1 → ℝ := fun w => w.1 i0
  have hπ : Measurable π :=
    (EuclideanSpace.proj i0).continuous.measurable.comp continuous_subtypeVal.measurable
  set μF : Measure ℝ := Measure.map π ((sphereProbMeasure d).restrict F)
  have hμF_ac : μF ≪ (volume : Measure ℝ) := by
    have h1 : μF ≪ Measure.map π (sphereProbMeasure d) :=
      (Measure.map_mono Measure.restrict_le_self hπ).absolutelyContinuous
    exact h1.trans (sphereProbMeasure_map_coord0_absolutelyContinuous hd)
  have : IsFiniteMeasure μF := Measure.isFiniteMeasure_map _ π
  set ρ : ℝ → ℂ := fun t => ((μF.rnDeriv volume t).toReal : ℂ)
  have hRL : Tendsto (fun w : ℝ => ∫ t : ℝ, Real.fourierChar (-(t * w)) • ρ t ∂volume)
      (cocompact ℝ) (𝓝 0) :=
    Real.tendsto_integral_exp_smul_cocompact ρ
  have hscale : Tendsto (fun r : ℝ => -(r / (2 * Real.pi))) atTop (cocompact ℝ) :=
    (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const (by positivity))).mono_right
      atBot_le_cocompact
  refine (hRL.comp hscale).congr' ?_
  filter_upwards with r
  simp only [Function.comp_apply]
  have hmap_int :
      ∫ w in F, Complex.exp (Complex.I * (r : ℂ) * (π w : ℂ)) ∂(sphereProbMeasure d) =
      ∫ t : ℝ, Complex.exp (Complex.I * (r : ℂ) * (t : ℂ)) ∂μF := by
    have hcont : Continuous (fun t : ℝ => Complex.exp (Complex.I * (r : ℂ) * (t : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    exact (integral_map hπ.aemeasurable hcont.aestronglyMeasurable).symm
  rw [hmap_int, ← Measure.withDensity_rnDeriv_eq μF volume hμF_ac]
  rw [integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv μF volume)
    (Measure.rnDeriv_lt_top μF volume)]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [ρ, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  rw [mul_comm (Complex.exp _) _]
  congr 1
  congr 1
  push_cast
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]

/-- Uniform Fourier decay on the sphere: `∫_{v ∈ E} e^{i ⟨y, v⟩} dσ(v) → 0` as `‖y‖ → ∞`. -/
lemma tendsto_sphere_fourier_cocompact {d : ℕ} (hd : 2 ≤ d)
    {E : Set (Metric.sphere (0 : EuclideanVec d) 1)} (hEm : MeasurableSet E) :
    Tendsto (fun y : EuclideanVec d =>
        ∫ v in E, Complex.exp (Complex.I * (⟪y, v.1⟫_ℝ : ℂ)) ∂(sphereProbMeasure d))
      (cocompact (EuclideanVec d)) (𝓝 0) := by
  have : NeZero d := ⟨by omega⟩
  set i0 : Fin d := ⟨0, by omega⟩
  set e0 : Metric.sphere (0 : EuclideanVec d) 1 :=
    ⟨stdBasisVec i0, by simp [stdBasisVec]⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  set fE : Lp ℂ 2 (sphereProbMeasure d) :=
    indicatorConstLp 2 hEm (measure_ne_top _ _) (1 : ℂ)
  have hcont_inv : Continuous (fun R : OrthGroup (EuclideanVec d) => orthSphereOp R⁻¹ fE) :=
    (continuous_orthSphereOp fE).comp continuous_inv
  have hcover : (Set.univ : Set (OrthGroup (EuclideanVec d))) ⊆
      ⋃ R₀ : OrthGroup (EuclideanVec d),
        { R | ‖orthSphereOp R⁻¹ fE - orthSphereOp R₀⁻¹ fE‖ < ε / 2 } := by
    intro R _
    exact Set.mem_iUnion.mpr ⟨R, by simp [half_pos hε]⟩
  have hopen : ∀ R₀ : OrthGroup (EuclideanVec d),
      IsOpen { R | ‖orthSphereOp R⁻¹ fE - orthSphereOp R₀⁻¹ fE‖ < ε / 2 } := fun R₀ =>
    isOpen_lt ((hcont_inv.sub continuous_const).norm) continuous_const
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover _ hopen hcover
  have hRL_each : ∀ R₀ : OrthGroup (EuclideanVec d), ∃ M : ℝ, ∀ r : ℝ, M ≤ r →
      ‖∫ w in (orthSphereMap R₀ ⁻¹' E),
        Complex.exp (Complex.I * (r : ℂ) * (w.1 i0 : ℂ)) ∂(sphereProbMeasure d)‖ < ε / 2 := by
    intro R₀
    have hFm : MeasurableSet (orthSphereMap R₀ ⁻¹' E) :=
      (haar_continuous_orthSphereMap R₀).measurable hEm
    have ht := Metric.tendsto_nhds.mp (tendsto_sphere_coord0_fourier hd hFm) (ε / 2) (half_pos hε)
    rw [Filter.eventually_atTop] at ht
    obtain ⟨M, hM⟩ := ht
    exact ⟨M, fun r hr => by simpa only [dist_zero_right] using hM r hr⟩
  choose M hM using hRL_each
  set M₀ : ℝ := max 1 (s.sup' (by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := hs (Set.mem_univ (1 : OrthGroup (EuclideanVec d)))
    simp [h] at h1) M)
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hev : ∀ᶠ y : EuclideanVec d in cocompact (EuclideanVec d), M₀ ≤ ‖y‖ := by
    rw [Filter.eventually_iff_exists_mem]
    refine ⟨(Metric.closedBall (0 : EuclideanVec d) M₀)ᶜ,
      mem_cocompact.mpr ⟨Metric.closedBall 0 M₀, isCompact_closedBall 0 M₀, Set.Subset.rfl⟩,
      fun y hy => ?_⟩
    rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hy
    exact hy.le
  filter_upwards [hev] with y hyM
  rw [dist_zero_right]
  have hy_pos : 0 < ‖y‖ := lt_of_lt_of_le hM₀_pos hyM
  set u : Metric.sphere (0 : EuclideanVec d) 1 :=
    ⟨‖y‖⁻¹ • y, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le),
        inv_mul_cancel₀ hy_pos.ne']⟩
  obtain ⟨R, -, hR⟩ := orthGroup_actsTransitivelyOnSphere e0 u
  have hRmem := hs (Set.mem_univ R)
  simp only [Set.mem_iUnion] at hRmem
  obtain ⟨R₀, hR₀s, hR₀_close⟩ := hRmem
  have hM_le : M R₀ ≤ ‖y‖ :=
    le_trans (Finset.le_sup' M hR₀s) (le_trans (le_max_right _ _) hyM)
  have hchg :
      ∫ v in E, Complex.exp (Complex.I * (⟪y, v.1⟫_ℝ : ℂ)) ∂(sphereProbMeasure d) =
      ∫ w, (orthSphereOp R⁻¹ fE) w * Complex.exp (Complex.I * (‖y‖ : ℂ) * (w.1 i0 : ℂ))
        ∂(sphereProbMeasure d) := by
    rw [← integral_indicator hEm]
    have hmp := (haar_measurePreserving_orthSphereMap R).integral_comp
      (orthSphereHomeomorph R).measurableEmbedding
      (fun v => E.indicator (fun v => Complex.exp (Complex.I * (⟪y, v.1⟫_ℝ : ℂ))) v)
    rw [← hmp]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_orthSphereOp R⁻¹ fE,
      (haar_measurePreserving_orthSphereMap R).quasiMeasurePreserving.ae
        (indicatorConstLp_coeFn (p := 2) (μ := sphereProbMeasure d) (hs := hEm)
          (hμs := measure_ne_top _ _) (c := (1 : ℂ)))] with w h1 h2
    have h1' : (orthSphereOp R⁻¹ fE) w = fE (orthSphereMap R w) := by
      simpa using h1
    rw [h1', h2]
    have hinner : ⟪y, (orthSphereMap R w).1⟫_ℝ = ‖y‖ * w.1 i0 := by
      have hy_eq : y = ‖y‖ • orthApply R (stdBasisVec i0) := by
        rw [show orthApply R (stdBasisVec i0) = u.1 from hR]
        simp [u, smul_smul, mul_inv_cancel₀ hy_pos.ne']
      conv_lhs => rw [hy_eq]
      rw [inner_smul_left]
      simp only [RCLike.conj_to_real]
      change ‖y‖ * ⟪orthApply R (stdBasisVec i0), orthApply R w.1⟫_ℝ = ‖y‖ * w.1 i0
      rw [haar_orthApply_inner, real_inner_comm]
      simp [stdBasisVec, EuclideanSpace.inner_single_right]
    by_cases hw : orthSphereMap R w ∈ E
    · simp only [Set.indicator_of_mem hw, one_mul, hinner, Complex.ofReal_mul, mul_assoc]
    · simp only [Set.indicator_of_notMem hw, zero_mul]
  have hchg₀ :
      ∫ w in (orthSphereMap R₀ ⁻¹' E),
        Complex.exp (Complex.I * (‖y‖ : ℂ) * (w.1 i0 : ℂ)) ∂(sphereProbMeasure d) =
      ∫ w, (orthSphereOp R₀⁻¹ fE) w * Complex.exp (Complex.I * (‖y‖ : ℂ) * (w.1 i0 : ℂ))
        ∂(sphereProbMeasure d) := by
    rw [← integral_indicator ((haar_continuous_orthSphereMap R₀).measurable hEm)]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_orthSphereOp R₀⁻¹ fE,
      (haar_measurePreserving_orthSphereMap R₀).quasiMeasurePreserving.ae
        (indicatorConstLp_coeFn (p := 2) (μ := sphereProbMeasure d) (hs := hEm)
          (hμs := measure_ne_top _ _) (c := (1 : ℂ)))] with w h1 h2
    have h1' : (orthSphereOp R₀⁻¹ fE) w = fE (orthSphereMap R₀ w) := by simpa using h1
    rw [h1', h2]
    by_cases hw : orthSphereMap R₀ w ∈ E
    · simp [Set.mem_preimage, hw]
    · simp [Set.mem_preimage, hw]
  rw [hchg]
  set efun : Metric.sphere (0 : EuclideanVec d) 1 → ℂ :=
    fun w => Complex.exp (Complex.I * (‖y‖ : ℂ) * (w.1 i0 : ℂ))
  have hefun_norm : ∀ w, ‖efun w‖ = 1 := fun w => by
    have : Complex.I * (‖y‖ : ℂ) * (w.1 i0 : ℂ) = ((‖y‖ * w.1 i0 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [show efun w = Complex.exp (Complex.I * (‖y‖ : ℂ) * (w.1 i0 : ℂ)) from rfl, this,
      Complex.norm_exp_ofReal_mul_I]
  have hint_prod : ∀ g : Lp ℂ 2 (sphereProbMeasure d),
      Integrable (fun w => g w * efun w) (sphereProbMeasure d) := by
    intro g
    have hg1 : Integrable g (sphereProbMeasure d) := (Lp.memLp g).integrable one_le_two
    have hefun_m : AEStronglyMeasurable efun (sphereProbMeasure d) :=
      (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          ((EuclideanSpace.proj i0).continuous.comp continuous_subtypeVal)))).aestronglyMeasurable
    refine Integrable.mono' hg1.norm (hg1.aestronglyMeasurable.mul hefun_m) ?_
    filter_upwards with w
    rw [norm_mul, hefun_norm, mul_one]
  have hdiff_bound :
      ‖(∫ w, (orthSphereOp R⁻¹ fE) w * efun w ∂(sphereProbMeasure d)) -
       (∫ w, (orthSphereOp R₀⁻¹ fE) w * efun w ∂(sphereProbMeasure d))‖ < ε / 2 := by
    rw [← integral_sub (hint_prod _) (hint_prod _)]
    calc ‖∫ w, ((orthSphereOp R⁻¹ fE) w * efun w - (orthSphereOp R₀⁻¹ fE) w * efun w)
            ∂(sphereProbMeasure d)‖
        ≤ ∫ w, ‖(orthSphereOp R⁻¹ fE) w * efun w - (orthSphereOp R₀⁻¹ fE) w * efun w‖
            ∂(sphereProbMeasure d) := norm_integral_le_integral_norm _
      _ = ∫ w, ‖(orthSphereOp R⁻¹ fE - orthSphereOp R₀⁻¹ fE) w‖ ∂(sphereProbMeasure d) := by
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub (orthSphereOp R⁻¹ fE) (orthSphereOp R₀⁻¹ fE)] with w hw
          rw [hw, Pi.sub_apply, ← sub_mul, norm_mul, hefun_norm, mul_one]
      _ ≤ ‖orthSphereOp R⁻¹ fE - orthSphereOp R₀⁻¹ fE‖ := by
          set g : Lp ℂ 2 (sphereProbMeasure d) := orthSphereOp R⁻¹ fE - orthSphereOp R₀⁻¹ fE
          have hmem : MemLp (g : _ → ℂ) 2 (sphereProbMeasure d) := Lp.memLp g
          have h12 : eLpNorm (g : _ → ℂ) 1 (sphereProbMeasure d) ≤
              eLpNorm (g : _ → ℂ) 2 (sphereProbMeasure d) := by
            have := eLpNorm_le_eLpNorm_of_exponent_le (p := 1) (q := 2) (by norm_num)
              (f := (g : _ → ℂ)) (μ := sphereProbMeasure d)
            simpa using this
          have h1eq : ENNReal.ofReal (∫ w, ‖g w‖ ∂(sphereProbMeasure d)) =
              eLpNorm (g : _ → ℂ) 1 (sphereProbMeasure d) := by
            rw [ofReal_integral_norm_eq_lintegral_eNorm (hmem.integrable one_le_two),
              eLpNorm_one_eq_lintegral_eNorm hmem.aestronglyMeasurable]
          rw [← ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _), h1eq, Lp.norm_def]
          exact ENNReal.toReal_mono (hmem.eLpNorm_lt_top.ne) h12
      _ < ε / 2 := hR₀_close
  have hmain_lt : ‖∫ w, (orthSphereOp R₀⁻¹ fE) w * efun w ∂(sphereProbMeasure d)‖ < ε / 2 := by
    rw [← hchg₀]
    exact hM R₀ ‖y‖ hM_le
  calc ‖∫ w, (orthSphereOp R⁻¹ fE) w * efun w ∂(sphereProbMeasure d)‖
      = ‖((∫ w, (orthSphereOp R⁻¹ fE) w * efun w ∂(sphereProbMeasure d)) -
          (∫ w, (orthSphereOp R₀⁻¹ fE) w * efun w ∂(sphereProbMeasure d))) +
          (∫ w, (orthSphereOp R₀⁻¹ fE) w * efun w ∂(sphereProbMeasure d))‖ := by ring_nf
    _ ≤ ‖(∫ w, (orthSphereOp R⁻¹ fE) w * efun w ∂(sphereProbMeasure d)) -
         (∫ w, (orthSphereOp R₀⁻¹ fE) w * efun w ∂(sphereProbMeasure d))‖ +
        ‖∫ w, (orthSphereOp R₀⁻¹ fE) w * efun w ∂(sphereProbMeasure d)‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hdiff_bound hmain_lt
    _ = ε := add_halves ε

lemma tendsto_psiE_cocompact {d : ℕ} (hd : 2 ≤ d)
    {E : Set (Metric.sphere (0 : EuclideanVec d) 1)} (hEm : MeasurableSet E) :
    Tendsto (psiE E) (cocompact (EuclideanVec d)) (𝓝 (2 * (sphereProbMeasure d).real E)) := by
  have : NeZero d := ⟨by omega⟩
  have hF := tendsto_sphere_fourier_cocompact hd hEm
  have hRe : Tendsto (fun y : EuclideanVec d =>
      2 * (sphereProbMeasure d).real E -
        2 * (∫ v in E, Complex.exp (Complex.I * (⟪y, v.1⟫_ℝ : ℂ)) ∂(sphereProbMeasure d)).re)
      (cocompact (EuclideanVec d)) (𝓝 (2 * (sphereProbMeasure d).real E)) := by
    have h0 : Tendsto (fun y : EuclideanVec d =>
        (∫ v in E, Complex.exp (Complex.I * (⟪y, v.1⟫_ℝ : ℂ)) ∂(sphereProbMeasure d)).re)
        (cocompact (EuclideanVec d)) (𝓝 0) :=
      (Complex.continuous_re.tendsto 0).comp hF
    simpa using tendsto_const_nhds.sub (h0.const_mul 2)
  refine hRe.congr fun y => ?_
  simp only [psiE]
  have hint_exp : Integrable
      (fun v : Metric.sphere (0 : EuclideanVec d) 1 =>
        Complex.exp (Complex.I * (⟪y, v.1⟫_ℝ : ℂ)))
      ((sphereProbMeasure d).restrict E) := by
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun v => ?_)
    · exact (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          ((innerSL ℝ y).continuous.comp continuous_subtypeVal)))).aestronglyMeasurable
    · rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hint_re : Integrable
      (fun v : Metric.sphere (0 : EuclideanVec d) 1 =>
        (Complex.exp (Complex.I * (⟪y, v.1⟫_ℝ : ℂ))).re)
      ((sphereProbMeasure d).restrict E) :=
    Complex.reCLM.integrable_comp hint_exp
  have hre_comm : (∫ v in E, Complex.exp (Complex.I * (⟪y, v.1⟫_ℝ : ℂ)) ∂(sphereProbMeasure d)).re =
      ∫ v in E, (Complex.exp (Complex.I * (⟪y, v.1⟫_ℝ : ℂ))).re ∂(sphereProbMeasure d) :=
    Complex.reCLM.integral_comp_comm hint_exp |>.symm
  rw [hre_comm]
  have hconst : (2 : ℝ) * (sphereProbMeasure d).real E =
      ∫ _v in E, (2 : ℝ) ∂(sphereProbMeasure d) := by
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  rw [hconst, ← integral_const_mul, ← integral_sub (integrable_const _) (hint_re.const_mul 2)]
  refine integral_congr_ae (.of_forall fun v => ?_)
  exact (norm_exp_I_sub_one_sq _).symm

/-- Quantitative coercivity of `ψ_E`: bounded away from `0` outside any ball around `0`. -/
lemma psiE_pos_lower_bound {d : ℕ} (hd : 2 ≤ d)
    {E : Set (Metric.sphere (0 : EuclideanVec d) 1)} (hEm : MeasurableSet E)
    (hEpos : sphereProbMeasure d E ≠ 0) :
    ∀ ε > 0, ∃ δ > 0, ∀ y : EuclideanVec d, ε ≤ ‖y‖ → δ ≤ psiE E y := by
  have : NeZero d := ⟨by omega⟩
  intro ε hε
  have hEreal_pos : 0 < (sphereProbMeasure d).real E :=
    ENNReal.toReal_pos hEpos (measure_ne_top _ _)
  have ht := Metric.tendsto_nhds.mp (tendsto_psiE_cocompact hd hEm)
    ((sphereProbMeasure d).real E) hEreal_pos
  rw [Filter.eventually_iff_exists_mem] at ht
  obtain ⟨U, hU, hUbound⟩ := ht
  obtain ⟨K, hKcomp, hKsub⟩ := mem_cocompact.mp hU
  obtain ⟨R, hR⟩ := hKcomp.isBounded.subset_closedBall (0 : EuclideanVec d)
  set R' : ℝ := max (R + 1) (ε + 1)
  have hfar : ∀ y : EuclideanVec d, R' ≤ ‖y‖ → (sphereProbMeasure d).real E ≤ psiE E y := by
    intro y hy
    have hyU : y ∈ U := hKsub (fun hyK => by
      have h1 := hR hyK
      rw [Metric.mem_closedBall, dist_zero_right] at h1
      have : R + 1 ≤ ‖y‖ := le_trans (le_max_left _ _) hy
      linarith)
    have hd_lt := hUbound y hyU
    rw [Real.dist_eq] at hd_lt
    have := abs_lt.mp hd_lt
    linarith
  set A : Set (EuclideanVec d) := { y | ε ≤ ‖y‖ ∧ ‖y‖ ≤ R' }
  have hAcomp : IsCompact A := by
    have hclosed : IsClosed A :=
      (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    have hbdd : Bornology.IsBounded A := by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      exact ⟨R', fun y hy => by simpa [Metric.mem_closedBall, dist_zero_right] using hy.2⟩
    exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  by_cases hAne : A.Nonempty
  · obtain ⟨y₀, hy₀A, hy₀min⟩ := hAcomp.exists_isMinOn hAne (continuous_psiE E).continuousOn
    have hy₀_ne : y₀ ≠ 0 := by
      intro h0
      have := hy₀A.1
      rw [h0, norm_zero] at this
      linarith
    have hm_pos : 0 < psiE E y₀ := psiE_pos_of_ne_zero hd hEm hEpos hy₀_ne
    refine ⟨min (psiE E y₀) ((sphereProbMeasure d).real E), lt_min hm_pos hEreal_pos, fun y hy => ?_⟩
    by_cases hle : ‖y‖ ≤ R'
    · exact le_trans (min_le_left _ _) (hy₀min ⟨hy, hle⟩)
    · exact le_trans (min_le_right _ _) (hfar y (le_of_not_ge hle))
  · refine ⟨(sphereProbMeasure d).real E, hEreal_pos, fun y hy => ?_⟩
    have hgt : R' < ‖y‖ := by
      by_contra hle
      exact hAne ⟨y, hy, le_of_not_gt hle⟩
    exact hfar y hgt.le

/-! ### 1.6 Lemma 5.1: Haar Cocycle Rigidity -/

/-- **Lemma 5.1 (Haar Cocycle Rigidity, §5.1).**
    If a nonzero `c ∈ L^2(S^{d-1}, σ)` satisfies the affine cocycle equation
    `c(v) = c(R⁻¹ v) e^{-i λ ⟨t, v⟩}` for all `(R, t) ∈ Γ̃ ≤ O(ℝ^d) ⋉ ℝ^d`, then:
    * (a) there exists `p₀ ∈ ℝ^d` such that `λ t = p₀ - R p₀` for all `(R, t) ∈ Γ̃`;
    * (b) if `λ ≠ 0`, then `q₀ := λ⁻¹ p₀` is a common fixed point `R q₀ + t = q₀` of `Γ̃`;
    * (c) if `λ = 0` and `G = \overline{Γ}` acts transitively on `S^{d-1}`, then `c` is a.e. constant. -/
theorem lemma_5_1_haar_cocycle {d : ℕ} (hd : 2 ≤ d)
    (Γtilde : Set (OrthGroup (EuclideanVec d) × EuclideanVec d))
    (h_one : ((1 : OrthGroup (EuclideanVec d)), (0 : EuclideanVec d)) ∈ Γtilde)
    (h_mul : ∀ p ∈ Γtilde, ∀ q ∈ Γtilde,
      (p.1 * q.1, orthApply p.1 q.2 + p.2) ∈ Γtilde)
    (h_inv : ∀ p ∈ Γtilde,
      (p.1⁻¹, -(orthApply p.1⁻¹ p.2)) ∈ Γtilde)
    (c : Lp ℂ 2 (sphereProbMeasure d)) (hc : c ≠ 0) (lam : ℝ)
    (hcoc : ∀ p ∈ Γtilde, ∀ᵐ v ∂(sphereProbMeasure d),
      c v = c (orthSphereMap p.1⁻¹ v) *
        Complex.exp (-Complex.I * (lam : ℂ) * (⟪p.2, v.1⟫_ℝ : ℂ))) :
    (∃ p₀ : EuclideanVec d, ∀ p ∈ Γtilde, lam • p.2 = p₀ - orthApply p.1 p₀) ∧
    (lam ≠ 0 → ∃ q₀ : EuclideanVec d, ∀ p ∈ Γtilde, orthApply p.1 q₀ + p.2 = q₀) ∧
    (lam = 0 →
      ActsTransitivelyOnSphere
        (affineLinearProj Γtilde h_one h_mul h_inv).topologicalClosure →
      ∃ a : ℂ, ∀ᵐ v ∂(sphereProbMeasure d), c v = a) := by
  have : NeZero d := ⟨by omega⟩
  set Γ : Subgroup (OrthGroup (EuclideanVec d)) := affineLinearProj Γtilde h_one h_mul h_inv
  set G : Subgroup (OrthGroup (EuclideanVec d)) := Γ.topologicalClosure
  have hG_closed : IsClosed (G : Set (OrthGroup (EuclideanVec d))) :=
    Γ.isClosed_topologicalClosure
  have : CompactSpace G := compactSpace_closedSubgroup_orthGroup G hG_closed
  -- Local Borel measurable space and normalized left-invariant Haar probability measure on `G`.
  let _instMeasG : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  let K₀ : TopologicalSpace.PositiveCompacts G :=
    ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  let μG : Measure G := Measure.haarMeasure K₀
  have : μG.IsMulLeftInvariant := Measure.isMulLeftInvariant_haarMeasure K₀
  have : IsProbabilityMeasure μG := ⟨by simpa [μG, K₀] using Measure.haarMeasure_self (K₀ := K₀)⟩
  -- Step 1: Prove Part (a), from which Part (b) follows immediately.
  have hPartA : ∃ p₀ : EuclideanVec d, ∀ p ∈ Γtilde, lam • p.2 = p₀ - orthApply p.1 p₀ := by
    by_cases hlam : lam = 0
    · refine ⟨0, fun p _ => ?_⟩
      simp [hlam]
    · set c₀ : Metric.sphere (0 : EuclideanVec d) 1 → ℂ := (Lp.aestronglyMeasurable c).mk c
      have hc₀_meas : StronglyMeasurable c₀ := (Lp.aestronglyMeasurable c).stronglyMeasurable_mk
      have hc₀_ae : (c : _ → ℂ) =ᵐ[sphereProbMeasure d] c₀ := (Lp.aestronglyMeasurable c).ae_eq_mk
      have hpos_set : sphereProbMeasure d { v | 0 < ‖c₀ v‖ } ≠ 0 := by
        intro h0
        apply hc
        apply Lp.ext
        filter_upwards [hc₀_ae, Lp.coeFn_zero ℂ 2 (sphereProbMeasure d),
          ae_iff.mpr (by simpa [norm_pos_iff] using h0)] with v h1 h2 h3
        rw [h1, h2]
        exact h3
      have hE_exists : ∃ n : ℕ, sphereProbMeasure d { v | (1 / (n + 1 : ℝ)) ≤ ‖c₀ v‖ } ≠ 0 := by
        by_contra hall
        push Not at hall
        have hunion : { v | 0 < ‖c₀ v‖ } = ⋃ n : ℕ, { v | (1 / (n + 1 : ℝ)) ≤ ‖c₀ v‖ } := by
          ext v
          simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
          constructor
          · intro hv
            obtain ⟨n, hn⟩ := exists_nat_one_div_lt hv
            exact ⟨n, hn.le⟩
          · rintro ⟨n, hn⟩
            exact lt_of_lt_of_le (by positivity) hn
        rw [hunion] at hpos_set
        exact hpos_set (measure_iUnion_null hall)
      obtain ⟨n₀, hEpos⟩ := hE_exists
      set η : ℝ := 1 / (n₀ + 1 : ℝ)
      have hη_pos : 0 < η := by positivity
      set E : Set (Metric.sphere (0 : EuclideanVec d) 1) := { v | η ≤ ‖c₀ v‖ }
      have hEm : MeasurableSet E :=
        measurableSet_le measurable_const hc₀_meas.measurable.norm
      have hcoc_T : ∀ p ∈ Γtilde, ∀ᵐ v ∂(sphereProbMeasure d),
          (orthSphereOp p.1 c) v = c₀ v * Complex.exp (Complex.I * (⟪lam • p.2, v.1⟫_ℝ : ℂ)) := by
        intro p hp
        filter_upwards [hcoc p hp, coeFn_orthSphereOp p.1 c, hc₀_ae] with v h1 h2 h3
        rw [h2, ← h3]
        have hmul_exp : Complex.exp (-Complex.I * (lam : ℂ) * (⟪p.2, v.1⟫_ℝ : ℂ)) *
            Complex.exp (Complex.I * (⟪lam • p.2, v.1⟫_ℝ : ℂ)) = 1 := by
          rw [← Complex.exp_add, inner_smul_left]
          simp only [RCLike.conj_to_real, Complex.ofReal_mul]
          convert Complex.exp_zero using 2
          ring
        calc c (orthSphereMap p.1⁻¹ v)
            = c (orthSphereMap p.1⁻¹ v) *
                (Complex.exp (-Complex.I * (lam : ℂ) * (⟪p.2, v.1⟫_ℝ : ℂ)) *
                 Complex.exp (Complex.I * (⟪lam • p.2, v.1⟫_ℝ : ℂ))) := by rw [hmul_exp, mul_one]
          _ = (c (orthSphereMap p.1⁻¹ v) *
                Complex.exp (-Complex.I * (lam : ℂ) * (⟪p.2, v.1⟫_ℝ : ℂ))) *
                Complex.exp (Complex.I * (⟪lam • p.2, v.1⟫_ℝ : ℂ)) := by ring
          _ = c v * Complex.exp (Complex.I * (⟪lam • p.2, v.1⟫_ℝ : ℂ)) := by rw [← h1]
      have hkey : ∀ p₁ ∈ Γtilde, ∀ p₂ ∈ Γtilde,
          η ^ 2 * psiE E (lam • (p₁.2 - p₂.2)) ≤
            ‖orthSphereOp p₁.1 c - orthSphereOp p₂.1 c‖ ^ 2 := by
        intro p₁ hp₁ p₂ hp₂
        have hnorm_sq : ‖orthSphereOp p₁.1 c - orthSphereOp p₂.1 c‖ ^ 2 =
            ∫ v, ‖(orthSphereOp p₁.1 c - orthSphereOp p₂.1 c) v‖ ^ 2 ∂(sphereProbMeasure d) := by
          set g := orthSphereOp p₁.1 c - orthSphereOp p₂.1 c
          have hmem := Lp.memLp g
          rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
            hmem.aestronglyMeasurable]
          simp only [ENNReal.toReal_ofNat, one_div]
          rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
          norm_num
          rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
            (hmem.aestronglyMeasurable.norm.pow 2)]
          congr 1
          refine lintegral_congr fun v => ?_
          rw [ENNReal.ofReal_pow (norm_nonneg _), ← coe_nnNorm (g v), ENNReal.ofReal_coe_nnreal]
          rfl
        rw [hnorm_sq]
        have hint_rhs : Integrable
            (fun v => ‖(orthSphereOp p₁.1 c - orthSphereOp p₂.1 c) v‖ ^ 2)
            (sphereProbMeasure d) :=
          (Lp.memLp (orthSphereOp p₁.1 c - orthSphereOp p₂.1 c)).norm.integrable_sq
        have hpoint : ∀ᵐ v ∂(sphereProbMeasure d),
            ‖(orthSphereOp p₁.1 c - orthSphereOp p₂.1 c) v‖ ^ 2 =
              ‖c₀ v‖ ^ 2 * ‖Complex.exp (Complex.I * (⟪lam • (p₁.2 - p₂.2), v.1⟫_ℝ : ℂ)) - 1‖ ^ 2 := by
          filter_upwards [Lp.coeFn_sub (orthSphereOp p₁.1 c) (orthSphereOp p₂.1 c),
            hcoc_T p₁ hp₁, hcoc_T p₂ hp₂] with v hsub h1 h2
          rw [hsub, Pi.sub_apply, h1, h2]
          have hfac :
              c₀ v * Complex.exp (Complex.I * (⟪lam • p₁.2, v.1⟫_ℝ : ℂ)) -
              c₀ v * Complex.exp (Complex.I * (⟪lam • p₂.2, v.1⟫_ℝ : ℂ)) =
              c₀ v * Complex.exp (Complex.I * (⟪lam • p₂.2, v.1⟫_ℝ : ℂ)) *
                (Complex.exp (Complex.I * (⟪lam • (p₁.2 - p₂.2), v.1⟫_ℝ : ℂ)) - 1) := by
            rw [mul_sub, mul_one, mul_assoc, ← Complex.exp_add]
            congr 1; congr 1; congr 1
            rw [smul_sub, inner_sub_left]
            push_cast
            ring
          rw [hfac, norm_mul, norm_mul]
          have hnorm1 : ‖Complex.exp (Complex.I * (⟪lam • p₂.2, v.1⟫_ℝ : ℂ))‖ = 1 := by
            rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
          rw [hnorm1, mul_one, mul_pow]
        have hint_lhs : Integrable
            (fun v => η ^ 2 * ‖Complex.exp (Complex.I * (⟪lam • (p₁.2 - p₂.2), v.1⟫_ℝ : ℂ)) - 1‖ ^ 2)
            ((sphereProbMeasure d).restrict E) := by
          refine Integrable.of_bound ?_ (η ^ 2 * 4) (ae_of_all _ fun v => ?_)
          · refine Continuous.aestronglyMeasurable ?_
            have h1 : Continuous (fun v : Metric.sphere (0 : EuclideanVec d) 1 =>
                (⟪lam • (p₁.2 - p₂.2), v.1⟫_ℝ : ℂ)) :=
              Complex.continuous_ofReal.comp
                ((innerSL ℝ (lam • (p₁.2 - p₂.2))).continuous.comp continuous_subtypeVal)
            exact continuous_const.mul
              (((Complex.continuous_exp.comp (continuous_const.mul h1)).sub continuous_const).norm.pow 2)
          · rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
            exact mul_le_mul_of_nonneg_left (norm_exp_I_sub_one_sq_le_four _) (sq_nonneg _)
        rw [psiE, ← integral_const_mul]
        calc ∫ v in E, η ^ 2 * ‖Complex.exp (Complex.I * (⟪lam • (p₁.2 - p₂.2), v.1⟫_ℝ : ℂ)) - 1‖ ^ 2
                ∂(sphereProbMeasure d)
            ≤ ∫ v in E, ‖(orthSphereOp p₁.1 c - orthSphereOp p₂.1 c) v‖ ^ 2
                ∂(sphereProbMeasure d) := by
              refine integral_mono_ae hint_lhs hint_rhs.integrableOn ?_
              filter_upwards [ae_restrict_of_ae hpoint, ae_restrict_mem hEm] with v hv hvE
              rw [hv]
              exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hη_pos.le hvE 2) (sq_nonneg _)
          _ ≤ ∫ v, ‖(orthSphereOp p₁.1 c - orthSphereOp p₂.1 c) v‖ ^ 2 ∂(sphereProbMeasure d) :=
              setIntegral_le_integral hint_rhs (ae_of_all _ fun _ => sq_nonneg _)
      have hwelldef : ∀ R t₁ t₂, (R, t₁) ∈ Γtilde → (R, t₂) ∈ Γtilde → lam • t₁ = lam • t₂ := by
        intro R t₁ t₂ h1 h2
        have hle := hkey (R, t₁) h1 (R, t₂) h2
        simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hle
        have hψ0 : psiE E (lam • (t₁ - t₂)) = 0 := by
          have hnn := psiE_nonneg E (lam • (t₁ - t₂))
          nlinarith [sq_pos_of_pos hη_pos]
        have hsub0 : lam • (t₁ - t₂) = 0 := by
          by_contra hne
          exact (psiE_pos_of_ne_zero hd hEm hEpos hne).ne' hψ0
        rw [smul_sub, sub_eq_zero] at hsub0
        exact hsub0
      let β : Γ → EuclideanVec d := fun R => lam • R.2.choose
      have hβ_eq : ∀ p ∈ Γtilde, ∀ (hmem : p.1 ∈ Γ), β ⟨p.1, hmem⟩ = lam • p.2 := by
        intro p hp hmem
        exact hwelldef p.1 hmem.choose p.2 hmem.choose_spec hp
      have hβ_cocycle : ∀ R₁ R₂ : Γ, β (R₁ * R₂) = orthApply R₁.1 (β R₂) + β R₁ := by
        intro R₁ R₂
        have h1 := R₁.2.choose_spec
        have h2 := R₂.2.choose_spec
        have h12 := h_mul _ h1 _ h2
        have heq := hβ_eq (R₁.1 * R₂.1, orthApply R₁.1 R₂.2.choose + R₁.2.choose) h12 (R₁ * R₂).2
        simpa [β, smul_add, orthApply_smul] using heq
      have hβ_bound : ∀ R₁ R₂ : Γ,
          η ^ 2 * psiE E (β R₁ - β R₂) ≤ ‖orthSphereOp R₁.1 c - orthSphereOp R₂.1 c‖ ^ 2 := by
        intro R₁ R₂
        have h1 := R₁.2.choose_spec
        have h2 := R₂.2.choose_spec
        simpa [β, smul_sub] using hkey _ h1 _ h2
      have hincl_ΓG : ∀ R : Γ, R.1 ∈ G := fun R => Subgroup.le_topologicalClosure Γ R.2
      let ι : Γ → G := fun R => ⟨R.1, hincl_ΓG R⟩
      have hι_dense : DenseRange ι := by
        intro g
        rw [mem_closure_iff_nhds]
        intro U hU
        rw [nhds_induced] at hU
        obtain ⟨V, hV, hVU⟩ := hU
        have hg_cl : g.1 ∈ closure (Γ : Set (OrthGroup (EuclideanVec d))) := g.2
        rw [mem_closure_iff_nhds] at hg_cl
        obtain ⟨r, hrV, hrΓ⟩ := hg_cl V hV
        exact ⟨ι ⟨r, hrΓ⟩, hVU hrV, ⟨⟨r, hrΓ⟩, rfl⟩⟩
      have hne_comap : ∀ g : G, (Filter.comap ι (𝓝 g)).NeBot := fun g =>
        Filter.comap_neBot_iff.mpr fun t ht => by
          obtain ⟨_, hy, R, rfl⟩ := mem_closure_iff_nhds.mp (hι_dense g) t ht
          exact ⟨R, hy⟩
      have hcont_Tc : Continuous (fun g : G => orthSphereOp g.1 c) :=
        (continuous_orthSphereOp c).comp continuous_subtypeVal
      have hlower := psiE_pos_lower_bound hd hEm hEpos
      have hCauchy : ∀ g : G, ∃ y : EuclideanVec d,
          Tendsto β (Filter.comap ι (𝓝 g)) (𝓝 y) := by
        intro g
        have hne : (Filter.comap ι (𝓝 g)).NeBot := hne_comap g
        have hcauchy : Cauchy (Filter.map β (Filter.comap ι (𝓝 g))) := by
          rw [Metric.cauchy_iff]
          refine ⟨Filter.map_neBot, fun ε hε => ?_⟩
          obtain ⟨δ, hδ, hδbound⟩ := hlower (ε / 2) (half_pos hε)
          set r : ℝ := (η * Real.sqrt δ) / 2
          have hr_pos : 0 < r := by positivity
          have hpre : { h : G | ‖orthSphereOp h.1 c - orthSphereOp g.1 c‖ < r } ∈ 𝓝 g := by
            have hopen : IsOpen { h : G | ‖orthSphereOp h.1 c - orthSphereOp g.1 c‖ < r } :=
              isOpen_lt (hcont_Tc.sub continuous_const).norm continuous_const
            exact hopen.mem_nhds (by simpa using hr_pos)
          refine ⟨β '' (ι ⁻¹' { h : G | ‖orthSphereOp h.1 c - orthSphereOp g.1 c‖ < r }),
            Filter.image_mem_map (Filter.preimage_mem_comap hpre), ?_⟩
          rintro _ ⟨R₁, hR₁, rfl⟩ _ ⟨R₂, hR₂, rfl⟩
          rw [dist_eq_norm]
          have htri : ‖orthSphereOp R₁.1 c - orthSphereOp R₂.1 c‖ < η * Real.sqrt δ := by
            calc ‖orthSphereOp R₁.1 c - orthSphereOp R₂.1 c‖
                = ‖(orthSphereOp R₁.1 c - orthSphereOp g.1 c) -
                   (orthSphereOp R₂.1 c - orthSphereOp g.1 c)‖ := by abel_nf
              _ ≤ ‖orthSphereOp R₁.1 c - orthSphereOp g.1 c‖ +
                  ‖orthSphereOp R₂.1 c - orthSphereOp g.1 c‖ := norm_sub_le _ _
              _ < r + r := add_lt_add hR₁ hR₂
              _ = η * Real.sqrt δ := by ring
          have hsq_lt : ‖orthSphereOp R₁.1 c - orthSphereOp R₂.1 c‖ ^ 2 < η ^ 2 * δ := by
            have hsq1 : ‖orthSphereOp R₁.1 c - orthSphereOp R₂.1 c‖ ^ 2 < (η * Real.sqrt δ) ^ 2 :=
              sq_lt_sq' (by linarith [norm_nonneg (orthSphereOp R₁.1 c - orthSphereOp R₂.1 c)]) htri
            rwa [mul_pow, Real.sq_sqrt hδ.le] at hsq1
          have hψ_lt : psiE E (β R₁ - β R₂) < δ := by
            have h1 := hβ_bound R₁ R₂
            nlinarith [sq_pos_of_pos hη_pos]
          have hnorm_lt : ‖β R₁ - β R₂‖ < ε / 2 := by
            by_contra hge
            exact not_lt_of_ge (hδbound _ (le_of_not_gt hge)) hψ_lt
          linarith
        exact CompleteSpace.complete hcauchy
      choose β_ext hβ_ext using hCauchy
      have hβ_ext_eq : ∀ R : Γ, β_ext (ι R) = β R := by
        intro R
        have hpure : pure R ≤ Filter.comap ι (𝓝 (ι R)) := by
          intro s hs
          rw [Filter.mem_comap] at hs
          obtain ⟨t, ht, hts⟩ := hs
          have hmem : ι R ∈ t := mem_of_mem_nhds ht
          exact hts hmem
        exact tendsto_nhds_unique ((hβ_ext (ι R)).mono_left hpure) (tendsto_pure_nhds β R)
      have hβ_ext_cont : Continuous β_ext := by
        rw [continuous_iff_continuousAt]
        intro g
        rw [ContinuousAt, Metric.tendsto_nhds]
        intro ε hε
        obtain ⟨δ, hδ, hδbound⟩ := hlower (ε / 2) (half_pos hε)
        set r : ℝ := (η * Real.sqrt δ) / 2
        have hr_pos : 0 < r := by positivity
        set U : Set G := { h : G | ‖orthSphereOp h.1 c - orthSphereOp g.1 c‖ < r }
        have hU_open : IsOpen U := isOpen_lt (hcont_Tc.sub continuous_const).norm continuous_const
        have hU_nhds : U ∈ 𝓝 g := hU_open.mem_nhds (by
          show ‖orthSphereOp g.1 c - orthSphereOp g.1 c‖ < r
          simpa using hr_pos)
        refine Filter.mem_of_superset hU_nhds fun h hhU => ?_
        have hbound_RR : ∀ R₁ R₂ : Γ, ι R₁ ∈ U → ι R₂ ∈ U → ‖β R₁ - β R₂‖ ≤ ε / 2 := by
          intro R₁ R₂ hR₁ hR₂
          have htri : ‖orthSphereOp R₁.1 c - orthSphereOp R₂.1 c‖ < η * Real.sqrt δ := by
            calc ‖orthSphereOp R₁.1 c - orthSphereOp R₂.1 c‖
                = ‖(orthSphereOp R₁.1 c - orthSphereOp g.1 c) -
                   (orthSphereOp R₂.1 c - orthSphereOp g.1 c)‖ := by abel_nf
              _ ≤ ‖orthSphereOp R₁.1 c - orthSphereOp g.1 c‖ +
                  ‖orthSphereOp R₂.1 c - orthSphereOp g.1 c‖ := norm_sub_le _ _
              _ < r + r := add_lt_add hR₁ hR₂
              _ = η * Real.sqrt δ := by ring
          have hsq_lt : ‖orthSphereOp R₁.1 c - orthSphereOp R₂.1 c‖ ^ 2 < η ^ 2 * δ := by
            have hsq1 : ‖orthSphereOp R₁.1 c - orthSphereOp R₂.1 c‖ ^ 2 < (η * Real.sqrt δ) ^ 2 :=
              sq_lt_sq' (by linarith [norm_nonneg (orthSphereOp R₁.1 c - orthSphereOp R₂.1 c)]) htri
            rwa [mul_pow, Real.sq_sqrt hδ.le] at hsq1
          have hψ_lt : psiE E (β R₁ - β R₂) < δ := by
            have h1 := hβ_bound R₁ R₂
            nlinarith [sq_pos_of_pos hη_pos]
          by_contra hgt
          exact not_lt_of_ge (hδbound _ (le_of_not_ge hgt)) hψ_lt
        have hne_g : (Filter.comap ι (𝓝 g)).NeBot := hne_comap g
        have hne_h : (Filter.comap ι (𝓝 h)).NeBot := hne_comap h
        have hmem_h : ι ⁻¹' U ∈ Filter.comap ι (𝓝 h) :=
          Filter.preimage_mem_comap (hU_open.mem_nhds hhU)
        have hmem_g : ι ⁻¹' U ∈ Filter.comap ι (𝓝 g) :=
          Filter.preimage_mem_comap hU_nhds
        have hdist_le : ∀ R₁ : Γ, ι R₁ ∈ U → dist (β R₁) (β_ext g) ≤ ε / 2 := by
          intro R₁ hR₁
          have ht : Tendsto (fun R₂ : Γ => dist (β R₁) (β R₂)) (Filter.comap ι (𝓝 g))
              (𝓝 (dist (β R₁) (β_ext g))) :=
            (continuous_const.dist continuous_id).tendsto (β_ext g) |>.comp (hβ_ext g)
          exact le_of_tendsto ht (Filter.mem_of_superset hmem_g fun R₂ hR₂ => by
            show dist (β R₁) (β R₂) ≤ ε / 2
            rw [dist_eq_norm]; exact hbound_RR R₁ R₂ hR₁ hR₂)
        have ht2 : Tendsto (fun R₁ : Γ => dist (β R₁) (β_ext g)) (Filter.comap ι (𝓝 h))
            (𝓝 (dist (β_ext h) (β_ext g))) :=
          (continuous_id.dist continuous_const).tendsto (β_ext h) |>.comp (hβ_ext h)
        have hle : dist (β_ext h) (β_ext g) ≤ ε / 2 :=
          le_of_tendsto ht2 (Filter.mem_of_superset hmem_h hdist_le)
        show dist (β_ext h) (β_ext g) < ε
        linarith
      have hβ_ext_cocycle : ∀ g₁ g₂ : G, β_ext (g₁ * g₂) = orthApply g₁.1 (β_ext g₂) + β_ext g₁ := by
        have hLHS_cont : Continuous (fun p : G × G => β_ext (p.1 * p.2)) :=
          hβ_ext_cont.comp continuous_mul
        have hRHS_cont : Continuous (fun p : G × G => orthApply p.1.1 (β_ext p.2) + β_ext p.1) :=
          (continuous_orthApply.comp
            ((continuous_subtypeVal.comp continuous_fst).prodMk
              (hβ_ext_cont.comp continuous_snd))).add (hβ_ext_cont.comp continuous_fst)
        have hdense_prod : DenseRange (Prod.map ι ι) := hι_dense.prodMap hι_dense
        have heq_fun := hdense_prod.equalizer hLHS_cont hRHS_cont (funext fun ⟨R₁, R₂⟩ => by
          simp only [Function.comp_apply, Prod.map_apply]
          have hmul_ι : ι R₁ * ι R₂ = ι (R₁ * R₂) := rfl
          rw [hmul_ι, hβ_ext_eq, hβ_ext_eq, hβ_ext_eq]
          exact hβ_cocycle R₁ R₂)
        intro g₁ g₂
        exact congrFun heq_fun (g₁, g₂)
      set p₀ : EuclideanVec d := ∫ g : G, β_ext g ∂μG
      have hβ_int : Integrable β_ext μG := hβ_ext_cont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace β_ext)
      refine ⟨p₀, fun p hp => ?_⟩
      have hpΓ : p.1 ∈ Γ := ⟨p.2, hp⟩
      set g₁ : G := ι ⟨p.1, hpΓ⟩
      have havg : p₀ = orthApply g₁.1 p₀ + β_ext g₁ := by
        calc p₀ = ∫ g₂ : G, β_ext (g₁ * g₂) ∂μG :=
              (integral_mul_left_eq_self β_ext g₁).symm
          _ = ∫ g₂ : G, (orthApply g₁.1 (β_ext g₂) + β_ext g₁) ∂μG :=
              integral_congr_ae (.of_forall fun g₂ => hβ_ext_cocycle g₁ g₂)
          _ = (∫ g₂ : G, g₁.1.1.val (β_ext g₂) ∂μG) + ∫ _g₂ : G, β_ext g₁ ∂μG :=
              integral_add (g₁.1.1.val.integrable_comp hβ_int) (integrable_const _)
          _ = orthApply g₁.1 p₀ + β_ext g₁ := by
              rw [g₁.1.1.val.integral_comp_comm hβ_int, integral_const]
              simp [p₀, orthApply]
      have hβp : β_ext g₁ = lam • p.2 := by
        rw [hβ_ext_eq ⟨p.1, hpΓ⟩]
        exact hβ_eq p hp hpΓ
      rw [← hβp]
      exact eq_sub_of_add_eq' havg.symm
  -- Step 2: Part (b) follows immediately from Part (a) by dividing by `lam ≠ 0`.
  have hPartB : lam ≠ 0 → ∃ q₀ : EuclideanVec d, ∀ p ∈ Γtilde, orthApply p.1 q₀ + p.2 = q₀ := by
    intro hlam
    obtain ⟨p₀, hp₀⟩ := hPartA
    refine ⟨lam⁻¹ • p₀, fun p hp => ?_⟩
    have h1 := hp₀ p hp
    have h2 : orthApply p.1 p₀ + lam • p.2 = p₀ := by
      rw [h1]; abel
    have h3 := congrArg (fun x : EuclideanVec d => lam⁻¹ • x) h2
    simp only [smul_add, smul_smul, inv_mul_cancel₀ hlam, one_smul] at h3
    rw [orthApply_smul]
    exact h3
  -- Step 3: Part (c) (`lam = 0` and `G` acts transitively on `S^{d-1}`).
  have hPartC : lam = 0 → ActsTransitivelyOnSphere G →
      ∃ a : ℂ, ∀ᵐ v ∂(sphereProbMeasure d), c v = a := by
    intro hlam htrans
    have hinv_Γ : ∀ R : OrthGroup (EuclideanVec d), R ∈ Γ → orthSphereOp R c = c := by
      rintro R ⟨t, ht⟩
      apply Lp.ext
      filter_upwards [coeFn_orthSphereOp R c, hcoc (R, t) ht] with v h1 h2
      rw [h1]
      simpa [hlam] using h2.symm
    have hinv_G : ∀ g : G, orthSphereOp g.1 c = c := by
      have hclosed_set : IsClosed { R : OrthGroup (EuclideanVec d) | orthSphereOp R c = c } :=
        isClosed_eq (continuous_orthSphereOp c) continuous_const
      intro g
      exact hclosed_set.closure_subset_iff.mpr hinv_Γ g.2
    set c₀ : Metric.sphere (0 : EuclideanVec d) 1 → ℂ := (Lp.aestronglyMeasurable c).mk c
    have hc₀_meas : StronglyMeasurable c₀ := (Lp.aestronglyMeasurable c).stronglyMeasurable_mk
    have hc₀_ae : (c : _ → ℂ) =ᵐ[sphereProbMeasure d] c₀ := (Lp.aestronglyMeasurable c).ae_eq_mk
    have hinv_c₀ : ∀ g : G, ∀ᵐ v ∂(sphereProbMeasure d),
        c₀ (orthSphereMap g.1⁻¹ v) = c₀ v := by
      intro g
      have hT := hinv_G g
      have h1 : (orthSphereOp g.1 c : _ → ℂ) =ᵐ[sphereProbMeasure d] (c : _ → ℂ) := by
        rw [hT]
      filter_upwards [h1, coeFn_orthSphereOp g.1 c, hc₀_ae,
        (haar_measurePreserving_orthSphereMap g.1⁻¹).quasiMeasurePreserving.ae hc₀_ae] with v hv1 hv2 hv3 hv4
      rw [← hv4, ← hv2, hv1, hv3]
    have hact_cont : Continuous (fun p : Metric.sphere (0 : EuclideanVec d) 1 × G =>
        orthSphereMap p.2.1⁻¹ p.1) :=
      continuous_orthSphereMap_uncurry.comp
        ((continuous_inv.comp (continuous_subtypeVal.comp continuous_snd)).prodMk continuous_fst)
    have hF_meas : Measurable (fun p : Metric.sphere (0 : EuclideanVec d) 1 × G =>
        ‖c₀ (orthSphereMap p.2.1⁻¹ p.1) - c₀ p.1‖ₑ) :=
      ((hc₀_meas.measurable.comp hact_cont.measurable).sub
        (hc₀_meas.measurable.comp measurable_fst)).eNorm
    have htonelli : ∫⁻ v, (∫⁻ g : G, ‖c₀ (orthSphereMap g.1⁻¹ v) - c₀ v‖ₑ ∂μG)
        ∂(sphereProbMeasure d) = 0 := by
      rw [lintegral_lintegral_swap hF_meas.aemeasurable]
      have hinner0 : ∀ g : G, ∫⁻ v, ‖c₀ (orthSphereMap g.1⁻¹ v) - c₀ v‖ₑ
          ∂(sphereProbMeasure d) = 0 := by
        intro g
        refine (lintegral_congr_ae ?_).trans lintegral_zero
        filter_upwards [hinv_c₀ g] with v hv
        simp [hv]
      simp [hinner0]
    have hae_v : ∀ᵐ v ∂(sphereProbMeasure d),
        ∀ᵐ g : G ∂μG, c₀ (orthSphereMap g.1⁻¹ v) = c₀ v := by
      have hv0 := (lintegral_eq_zero_iff (hF_meas.lintegral_prod_right')).mp htonelli
      filter_upwards [hv0] with v hv
      have hg0 := (lintegral_eq_zero_iff
        (hF_meas.comp (measurable_const.prodMk measurable_id))).mp hv
      filter_upwards [hg0] with g hg
      exact sub_eq_zero.mp (eNorm_eq_zero.mp hg)
    set v₀ : Metric.sphere (0 : EuclideanVec d) 1 :=
      ⟨stdBasisVec ⟨0, by omega⟩, by simp [stdBasisVec]⟩
    set a : ℂ := ∫ g : G, c₀ (orthSphereMap g.1⁻¹ v₀) ∂μG
    have hI_const : ∀ v : Metric.sphere (0 : EuclideanVec d) 1,
        ∫ g : G, c₀ (orthSphereMap g.1⁻¹ v) ∂μG = a := by
      intro v
      obtain ⟨h, hhG, hh⟩ := htrans v₀ v
      let hG : G := ⟨h, hhG⟩
      have hv_eq : v = orthSphereMap hG.1 v₀ := Subtype.ext hh.symm
      rw [hv_eq]
      calc ∫ g : G, c₀ (orthSphereMap g.1⁻¹ (orthSphereMap hG.1 v₀)) ∂μG
          = ∫ g : G, c₀ (orthSphereMap (hG * g).1⁻¹ (orthSphereMap hG.1 v₀)) ∂μG :=
            (integral_mul_left_eq_self
              (fun g : G => c₀ (orthSphereMap g.1⁻¹ (orthSphereMap hG.1 v₀))) hG).symm
        _ = ∫ g : G, c₀ (orthSphereMap g.1⁻¹ v₀) ∂μG := by
            refine integral_congr_ae (.of_forall fun g => ?_)
            dsimp only
            congr 1
            change orthSphereMap (hG.1 * g.1)⁻¹ (orthSphereMap hG.1 v₀) = orthSphereMap g.1⁻¹ v₀
            rw [mul_inv_rev, orthSphereMap_mul, orthSphereMap_inv_apply]
    refine ⟨a, ?_⟩
    filter_upwards [hc₀_ae, hae_v] with v hv1 hv2
    rw [hv1]
    have hconst_int : c₀ v = ∫ _g : G, c₀ v ∂μG := by
      rw [integral_const]; simp
    rw [hconst_int, ← integral_congr_ae hv2, hI_const v]
  exact ⟨hPartA, hPartB, hPartC⟩

/-- Convenience formulation of `lemma_5_1_haar_cocycle` for a bundled `Subgroup (AffOrth d)`. -/
theorem lemma_5_1_haar_cocycle_subgroup {d : ℕ} (hd : 2 ≤ d)
    (Γtilde : Subgroup (AffOrth d))
    (c : Lp ℂ 2 (sphereProbMeasure d)) (hc : c ≠ 0) (lam : ℝ)
    (hcoc : ∀ p ∈ Γtilde, ∀ᵐ v ∂(sphereProbMeasure d),
      c v = c (orthSphereMap p.rot⁻¹ v) *
        Complex.exp (-Complex.I * (lam : ℂ) * (⟪p.trans, v.1⟫_ℝ : ℂ))) :
    (∃ p₀ : EuclideanVec d, ∀ p ∈ Γtilde, lam • p.trans = p₀ - orthApply p.rot p₀) ∧
    (lam ≠ 0 → ∃ q₀ : EuclideanVec d, ∀ p ∈ Γtilde, orthApply p.rot q₀ + p.trans = q₀) ∧
    (lam = 0 →
      ActsTransitivelyOnSphere (Γtilde.map (AffOrth.linearProj d)).topologicalClosure →
      ∃ a : ℂ, ∀ᵐ v ∂(sphereProbMeasure d), c v = a) := by
  let S : Set (OrthGroup (EuclideanVec d) × EuclideanVec d) :=
    { p | (⟨p.1, p.2⟩ : AffOrth d) ∈ Γtilde }
  have h1 : ((1 : OrthGroup (EuclideanVec d)), (0 : EuclideanVec d)) ∈ S := Γtilde.one_mem
  have hmul : ∀ p ∈ S, ∀ q ∈ S, (p.1 * q.1, orthApply p.1 q.2 + p.2) ∈ S :=
    fun p hp q hq => Γtilde.mul_mem hp hq
  have hinv : ∀ p ∈ S, (p.1⁻¹, -(orthApply p.1⁻¹ p.2)) ∈ S :=
    fun p hp => Γtilde.inv_mem hp
  have hproj : affineLinearProj S h1 hmul hinv = Γtilde.map (AffOrth.linearProj d) := by
    ext R
    simp only [affineLinearProj, Subgroup.mem_mk, Subgroup.mem_map, S, AffOrth.linearProj,
      MonoidHom.coe_mk, OneHom.coe_mk, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨t, ht⟩; exact ⟨⟨R, t⟩, ht, rfl⟩
    · rintro ⟨⟨R', t⟩, ht, rfl⟩; exact ⟨t, ht⟩
  have hmain := lemma_5_1_haar_cocycle hd S h1 hmul hinv c hc lam
    (fun p hp => hcoc ⟨p.1, p.2⟩ hp)
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨p₀, hp₀⟩ := hmain.1
    exact ⟨p₀, fun p hp => hp₀ (p.rot, p.trans) hp⟩
  · intro hlam
    obtain ⟨q₀, hq₀⟩ := hmain.2.1 hlam
    exact ⟨q₀, fun p hp => hq₀ (p.rot, p.trans) hp⟩
  · intro hlam htrans
    rw [← hproj] at htrans
    exact hmain.2.2 hlam htrans

/-! ## Part 2: Lemma 5.2 (Spectral Characterization of Weak Mixing) -/

section WeakMixingSpectral

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-! ### 2.1 Basic Koopman Operator Identities -/

lemma coeFn_koopmanOp (Φ : MeasurePreservingFlow X μ) (t : ℝ) (f : Lp ℂ 2 μ) :
    (Φ.koopmanOp t f : X → ℂ) =ᵐ[μ] fun x => f (Φ.flow t x) :=
  Lp.coeFn_compMeasurePreserving f (Φ.measurePreserving t)

lemma haar_koopmanOp_zero (Φ : MeasurePreservingFlow X μ) (f : Lp ℂ 2 μ) :
    Φ.koopmanOp 0 f = f := by
  apply Lp.ext
  filter_upwards [coeFn_koopmanOp Φ 0 f] with x hx
  simpa [Φ.flow_zero] using hx

lemma haar_koopmanOp_add (Φ : MeasurePreservingFlow X μ) (s t : ℝ) (f : Lp ℂ 2 μ) :
    Φ.koopmanOp (s + t) f = Φ.koopmanOp t (Φ.koopmanOp s f) := by
  apply Lp.ext
  have hflow := Φ.flow_add s t
  have h1 := coeFn_koopmanOp Φ (s + t) f
  have h2 := coeFn_koopmanOp Φ t (Φ.koopmanOp s f)
  have h3 := (Φ.measurePreserving t).quasiMeasurePreserving.ae (coeFn_koopmanOp Φ s f)
  filter_upwards [h1, h2, h3, hflow] with x hx1 hx2 hx3 hfx
  rw [hx1, hx2, hx3, hfx]

lemma koopmanOp_comm (Φ : MeasurePreservingFlow X μ) (s t : ℝ) (f : Lp ℂ 2 μ) :
    Φ.koopmanOp s (Φ.koopmanOp t f) = Φ.koopmanOp t (Φ.koopmanOp s f) := by
  rw [← haar_koopmanOp_add Φ t s f, add_comm, haar_koopmanOp_add Φ s t f]

lemma koopmanOp_inner (Φ : MeasurePreservingFlow X μ) (t : ℝ) (f g : Lp ℂ 2 μ) :
    ⟪Φ.koopmanOp t f, Φ.koopmanOp t g⟫_ℂ = ⟪f, g⟫_ℂ :=
  (Φ.koopmanIsometry t).inner_map_map f g

lemma koopmanOp_adjoint (Φ : MeasurePreservingFlow X μ) (t : ℝ) :
    (Φ.koopmanOp t).adjoint = Φ.koopmanOp (-t) := by
  refine ContinuousLinearMap.ext fun f => ?_
  apply ext_inner_right ℂ
  intro g
  rw [ContinuousLinearMap.adjoint_inner_left]
  calc ⟪f, Φ.koopmanOp t g⟫_ℂ
      = ⟪Φ.koopmanOp (-t) f, Φ.koopmanOp (-t) (Φ.koopmanOp t g)⟫_ℂ :=
        (koopmanOp_inner Φ (-t) f (Φ.koopmanOp t g)).symm
    _ = ⟪Φ.koopmanOp (-t) f, g⟫_ℂ := by
        rw [← haar_koopmanOp_add Φ t (-t) g, add_neg_cancel, haar_koopmanOp_zero]

/-- Constant function `a` as an element of `L^2(X, μ; ℂ)`. -/
noncomputable def constLp (μ : Measure X) [IsProbabilityMeasure μ] (a : ℂ) : Lp ℂ 2 μ :=
  indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ Set.univ) a

lemma coeFn_constLp (a : ℂ) :
    (constLp μ a : X → ℂ) =ᵐ[μ] fun _ => a := by
  filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := μ) (hs := MeasurableSet.univ)
    (hμs := measure_ne_top μ Set.univ) (c := a)] with x hx
  simp [constLp]

lemma koopmanOp_constLp (Φ : MeasurePreservingFlow X μ) (t : ℝ) (a : ℂ) :
    Φ.koopmanOp t (constLp μ a) = constLp μ a := by
  apply Lp.ext
  filter_upwards [coeFn_koopmanOp Φ t (constLp μ a), coeFn_constLp (μ := μ) a,
    (Φ.measurePreserving t).quasiMeasurePreserving.ae (coeFn_constLp (μ := μ) a)] with x h1 h2 h3
  rw [h1, h2, h3]

lemma inner_constLp_one (f : Lp ℂ 2 μ) :
    ⟪constLp μ 1, f⟫_ℂ = ∫ x, f x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_constLp (μ := μ) 1] with x hx
  simp [hx]

/-! ### 2.2 Density of Measurable Rectangles in `L^2(μ ⊗ μ)` -/

/-- The closed linear span of indicator functions of measurable rectangles `A ×ˢ B` is all of
    `L^2(X × X, μ ⊗ μ; ℂ)`. -/
lemma rect_span_topologicalClosure_eq_top :
    (Submodule.span ℂ
      { f : Lp ℂ 2 (μ.prod μ) |
        ∃ (A B : Set X) (hA : MeasurableSet A) (hB : MeasurableSet B),
          f = indicatorConstLp 2 (hA.prod hB) (measure_ne_top _ _) (1 : ℂ) }).topologicalClosure =
      ⊤ := by
  set M : Submodule ℂ (Lp ℂ 2 (μ.prod μ)) :=
    (Submodule.span ℂ
      { f : Lp ℂ 2 (μ.prod μ) |
        ∃ (A B : Set X) (hA : MeasurableSet A) (hB : MeasurableSet B),
          f = indicatorConstLp 2 (hA.prod hB) (measure_ne_top _ _) (1 : ℂ) }).topologicalClosure
  have hM_closed : IsClosed (M : Set (Lp ℂ 2 (μ.prod μ))) := Submodule.isClosed_topologicalClosure _
  have hrect_mem : ∀ (A B : Set X) (hA : MeasurableSet A) (hB : MeasurableSet B),
      indicatorConstLp 2 (hA.prod hB) (measure_ne_top (μ.prod μ) _) (1 : ℂ) ∈ M :=
    fun A B hA hB => Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨A, B, hA, hB, rfl⟩)
  -- Step 1: Every measurable set indicator `1_s` lies in `M`, by π-λ induction on `generateFrom_prod`.
  have hind_mem : ∀ (s : Set (X × X)) (hs : MeasurableSet s),
      indicatorConstLp 2 hs (measure_ne_top _ _) (1 : ℂ) ∈ M := by
    intro s hs
    induction s, hs using MeasurableSpace.induction_on_inter generateFrom_prod.symm isPiSystem_prod with
    | empty =>
      have : indicatorConstLp 2 MeasurableSet.empty (measure_ne_top (μ.prod μ) ∅) (1 : ℂ) = 0 :=
        indicatorConstLp_empty
      rw [this]
      exact M.zero_mem
    | basic s hs =>
      rcases hs with ⟨A, hA, B, hB, rfl⟩
      exact hrect_mem A B hA hB
    | compl s hs ih =>
      have hsub :
          indicatorConstLp 2 hs.compl (measure_ne_top (μ.prod μ) sᶜ) (1 : ℂ) =
          indicatorConstLp 2 (MeasurableSet.univ.prod MeasurableSet.univ)
            (measure_ne_top (μ.prod μ) _) (1 : ℂ) -
          indicatorConstLp 2 hs (measure_ne_top (μ.prod μ) s) (1 : ℂ) := by
        apply Lp.ext
        filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := μ.prod μ) (hs := hs.compl)
            (hμs := measure_ne_top _ _) (c := (1 : ℂ)),
          Lp.coeFn_sub
            (indicatorConstLp 2 (MeasurableSet.univ.prod MeasurableSet.univ)
              (measure_ne_top (μ.prod μ) _) (1 : ℂ))
            (indicatorConstLp 2 hs (measure_ne_top (μ.prod μ) s) (1 : ℂ)),
          indicatorConstLp_coeFn (p := 2) (μ := μ.prod μ)
            (hs := MeasurableSet.univ.prod MeasurableSet.univ)
            (hμs := measure_ne_top _ _) (c := (1 : ℂ)),
          indicatorConstLp_coeFn (p := 2) (μ := μ.prod μ) (hs := hs)
            (hμs := measure_ne_top _ _) (c := (1 : ℂ))] with p h1 h2 h3 h4
        rw [h1, h2, Pi.sub_apply, h3, h4]
        by_cases hp : p ∈ s <;> simp [hp]
      rw [hsub]
      exact M.sub_mem (hrect_mem Set.univ Set.univ MeasurableSet.univ MeasurableSet.univ) ih
    | iUnion f hdisj hf ih =>
      set g : ℕ → Lp ℂ 2 (μ.prod μ) := fun N =>
        ∑ k ∈ Finset.range N, indicatorConstLp 2 (hf k) (measure_ne_top _ _) (1 : ℂ)
      have hgM : ∀ N, g N ∈ M := fun N => M.sum_mem fun k _ => ih k
      set target : Lp ℂ 2 (μ.prod μ) :=
        indicatorConstLp 2 (MeasurableSet.iUnion hf) (measure_ne_top _ _) (1 : ℂ)
      have htend : Tendsto g atTop (𝓝 target) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        have htail : Tendsto (fun N => (μ.prod μ) (⋃ n ≥ N, f n)) atTop (𝓝 0) := by
          have hanti : Antitone (fun N : ℕ => ⋃ n ≥ N, f n) := fun m n hmn =>
            Set.iUnion₂_mono' fun k hk => ⟨k, le_trans hmn hk, Set.Subset.rfl⟩
          have hinter : (⋂ N : ℕ, ⋃ n ≥ N, f n) = ∅ := by
            ext p
            simp only [Set.mem_iInter, Set.mem_iUnion, Set.mem_empty_iff_false, iff_false, not_forall,
              not_exists]
            by_cases hp : ∃ k, p ∈ f k
            · obtain ⟨k, hk⟩ := hp
              refine ⟨k + 1, fun n hn hpn => ?_⟩
              have hne : k ≠ n := by omega
              exact Set.disjoint_left.mp (hdisj hne) hk hpn
            · push Not at hp
              exact ⟨0, fun n _ => hp n⟩
          have hmeas : ∀ N, NullMeasurableSet (⋃ n ≥ N, f n) (μ.prod μ) := fun N =>
            (MeasurableSet.biUnion (Set.to_countable _) fun n _ => hf n).nullMeasurableSet
          simpa only [Function.comp_def, hinter, measure_empty] using
            tendsto_measure_iInter_atTop hmeas hanti ⟨0, measure_ne_top _ _⟩
        have hreal : Tendsto (fun N => ((μ.prod μ) (⋃ n ≥ N, f n)).toReal) atTop (𝓝 0) := by
          simpa only [Function.comp_def, ENNReal.toReal_zero] using
            (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htail
        have hev := (Metric.tendsto_nhds.mp hreal (ε ^ 2) (sq_pos_of_pos hε))
        filter_upwards [hev] with N hN
        rw [dist_zero_right, Real.norm_of_nonneg ENNReal.toReal_nonneg] at hN
        rw [dist_eq_norm]
        have hsum_ae : ∀ n : ℕ, (g n : X × X → ℂ) =ᵐ[μ.prod μ]
            fun p => ∑ k ∈ Finset.range n, (f k).indicator (fun _ => (1 : ℂ)) p := by
          intro n
          induction n with
          | zero =>
            filter_upwards [Lp.coeFn_zero ℂ 2 (μ.prod μ)] with p hp
            simp [g]
          | succ n ihn =>
            have hg_succ : g (n + 1) = g n +
                indicatorConstLp 2 (hf n) (measure_ne_top (μ.prod μ) (f n)) (1 : ℂ) := by
              simp [g, Finset.sum_range_succ]
            rw [hg_succ]
            filter_upwards [Lp.coeFn_add (g n) _, ihn,
              indicatorConstLp_coeFn (p := 2) (μ := μ.prod μ) (hs := hf n)
                (hμs := measure_ne_top _ _) (c := (1 : ℂ))] with p h1 h2 h3
            rw [h1, Pi.add_apply, h2, h3, Finset.sum_range_succ]
        have hdiff_eq : target - g N =
            indicatorConstLp 2
              (MeasurableSet.biUnion (Set.to_countable _) fun n _ => hf n)
              (measure_ne_top (μ.prod μ) (⋃ n ≥ N, f n)) (1 : ℂ) := by
          apply Lp.ext
          filter_upwards [Lp.coeFn_sub target (g N),
            indicatorConstLp_coeFn (p := 2) (μ := μ.prod μ) (hs := MeasurableSet.iUnion hf)
              (hμs := measure_ne_top _ _) (c := (1 : ℂ)),
            hsum_ae N,
            indicatorConstLp_coeFn (p := 2) (μ := μ.prod μ)
              (hs := MeasurableSet.biUnion (Set.to_countable _) fun n _ => hf n)
              (hμs := measure_ne_top _ _) (c := (1 : ℂ))] with p h1 h2 h3 h4
          rw [h1, Pi.sub_apply, h2, h3, h4]
          by_cases hp : ∃ k, p ∈ f k
          · obtain ⟨k, hpk⟩ := hp
            have huniq : ∀ j, p ∈ f j ↔ j = k := fun j =>
              ⟨fun hj => by_contra fun hne => Set.disjoint_left.mp (hdisj hne) hj hpk,
               fun hjk => hjk ▸ hpk⟩
            have hun : p ∈ ⋃ n, f n := Set.mem_iUnion.mpr ⟨k, hpk⟩
            rw [Set.indicator_of_mem hun]
            by_cases hkN : k < N
            · have hsum1 : (∑ j ∈ Finset.range N, (f j).indicator (fun _ => (1 : ℂ)) p) = 1 := by
                rw [Finset.sum_eq_single k]
                · exact Set.indicator_of_mem hpk _
                · intro j _ hjk
                  exact Set.indicator_of_notMem (by rw [huniq]; exact hjk) _
                · intro hmem; exact absurd (Finset.mem_range.mpr hkN) hmem
              have hnot : p ∉ ⋃ n ≥ N, f n := by
                simp only [Set.mem_iUnion, not_exists]
                intro n hn hpn
                have := (huniq n).mp hpn
                omega
              rw [hsum1, sub_self, Set.indicator_of_notMem hnot]
            · have hsum0 : (∑ j ∈ Finset.range N, (f j).indicator (fun _ => (1 : ℂ)) p) = 0 := by
                refine Finset.sum_eq_zero fun j hj => ?_
                have hjk : j ≠ k := by
                  have := Finset.mem_range.mp hj
                  omega
                exact Set.indicator_of_notMem (by rw [huniq]; exact hjk) _
              have hmem_tail : p ∈ ⋃ n ≥ N, f n := by
                simp only [Set.mem_iUnion]
                exact ⟨k, le_of_not_gt hkN, hpk⟩
              rw [hsum0, sub_zero, Set.indicator_of_mem hmem_tail]
          · push Not at hp
            have hnot1 : p ∉ ⋃ n, f n := by simp [hp]
            have hnot2 : p ∉ ⋃ n ≥ N, f n := by simp [hp]
            have hsum0 : (∑ j ∈ Finset.range N, (f j).indicator (fun _ => (1 : ℂ)) p) = 0 :=
              Finset.sum_eq_zero fun j _ => Set.indicator_of_notMem (hp j) _
            rw [Set.indicator_of_notMem hnot1, hsum0, sub_zero, Set.indicator_of_notMem hnot2]
        rw [norm_sub_rev, hdiff_eq, norm_indicatorConstLp (by norm_num) (by norm_num)]
        simp only [norm_one, one_mul, ENNReal.toReal_ofNat, measureReal_def]
        rw [← Real.sqrt_eq_rpow]
        exact (Real.sqrt_lt' hε).mpr hN
      exact hM_closed.mem_of_tendsto htend (Filter.Eventually.of_forall hgM)
  -- Step 2: Every simple function in `Lp ℂ 2 (μ.prod μ)` lies in `M`, and simple functions are dense.
  rw [eq_top_iff]
  intro f _
  have hdense := MeasureTheory.Lp.simpleFunc.dense (E := ℂ) (p := 2) (μ := μ.prod μ) (by norm_num)
  have hsf_le : ∀ g : Lp.simpleFunc ℂ 2 (μ.prod μ), (g : Lp ℂ 2 (μ.prod μ)) ∈ M := by
    intro g
    induction g using Lp.simpleFunc.induction (by norm_num : (2 : ℝ≥0∞) ≠ ∞) with
    | add h1 h2 _ ih1 ih2 => exact M.add_mem ih1 ih2
    | @indicatorConst c s hs hμs =>
      have heq : (Lp.simpleFunc.indicatorConst 2 hs hμs.ne c : Lp ℂ 2 (μ.prod μ)) =
          c • indicatorConstLp 2 hs hμs.ne (1 : ℂ) := by
        rw [Lp.simpleFunc.coe_indicatorConst]
        apply Lp.ext
        filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := μ.prod μ) (hs := hs) (hμs := hμs.ne) (c := c),
          Lp.coeFn_smul c (indicatorConstLp 2 hs hμs.ne (1 : ℂ)),
          indicatorConstLp_coeFn (p := 2) (μ := μ.prod μ) (hs := hs) (hμs := hμs.ne) (c := (1 : ℂ))] with p h1 h2 h3
        rw [h1, h2, Pi.smul_apply, h3]
        by_cases hp : p ∈ s <;> simp [hp]
      rw [heq]
      exact M.smul_mem c (hind_mem s hs)
  have hsub : (Lp.simpleFunc ℂ 2 (μ.prod μ) : Set (Lp ℂ 2 (μ.prod μ))) ⊆ (M : Set _) :=
    fun x hx => hsf_le ⟨x, hx⟩
  have hcl := closure_mono hsub
  rw [hM_closed.closure_eq, hdense.closure_eq] at hcl
  exact hcl (Set.mem_univ f)

/-! ### 2.3 Hilbert-Schmidt Integral Operator `hsOp` -/

/-- Pointwise integral kernel action `(hsFun K h)(x) = ∫ y, K(x, y) * h(y) ∂μ`. -/
noncomputable def hsFun (K : Lp ℂ 2 (μ.prod μ)) (h : Lp ℂ 2 μ) (x : X) : ℂ :=
  ∫ y, K (x, y) * h y ∂μ

lemma hsFun_memLp_and_norm_le (K : Lp ℂ 2 (μ.prod μ)) (h : Lp ℂ 2 μ) :
    MemLp (hsFun K h) 2 μ ∧ eLpNorm (hsFun K h) 2 μ ≤ eLpNorm K 2 (μ.prod μ) * eLpNorm h 2 μ := by
  set K₀ : X × X → ℂ := (Lp.aestronglyMeasurable K).mk K
  have hK₀_m : StronglyMeasurable K₀ := (Lp.aestronglyMeasurable K).stronglyMeasurable_mk
  have hK₀_ae : (K : X × X → ℂ) =ᵐ[μ.prod μ] K₀ := (Lp.aestronglyMeasurable K).ae_eq_mk
  have hK_m : AEStronglyMeasurable (fun p : X × X => K p * h p.2) (μ.prod μ) :=
    (Lp.aestronglyMeasurable K).mul
      ((Lp.aestronglyMeasurable h).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hmeas : AEStronglyMeasurable (hsFun K h) μ := hK_m.integral_prod_right'
  have hbound : eLpNorm (hsFun K h) 2 μ ≤ eLpNorm K 2 (μ.prod μ) * eLpNorm h 2 μ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hmeas,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) (Lp.aestronglyMeasurable K),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) (Lp.aestronglyMeasurable h)]
    simp only [ENNReal.toReal_ofNat, one_div]
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    have hK_sq : ∫⁻ p, ‖K p‖ₑ ^ (2 : ℝ) ∂(μ.prod μ) =
        ∫⁻ x, (∫⁻ y, ‖K₀ (x, y)‖ₑ ^ (2 : ℝ) ∂μ) ∂μ := by
      rw [lintegral_congr_ae (hK₀_ae.mono fun p hp => by rw [hp])]
      exact lintegral_prod _ (hK₀_m.eNorm.pow_const 2).aemeasurable
    rw [hK_sq, ← lintegral_mul_const'' _ (hK₀_m.eNorm.pow_const 2).lintegral_prod_right'.aemeasurable]
    have hae_x : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, K (x, y) = K₀ (x, y) :=
      Measure.ae_ae_of_ae_prod hK₀_ae
    refine lintegral_mono_ae ?_
    filter_upwards [hae_x] with x hx
    have hhs_eq : hsFun K h x = ∫ y, K₀ (x, y) * h y ∂μ :=
      integral_congr_ae (hx.mono fun y hy => by dsimp only; rw [hy])
    have h1 : ‖hsFun K h x‖ₑ ≤ ∫⁻ y, ‖K₀ (x, y)‖ₑ * ‖h y‖ₑ ∂μ := by
      rw [hhs_eq]
      calc ‖∫ y, K₀ (x, y) * h y ∂μ‖ₑ
          ≤ ∫⁻ y, ‖K₀ (x, y) * h y‖ₑ ∂μ := eNorm_integral_le_lintegral_eNorm _
        _ = ∫⁻ y, ‖K₀ (x, y)‖ₑ * ‖h y‖ₑ ∂μ := by simp
    have hconj : Real.HolderConjugate 2 2 := by constructor <;> norm_num
    have hK₀_x : AEMeasurable (fun y => ‖K₀ (x, y)‖ₑ) μ :=
      (hK₀_m.eNorm.comp (measurable_const.prodMk measurable_id)).aemeasurable
    have hholder : ∫⁻ y, ‖K₀ (x, y)‖ₑ * ‖h y‖ₑ ∂μ ≤
        (∫⁻ y, ‖K₀ (x, y)‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) *
        (∫⁻ y, ‖h y‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) :=
      ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj hK₀_x (Lp.aestronglyMeasurable h).eNorm
    have hpow := ENNReal.rpow_le_rpow (h1.trans hholder) (by norm_num : (0 : ℝ) ≤ 2)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at hpow
    simpa using hpow
  exact ⟨(memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mpr
      (lt_of_le_of_lt hbound (ENNReal.mul_lt_top (Lp.eLpNorm_lt_top K) (Lp.eLpNorm_lt_top h))),
    hbound⟩

lemma hsFun_integrable_prod (K : Lp ℂ 2 (μ.prod μ)) (h : Lp ℂ 2 μ) :
    Integrable (fun p : X × X => K p * h p.2) (μ.prod μ) := by
  have h1 : MemLp K 2 (μ.prod μ) := Lp.memLp K
  have h2 : MemLp (fun p : X × X => h p.2) 2 (μ.prod μ) :=
    (Lp.memLp h).comp_measurePreserving MeasureTheory.measurePreserving_snd
  exact h1.integrable_mul h2

/-- The Hilbert-Schmidt integral operator `T_K : L^2(μ) →L[ℂ] L^2(μ)` associated to `K ∈ L^2(μ ⊗ μ)`. -/
noncomputable def hsOpCLM (K : Lp ℂ 2 (μ.prod μ)) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun h => (hsFun_memLp_and_norm_le K h).1.toLp (hsFun K h)
      map_add' := fun h₁ h₂ => by
        apply Lp.ext
        have hInt1 := (hsFun_integrable_prod K h₁).prod_right_ae
        have hInt2 := (hsFun_integrable_prod K h₂).prod_right_ae
        filter_upwards [(hsFun_memLp_and_norm_le K (h₁ + h₂)).1.coeFn_toLp,
          Lp.coeFn_add ((hsFun_memLp_and_norm_le K h₁).1.toLp _)
            ((hsFun_memLp_and_norm_le K h₂).1.toLp _),
          (hsFun_memLp_and_norm_le K h₁).1.coeFn_toLp,
          (hsFun_memLp_and_norm_le K h₂).1.coeFn_toLp, hInt1, hInt2] with x hx1 hx2 hx3 hx4 hi1 hi2
        rw [hx1, hx2, Pi.add_apply, hx3, hx4]
        simp only [hsFun]
        rw [← integral_add hi1 hi2]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add h₁ h₂] with y hy
        rw [hy, Pi.add_apply, mul_add]
      map_smul' := fun c h => by
        apply Lp.ext
        filter_upwards [(hsFun_memLp_and_norm_le K (c • h)).1.coeFn_toLp,
          Lp.coeFn_smul c ((hsFun_memLp_and_norm_le K h).1.toLp _),
          (hsFun_memLp_and_norm_le K h).1.coeFn_toLp] with x hx1 hx2 hx3
        simp only [RingHom.id_apply] at hx1 hx2 hx3 ⊢
        rw [hx1, hx2, Pi.smul_apply, hx3]
        simp only [hsFun, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c h] with y hy
        rw [hy, Pi.smul_apply, smul_eq_mul]
        ring }
    ‖K‖
    (fun h => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Lp.norm_toLp, Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono
        (ENNReal.mul_ne_top (Lp.eLpNorm_lt_top K).ne (Lp.eLpNorm_lt_top h).ne)
        (hsFun_memLp_and_norm_le K h).2)

lemma coeFn_hsOpCLM (K : Lp ℂ 2 (μ.prod μ)) (h : Lp ℂ 2 μ) :
    (hsOpCLM K h : X → ℂ) =ᵐ[μ] hsFun K h := by
  simpa [hsOpCLM] using (hsFun_memLp_and_norm_le K h).1.coeFn_toLp

/-- `K ↦ hsOpCLM K` as a bounded linear map `L^2(μ ⊗ μ) →L[ℂ] (L^2(μ) →L[ℂ] L^2(μ))`. -/
noncomputable def hsOp : Lp ℂ 2 (μ.prod μ) →L[ℂ] (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :=
  LinearMap.mkContinuous
    { toFun := hsOpCLM
      map_add' := fun K₁ K₂ => by
        refine ContinuousLinearMap.ext fun h => ?_
        apply Lp.ext
        have hInt1 := (hsFun_integrable_prod K₁ h).prod_right_ae
        have hInt2 := (hsFun_integrable_prod K₂ h).prod_right_ae
        have hae := Measure.ae_ae_of_ae_prod (Lp.coeFn_add K₁ K₂)
        filter_upwards [coeFn_hsOpCLM (K₁ + K₂) h,
          Lp.coeFn_add (hsOpCLM K₁ h) (hsOpCLM K₂ h),
          coeFn_hsOpCLM K₁ h, coeFn_hsOpCLM K₂ h, hInt1, hInt2, hae] with x h1 h2 h3 h4 hi1 hi2 hadd
        change (hsOpCLM (K₁ + K₂) h : X → ℂ) x = (hsOpCLM K₁ h + hsOpCLM K₂ h : Lp ℂ 2 μ) x
        rw [h1, h2, Pi.add_apply, h3, h4]
        simp only [hsFun]
        rw [← integral_add hi1 hi2]
        refine integral_congr_ae ?_
        filter_upwards [hadd] with y hy
        rw [hy, Pi.add_apply, add_mul]
      map_smul' := fun c K => by
        refine ContinuousLinearMap.ext fun h => ?_
        apply Lp.ext
        have hae := Measure.ae_ae_of_ae_prod (Lp.coeFn_smul c K)
        filter_upwards [coeFn_hsOpCLM (c • K) h,
          Lp.coeFn_smul c (hsOpCLM K h), coeFn_hsOpCLM K h, hae] with x h1 h2 h3 hsm
        change (hsOpCLM (c • K) h : X → ℂ) x = (c • hsOpCLM K h : Lp ℂ 2 μ) x
        rw [h1, h2, Pi.smul_apply, h3]
        simp only [hsFun, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [hsm] with y hy
        rw [hy, Pi.smul_apply, smul_eq_mul, mul_assoc] }
    1
    (fun K => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg K) fun h => ?_
      dsimp only [hsOpCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Lp.norm_toLp, Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono
        (ENNReal.mul_ne_top (Lp.eLpNorm_lt_top K).ne (Lp.eLpNorm_lt_top h).ne)
        (hsFun_memLp_and_norm_le K h).2)

lemma coeFn_hsOp (K : Lp ℂ 2 (μ.prod μ)) (h : Lp ℂ 2 μ) :
    (hsOp K h : X → ℂ) =ᵐ[μ] hsFun K h := by
  dsimp only [hsOp, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact coeFn_hsOpCLM K h

/-- For a rectangle indicator `1_{A ×ˢ B}`, `hsOp` is the rank-one operator `h ↦ ⟪1_B, h⟫ • 1_A`. -/
lemma hsOp_rect {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    hsOp (indicatorConstLp 2 (hA.prod hB) (measure_ne_top (μ.prod μ) _) (1 : ℂ)) =
      (innerSL ℂ (indicatorConstLp 2 hB (measure_ne_top μ _) (1 : ℂ))).smulRight
        (indicatorConstLp 2 hA (measure_ne_top μ _) (1 : ℂ)) := by
  refine ContinuousLinearMap.ext fun h => ?_
  apply Lp.ext
  have hae_rect := Measure.ae_ae_of_ae_prod
    (indicatorConstLp_coeFn (p := 2) (μ := μ.prod μ) (hs := hA.prod hB)
      (hμs := measure_ne_top (μ.prod μ) _) (c := (1 : ℂ)))
  filter_upwards [coeFn_hsOp _ h,
    Lp.coeFn_smul (⟪indicatorConstLp 2 hB (measure_ne_top μ _) (1 : ℂ), h⟫_ℂ)
      (indicatorConstLp 2 hA (measure_ne_top μ _) (1 : ℂ)),
    indicatorConstLp_coeFn (p := 2) (μ := μ) (hs := hA) (hμs := measure_ne_top μ _) (c := (1 : ℂ)),
    hae_rect] with x h1 h2 h3 h4
  simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  rw [h1, h2, Pi.smul_apply, h3, hsFun]
  have hinner : ⟪indicatorConstLp 2 hB (measure_ne_top μ _) (1 : ℂ), h⟫_ℂ =
      ∫ y, B.indicator (fun _ => (1 : ℂ)) y * h y ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := μ) (hs := hB)
      (hμs := measure_ne_top μ _) (c := (1 : ℂ))] with y hy
    rw [hy]
    by_cases hyB : y ∈ B <;> simp [hyB]
  rw [smul_eq_mul, hinner]
  by_cases hxA : x ∈ A
  · simp only [Set.indicator_of_mem hxA, mul_one]
    refine integral_congr_ae ?_
    filter_upwards [h4] with y hy
    rw [hy]
    by_cases hyB : y ∈ B <;> simp [Set.mem_prod, hxA, hyB]
  · simp only [Set.indicator_of_notMem hxA, mul_zero]
    rw [integral_congr_ae (h4.mono fun y hy => by
      rw [hy, Set.indicator_of_notMem (by simp [Set.mem_prod, hxA]), zero_mul])]
    simp

/-- Every rank-one operator `φ.smulRight v` is compact. -/
lemma isCompactOperator_smulRight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (φ : E →L[ℂ] ℂ) (v : E) :
    IsCompactOperator (φ.smulRight v) := by
  have hid : IsCompactOperator (id : ℂ → ℂ) :=
    (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℂ) (E := ℂ)).mpr inferInstance
  let f : ℂ →L[ℂ] E := (ContinuousLinearMap.id ℂ ℂ).smulRight v
  have hcomp : (φ.smulRight v : E → E) = (f : ℂ → E) ∘ (id : ℂ → ℂ) ∘ (φ : E → ℂ) := by
    ext x; simp [f]
  rw [hcomp]
  exact (hid.comp_clm φ).clm_comp f

/-- Every Hilbert-Schmidt integral operator `hsOp K` is a compact operator. -/
lemma isCompactOperator_hsOp (K : Lp ℂ 2 (μ.prod μ)) :
    IsCompactOperator (hsOp K) := by
  let N : Submodule ℂ (Lp ℂ 2 (μ.prod μ)) :=
    { carrier := { K | IsCompactOperator (hsOp K) }
      add_mem' := fun {a b} ha hb => by
        show IsCompactOperator (hsOp (a + b))
        rw [map_add]; exact ha.add hb
      zero_mem' := by
        show IsCompactOperator (hsOp 0)
        rw [map_zero]; exact isCompactOperator_zero
      smul_mem' := fun c {a} ha => by
        show IsCompactOperator (hsOp (c • a))
        rw [map_smul]; exact ha.smul c }
  have hN_closed : IsClosed (N : Set (Lp ℂ 2 (μ.prod μ))) :=
    isClosed_setOfPred_isCompactOperator.preimage hsOp.continuous
  have hspan : (Submodule.span ℂ
      { f : Lp ℂ 2 (μ.prod μ) |
        ∃ (A B : Set X) (hA : MeasurableSet A) (hB : MeasurableSet B),
          f = indicatorConstLp 2 (hA.prod hB) (measure_ne_top _ _) (1 : ℂ) } :
      Set (Lp ℂ 2 (μ.prod μ))) ⊆ (N : Set _) := by
    have hle : Submodule.span ℂ
        { f : Lp ℂ 2 (μ.prod μ) |
          ∃ (A B : Set X) (hA : MeasurableSet A) (hB : MeasurableSet B),
            f = indicatorConstLp 2 (hA.prod hB) (measure_ne_top _ _) (1 : ℂ) } ≤ N := by
      rw [Submodule.span_le]
      rintro _ ⟨A, B, hA, hB, rfl⟩
      show IsCompactOperator (hsOp _)
      rw [hsOp_rect hA hB]
      exact isCompactOperator_smulRight _ _
    exact hle
  have hcl : closure (Submodule.span ℂ
      { f : Lp ℂ 2 (μ.prod μ) |
        ∃ (A B : Set X) (hA : MeasurableSet A) (hB : MeasurableSet B),
          f = indicatorConstLp 2 (hA.prod hB) (measure_ne_top _ _) (1 : ℂ) } :
      Set (Lp ℂ 2 (μ.prod μ))) ⊆ (N : Set _) :=
    hN_closed.closure_subset_iff.mpr hspan
  have hmem : K ∈ closure (Submodule.span ℂ
      { f : Lp ℂ 2 (μ.prod μ) |
        ∃ (A B : Set X) (hA : MeasurableSet A) (hB : MeasurableSet B),
          f = indicatorConstLp 2 (hA.prod hB) (measure_ne_top _ _) (1 : ℂ) } :
      Set (Lp ℂ 2 (μ.prod μ))) := by
    change K ∈ (Submodule.span ℂ _).topologicalClosure
    rw [rect_span_topologicalClosure_eq_top]
    exact Submodule.mem_top
  exact hcl hmem

/-- Injectivity of `hsOp`: if `hsOp K = 0`, then `K = 0` in `L^2(μ ⊗ μ)`. -/
lemma eq_zero_of_hsOp_eq_zero {K : Lp ℂ 2 (μ.prod μ)} (hK : hsOp K = 0) : K = 0 := by
  let N : Submodule ℂ (Lp ℂ 2 (μ.prod μ)) :=
    { carrier := { f | ⟪f, K⟫_ℂ = 0 }
      add_mem' := fun {a b} ha hb => by
        show ⟪a + b, K⟫_ℂ = 0
        rw [inner_add_left, ha, hb, add_zero]
      zero_mem' := inner_zero_left K
      smul_mem' := fun c {a} ha => by
        show ⟪c • a, K⟫_ℂ = 0
        rw [inner_smul_left, ha, mul_zero] }
  have hN_closed : IsClosed (N : Set (Lp ℂ 2 (μ.prod μ))) :=
    isClosed_eq (Continuous.inner continuous_id continuous_const) continuous_const
  have hspan : (Submodule.span ℂ
      { f : Lp ℂ 2 (μ.prod μ) |
        ∃ (A B : Set X) (hA : MeasurableSet A) (hB : MeasurableSet B),
          f = indicatorConstLp 2 (hA.prod hB) (measure_ne_top _ _) (1 : ℂ) } :
      Set (Lp ℂ 2 (μ.prod μ))) ⊆ (N : Set _) := by
    have hle : Submodule.span ℂ
        { f : Lp ℂ 2 (μ.prod μ) |
          ∃ (A B : Set X) (hA : MeasurableSet A) (hB : MeasurableSet B),
            f = indicatorConstLp 2 (hA.prod hB) (measure_ne_top _ _) (1 : ℂ) } ≤ N := by
      rw [Submodule.span_le]
      rintro _ ⟨A, B, hA, hB, rfl⟩
      show ⟪indicatorConstLp 2 (hA.prod hB) (measure_ne_top _ _) (1 : ℂ), K⟫_ℂ = 0
      have h0 : ⟪indicatorConstLp 2 hA (measure_ne_top μ _) (1 : ℂ),
          hsOp K (indicatorConstLp 2 hB (measure_ne_top μ _) (1 : ℂ))⟫_ℂ = 0 := by
        simp [hK]
      rw [← h0, L2.inner_def, L2.inner_def]
      have hK_int : Integrable (fun p : X × X =>
          (A ×ˢ B).indicator (fun _ => (1 : ℂ)) p * K p) (μ.prod μ) :=
        ((Lp.memLp K).integrable one_le_two).indicator (hA.prod hB) |>.congr
          (.of_forall fun p => by by_cases hp : p ∈ A ×ˢ B <;> simp [hp])
      have hLHS : ∫ p, ⟪(indicatorConstLp 2 (hA.prod hB) (measure_ne_top (μ.prod μ) _) (1 : ℂ)) p,
          K p⟫_ℂ ∂(μ.prod μ) =
          ∫ p, (A ×ˢ B).indicator (fun _ => (1 : ℂ)) p * K p ∂(μ.prod μ) := by
        refine integral_congr_ae ?_
        filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := μ.prod μ) (hs := hA.prod hB)
          (hμs := measure_ne_top _ _) (c := (1 : ℂ))] with p hp
        rw [hp, RCLike.inner_apply, mul_comm]
        by_cases h : p ∈ A ×ˢ B <;> simp [h]
      rw [hLHS, integral_prod _ hK_int]
      refine integral_congr_ae ?_
      filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := μ) (hs := hA)
          (hμs := measure_ne_top μ _) (c := (1 : ℂ)),
        coeFn_hsOp K (indicatorConstLp 2 hB (measure_ne_top μ _) (1 : ℂ))] with x hx1 hx2
      rw [RCLike.inner_apply, mul_comm, hx1, hx2, hsFun]
      by_cases hxA : x ∈ A
      · simp only [Set.indicator_of_mem hxA, map_one, one_mul]
        refine integral_congr_ae ?_
        filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := μ) (hs := hB)
          (hμs := measure_ne_top μ _) (c := (1 : ℂ))] with y hy
        rw [hy]
        by_cases hyB : y ∈ B <;> simp [Set.mem_prod, hxA, hyB]
      · simp only [Set.indicator_of_notMem hxA, map_zero, zero_mul]
        refine integral_eq_zero_of_ae (.of_forall fun y => ?_)
        simp [Set.mem_prod, hxA]
    exact hle
  have hcl : closure (Submodule.span ℂ
      { f : Lp ℂ 2 (μ.prod μ) |
        ∃ (A B : Set X) (hA : MeasurableSet A) (hB : MeasurableSet B),
          f = indicatorConstLp 2 (hA.prod hB) (measure_ne_top _ _) (1 : ℂ) } :
      Set (Lp ℂ 2 (μ.prod μ))) ⊆ (N : Set _) :=
    hN_closed.closure_subset_iff.mpr hspan
  have hmem : K ∈ closure (Submodule.span ℂ
      { f : Lp ℂ 2 (μ.prod μ) |
        ∃ (A B : Set X) (hA : MeasurableSet A) (hB : MeasurableSet B),
          f = indicatorConstLp 2 (hA.prod hB) (measure_ne_top _ _) (1 : ℂ) } :
      Set (Lp ℂ 2 (μ.prod μ))) := by
    change K ∈ (Submodule.span ℂ _).topologicalClosure
    rw [rect_span_topologicalClosure_eq_top]
    exact Submodule.mem_top
  exact inner_self_eq_zero.mp (hcl hmem)

/-- If `K ∈ L^2(μ ⊗ μ)` is `(Φ × Φ)`-invariant, then `hsOp K` commutes with `Φ.koopmanOp t`. -/
lemma hsOp_comm_koopmanOp (Φ : MeasurePreservingFlow X μ) (K : Lp ℂ 2 (μ.prod μ))
    (hK : ∀ t : ℝ, ∀ᵐ p ∂(μ.prod μ), K (Φ.flow t p.1, Φ.flow t p.2) = K p) (t : ℝ) :
    (Φ.koopmanOp t).comp (hsOp K) = (hsOp K).comp (Φ.koopmanOp t) := by
  refine ContinuousLinearMap.ext fun h => ?_
  apply Lp.ext
  have hae_K : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, K (Φ.flow t x, Φ.flow t y) = K (x, y) :=
    Measure.ae_ae_of_ae_prod (hK t)
  have hInt_x := (Φ.measurePreserving t).quasiMeasurePreserving.ae
    (hsFun_integrable_prod K h).prod_right_ae
  filter_upwards [coeFn_koopmanOp Φ t (hsOp K h),
    (Φ.measurePreserving t).quasiMeasurePreserving.ae (coeFn_hsOp K h),
    coeFn_hsOp K (Φ.koopmanOp t h), hae_K, hInt_x] with x h1 h2 h3 hxK hxInt
  simp only [ContinuousLinearMap.comp_apply]
  rw [h1, h2, h3]
  simp only [hsFun]
  have hchg : ∫ y, K (Φ.flow t x, y) * h y ∂μ =
      ∫ y, K (Φ.flow t x, Φ.flow t y) * h (Φ.flow t y) ∂μ := by
    have hmap := integral_map (Φ.measurable_flow t).aemeasurable
      (f := fun y => K (Φ.flow t x, y) * h y)
      (by rw [(Φ.measurePreserving t).map_eq]; exact hxInt.aestronglyMeasurable)
    rw [(Φ.measurePreserving t).map_eq] at hmap
    exact hmap
  rw [hchg]
  refine integral_congr_ae ?_
  filter_upwards [hxK, coeFn_koopmanOp Φ t h] with y hyK hyh
  rw [hyK, hyh]

/-! ### 2.4 Commuting Family of Endomorphisms on Finite-Dimensional `ℂ`-Vector Space -/

/-- Any commuting family of endomorphisms on a nonzero finite-dimensional complex vector space
    admits a common nonzero eigenvector. -/
lemma exists_common_eigenvector_of_commute {ι : Type*} :
    ∀ (n : ℕ) {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
      (_hn : Module.finrank ℂ V ≤ n)
      (F : ι → Module.End ℂ V) (_hcomm : ∀ i j, F i ∘ₗ F j = F j ∘ₗ F i),
      ∃ v : V, v ≠ 0 ∧ ∀ i, ∃ c : ℂ, F i v = c • v := by
  intro n
  induction n with
  | zero =>
    intro V _ _ _ _ hn
    exfalso
    have hpos : 0 < Module.finrank ℂ V := Module.finrank_pos
    omega
  | succ n ih =>
    intro V _ _ _ _ hn F hcomm
    by_cases hscalar : ∀ i, ∃ c : ℂ, F i = c • LinearMap.id
    · obtain ⟨v, hv⟩ := exists_ne (0 : V)
      refine ⟨v, hv, fun i => ?_⟩
      obtain ⟨c, hc⟩ := hscalar i
      exact ⟨c, by simp [hc]⟩
    · push Not at hscalar
      obtain ⟨i₀, hi₀⟩ := hscalar
      obtain ⟨c₀, hc₀⟩ := Module.End.exists_eigenvalue (F i₀)
      set W : Submodule ℂ V := Module.End.eigenspace (F i₀) c₀
      have hW_ne_bot : W ≠ ⊥ := hc₀
      have hW_nontriv : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW_ne_bot
      have hW_ne_top : W ≠ ⊤ := by
        intro htop
        apply hi₀ c₀
        ext v
        have hv : v ∈ W := htop.symm ▸ Submodule.mem_top
        simpa [W, Module.End.mem_eigenspace_iff] using hv
      have hW_lt : Module.finrank ℂ W < Module.finrank ℂ V :=
        Submodule.finrank_lt hW_ne_top
      have hW_inv : ∀ i, ∀ w ∈ W, F i w ∈ W := by
        intro i w hw
        rw [Module.End.mem_eigenspace_iff] at hw ⊢
        calc F i₀ (F i w) = (F i₀ ∘ₗ F i) w := rfl
          _ = (F i ∘ₗ F i₀) w := by rw [hcomm i₀ i]
          _ = F i (F i₀ w) := rfl
          _ = F i (c₀ • w) := by rw [hw]
          _ = c₀ • F i w := map_smul (F i) c₀ w
      let F' : ι → Module.End ℂ W := fun i => (F i).restrict (hW_inv i)
      have hcomm' : ∀ i j, F' i ∘ₗ F' j = F' j ∘ₗ F' i := by
        intro i j
        refine LinearMap.ext fun ⟨w, hw⟩ => Subtype.ext ?_
        exact LinearMap.congr_fun (hcomm i j) w
      obtain ⟨w, hw0, hweig⟩ := ih (V := W) (by omega) F' hcomm'
      refine ⟨w.1, fun h => hw0 (Subtype.ext h), fun i => ?_⟩
      obtain ⟨c, hc⟩ := hweig i
      exact ⟨c, congrArg Subtype.val hc⟩

/-! ### 2.5 Continuous Unitary Characters of `(ℝ, +)` -/

/-- Every continuous homomorphism `χ : ℝ → S¹ ⊂ ℂ` has the form `χ(t) = exp(i λ t)` for some `λ ∈ ℝ`. -/
lemma exists_exp_of_continuous_hom_unitary (χ : ℝ → ℂ)
    (hcont : Continuous χ) (h0 : χ 0 = 1)
    (hadd : ∀ s t : ℝ, χ (s + t) = χ s * χ t)
    (hnorm : ∀ t : ℝ, ‖χ t‖ = 1) :
    ∃ lam : ℝ, ∀ t : ℝ, χ t = Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)) := by
  have hre0 : (χ 0).re = 1 := by rw [h0]; simp
  have hre_cont : Continuous (fun s : ℝ => (χ s).re) := Complex.continuous_re.comp hcont
  have hnhds : { s : ℝ | (1 / 2 : ℝ) < (χ s).re } ∈ 𝓝 (0 : ℝ) :=
    (isOpen_lt continuous_const hre_cont).mem_nhds (by simp [hre0]; norm_num)
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp hnhds
  set δ' : ℝ := δ / 2
  have hδ'_pos : 0 < δ' := half_pos hδ_pos
  have hre_ge : ∀ s ∈ Set.Icc (0 : ℝ) δ', (1 / 2 : ℝ) ≤ (χ s).re := by
    intro s hs
    have hball : s ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      have hs2 : s ≤ δ / 2 := hs.2
      linarith
    exact (hδ_ball hball).le
  set C : ℂ := ∫ s in (0 : ℝ)..δ', χ s
  have hC_ne : C ≠ 0 := by
    intro hC0
    have hreC : C.re = ∫ s in (0 : ℝ)..δ', (χ s).re := by
      have hint : IntervalIntegrable χ volume 0 δ' := hcont.intervalIntegrable 0 δ'
      exact (Complex.reCLM.intervalIntegral_comp_comm hint).symm
    have hge : (1 / 2 : ℝ) * δ' ≤ ∫ s in (0 : ℝ)..δ', (χ s).re := by
      calc (1 / 2 : ℝ) * δ' = ∫ _s in (0 : ℝ)..δ', (1 / 2 : ℝ) := by simp; ring
        _ ≤ ∫ s in (0 : ℝ)..δ', (χ s).re :=
          intervalIntegral.integral_mono_on hδ'_pos.le intervalIntegrable_const
            (hre_cont.intervalIntegrable 0 δ') hre_ge
    rw [hC0, Complex.zero_re] at hreC
    linarith
  set c : ℂ := (χ δ' - 1) / C
  have hderiv : ∀ t : ℝ, HasDerivAt χ (c * χ t) t := by
    intro t
    have hF1 : HasDerivAt (fun x : ℝ => ∫ u in (0 : ℝ)..x, χ u) (χ t) t :=
      intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
        (hcont.stronglyMeasurableAtFilter volume (𝓝 t)) hcont.continuousAt
    have hF2 : HasDerivAt (fun x : ℝ => ∫ u in (0 : ℝ)..(x + δ'), χ u) (χ (t + δ')) t := by
      have h1 : HasDerivAt (fun y : ℝ => ∫ u in (0 : ℝ)..y, χ u) (χ (t + δ')) (t + δ') :=
        intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 (t + δ'))
          (hcont.stronglyMeasurableAtFilter volume (𝓝 (t + δ'))) hcont.continuousAt
      have h2 : HasDerivAt (fun x : ℝ => x + δ') 1 t := (hasDerivAt_id t).add_const δ'
      have h3 := h1.scomp t h2
      rw [one_smul] at h3
      exact h3
    have hsub := hF2.sub hF1
    have heq_fun : (fun x : ℝ => χ x * C) =
        (fun x : ℝ => (∫ u in (0 : ℝ)..(x + δ'), χ u) - (∫ u in (0 : ℝ)..x, χ u)) := by
      ext x
      have h1 : χ x * C = ∫ s in (0 : ℝ)..δ', χ (x + s) := by
        rw [show C = ∫ s in (0 : ℝ)..δ', χ s from rfl, ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun s _ => (hadd x s).symm
      have h2 : ∫ s in (0 : ℝ)..δ', χ (x + s) = ∫ u in x..(x + δ'), χ u := by
        have := intervalIntegral.integral_comp_add_left χ x (a := (0 : ℝ)) (b := δ')
        simpa only [add_zero] using this
      have h3 : (∫ u in (0 : ℝ)..x, χ u) + (∫ u in x..(x + δ'), χ u) =
          ∫ u in (0 : ℝ)..(x + δ'), χ u :=
        intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable 0 x) (hcont.intervalIntegrable x (x + δ'))
      rw [h1, h2]
      exact eq_sub_of_add_eq' h3
    have hsub' : HasDerivAt (fun x : ℝ => χ x * C) (χ (t + δ') - χ t) t := by
      convert hsub using 1
    have hdiv := hsub'.div_const C
    have hfun_eq : (fun x : ℝ => χ x * C / C) = χ := by
      ext x; exact mul_div_cancel_right₀ _ hC_ne
    rw [hfun_eq] at hdiv
    convert hdiv using 1
    rw [hadd t δ', mul_comm (χ t) (χ δ')]
    simp only [c]
    ring
  let g : ℝ → ℂ := fun t => χ t * Complex.exp (-(c * (t : ℂ)))
  have hg_deriv : ∀ t : ℝ, HasDerivAt g 0 t := by
    intro t
    have hexp : HasDerivAt (fun x : ℝ => Complex.exp (-(c * (x : ℂ))))
        (Complex.exp (-(c * (t : ℂ))) * (-c)) t := by
      have hlin : HasDerivAt (fun x : ℝ => -(c * (x : ℂ))) (-c) t := by
        have h1 : HasDerivAt (fun x : ℝ => (-c) * (x : ℂ)) (-c) t := by
          simpa [Complex.ofRealCLM_apply] using
            (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-c)
        refine h1.congr_of_eventuallyEq (.of_forall fun x => ?_)
        ring
      exact hlin.cexp
    convert (hderiv t).mul hexp using 1
    ring
  have hg_const : ∀ t : ℝ, g t = g 0 := fun t =>
    is_const_of_deriv_eq_zero (fun x => (hg_deriv x).differentiableAt)
      (fun x => (hg_deriv x).deriv) t 0
  have hχ_exp : ∀ t : ℝ, χ t = Complex.exp (c * (t : ℂ)) := by
    intro t
    have hgt := hg_const t
    simp only [g, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one, h0] at hgt
    calc χ t = χ t * (Complex.exp (-(c * (t : ℂ))) * Complex.exp (c * (t : ℂ))) := by
          rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = (χ t * Complex.exp (-(c * (t : ℂ)))) * Complex.exp (c * (t : ℂ)) := by ring
      _ = Complex.exp (c * (t : ℂ)) := by rw [hgt, one_mul]
  have hcre : c.re = 0 := by
    have h1 : ‖Complex.exp c‖ = 1 := by
      have := hnorm 1
      rwa [hχ_exp 1, Complex.ofReal_one, mul_one] at this
    rw [Complex.norm_exp] at h1
    exact Real.exp_injective (by simpa using h1)
  refine ⟨c.im, fun t => ?_⟩
  rw [hχ_exp t]
  congr 1
  have hc_eq : c = Complex.I * (c.im : ℂ) := by
    apply Complex.ext <;> simp [hcre]
  conv_lhs => rw [hc_eq]

/-! ### 2.6 Lemma 5.2: Spectral Characterization of Weak Mixing -/

/-- **Lemma 5.2 (Spectral Characterization of Weak Mixing, §5.1).**
    A strongly continuous measure-preserving flow `Φ` on a probability space `(X, μ)` is weakly
    mixing if every `L^2`-eigenfunction of its Koopman unitary group is a.e. constant. -/
theorem lemma_5_2_wm_spectral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] (Φ : MeasurePreservingFlow X μ)
    (hcont : Φ.StronglyContinuousKoopman)
    (heig : ∀ (lam : ℝ) (f : Lp ℂ 2 μ), f ∈ Φ.eigenspace lam →
      ∃ a : ℂ, ∀ᵐ x ∂μ, f x = a) :
    Φ.IsWeaklyMixing := by
  intro A hAm hAinv
  by_contra hnot
  push Not at hnot
  obtain ⟨hA_ne, hAc_ne⟩ := hnot
  set cA : ℂ := ((μ.prod μ).real A : ℂ)
  set K : Lp ℂ 2 (μ.prod μ) :=
    indicatorConstLp 2 hAm (measure_ne_top _ _) (1 : ℂ) - constLp (μ.prod μ) cA
  have hK_ae : (K : X × X → ℂ) =ᵐ[μ.prod μ]
      fun p => A.indicator (fun _ => (1 : ℂ)) p - cA := by
    filter_upwards [Lp.coeFn_sub
        (indicatorConstLp 2 hAm (measure_ne_top _ _) (1 : ℂ)) (constLp (μ.prod μ) cA),
      indicatorConstLp_coeFn (p := 2) (μ := μ.prod μ) (hs := hAm)
        (hμs := measure_ne_top _ _) (c := (1 : ℂ)),
      coeFn_constLp (μ := μ.prod μ) cA] with p h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  have hK_ne : K ≠ 0 := by
    intro hK0
    have hconst : ∀ᵐ p ∂(μ.prod μ), A.indicator (fun _ => (1 : ℂ)) p = cA := by
      have h0 : (K : X × X → ℂ) =ᵐ[μ.prod μ] 0 := by
        rw [hK0]; exact Lp.coeFn_zero ℂ 2 (μ.prod μ)
      filter_upwards [hK_ae, h0] with p h1 h2
      exact sub_eq_zero.mp (h1.symm.trans h2)
    have hA_ae : ∃ p ∈ A, A.indicator (fun _ => (1 : ℂ)) p = cA := by
      by_contra h
      push Not at h
      have hsub : A ⊆ { p | A.indicator (fun _ => (1 : ℂ)) p ≠ cA } := h
      exact hA_ne (measure_mono_null hsub (ae_iff.mp hconst))
    have hAc_ae : ∃ p ∈ Aᶜ, A.indicator (fun _ => (1 : ℂ)) p = cA := by
      by_contra h
      push Not at h
      have hsub : Aᶜ ⊆ { p | A.indicator (fun _ => (1 : ℂ)) p ≠ cA } := h
      exact hAc_ne (measure_mono_null hsub (ae_iff.mp hconst))
    obtain ⟨p₁, hp₁, h1⟩ := hA_ae
    obtain ⟨p₂, hp₂, h2⟩ := hAc_ae
    rw [Set.indicator_of_mem hp₁] at h1
    rw [Set.indicator_of_notMem hp₂] at h2
    have : (1 : ℂ) = 0 := h1.trans h2.symm
    norm_num at this
  have hK_inv : ∀ t : ℝ, ∀ᵐ p ∂(μ.prod μ), K (Φ.flow t p.1, Φ.flow t p.2) = K p := by
    intro t
    have hmp := Φ.prodSelf.measurePreserving t
    have hpre_eq : (fun p : X × X => A.indicator (fun _ => (1 : ℂ)) (Φ.flow t p.1, Φ.flow t p.2)) =ᵐ[μ.prod μ]
        A.indicator (fun _ => (1 : ℂ)) := by
      have hset : (Φ.prodSelf.flow t ⁻¹' A : Set (X × X)) =ᵐ[μ.prod μ] A := hAinv t
      filter_upwards [hset] with p hp
      have hiff : (Φ.flow t p.1, Φ.flow t p.2) ∈ A ↔ p ∈ A := by
        simpa [MeasurePreservingFlow.prodSelf] using hp
      by_cases h : p ∈ A
      · rw [Set.indicator_of_mem (hiff.mpr h), Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem (mt hiff.mp h), Set.indicator_of_notMem h]
    filter_upwards [hK_ae, hmp.quasiMeasurePreserving.ae hK_ae, hpre_eq] with p h1 h2 h3
    change (K : X × X → ℂ) (Φ.prodSelf.flow t p) = K p
    rw [h2, h1]
    change A.indicator (fun _ => (1 : ℂ)) (Φ.flow t p.1, Φ.flow t p.2) - cA =
      A.indicator (fun _ => (1 : ℂ)) p - cA
    rw [h3]
  set T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := hsOp K
  have hT_compact : IsCompactOperator T := isCompactOperator_hsOp K
  have hT_ne : T ≠ 0 := fun h0 => hK_ne (eq_zero_of_hsOp_eq_zero h0)
  have hT_comm : ∀ t : ℝ, (Φ.koopmanOp t).comp T = T.comp (Φ.koopmanOp t) :=
    fun t => hsOp_comm_koopmanOp Φ K hK_inv t
  have hT_const1 : T (constLp μ 1) = 0 := by
    have heig0 : T (constLp μ 1) ∈ Φ.eigenspace 0 := by
      intro t
      have hc := DFunLike.congr_fun (hT_comm t) (constLp μ 1)
      simp only [ContinuousLinearMap.comp_apply, koopmanOp_constLp, Complex.ofReal_zero,
        mul_zero, zero_mul, Complex.exp_zero, one_smul] at hc ⊢
      exact hc
    obtain ⟨a, ha⟩ := heig 0 (T (constLp μ 1)) heig0
    have hint0 : ∫ x, (T (constLp μ 1)) x ∂μ = 0 := by
      have h1 : ∫ x, (T (constLp μ 1)) x ∂μ = ∫ p, K p ∂(μ.prod μ) := by
        have hK_int : Integrable (K : X × X → ℂ) (μ.prod μ) := (Lp.memLp K).integrable one_le_two
        rw [integral_prod _ hK_int]
        refine integral_congr_ae ?_
        filter_upwards [coeFn_hsOp K (constLp μ 1)] with x hx
        rw [show T = hsOp K from rfl, hx, hsFun]
        refine integral_congr_ae ?_
        filter_upwards [coeFn_constLp (μ := μ) 1] with y hy
        rw [hy, mul_one]
      rw [h1, integral_congr_ae hK_ae,
        integral_sub ((integrable_const (1 : ℂ)).indicator hAm) (integrable_const cA),
        integral_indicator_const _ hAm, integral_const]
      simp [cA, measureReal_def]
    have ha0 : a = 0 := by
      have := integral_congr_ae ha
      rw [hint0, integral_const] at this
      simpa using this.symm
    apply Lp.ext
    filter_upwards [ha, Lp.coeFn_zero ℂ 2 μ] with x h1 _
    simp [h1, ha0]
  set S : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := T.adjoint.comp T
  have hS_compact : IsCompactOperator S := hT_compact.clm_comp T.adjoint
  have hS_symm : S.IsSymmetric := by
    intro f g
    change ⟪T.adjoint (T f), g⟫_ℂ = ⟪f, T.adjoint (T g)⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  have hS_ne : S ≠ 0 := by
    intro hS0
    apply hT_ne
    refine ContinuousLinearMap.ext fun f => ?_
    have h0 : ⟪S f, f⟫_ℂ = 0 := by rw [hS0]; simp
    have hinner : ⟪S f, f⟫_ℂ = ⟪T f, T f⟫_ℂ := by
      change ⟪T.adjoint (T f), f⟫_ℂ = ⟪T f, T f⟫_ℂ
      rw [ContinuousLinearMap.adjoint_inner_left]
    rw [hinner, inner_self_eq_zero] at h0
    simpa using h0
  have hS_comm : ∀ t : ℝ, (Φ.koopmanOp t).comp S = S.comp (Φ.koopmanOp t) := by
    intro t
    have hTadj_comm : (Φ.koopmanOp t).comp T.adjoint = T.adjoint.comp (Φ.koopmanOp t) := by
      have h1 := congrArg ContinuousLinearMap.adjoint (hT_comm (-t))
      rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
        koopmanOp_adjoint, neg_neg] at h1
      exact h1.symm
    simp only [S]
    calc (Φ.koopmanOp t).comp (T.adjoint.comp T)
        = ((Φ.koopmanOp t).comp T.adjoint).comp T := (ContinuousLinearMap.comp_assoc _ _ _).symm
      _ = (T.adjoint.comp (Φ.koopmanOp t)).comp T := by rw [hTadj_comm]
      _ = T.adjoint.comp ((Φ.koopmanOp t).comp T) := ContinuousLinearMap.comp_assoc _ _ _
      _ = T.adjoint.comp (T.comp (Φ.koopmanOp t)) := by rw [hT_comm t]
      _ = (T.adjoint.comp T).comp (Φ.koopmanOp t) := (ContinuousLinearMap.comp_assoc _ _ _).symm
  have hS_const1 : S (constLp μ 1) = 0 := by
    simp [S, hT_const1]
  have hex_eig : ∃ r : ℂ, r ≠ 0 ∧ Module.End.HasEigenvalue (S : Module.End ℂ (Lp ℂ 2 μ)) r := by
    by_contra hall
    push Not at hall
    have hzero := (ContinuousLinearMap.eq_zero_of_forall_hasEigenvalue_eq_zero hS_compact hS_symm).mp
      (fun r hr => by_contra fun hr0 => hall r hr0 hr)
    exact hS_ne hzero
  obtain ⟨r, hr_ne, hr_eig⟩ := hex_eig
  set E : Submodule ℂ (Lp ℂ 2 μ) := Module.End.eigenspace (S : Module.End ℂ (Lp ℂ 2 μ)) r
  have : FiniteDimensional ℂ E := ContinuousLinearMap.finite_dimensional_eigenspace hS_compact r hr_ne
  have : Nontrivial E := Submodule.nontrivial_iff_ne_bot.mpr hr_eig
  have hE_orth : ∀ f ∈ E, ⟪constLp μ 1, f⟫_ℂ = 0 := by
    intro f hf
    rw [Module.End.mem_eigenspace_iff] at hf
    have h1 : r * ⟪constLp μ 1, f⟫_ℂ = 0 := by
      calc r * ⟪constLp μ 1, f⟫_ℂ
          = ⟪constLp μ 1, r • f⟫_ℂ := (inner_smul_right _ _ _).symm
        _ = ⟪constLp μ 1, S f⟫_ℂ := by rw [← hf]; rfl
        _ = ⟪S (constLp μ 1), f⟫_ℂ := (hS_symm (constLp μ 1) f).symm
        _ = 0 := by rw [hS_const1, inner_zero_left]
    exact (mul_eq_zero.mp h1).resolve_left hr_ne
  have hE_inv : ∀ t : ℝ, ∀ f ∈ E, Φ.koopmanOp t f ∈ E := by
    intro t f hf
    rw [Module.End.mem_eigenspace_iff] at hf ⊢
    change S (Φ.koopmanOp t f) = r • Φ.koopmanOp t f
    have hc := DFunLike.congr_fun (hS_comm t) f
    simp only [ContinuousLinearMap.comp_apply] at hc
    rw [← hc]
    change Φ.koopmanOp t (S f) = r • Φ.koopmanOp t f
    rw [show S f = r • f from hf, map_smul]
  let F : ℝ → Module.End ℂ E := fun t => (Φ.koopmanOp t).toLinearMap.restrict (hE_inv t)
  have hF_comm : ∀ s t : ℝ, F s ∘ₗ F t = F t ∘ₗ F s := by
    intro s t
    refine LinearMap.ext fun ⟨f, hf⟩ => Subtype.ext ?_
    exact koopmanOp_comm Φ s t f
  obtain ⟨h, hh_ne, hχ_ex⟩ := exists_common_eigenvector_of_commute (Module.finrank ℂ E) le_rfl F hF_comm
  choose χ hχ using hχ_ex
  have hh_val_ne : (h : Lp ℂ 2 μ) ≠ 0 := fun h0 => hh_ne (Subtype.ext h0)
  have hU_h : ∀ t : ℝ, Φ.koopmanOp t h.1 = χ t • h.1 := fun t => congrArg Subtype.val (hχ t)
  have hχ_0 : χ 0 = 1 := by
    have h1 := hU_h 0
    rw [haar_koopmanOp_zero] at h1
    exact smul_left_injective ℂ hh_val_ne (by simpa using h1.symm)
  have hχ_add : ∀ s t : ℝ, χ (s + t) = χ s * χ t := by
    intro s t
    have h1 : χ (s + t) • h.1 = (χ s * χ t) • h.1 := by
      calc χ (s + t) • h.1 = Φ.koopmanOp (s + t) h.1 := (hU_h (s + t)).symm
        _ = Φ.koopmanOp t (Φ.koopmanOp s h.1) := haar_koopmanOp_add Φ s t h.1
        _ = Φ.koopmanOp t (χ s • h.1) := by rw [hU_h s]
        _ = χ s • Φ.koopmanOp t h.1 := map_smul (Φ.koopmanOp t) _ _
        _ = χ s • (χ t • h.1) := by rw [hU_h t]
        _ = (χ s * χ t) • h.1 := by rw [smul_smul]
    exact smul_left_injective ℂ hh_val_ne h1
  have hχ_norm : ∀ t : ℝ, ‖χ t‖ = 1 := by
    intro t
    have h1 : ‖h.1‖ = ‖χ t‖ * ‖h.1‖ := by
      calc ‖h.1‖ = ‖Φ.koopmanOp t h.1‖ := ((Φ.koopmanIsometry t).norm_map h.1).symm
        _ = ‖χ t • h.1‖ := by rw [hU_h t]
        _ = ‖χ t‖ * ‖h.1‖ := norm_smul _ _
    have hpos : ‖h.1‖ ≠ 0 := norm_ne_zero_iff.mpr hh_val_ne
    exact mul_right_cancel₀ hpos (by simpa using h1.symm)
  have hχ_cont : Continuous χ := by
    have hinner_ne : ⟪h.1, h.1⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hh_val_ne
    have hχ_eq : χ = fun t : ℝ => (⟪h.1, h.1⟫_ℂ)⁻¹ * ⟪h.1, Φ.koopmanOp t h.1⟫_ℂ := by
      ext t
      rw [hU_h t, inner_smul_right, mul_comm (χ t), ← mul_assoc, inv_mul_cancel₀ hinner_ne, one_mul]
    rw [hχ_eq]
    exact continuous_const.mul (Continuous.inner continuous_const (hcont h.1))
  obtain ⟨lam, hlam⟩ := exists_exp_of_continuous_hom_unitary χ hχ_cont hχ_0 hχ_add hχ_norm
  have hh_eig : h.1 ∈ Φ.eigenspace lam := by
    intro t
    rw [hU_h t, hlam t]
  obtain ⟨a, ha⟩ := heig lam h.1 hh_eig
  have ha0 : a = 0 := by
    have h0 := hE_orth h.1 h.2
    rw [inner_constLp_one, integral_congr_ae ha, integral_const] at h0
    simpa using h0
  apply hh_val_ne
  apply Lp.ext
  filter_upwards [ha, Lp.coeFn_zero ℂ 2 μ] with x h1 _
  simp [h1, ha0]

end WeakMixingSpectral

end PolyhedralBilliards

end
