-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.Defs
public import PolyhedralBilliards.ExternalInputs
public import PolyhedralBilliards.Sec6HardPointGas
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Section 6 Real-Number Bridge: Lemma 6.1 and Reflection-Group Classifications
(Theorems 1.4 and 1.6 and Corollary 1.5)

Bridges the exact `ℤ[√5]` / `ℚ(√5)` kernel-verified computations in
`PolyhedralBilliards.Sec6HardPointGas` to real Euclidean geometry (`EuclideanVec N`,
`RelativeHyperplane M`, `OrthGroup`, `reflectionSubgroup`) and `ReflectionNormalAlternatives`.
-/

@[expose] public section

namespace PolyhedralBilliards

open scoped BigOperators InnerProductSpace
open HardPointClassification

/-! ## Section 1: Orthogonal Group, Reflections, Gram Isometries, and Finite-Orbit Helpers -/

section OrthHelpers

variable {E E₁ E₂ : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

@[simp] lemma orthApply_one (x : E) : orthApply (1 : OrthGroup E) x = x := rfl

@[simp] lemma orthApply_mul (g h : OrthGroup E) (x : E) :
    orthApply (g * h) x = orthApply g (orthApply h x) := rfl

lemma orthApply_inv_apply (g : OrthGroup E) (x : E) :
    orthApply g⁻¹ (orthApply g x) = x := by
  change (g.1⁻¹ * g.1).val x = x
  simp

lemma orthApply_apply_inv (g : OrthGroup E) (x : E) :
    orthApply g (orthApply g⁻¹ x) = x := by
  change (g.1 * g.1⁻¹).val x = x
  simp

lemma orthApply_add (g : OrthGroup E) (x y : E) :
    orthApply g (x + y) = orthApply g x + orthApply g y :=
  g.1.val.map_add x y

lemma orthApply_smul (g : OrthGroup E) (c : ℝ) (x : E) :
    orthApply g (c • x) = c • orthApply g x :=
  g.1.val.map_smul c x

lemma orthApply_neg (g : OrthGroup E) (x : E) :
    orthApply g (-x) = -orthApply g x :=
  g.1.val.map_neg x

lemma orthApply_norm (g : OrthGroup E) (x : E) : ‖orthApply g x‖ = ‖x‖ :=
  g.2 x

lemma inner_orthApply (g : OrthGroup E) (x y : E) :
    ⟪orthApply g x, orthApply g y⟫_ℝ = ⟪x, y⟫_ℝ :=
  (orthToLinearIsometryEquiv g).inner_map_map x y

lemma orthGroup_ext {g h : OrthGroup E} (hfg : ∀ x : E, orthApply g x = orthApply h x) :
    g = h := by
  apply Subtype.ext
  apply Units.ext
  ext x
  exact hfg x

@[simp] lemma reflOrth_apply {u : E} (hu : ‖u‖ = 1) (w : E) :
    orthApply (reflOrth u hu) w = w - (2 * ⟪u, w⟫_ℝ) • u :=
  reflCLM_apply u w

lemma reflOrth_inv {u : E} (hu : ‖u‖ = 1) : (reflOrth u hu)⁻¹ = reflOrth u hu := by
  apply orthGroup_ext
  intro w
  have h : orthApply (reflOrth u hu) (orthApply (reflOrth u hu) w) = w := by
    change ((reflCLM u).comp (reflCLM u)) w = w
    rw [reflCLM_comp_self hu]
    rfl
  calc orthApply (reflOrth u hu)⁻¹ w
      = orthApply (reflOrth u hu)⁻¹ (orthApply (reflOrth u hu) (orthApply (reflOrth u hu) w)) := by
        rw [h]
    _ = orthApply (reflOrth u hu) w := orthApply_inv_apply _ _

lemma reflOrth_mem_reflectionSubgroup {S : Set E} {hS : ∀ u ∈ S, ‖u‖ = 1}
    {u : E} (hu : u ∈ S) :
    reflOrth u (hS u hu) ∈ reflectionSubgroup S hS :=
  Subgroup.subset_closure ⟨u, hu, rfl⟩

lemma orthApply_eq_of_eq_on_span {g h : OrthGroup E} {F : Set E}
    (hspan : Submodule.span ℝ F = ⊤) (heq : ∀ x ∈ F, orthApply g x = orthApply h x) :
    g = h := by
  apply orthGroup_ext
  intro x
  have hx : x ∈ Submodule.span ℝ F := by rw [hspan]; trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · intro y hy; exact heq y hy
  · simp [orthApply]
  · intro y z _ _ hy hz; rw [orthApply_add, orthApply_add, hy, hz]
  · intro a y _ hy; rw [orthApply_smul, orthApply_smul, hy]

/-- If every generator reflection `r_u` (`u ∈ S`) maps a finite spanning set `F` into itself,
    then `reflectionSubgroup S hS` is finite. -/
theorem finite_of_preserves_spanning_finite_set
    {S : Set E} (hS : ∀ u ∈ S, ‖u‖ = 1)
    {F : Set E} (hF : F.Finite) (hspan : Submodule.span ℝ F = ⊤)
    (hpres : ∀ u, ∀ hu : u ∈ S, ∀ x ∈ F, orthApply (reflOrth u (hS u hu)) x ∈ F) :
    Set.Finite (reflectionSubgroup S hS : Set (OrthGroup E)) := by
  have hGpres : ∀ g ∈ reflectionSubgroup S hS,
      (∀ x ∈ F, orthApply g x ∈ F) ∧ (∀ x ∈ F, orthApply g⁻¹ x ∈ F) := by
    intro g hg
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨u, hu, rfl⟩
      refine ⟨fun x hx => hpres u hu x hx, fun x hx => ?_⟩
      rw [reflOrth_inv]
      exact hpres u hu x hx
    · exact ⟨fun x hx => hx, fun x hx => hx⟩
    · intro a b _ _ ha hb
      refine ⟨fun x hx => ha.1 _ (hb.1 x hx), fun x hx => ?_⟩
      rw [mul_inv_rev]
      exact hb.2 _ (ha.2 x hx)
    · intro a _ ha
      refine ⟨ha.2, ?_⟩
      simpa only [inv_inv] using ha.1
  let _ : Finite F := hF.to_subtype
  let φ : reflectionSubgroup S hS → (F → F) := fun g x =>
    ⟨orthApply g.1 x.1, (hGpres g.1 g.2).1 x.1 x.2⟩
  have hφ : Function.Injective φ := by
    intro g₁ g₂ h
    apply Subtype.ext
    refine orthApply_eq_of_eq_on_span hspan (fun x hx => ?_)
    have h' := congr_arg (fun f => (f ⟨x, hx⟩).1) h
    exact h'
  have _ : Finite (reflectionSubgroup S hS) := Finite.of_injective φ hφ
  exact Set.toFinite _

/-- Conjugation of `OrthGroup` along a linear isometry equivalence `e : E₁ ≃ₗᵢ[ℝ] E₂`. -/
noncomputable def orthGroupCongr (e : E₁ ≃ₗᵢ[ℝ] E₂) : OrthGroup E₁ ≃* OrthGroup E₂ where
  toFun g :=
    ⟨⟨e.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (g.1.val.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap),
      e.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (g.1⁻¹.val.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap),
      by
        ext y
        change e (g.1.val (e.symm (e (g.1⁻¹.val (e.symm y))))) = y
        rw [e.symm_apply_apply]
        have h2 : g.1.val (g.1⁻¹.val (e.symm y)) = e.symm y := by
          change (g.1 * g.1⁻¹).val (e.symm y) = e.symm y
          rw [mul_inv_cancel]; rfl
        rw [h2, e.apply_symm_apply],
      by
        ext y
        change e (g.1⁻¹.val (e.symm (e (g.1.val (e.symm y))))) = y
        rw [e.symm_apply_apply]
        have h2 : g.1⁻¹.val (g.1.val (e.symm y)) = e.symm y := by
          change (g.1⁻¹ * g.1).val (e.symm y) = e.symm y
          rw [inv_mul_cancel]; rfl
        rw [h2, e.apply_symm_apply]⟩,
     fun y => by
      change ‖e (g.1.val (e.symm y))‖ = ‖y‖
      rw [e.norm_map, g.2, e.symm.norm_map]⟩
  invFun g :=
    ⟨⟨e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (g.1.val.comp e.toContinuousLinearEquiv.toContinuousLinearMap),
      e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (g.1⁻¹.val.comp e.toContinuousLinearEquiv.toContinuousLinearMap),
      by
        ext x
        change e.symm (g.1.val (e (e.symm (g.1⁻¹.val (e x))))) = x
        rw [e.apply_symm_apply]
        have h2 : g.1.val (g.1⁻¹.val (e x)) = e x := by
          change (g.1 * g.1⁻¹).val (e x) = e x
          rw [mul_inv_cancel]; rfl
        rw [h2, e.symm_apply_apply],
      by
        ext x
        change e.symm (g.1⁻¹.val (e (e.symm (g.1.val (e x))))) = x
        rw [e.apply_symm_apply]
        have h2 : g.1⁻¹.val (g.1.val (e x)) = e x := by
          change (g.1⁻¹ * g.1).val (e x) = e x
          rw [inv_mul_cancel]; rfl
        rw [h2, e.symm_apply_apply]⟩,
     fun x => by
      change ‖e.symm (g.1.val (e x))‖ = ‖x‖
      rw [e.symm.norm_map, g.2, e.norm_map]⟩
  left_inv g := by
    apply orthGroup_ext
    intro x
    change e.symm (e (g.1.val (e.symm (e x)))) = g.1.val x
    rw [e.symm_apply_apply, e.symm_apply_apply]
  right_inv g := by
    apply orthGroup_ext
    intro y
    change e (e.symm (g.1.val (e (e.symm y)))) = g.1.val y
    rw [e.apply_symm_apply, e.apply_symm_apply]
  map_mul' g h := by
    apply orthGroup_ext
    intro y
    change e (g.1.val (h.1.val (e.symm y))) = e (g.1.val (e.symm (e (h.1.val (e.symm y)))))
    rw [e.symm_apply_apply]

@[simp] lemma orthApply_orthGroupCongr (e : E₁ ≃ₗᵢ[ℝ] E₂) (g : OrthGroup E₁) (y : E₂) :
    orthApply (orthGroupCongr e g) y = e (orthApply g (e.symm y)) := rfl

lemma orthGroupCongr_reflOrth (e : E₁ ≃ₗᵢ[ℝ] E₂) {u : E₁} (hu : ‖u‖ = 1) :
    orthGroupCongr e (reflOrth u hu) = reflOrth (e u) (by rw [e.norm_map, hu]) := by
  apply orthGroup_ext
  intro y
  rw [orthApply_orthGroupCongr, reflOrth_apply, reflOrth_apply, map_sub, map_smul,
    e.apply_symm_apply]
  have hinn : ⟪u, e.symm y⟫_ℝ = ⟪e u, y⟫_ℝ := by
    rw [← e.inner_map_map u (e.symm y), e.apply_symm_apply]
  rw [hinn]

lemma orthGroupCongr_reflectionSubgroup (e : E₁ ≃ₗᵢ[ℝ] E₂)
    (S : Set E₁) (hS : ∀ u ∈ S, ‖u‖ = 1) :
    (reflectionSubgroup S hS).map (orthGroupCongr e).toMonoidHom =
      reflectionSubgroup (e '' S) (by rintro _ ⟨u, hu, rfl⟩; rw [e.norm_map, hS u hu]) := by
  simp only [reflectionSubgroup, MonoidHom.map_closure]
  congr 1
  ext g
  simp only [Set.mem_image, Set.mem_ofPred_eq, MulEquiv.coe_toMonoidHom]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨e u, ⟨u, hu, rfl⟩, orthGroupCongr_reflOrth e (hS u hu)⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨reflOrth u (hS u hu), ⟨u, hu, rfl⟩, orthGroupCongr_reflOrth e (hS u hu)⟩

lemma finite_of_linearIsometryEquiv_into_closed_finite_set
    (T : E₁ ≃ₗᵢ[ℝ] E₂)
    {S : Set E₁} (hS : ∀ u ∈ S, ‖u‖ = 1)
    {F : Set E₂} (hF : F.Finite) (hspan : Submodule.span ℝ F = ⊤)
    (hclosed : ∀ r ∈ F, ∀ hr : ‖r‖ = 1, ∀ x ∈ F, orthApply (reflOrth r hr) x ∈ F)
    (hmap : ∀ u ∈ S, T u ∈ F) :
    Set.Finite (reflectionSubgroup S hS : Set (OrthGroup E₁)) := by
  refine finite_of_preserves_spanning_finite_set hS (hF.image T.symm) ?_ ?_
  · change Submodule.span ℝ (T.symm.toLinearEquiv.toLinearMap '' F) = ⊤
    rw [← Submodule.map_span, hspan, Submodule.map_top, LinearMap.range_eq_top]
    exact T.symm.surjective
  · intro u hu x hx
    rcases hx with ⟨y, hy, rfl⟩
    have hTu : T u ∈ F := hmap u hu
    have hTun : ‖T u‖ = 1 := by rw [T.norm_map, hS u hu]
    have hmem : orthApply (reflOrth (T u) hTun) y ∈ F := hclosed (T u) hTu hTun y hy
    refine ⟨orthApply (reflOrth (T u) hTun) y, hmem, ?_⟩
    rw [reflOrth_apply, reflOrth_apply, map_sub, map_smul, T.symm_apply_apply]
    have hinn : ⟪T u, y⟫_ℝ = ⟪u, T.symm y⟫_ℝ := by
      rw [← T.inner_map_map u (T.symm y), T.apply_symm_apply]
    rw [hinn]

/-- Build a linear isometry equivalence `E₁ ≃ₗᵢ[ℝ] E₂` sending a spanning `d`-tuple `u` to a
    `d`-tuple `v` with the exact same Gram matrix. -/
noncomputable def linearIsometryEquivOfGramEq
    [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
    {d : ℕ} (hd₁ : Module.finrank ℝ E₁ = d) (hd₂ : Module.finrank ℝ E₂ = d)
    (u : Fin d → E₁) (hspan : Submodule.span ℝ (Set.range u) = ⊤)
    (v : Fin d → E₂) (hgram : ∀ i j : Fin d, ⟪u i, u j⟫_ℝ = ⟪v i, v j⟫_ℝ) :
    { T : E₁ ≃ₗᵢ[ℝ] E₂ // ∀ i : Fin d, T (u i) = v i } := by
  let b : Module.Basis (Fin d) ℝ E₁ :=
    basisOfTopLeSpanOfCardEqFinrank u (by rw [hspan]) (by rw [Fintype.card_fin, hd₁])
  let f : E₁ →ₗ[ℝ] E₂ := b.constr ℝ v
  have hf_apply : ∀ i : Fin d, f (u i) = v i := fun i => by
    have hbi : b i = u i := by simp [b, coe_basisOfTopLeSpanOfCardEqFinrank]
    rw [← hbi]
    exact b.constr_basis ℝ v i
  have hf_inner : ∀ x y : E₁, ⟪f x, f y⟫_ℝ = ⟪x, y⟫_ℝ := by
    intro x y
    have hx : x = ∑ i : Fin d, b.repr x i • u i := by
      have := (b.sum_repr x).symm
      simpa [b, coe_basisOfTopLeSpanOfCardEqFinrank] using this
    have hy : y = ∑ j : Fin d, b.repr y j • u j := by
      have := (b.sum_repr y).symm
      simpa [b, coe_basisOfTopLeSpanOfCardEqFinrank] using this
    conv_lhs => rw [hx, hy, map_sum, map_sum]
    conv_rhs => rw [hx, hy]
    simp only [map_smul, hf_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hgram i j]
  have hf_norm : ∀ x : E₁, ‖f x‖ = ‖x‖ := by
    intro x
    have hsq : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hf_inner]
    nlinarith [norm_nonneg (f x), norm_nonneg x]
  let fi : E₁ →ₗᵢ[ℝ] E₂ := ⟨f, hf_norm⟩
  have hinj : Function.Injective f := fi.injective
  have hbij : Function.Bijective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [hd₁, hd₂])).mp hinj
      |> fun hsurj => ⟨hinj, hsurj⟩
  let e : E₁ ≃ₗ[ℝ] E₂ := LinearEquiv.ofBijective f hbij
  refine ⟨⟨e, hf_norm⟩, hf_apply⟩

lemma linearIsometryEquiv_eq_on_extra
    {d : ℕ} (T : E₁ ≃ₗᵢ[ℝ] E₂)
    (u : Fin d → E₁) (hspan : Submodule.span ℝ (Set.range u) = ⊤)
    (v : Fin d → E₂) (hT : ∀ i : Fin d, T (u i) = v i)
    (u' : E₁) (v' : E₂) (hgram : ∀ i : Fin d, ⟪u', u i⟫_ℝ = ⟪v', v i⟫_ℝ) :
    T u' = v' := by
  have horth : ∀ y : E₂, ⟪T u' - v', y⟫_ℝ = 0 := by
    intro y
    have hy : T.symm y ∈ Submodule.span ℝ (Set.range u) := by rw [hspan]; trivial
    have hmain : ∀ x ∈ Submodule.span ℝ (Set.range u), ⟪T u' - v', T x⟫_ℝ = 0 := by
      intro x hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨i, rfl⟩
        rw [inner_sub_left, T.inner_map_map, hT i, hgram i, sub_self]
      · simp
      · intro a b _ _ ha hb
        rw [map_add, inner_add_right, ha, hb, add_zero]
      · intro c a _ ha
        rw [map_smul, inner_smul_right, ha, mul_zero]
    simpa only [T.apply_symm_apply] using hmain (T.symm y) hy
  have hzero : ‖T u' - v'‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, horth]
  have hnorm : ‖T u' - v'‖ = 0 := by nlinarith [norm_nonneg (T u' - v')]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

end OrthHelpers

/-! ## Section 2: Exact `Z5` / `Q5` / `HVal` Real Bridge -/

section Z5Q5Bridge

private lemma not_sq_eq_five_mul_sq : ∀ n a b : ℕ, a + b ≤ n → 0 < b → a * a ≠ 5 * (b * b) := by
  intro n
  induction n with
  | zero =>
    intro a b hab hb; omega
  | succ n ih =>
    intro a b hab hb heq
    have ha5 : a % 5 = 0 := by
      have hmod : (a * a) % 5 = 0 := by omega
      have hrem : (a % 5) * (a % 5) % 5 = 0 := by
        simpa [Nat.mul_mod] using hmod
      have hlt : a % 5 < 5 := Nat.mod_lt a (by omega)
      interval_cases h : a % 5 <;> simp_all
    obtain ⟨k, hk⟩ : ∃ k, a = 5 * k := ⟨a / 5, by omega⟩
    have hb_eq : b * b = 5 * (k * k) := by
      subst hk
      nlinarith
    have hb5 : b % 5 = 0 := by
      have hmod : (b * b) % 5 = 0 := by omega
      have hrem : (b % 5) * (b % 5) % 5 = 0 := by
        simpa [Nat.mul_mod] using hmod
      have hlt : b % 5 < 5 := Nat.mod_lt b (by omega)
      interval_cases h : b % 5 <;> simp_all
    obtain ⟨l, hl⟩ : ∃ l, b = 5 * l := ⟨b / 5, by omega⟩
    have hkl : k * k = 5 * (l * l) := by
      subst hl
      nlinarith
    exact ih k l (by omega) (by omega) hkl

lemma z5ToReal_zero : z5ToReal Z5.zero = 0 := by simp [z5ToReal, Z5.zero]
lemma z5ToReal_one : z5ToReal Z5.one = 1 := by simp [z5ToReal, Z5.one]
lemma z5ToReal_ofInt (n : ℤ) : z5ToReal (Z5.ofInt n) = (n : ℝ) := by simp [z5ToReal, Z5.ofInt]

lemma z5ToReal_add (x y : Z5) : z5ToReal (x + y) = z5ToReal x + z5ToReal y := by
  change ((x.a + y.a : ℤ) : ℝ) + ((x.b + y.b : ℤ) : ℝ) * Real.sqrt 5 = _
  simp only [z5ToReal, Int.cast_add]; ring

lemma z5ToReal_sub (x y : Z5) : z5ToReal (x - y) = z5ToReal x - z5ToReal y := by
  change ((x.a - y.a : ℤ) : ℝ) + ((x.b - y.b : ℤ) : ℝ) * Real.sqrt 5 = _
  simp only [z5ToReal, Int.cast_sub]; ring

lemma z5ToReal_neg (x : Z5) : z5ToReal (-x) = -z5ToReal x := by
  change ((-x.a : ℤ) : ℝ) + ((-x.b : ℤ) : ℝ) * Real.sqrt 5 = _
  simp only [z5ToReal, Int.cast_neg]; ring

lemma z5ToReal_mul (x y : Z5) : z5ToReal (x * y) = z5ToReal x * z5ToReal y := by
  change ((x.a * y.a + 5 * x.b * y.b : ℤ) : ℝ) +
      ((x.a * y.b + x.b * y.a : ℤ) : ℝ) * Real.sqrt 5 = _
  simp only [z5ToReal, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  ring_nf
  rw [Real.sq_sqrt (by norm_num)]

lemma z5ToReal_sq (x : Z5) : z5ToReal (Z5.sq x) = z5ToReal x ^ 2 := by
  change z5ToReal (x * x) = _
  rw [z5ToReal_mul, sq]

lemma z5ToReal_scale (k : ℤ) (x : Z5) : z5ToReal (Z5.scale k x) = (k : ℝ) * z5ToReal x := by
  simp only [z5ToReal, Z5.scale, Int.cast_mul]; ring

lemma z5ToReal_norm (x : Z5) : (Z5.norm x : ℝ) = z5ToReal x * z5ToReal (Z5.conj x) := by
  simp only [z5ToReal, Z5.norm, Z5.conj, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_ofNat]
  ring_nf
  rw [Real.sq_sqrt (by norm_num)]

lemma z5ToReal_eq_zero_iff (x : Z5) : z5ToReal x = 0 ↔ x = Z5.zero := by
  constructor
  · intro h
    have hab : (x.a : ℝ) = -(x.b : ℝ) * Real.sqrt 5 := by
      simp only [z5ToReal] at h; linarith
    have hsqR : ((x.a * x.a : ℤ) : ℝ) = ((5 * (x.b * x.b) : ℤ) : ℝ) := by
      simp only [Int.cast_mul, Int.cast_ofNat]
      have hsq : (x.a : ℝ) ^ 2 = (-(x.b : ℝ) * Real.sqrt 5) ^ 2 := by rw [hab]
      ring_nf at hsq
      rw [Real.sq_sqrt (by norm_num)] at hsq
      nlinarith
    have hsqZ : x.a * x.a = 5 * (x.b * x.b) := Int.cast_injective hsqR
    have hsqN : x.a.natAbs * x.a.natAbs = 5 * (x.b.natAbs * x.b.natAbs) := by
      zify
      simpa [sq_abs] using hsqZ
    have hb0 : x.b.natAbs = 0 := by
      by_contra hne
      exact not_sq_eq_five_mul_sq (x.a.natAbs + x.b.natAbs) x.a.natAbs x.b.natAbs
        (le_refl _) (Nat.pos_of_ne_zero hne) hsqN
    have hbZ : x.b = 0 := Int.natAbs_eq_zero.mp hb0
    have haZ : x.a = 0 := by
      rw [hbZ] at hsqZ
      nlinarith
    cases x
    simp only [Z5.zero]
    congr
  · rintro rfl; exact z5ToReal_zero

lemma z5ToReal_injective : Function.Injective z5ToReal := by
  intro x y h
  have hsub : z5ToReal (x - y) = 0 := by rw [z5ToReal_sub, h, sub_self]
  have hz : x - y = Z5.zero := (z5ToReal_eq_zero_iff _).mp hsub
  have ha : x.a - y.a = 0 := congr_arg Z5.a hz
  have hb : x.b - y.b = 0 := congr_arg Z5.b hz
  cases x; cases y
  dsimp at ha hb
  congr <;> omega

lemma z5ToReal_pos_iff (x : Z5) : 0 < z5ToReal x ↔ Z5.isPos x = true := by
  have hs5 : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hs5_sq : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  unfold Z5.isPos
  by_cases hz : x.a = 0 ∧ x.b = 0
  · rcases hz with ⟨ha, hb⟩
    simp [z5ToReal, ha, hb]
  · have hcond1 : (x.a == 0 && x.b == 0) = false := by
      simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      tauto
    rw [hcond1]; simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hnn : x.a ≥ 0 ∧ x.b ≥ 0
    · have hcond2 : (decide (x.a ≥ 0) && decide (x.b ≥ 0)) = true := by simp [hnn]
      rw [hcond2]; simp only [↓reduceIte, iff_true]
      have ha : (0 : ℝ) ≤ x.a := by exact_mod_cast hnn.1
      have hb : (0 : ℝ) ≤ x.b := by exact_mod_cast hnn.2
      simp only [z5ToReal]
      rcases lt_or_eq_of_le ha with ha' | ha'
      · nlinarith
      · have ha0 : x.a = 0 := by exact_mod_cast ha'.symm
        have hb0 : x.b ≠ 0 := fun h => hz ⟨ha0, h⟩
        have hb' : (0 : ℝ) < x.b := by
          have : 0 < x.b := by omega
          exact_mod_cast this
        nlinarith
    · have hcond2 : (decide (x.a ≥ 0) && decide (x.b ≥ 0)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto
      rw [hcond2]; simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hnp : x.a ≤ 0 ∧ x.b ≤ 0
      · have hcond3 : (decide (x.a ≤ 0) && decide (x.b ≤ 0)) = true := by simp [hnp]
        rw [hcond3]; simp only [↓reduceIte, Bool.false_eq_true, iff_false, not_lt]
        have ha : (x.a : ℝ) ≤ 0 := by exact_mod_cast hnp.1
        have hb : (x.b : ℝ) ≤ 0 := by exact_mod_cast hnp.2
        simp only [z5ToReal]; nlinarith
      · have hcond3 : (decide (x.a ≤ 0) && decide (x.b ≤ 0)) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto
        rw [hcond3]; simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hap : x.a > 0
        · have hbm : x.b < 0 := by omega
          simp only [hap, ↓reduceIte, decide_eq_true_eq]
          have ha : (0 : ℝ) < x.a := by exact_mod_cast hap
          have hb : (x.b : ℝ) < 0 := by exact_mod_cast hbm
          have hdiff : ((x.a : ℝ) + (x.b : ℝ) * Real.sqrt 5) * ((x.a : ℝ) - (x.b : ℝ) * Real.sqrt 5) =
              (x.a : ℝ) * x.a - 5 * ((x.b : ℝ) * x.b) := by
            ring_nf; rw [Real.sq_sqrt (by norm_num)]
          have hpos2 : 0 < (x.a : ℝ) - (x.b : ℝ) * Real.sqrt 5 := by nlinarith
          simp only [z5ToReal]
          constructor
          · intro h
            have hsq : 5 * ((x.b : ℝ) * x.b) < (x.a : ℝ) * x.a := by nlinarith
            have hsq' : ((5 * x.b * x.b : ℤ) : ℝ) < ((x.a * x.a : ℤ) : ℝ) := by
              push_cast; linarith
            have hZ : 5 * x.b * x.b < x.a * x.a := Int.cast_lt.mp hsq'
            exact hZ
          · intro h
            have hsq' : ((5 * x.b * x.b : ℤ) : ℝ) < ((x.a * x.a : ℤ) : ℝ) :=
              Int.cast_lt.mpr h
            have hsq : 5 * ((x.b : ℝ) * x.b) < (x.a : ℝ) * x.a := by push_cast at hsq'; linarith
            nlinarith
        · have ham : x.a < 0 := by omega
          have hbp : x.b > 0 := by omega
          simp only [hap, ↓reduceIte, decide_eq_true_eq]
          have ha : (x.a : ℝ) < 0 := by exact_mod_cast ham
          have hb : (0 : ℝ) < x.b := by exact_mod_cast hbp
          have hdiff : ((x.a : ℝ) + (x.b : ℝ) * Real.sqrt 5) * ((x.b : ℝ) * Real.sqrt 5 - (x.a : ℝ)) =
              5 * ((x.b : ℝ) * x.b) - (x.a : ℝ) * x.a := by
            ring_nf; rw [Real.sq_sqrt (by norm_num)]
          have hpos2 : 0 < (x.b : ℝ) * Real.sqrt 5 - (x.a : ℝ) := by nlinarith
          simp only [z5ToReal]
          constructor
          · intro h
            have hsq : (x.a : ℝ) * x.a < 5 * ((x.b : ℝ) * x.b) := by nlinarith
            have hsq' : ((x.a * x.a : ℤ) : ℝ) < ((5 * x.b * x.b : ℤ) : ℝ) := by
              push_cast; linarith
            have hZ : x.a * x.a < 5 * x.b * x.b := Int.cast_lt.mp hsq'
            exact hZ
          · intro h
            have hsq' : ((x.a * x.a : ℤ) : ℝ) < ((5 * x.b * x.b : ℤ) : ℝ) :=
              Int.cast_lt.mpr h
            have hsq : (x.a : ℝ) * x.a < 5 * ((x.b : ℝ) * x.b) := by push_cast at hsq'; linarith
            nlinarith

/-- Real embedding of `Q5 = ℚ(√5)`. -/
noncomputable def q5ToReal (q : Q5) : ℝ :=
  z5ToReal q.num / (q.den : ℝ)

lemma q5ToReal_ofInt (n : ℤ) : q5ToReal (Q5.ofInt n) = (n : ℝ) := by
  simp [q5ToReal, Q5.ofInt, z5ToReal_ofInt]

lemma q5ToReal_eq_iff {x y : Q5} (hx : 0 < x.den) (hy : 0 < y.den) :
    Q5.eqQ x y = true ↔ q5ToReal x = q5ToReal y := by
  have hxR : (0 : ℝ) < x.den := by exact_mod_cast hx
  have hyR : (0 : ℝ) < y.den := by exact_mod_cast hy
  simp only [Q5.eqQ, beq_iff_eq, q5ToReal]
  constructor
  · intro h
    have hR := congr_arg z5ToReal h
    rw [z5ToReal_scale, z5ToReal_scale] at hR
    rw [div_eq_div_iff (ne_of_gt hxR) (ne_of_gt hyR)]
    linarith
  · intro h
    rw [div_eq_div_iff (ne_of_gt hxR) (ne_of_gt hyR)] at h
    apply z5ToReal_injective
    rw [z5ToReal_scale, z5ToReal_scale]
    linarith

lemma q5ToReal_pos_iff {x : Q5} (hx : 0 < x.den) :
    0 < q5ToReal x ↔ Q5.isPos x = true := by
  have hxR : (0 : ℝ) < x.den := by exact_mod_cast hx
  rw [q5ToReal, div_pos_iff_of_pos_right hxR, Q5.isPos, z5ToReal_pos_iff]

lemma q5ToReal_add {x y : Q5} (hx : 0 < x.den) (hy : 0 < y.den) :
    q5ToReal (Q5.add x y) = q5ToReal x + q5ToReal y := by
  have hxR : (x.den : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hx
  have hyR : (y.den : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hy
  simp only [q5ToReal, Q5.add, z5ToReal_add, z5ToReal_scale, Int.cast_mul]
  field_simp

lemma q5ToReal_sub {x y : Q5} (hx : 0 < x.den) (hy : 0 < y.den) :
    q5ToReal (Q5.sub x y) = q5ToReal x - q5ToReal y := by
  have hxR : (x.den : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hx
  have hyR : (y.den : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hy
  simp only [q5ToReal, Q5.sub, z5ToReal_sub, z5ToReal_scale, Int.cast_mul]
  field_simp

lemma q5ToReal_div {x y : Q5} (hx : 0 < x.den) (hy : 0 < y.den) (hyn : y.num ≠ Z5.zero) :
    q5ToReal (Q5.div x y) = q5ToReal x / q5ToReal y := by
  have hxR : (x.den : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hx
  have hyR : (y.den : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hy
  have hynR : z5ToReal y.num ≠ 0 := fun h => hyn ((z5ToReal_eq_zero_iff _).mp h)
  have hycR : z5ToReal (Z5.conj y.num) ≠ 0 := by
    intro h
    have hc0 : Z5.conj y.num = Z5.zero := (z5ToReal_eq_zero_iff _).mp h
    apply hyn
    cases hyn_eq : y.num with
    | mk a b =>
      rw [hyn_eq] at hc0
      simp only [Z5.conj, Z5.zero] at hc0
      injection hc0 with ha hb
      simp only [Z5.zero, Z5.mk.injEq]
      exact ⟨by omega, by omega⟩
  have hnormR : (Z5.norm y.num : ℝ) ≠ 0 := by
    rw [z5ToReal_norm]
    exact mul_ne_zero hynR hycR
  simp only [q5ToReal, Q5.div]
  split_ifs with hlt
  · simp only [z5ToReal_neg, z5ToReal_scale, z5ToReal_mul, Int.cast_neg, Int.cast_mul]
    rw [z5ToReal_norm]
    field_simp
  · simp only [z5ToReal_scale, z5ToReal_mul, Int.cast_mul]
    rw [z5ToReal_norm]
    field_simp

lemma hval_c2_den_pos (v : HVal) : 0 < v.c2.den := by
  cases v <;> decide

lemma hval_c2_toReal (v : HVal) :
    q5ToReal v.c2 = match v with
      | .minus => (3 - Real.sqrt 5) / 8
      | .zero  => 1 / 4
      | .plus  => (3 + Real.sqrt 5) / 8 := by
  cases v
  · simp [q5ToReal, HVal.c2, Q5.mk', z5ToReal]; ring
  · simp [q5ToReal, HVal.c2, Q5.mk', z5ToReal]
  · simp [q5ToReal, HVal.c2, Q5.mk', z5ToReal]

lemma hval_s4_toReal (v : HVal) :
    z5ToReal v.s4 = match v with
      | .minus => Real.sqrt 5 - 1
      | .zero  => 2
      | .plus  => 1 + Real.sqrt 5 := by
  cases v
  · simp [HVal.s4, z5ToReal]; ring
  · simp [HVal.s4, z5ToReal]
  · simp [HVal.s4, z5ToReal]

lemma hval_s4_pos (v : HVal) : 0 < z5ToReal v.s4 := by
  have hs5 : (2 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  cases v <;> (rw [hval_s4_toReal]; linarith)

lemma hval_s4_sq (v : HVal) : (z5ToReal v.s4 / 4) ^ 2 = q5ToReal v.c2 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  cases v <;> (rw [hval_s4_toReal, hval_c2_toReal]; nlinarith)

lemma hval_c2_16_toReal (v : HVal) : z5ToReal v.c2_16 = 16 * q5ToReal v.c2 := by
  rw [HVal.c2_16, z5ToReal_sq]
  have := hval_s4_sq v
  linarith

lemma F_val_den_pos (a b : HVal) : 0 < (F_val a b).den := by
  cases a <;> cases b <;> decide

lemma q5ToReal_F_val (a b : HVal) :
    q5ToReal (F_val a b) = 1 - q5ToReal b.c2 / (1 - q5ToReal a.c2) := by
  have ha_sub_pos : 0 < (Q5.sub (Q5.ofInt 1) a.c2).den := by cases a <;> decide
  have ha_sub_ne : (Q5.sub (Q5.ofInt 1) a.c2).num ≠ Z5.zero := by cases a <;> decide
  have hdiv_pos : 0 < (Q5.div b.c2 (Q5.sub (Q5.ofInt 1) a.c2)).den := by
    cases a <;> cases b <;> decide
  unfold F_val
  rw [q5ToReal_sub (by decide) hdiv_pos, q5ToReal_ofInt,
    q5ToReal_div (hval_c2_den_pos b) ha_sub_pos ha_sub_ne,
    q5ToReal_sub (by decide) (hval_c2_den_pos a), q5ToReal_ofInt]
  norm_num

end Z5Q5Bridge

/-! ## Section 3: Root Systems `F_4`, `H_3`, and `H_4` (with `2I` Quaternion Closure) -/

section RootSystems

/-- Normalized unit root in `ℝ^4` from a scaled integer root in `f4RootsList`. -/
noncomputable def f4UnitVec (v : IVec4) : EuclideanVec 4 :=
  (Real.sqrt (idot4 v v : ℝ))⁻¹ •
    WithLp.toLp 2 ![(v.1 : ℝ), (v.2.1 : ℝ), (v.2.2.1 : ℝ), (v.2.2.2 : ℝ)]

/-- Unit root system `Φ(F_4) ⊂ S^3` (48 unit vectors). -/
def F4UnitRoots : Set (EuclideanVec 4) :=
  { w | ∃ v ∈ f4RootsList, w = f4UnitVec v }

lemma inner_withLp4 (a b c d e f g h : ℝ) :
    ⟪WithLp.toLp 2 ![a, b, c, d], WithLp.toLp 2 ![e, f, g, h]⟫_ℝ =
      a * e + b * f + c * g + d * h := by
  rw [PiLp.inner_apply]
  simp [Fin.sum_univ_four]
  ring

lemma inner_withLp3 (a b c e f g : ℝ) :
    ⟪WithLp.toLp 2 ![a, b, c], WithLp.toLp 2 ![e, f, g]⟫_ℝ =
      a * e + b * f + c * g := by
  rw [PiLp.inner_apply]
  simp [Fin.sum_univ_three]
  ring

lemma isF4Root2_imp_mem (v : IVec4) (hv : isF4Root2 v = true) : v ∈ f4RootsList := by
  rcases v with ⟨a, b, c, d⟩
  simp only [isF4Root2, idot4, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hv
  rcases hv with ⟨hn2, h1 | h2⟩ | ⟨⟨⟨⟨hn2, ha⟩, hb⟩, hc⟩, hd⟩
  · rcases h1 with ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩
    rcases ha with (rfl | rfl) | rfl <;>
    rcases hb with (rfl | rfl) | rfl <;>
    rcases hc with (rfl | rfl) | rfl <;>
    rcases hd with (rfl | rfl) | rfl <;>
    (try omega) <;> decide
  · rcases h2 with ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩
    rcases ha with rfl | rfl <;>
    rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;>
    rcases hd with rfl | rfl <;>
    decide
  · rcases ha with (rfl | rfl) | rfl <;>
    rcases hb with (rfl | rfl) | rfl <;>
    rcases hc with (rfl | rfl) | rfl <;>
    rcases hd with (rfl | rfl) | rfl <;>
    (try omega) <;> decide

lemma f4RootsList_idot_pos {v : IVec4} (hv : v ∈ f4RootsList) : 0 < idot4 v v := by
  have hall : f4RootsList.all (fun u => decide (0 < idot4 u u)) = true := by decide
  rw [List.all_eq_true] at hall
  exact of_decide_eq_true (hall v hv)

lemma f4UnitVec_norm {v : IVec4} (hv : v ∈ f4RootsList) : ‖f4UnitVec v‖ = 1 := by
  have hpos : (0 : ℝ) < (idot4 v v : ℝ) := by exact_mod_cast f4RootsList_idot_pos hv
  have hsq : ‖f4UnitVec v‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, f4UnitVec, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, inner_withLp4]
    have hdot : (v.1 : ℝ) * v.1 + (v.2.1 : ℝ) * v.2.1 + (v.2.2.1 : ℝ) * v.2.2.1 +
        (v.2.2.2 : ℝ) * v.2.2.2 = (idot4 v v : ℝ) := by
      simp [idot4]
    rw [hdot]
    have hs : Real.sqrt (idot4 v v : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
    have hs2 : Real.sqrt (idot4 v v : ℝ) * Real.sqrt (idot4 v v : ℝ) = (idot4 v v : ℝ) :=
      Real.mul_self_sqrt (le_of_lt hpos)
    field_simp
    nlinarith
  nlinarith [norm_nonneg (f4UnitVec v)]

lemma inner_f4UnitVec (u v : IVec4) :
    ⟪f4UnitVec u, f4UnitVec v⟫_ℝ =
      (idot4 u v : ℝ) / (Real.sqrt (idot4 u u : ℝ) * Real.sqrt (idot4 v v : ℝ)) := by
  simp only [f4UnitVec, inner_smul_left, inner_smul_right, RCLike.conj_to_real, inner_withLp4, idot4,
    Int.cast_add, Int.cast_mul]
  ring

lemma F4UnitRoots_finite : F4UnitRoots.Finite := by
  refine (f4RootsList.toFinset.finite_toSet.image f4UnitVec).subset ?_
  rintro _ ⟨v, hv, rfl⟩
  exact ⟨v, List.mem_toFinset.mpr hv, rfl⟩

lemma F4UnitRoots_span : Submodule.span ℝ F4UnitRoots = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hbasis : ∀ i : Fin 4, stdBasisVec i ∈ Submodule.span ℝ F4UnitRoots := by
    intro i
    fin_cases i
    · have hm : f4UnitVec (2, 0, 0, 0) ∈ F4UnitRoots := ⟨(2, 0, 0, 0), by decide, rfl⟩
      have hsqrt4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have heq : f4UnitVec (2, 0, 0, 0) = stdBasisVec (0 : Fin 4) := by
        ext j; fin_cases j <;> simp [f4UnitVec, stdBasisVec, idot4, hsqrt4]
      change stdBasisVec (0 : Fin 4) ∈ _; rw [← heq]; exact Submodule.subset_span hm
    · have hm : f4UnitVec (0, 2, 0, 0) ∈ F4UnitRoots := ⟨(0, 2, 0, 0), by decide, rfl⟩
      have hsqrt4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have heq : f4UnitVec (0, 2, 0, 0) = stdBasisVec (1 : Fin 4) := by
        ext j; fin_cases j <;> simp [f4UnitVec, stdBasisVec, idot4, hsqrt4]
      change stdBasisVec (1 : Fin 4) ∈ _; rw [← heq]; exact Submodule.subset_span hm
    · have hm : f4UnitVec (0, 0, 2, 0) ∈ F4UnitRoots := ⟨(0, 0, 2, 0), by decide, rfl⟩
      have hsqrt4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have heq : f4UnitVec (0, 0, 2, 0) = stdBasisVec (2 : Fin 4) := by
        ext j; fin_cases j <;> simp [f4UnitVec, stdBasisVec, idot4, hsqrt4]
      change stdBasisVec (2 : Fin 4) ∈ _; rw [← heq]; exact Submodule.subset_span hm
    · have hm : f4UnitVec (0, 0, 0, 2) ∈ F4UnitRoots := ⟨(0, 0, 0, 2), by decide, rfl⟩
      have hsqrt4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have heq : f4UnitVec (0, 0, 0, 2) = stdBasisVec (3 : Fin 4) := by
        ext j; fin_cases j <;> simp [f4UnitVec, stdBasisVec, idot4, hsqrt4]
      change stdBasisVec (3 : Fin 4) ∈ _; rw [← heq]; exact Submodule.subset_span hm
  have hx : x = ∑ i : Fin 4, x i • stdBasisVec i := by
    ext j; fin_cases j <;> simp [stdBasisVec, Fin.sum_univ_four]
  rw [hx]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hbasis i)

lemma F4UnitRoots_refl_closed :
    ∀ r ∈ F4UnitRoots, ∀ hr : ‖r‖ = 1, ∀ x ∈ F4UnitRoots,
      orthApply (reflOrth r hr) x ∈ F4UnitRoots := by
  rintro _ ⟨u, hu, rfl⟩ hr _ ⟨v, hv, rfl⟩
  have hF4 := lemma6_1_F4_complete
  rw [List.all_eq_true] at hF4
  have hu_all := hF4 u hu
  simp only [Bool.and_eq_true] at hu_all
  have hv_all := List.all_eq_true.mp hu_all.2 v hv
  simp only [Bool.and_eq_true] at hv_all
  have hrefl := hv_all.2
  cases hopt : reflectF4 u v with
  | none => rw [hopt] at hrefl; simp at hrefl
  | some w =>
    rw [hopt] at hrefl
    have hw_mem : w ∈ f4RootsList := isF4Root2_imp_mem w hrefl
    refine ⟨w, hw_mem, ?_⟩
    simp only [reflectF4] at hopt
    split_ifs at hopt with hdiv
    injection hopt with hw_eq
    simp only [Bool.and_eq_true, beq_iff_eq] at hdiv
    rcases hdiv with ⟨⟨⟨hd1, hd2⟩, hd3⟩, hd4⟩
    have hnu_pos : (0 : ℝ) < (idot4 u u : ℝ) := by exact_mod_cast f4RootsList_idot_pos hu
    have hnv_pos : (0 : ℝ) < (idot4 v v : ℝ) := by exact_mod_cast f4RootsList_idot_pos hv
    have hnu_ne : (idot4 u u : ℝ) ≠ 0 := ne_of_gt hnu_pos
    have hq1 : ((2 * idot4 u v * u.1 / idot4 u u : ℤ) : ℝ) =
        2 * (idot4 u v : ℝ) * (u.1 : ℝ) / (idot4 u u : ℝ) := by
      have := Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero hd1)
      have hR : ((2 * idot4 u v * u.1 / idot4 u u : ℤ) : ℝ) * (idot4 u u : ℝ) =
          2 * (idot4 u v : ℝ) * (u.1 : ℝ) := by exact_mod_cast this
      exact eq_div_of_mul_eq hnu_ne hR
    have hq2 : ((2 * idot4 u v * u.2.1 / idot4 u u : ℤ) : ℝ) =
        2 * (idot4 u v : ℝ) * (u.2.1 : ℝ) / (idot4 u u : ℝ) := by
      have := Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero hd2)
      have hR : ((2 * idot4 u v * u.2.1 / idot4 u u : ℤ) : ℝ) * (idot4 u u : ℝ) =
          2 * (idot4 u v : ℝ) * (u.2.1 : ℝ) := by exact_mod_cast this
      exact eq_div_of_mul_eq hnu_ne hR
    have hq3 : ((2 * idot4 u v * u.2.2.1 / idot4 u u : ℤ) : ℝ) =
        2 * (idot4 u v : ℝ) * (u.2.2.1 : ℝ) / (idot4 u u : ℝ) := by
      have := Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero hd3)
      have hR : ((2 * idot4 u v * u.2.2.1 / idot4 u u : ℤ) : ℝ) * (idot4 u u : ℝ) =
          2 * (idot4 u v : ℝ) * (u.2.2.1 : ℝ) := by exact_mod_cast this
      exact eq_div_of_mul_eq hnu_ne hR
    have hq4 : ((2 * idot4 u v * u.2.2.2 / idot4 u u : ℤ) : ℝ) =
        2 * (idot4 u v : ℝ) * (u.2.2.2 : ℝ) / (idot4 u u : ℝ) := by
      have := Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero hd4)
      have hR : ((2 * idot4 u v * u.2.2.2 / idot4 u u : ℤ) : ℝ) * (idot4 u u : ℝ) =
          2 * (idot4 u v : ℝ) * (u.2.2.2 : ℝ) := by exact_mod_cast this
      exact eq_div_of_mul_eq hnu_ne hR
    have hnw : (idot4 w w : ℝ) = (idot4 v v : ℝ) := by
      have hww : (idot4 w w : ℝ) = (w.1 : ℝ) * w.1 + (w.2.1 : ℝ) * w.2.1 +
          (w.2.2.1 : ℝ) * w.2.2.1 + (w.2.2.2 : ℝ) * w.2.2.2 := by simp [idot4]
      rw [hww, ← hw_eq]
      dsimp only
      push_cast
      rw [hq1, hq2, hq3, hq4]
      field_simp [hnu_ne]
      simp only [idot4]
      push_cast
      ring
    have hs_u : Real.sqrt (idot4 u u : ℝ) ^ 2 = (idot4 u u : ℝ) :=
      Real.sq_sqrt (le_of_lt hnu_pos)
    have hs_u_ne : Real.sqrt (idot4 u u : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hnu_pos)
    have hs_v_ne : Real.sqrt (idot4 v v : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hnv_pos)
    rw [reflOrth_apply, inner_f4UnitVec]
    ext j
    fin_cases j
    · change (Real.sqrt (idot4 v v : ℝ))⁻¹ * (v.1 : ℝ) -
          2 * ((idot4 u v : ℝ) / (Real.sqrt (idot4 u u : ℝ) * Real.sqrt (idot4 v v : ℝ))) *
          ((Real.sqrt (idot4 u u : ℝ))⁻¹ * (u.1 : ℝ)) =
          (Real.sqrt (idot4 w w : ℝ))⁻¹ * (w.1 : ℝ)
      rw [hnw, ← hw_eq]; push_cast; rw [hq1]; field_simp; rw [hs_u]; ring
    · change (Real.sqrt (idot4 v v : ℝ))⁻¹ * (v.2.1 : ℝ) -
          2 * ((idot4 u v : ℝ) / (Real.sqrt (idot4 u u : ℝ) * Real.sqrt (idot4 v v : ℝ))) *
          ((Real.sqrt (idot4 u u : ℝ))⁻¹ * (u.2.1 : ℝ)) =
          (Real.sqrt (idot4 w w : ℝ))⁻¹ * (w.2.1 : ℝ)
      rw [hnw, ← hw_eq]; push_cast; rw [hq2]; field_simp; rw [hs_u]; ring
    · change (Real.sqrt (idot4 v v : ℝ))⁻¹ * (v.2.2.1 : ℝ) -
          2 * ((idot4 u v : ℝ) / (Real.sqrt (idot4 u u : ℝ) * Real.sqrt (idot4 v v : ℝ))) *
          ((Real.sqrt (idot4 u u : ℝ))⁻¹ * (u.2.2.1 : ℝ)) =
          (Real.sqrt (idot4 w w : ℝ))⁻¹ * (w.2.2.1 : ℝ)
      rw [hnw, ← hw_eq]; push_cast; rw [hq3]; field_simp; rw [hs_u]; ring
    · change (Real.sqrt (idot4 v v : ℝ))⁻¹ * (v.2.2.2 : ℝ) -
          2 * ((idot4 u v : ℝ) / (Real.sqrt (idot4 u u : ℝ) * Real.sqrt (idot4 v v : ℝ))) *
          ((Real.sqrt (idot4 u u : ℝ))⁻¹ * (u.2.2.2 : ℝ)) =
          (Real.sqrt (idot4 w w : ℝ))⁻¹ * (w.2.2.2 : ℝ)
      rw [hnw, ← hw_eq]; push_cast; rw [hq4]; field_simp; rw [hs_u]; ring

/-! ### `H_3` unit roots -/

lemma isH3Root4_imp_mem (v : Vec3) (hv : isH3Root4 v = true) : v ∈ h3RootsList := by
  rcases v with ⟨x, y, z⟩
  simp only [isH3Root4, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hv
  rcases hv with (((⟨⟨hx, rfl⟩, rfl⟩ | ⟨⟨rfl, hy⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, hz⟩) |
      ((⟨⟨hx, hy⟩, hz⟩ | ⟨⟨hx, hy⟩, hz⟩) | ⟨⟨hx, hy⟩, hz⟩))
  · rcases hx with rfl | rfl <;> decide
  · rcases hy with rfl | rfl <;> decide
  · rcases hz with rfl | rfl <;> decide
  · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> decide
  · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> decide
  · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> decide

lemma inner_h3VecToReal (u v : Vec3) :
    ⟪h3VecToReal u, h3VecToReal v⟫_ℝ = z5ToReal (dot3 u v) / 16 := by
  simp only [h3VecToReal, inner_withLp3, dot3, z5ToReal_add, z5ToReal_mul]
  ring

lemma H3UnitRoots_finite : H3UnitRoots.Finite := by
  refine (h3RootsList.toFinset.finite_toSet.image h3VecToReal).subset ?_
  rintro _ ⟨v, hv, rfl⟩
  exact ⟨v, List.mem_toFinset.mpr hv, rfl⟩

lemma H3UnitRoots_span : Submodule.span ℝ H3UnitRoots = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hbasis : ∀ i : Fin 3, stdBasisVec i ∈ Submodule.span ℝ H3UnitRoots := by
    intro i
    fin_cases i
    · have hm : h3VecToReal (z4, z0, z0) ∈ H3UnitRoots := ⟨(z4, z0, z0), by decide, rfl⟩
      have heq : h3VecToReal (z4, z0, z0) = stdBasisVec (0 : Fin 3) := by
        ext j; fin_cases j <;> simp [h3VecToReal, stdBasisVec, z4, z0, z5ToReal]
      change stdBasisVec (0 : Fin 3) ∈ _; rw [← heq]; exact Submodule.subset_span hm
    · have hm : h3VecToReal (z0, z4, z0) ∈ H3UnitRoots := ⟨(z0, z4, z0), by decide, rfl⟩
      have heq : h3VecToReal (z0, z4, z0) = stdBasisVec (1 : Fin 3) := by
        ext j; fin_cases j <;> simp [h3VecToReal, stdBasisVec, z4, z0, z5ToReal]
      change stdBasisVec (1 : Fin 3) ∈ _; rw [← heq]; exact Submodule.subset_span hm
    · have hm : h3VecToReal (z0, z0, z4) ∈ H3UnitRoots := ⟨(z0, z0, z4), by decide, rfl⟩
      have heq : h3VecToReal (z0, z0, z4) = stdBasisVec (2 : Fin 3) := by
        ext j; fin_cases j <;> simp [h3VecToReal, stdBasisVec, z4, z0, z5ToReal]
      change stdBasisVec (2 : Fin 3) ∈ _; rw [← heq]; exact Submodule.subset_span hm
  have hx : x = ∑ i : Fin 3, x i • stdBasisVec i := by
    ext j; fin_cases j <;> simp [stdBasisVec, Fin.sum_univ_three]
  rw [hx]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hbasis i)

lemma H3UnitRoots_dot_sq {u v : EuclideanVec 3} (hu : u ∈ H3UnitRoots) (hv : v ∈ H3UnitRoots) :
    ⟪u, v⟫_ℝ ^ 2 ∈ ({0, 1 / 4, (3 - Real.sqrt 5) / 8, (3 + Real.sqrt 5) / 8, 1} : Set ℝ) := by
  rcases hu with ⟨a, ha, rfl⟩
  rcases hv with ⟨b, hb, rfl⟩
  have hH3 := lemma6_1_H3_complete
  rw [List.all_eq_true] at hH3
  have ha_all := hH3 a ha
  simp only [Bool.and_eq_true] at ha_all
  have hb_all := List.all_eq_true.mp ha_all.2 b hb
  simp only [Bool.and_eq_true] at hb_all
  have hmem : Z5.sq (dot3 a b) ∈ allowedDotSq256 := List.contains_iff_mem.mp hb_all.1
  rw [inner_h3VecToReal]
  have hsq : (z5ToReal (dot3 a b) / 16) ^ 2 = z5ToReal (Z5.sq (dot3 a b)) / 256 := by
    rw [z5ToReal_sq]; ring
  rw [hsq]
  simp only [allowedDotSq256, List.mem_cons, List.not_mem_nil, or_false] at hmem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases hmem with h | h | h | h | h
  · left; rw [h]; simp [z5ToReal]
  · right; left; rw [h]; simp [z5ToReal]; ring
  · right; right; left; rw [h]; simp [z5ToReal]; ring
  · right; right; right; left; rw [h]; simp [z5ToReal]; ring
  · right; right; right; right; rw [h]; simp [z5ToReal]

lemma H3UnitRoots_refl_closed :
    ∀ r ∈ H3UnitRoots, ∀ hr : ‖r‖ = 1, ∀ x ∈ H3UnitRoots,
      orthApply (reflOrth r hr) x ∈ H3UnitRoots := by
  rintro _ ⟨u, hu, rfl⟩ hr _ ⟨v, hv, rfl⟩
  have hH3 := lemma6_1_H3_complete
  rw [List.all_eq_true] at hH3
  have hu_all := hH3 u hu
  simp only [Bool.and_eq_true] at hu_all
  have hv_all := List.all_eq_true.mp hu_all.2 v hv
  simp only [Bool.and_eq_true] at hv_all
  have hrefl := hv_all.2
  cases hopt : reflectH3 u v with
  | none => rw [hopt] at hrefl; simp at hrefl
  | some w =>
    rw [hopt] at hrefl
    have hw_mem : w ∈ h3RootsList := isH3Root4_imp_mem w hrefl
    refine ⟨w, hw_mem, ?_⟩
    simp only [reflectH3] at hopt
    have hdivExact : ∀ (z q : Z5), Z5.divExactInt z 8 = some q →
        z5ToReal q = z5ToReal z / 8 := by
      intro z q hq
      simp only [Z5.divExactInt] at hq
      split_ifs at hq with hd
      injection hq with hqe
      simp only [Bool.and_eq_true, beq_iff_eq] at hd
      rw [← hqe, z5ToReal, z5ToReal]
      dsimp
      have h1 : ((z.a / 8 : ℤ) : ℝ) * 8 = (z.a : ℝ) := by
        exact_mod_cast Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero hd.1)
      have h2 : ((z.b / 8 : ℤ) : ℝ) * 8 = (z.b : ℝ) := by
        exact_mod_cast Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero hd.2)
      rw [← h1, ← h2]; ring
    cases h1 : Z5.divExactInt (dot3 u v * u.1) 8 with
    | none => rw [h1] at hopt; simp at hopt
    | some q1 =>
      cases h2 : Z5.divExactInt (dot3 u v * u.2.1) 8 with
      | none => rw [h1, h2] at hopt; simp at hopt
      | some q2 =>
        cases h3 : Z5.divExactInt (dot3 u v * u.2.2) 8 with
        | none => rw [h1, h2, h3] at hopt; simp at hopt
        | some q3 =>
          rw [h1, h2, h3] at hopt
          injection hopt with hw_eq
          have hq1 := hdivExact _ _ h1
          have hq2 := hdivExact _ _ h2
          have hq3 := hdivExact _ _ h3
          rw [reflOrth_apply, inner_h3VecToReal, ← hw_eq]
          ext j
          fin_cases j
          · change z5ToReal v.1 / 4 - 2 * (z5ToReal (dot3 u v) / 16) * (z5ToReal u.1 / 4) =
                z5ToReal (v.1 - q1) / 4
            rw [z5ToReal_sub, hq1, z5ToReal_mul]; ring
          · change z5ToReal v.2.1 / 4 - 2 * (z5ToReal (dot3 u v) / 16) * (z5ToReal u.2.1 / 4) =
                z5ToReal (v.2.1 - q2) / 4
            rw [z5ToReal_sub, hq2, z5ToReal_mul]; ring
          · change z5ToReal v.2.2 / 4 - 2 * (z5ToReal (dot3 u v) / 16) * (z5ToReal u.2.2 / 4) =
                z5ToReal (v.2.2 - q3) / 4
            rw [z5ToReal_sub, hq3, z5ToReal_mul]; ring

/-! ### `H_4` unit roots via binary icosahedral group `2I ⊂ S^3` -/

lemma inner_h4VecToReal (u v : Vec4) :
    ⟪h4VecToReal u, h4VecToReal v⟫_ℝ = z5ToReal (dot4 u v) / 16 := by
  simp only [h4VecToReal, inner_withLp4, dot4, z5ToReal_add, z5ToReal_mul]
  ring

private lemma is2_iff_scale {x : Z5} :
    (x == z2 || x == -z2) = true ↔ ∃ s ∈ signs2, x = Z5.scale s z2 := by
  simp only [Bool.or_eq_true, beq_iff_eq, signs2, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨1, Or.inl rfl, by decide⟩
    · exact ⟨-1, Or.inr rfl, by decide⟩
  · rintro ⟨s, rfl | rfl, rfl⟩
    · exact Or.inl (by decide)
    · exact Or.inr (by decide)

private lemma isP_iff_scale {x : Z5} :
    (x == zPhi2 || x == -zPhi2) = true ↔ ∃ s ∈ signs2, x = Z5.scale s zPhi2 := by
  simp only [Bool.or_eq_true, beq_iff_eq, signs2, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨1, Or.inl rfl, by decide⟩
    · exact ⟨-1, Or.inr rfl, by decide⟩
  · rintro ⟨s, rfl | rfl, rfl⟩
    · exact Or.inl (by decide)
    · exact Or.inr (by decide)

private lemma isIP_iff_scale {x : Z5} :
    (x == zInvPhi2 || x == -zInvPhi2) = true ↔ ∃ s ∈ signs2, x = Z5.scale s zInvPhi2 := by
  simp only [Bool.or_eq_true, beq_iff_eq, signs2, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨1, Or.inl rfl, by decide⟩
    · exact ⟨-1, Or.inr rfl, by decide⟩
  · rintro ⟨s, rfl | rfl, rfl⟩
    · exact Or.inl (by decide)
    · exact Or.inr (by decide)

lemma isH4Root4_imp_mem (v : Vec4) (hv : isH4Root4 v = true) : v ∈ h4RootsList := by
  rcases v with ⟨x, y, z, w⟩
  unfold isH4Root4 at hv
  simp only [Bool.or_eq_true] at hv
  rcases hv with (ht1 | ht2) | ht3
  · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ht1
    rcases ht1 with ((⟨⟨⟨hx, rfl⟩, rfl⟩, rfl⟩ | ⟨⟨⟨rfl, hy⟩, rfl⟩, rfl⟩) | ⟨⟨⟨rfl, rfl⟩, hz⟩, rfl⟩) |
        ⟨⟨⟨rfl, rfl⟩, rfl⟩, hw⟩
    · rcases hx with rfl | rfl <;> decide
    · rcases hy with rfl | rfl <;> decide
    · rcases hz with rfl | rfl <;> decide
    · rcases hw with rfl | rfl <;> decide
  · simp only [Bool.and_eq_true] at ht2
    obtain ⟨s1, hs1, rfl⟩ := is2_iff_scale.mp ht2.1.1.1
    obtain ⟨s2, hs2, rfl⟩ := is2_iff_scale.mp ht2.1.1.2
    obtain ⟨s3, hs3, rfl⟩ := is2_iff_scale.mp ht2.1.2
    obtain ⟨s4, hs4, rfl⟩ := is2_iff_scale.mp ht2.2
    unfold h4RootsList
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    simp only [List.mem_flatMap, List.mem_singleton]
    exact ⟨s1, hs1, s2, hs2, s3, hs3, s4, hs4, rfl⟩
  · have ht3_mem : ∀ s1 ∈ signs2, ∀ s2 ∈ signs2, ∀ s3 ∈ signs2,
        let a := Z5.scale s1 z2; let b := Z5.scale s2 zPhi2; let c := Z5.scale s3 zInvPhi2
        ∀ u ∈ [(z0, a, b, c), (z0, b, c, a), (z0, c, a, b),
               (a, z0, c, b), (a, b, z0, c), (a, c, b, z0),
               (b, z0, a, c), (b, a, c, z0), (b, c, z0, a),
               (c, z0, b, a), (c, a, z0, b), (c, b, a, z0)],
          u ∈ h4RootsList := by
      intro s1 hs1 s2 hs2 s3 hs3 a b c u hu
      unfold h4RootsList
      refine List.mem_append_right _ ?_
      simp only [List.mem_flatMap]
      exact ⟨s1, hs1, s2, hs2, s3, hs3, hu⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ht3
    rcases ht3 with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
    · rcases h with ⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩
      obtain ⟨s1, hs1, rfl⟩ := is2_iff_scale.mp (by simpa [Bool.or_eq_true, beq_iff_eq] using h1)
      obtain ⟨s2, hs2, rfl⟩ := isP_iff_scale.mp (by simpa [Bool.or_eq_true, beq_iff_eq] using h2)
      obtain ⟨s3, hs3, rfl⟩ := isIP_iff_scale.mp (by simpa [Bool.or_eq_true, beq_iff_eq] using h3)
      exact ht3_mem s1 hs1 s2 hs2 s3 hs3 _ (by simp)
    · rcases h with ⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩
      obtain ⟨s2, hs2, rfl⟩ := isP_iff_scale.mp (by simpa [Bool.or_eq_true, beq_iff_eq] using h1)
      obtain ⟨s3, hs3, rfl⟩ := isIP_iff_scale.mp (by simpa [Bool.or_eq_true, beq_iff_eq] using h2)
      obtain ⟨s1, hs1, rfl⟩ := is2_iff_scale.mp (by simpa [Bool.or_eq_true, beq_iff_eq] using h3)
      exact ht3_mem s1 hs1 s2 hs2 s3 hs3 _ (by simp)
    · rcases h with ⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩
      obtain ⟨s3, hs3, rfl⟩ := isIP_iff_scale.mp (by simpa [Bool.or_eq_true, beq_iff_eq] using h1)
      obtain ⟨s1, hs1, rfl⟩ := is2_iff_scale.mp (by simpa [Bool.or_eq_true, beq_iff_eq] using h2)
      obtain ⟨s2, hs2, rfl⟩ := isP_iff_scale.mp (by simpa [Bool.or_eq_true, beq_iff_eq] using h3)
      exact ht3_mem s1 hs1 s2 hs2 s3 hs3 _ (by simp)
    · rcases h with ⟨⟨⟨h1, rfl⟩, h2⟩, h3⟩
      obtain ⟨s1, hs1, rfl⟩ := is2_iff_scale.mp (by simpa [Bool.or_eq_true, beq_iff_eq] using h1)
      obtain ⟨s3, hs3, rfl⟩ := isIP_iff_scale.mp (by simpa [Bool.or_eq_true, beq_iff_eq] using h2)
      obtain ⟨s2, hs2, rfl⟩ := isP_iff_scale.mp (by simpa [Bool.or_eq_true, beq_iff_eq] using h3)
      exact ht3_mem s1 hs1 s2 hs2 s3 hs3 _ (by simp)
    · rcases h with ⟨⟨⟨h1, h2⟩, rfl⟩, h3⟩
      obtain ⟨s1, hs1, rfl⟩ := is2_iff_scale.mp (by simpa [Bool.or_eq_true, beq_iff_eq] using h1)
      obtain ⟨s2, hs2, rfl⟩ := isP_iff_scale.mp (by simpa [Bool.or_eq_true, beq_iff_eq] using h2)
      obtain ⟨s3, hs3, rfl⟩ := isIP_iff_scale.mp (by simpa [Bool.or_eq_true, beq_iff_eq] using h3)
      exact ht3_mem s1 hs1 s2 hs2 s3 hs3 _ (by simp)
    · rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, rfl⟩
      obtain ⟨s1, hs1, rfl⟩ := is2_iff_scale.mp (by simpa [Bool.or_eq_true, beq_iff_eq] using h1)
      obtain ⟨s3, hs3, rfl⟩ := isIP_iff_scale.mp (by simpa [Bool.or_eq_true, beq_iff_eq] using h2)
      obtain ⟨s2, hs2, rfl⟩ := isP_iff_scale.mp (by simpa [Bool.or_eq_true, beq_iff_eq] using h3)
      exact ht3_mem s1 hs1 s2 hs2 s3 hs3 _ (by simp)
    · rcases h with ⟨⟨⟨h1, rfl⟩, h2⟩, h3⟩
      obtain ⟨s2, hs2, rfl⟩ := isP_iff_scale.mp (by simpa [Bool.or_eq_true, beq_iff_eq] using h1)
      obtain ⟨s1, hs1, rfl⟩ := is2_iff_scale.mp (by simpa [Bool.or_eq_true, beq_iff_eq] using h2)
      obtain ⟨s3, hs3, rfl⟩ := isIP_iff_scale.mp (by simpa [Bool.or_eq_true, beq_iff_eq] using h3)
      exact ht3_mem s1 hs1 s2 hs2 s3 hs3 _ (by simp)
    · rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, rfl⟩
      obtain ⟨s2, hs2, rfl⟩ := isP_iff_scale.mp (by simpa [Bool.or_eq_true, beq_iff_eq] using h1)
      obtain ⟨s1, hs1, rfl⟩ := is2_iff_scale.mp (by simpa [Bool.or_eq_true, beq_iff_eq] using h2)
      obtain ⟨s3, hs3, rfl⟩ := isIP_iff_scale.mp (by simpa [Bool.or_eq_true, beq_iff_eq] using h3)
      exact ht3_mem s1 hs1 s2 hs2 s3 hs3 _ (by simp)
    · rcases h with ⟨⟨⟨h1, h2⟩, rfl⟩, h3⟩
      obtain ⟨s2, hs2, rfl⟩ := isP_iff_scale.mp (by simpa [Bool.or_eq_true, beq_iff_eq] using h1)
      obtain ⟨s3, hs3, rfl⟩ := isIP_iff_scale.mp (by simpa [Bool.or_eq_true, beq_iff_eq] using h2)
      obtain ⟨s1, hs1, rfl⟩ := is2_iff_scale.mp (by simpa [Bool.or_eq_true, beq_iff_eq] using h3)
      exact ht3_mem s1 hs1 s2 hs2 s3 hs3 _ (by simp)
    · rcases h with ⟨⟨⟨h1, rfl⟩, h2⟩, h3⟩
      obtain ⟨s3, hs3, rfl⟩ := isIP_iff_scale.mp (by simpa [Bool.or_eq_true, beq_iff_eq] using h1)
      obtain ⟨s2, hs2, rfl⟩ := isP_iff_scale.mp (by simpa [Bool.or_eq_true, beq_iff_eq] using h2)
      obtain ⟨s1, hs1, rfl⟩ := is2_iff_scale.mp (by simpa [Bool.or_eq_true, beq_iff_eq] using h3)
      exact ht3_mem s1 hs1 s2 hs2 s3 hs3 _ (by simp)
    · rcases h with ⟨⟨⟨h1, h2⟩, rfl⟩, h3⟩
      obtain ⟨s3, hs3, rfl⟩ := isIP_iff_scale.mp (by simpa [Bool.or_eq_true, beq_iff_eq] using h1)
      obtain ⟨s1, hs1, rfl⟩ := is2_iff_scale.mp (by simpa [Bool.or_eq_true, beq_iff_eq] using h2)
      obtain ⟨s2, hs2, rfl⟩ := isP_iff_scale.mp (by simpa [Bool.or_eq_true, beq_iff_eq] using h3)
      exact ht3_mem s1 hs1 s2 hs2 s3 hs3 _ (by simp)
    · rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, rfl⟩
      obtain ⟨s3, hs3, rfl⟩ := isIP_iff_scale.mp (by simpa [Bool.or_eq_true, beq_iff_eq] using h1)
      obtain ⟨s2, hs2, rfl⟩ := isP_iff_scale.mp (by simpa [Bool.or_eq_true, beq_iff_eq] using h2)
      obtain ⟨s1, hs1, rfl⟩ := is2_iff_scale.mp (by simpa [Bool.or_eq_true, beq_iff_eq] using h3)
      exact ht3_mem s1 hs1 s2 hs2 s3 hs3 _ (by simp)

/-- Hamilton quaternion multiplication on `EuclideanVec 4`. -/
noncomputable def qmulR (u v : EuclideanVec 4) : EuclideanVec 4 :=
  WithLp.toLp 2
    ![u 0 * v 0 - u 1 * v 1 - u 2 * v 2 - u 3 * v 3,
      u 0 * v 1 + u 1 * v 0 + u 2 * v 3 - u 3 * v 2,
      u 0 * v 2 - u 1 * v 3 + u 2 * v 0 + u 3 * v 1,
      u 0 * v 3 + u 1 * v 2 - u 2 * v 1 + u 3 * v 0]

/-- Hamilton quaternion conjugation on `EuclideanVec 4`. -/
noncomputable def qconjR (u : EuclideanVec 4) : EuclideanVec 4 :=
  WithLp.toLp 2 ![u 0, -u 1, -u 2, -u 3]

lemma qmulR_assoc (u v w : EuclideanVec 4) : qmulR (qmulR u v) w = qmulR u (qmulR v w) := by
  ext j; fin_cases j <;> simp [qmulR] <;> ring

lemma qmulR_one_left (v : EuclideanVec 4) : qmulR (h4VecToReal (z4, z0, z0, z0)) v = v := by
  ext j; fin_cases j <;> simp [qmulR, h4VecToReal, z4, z0, z5ToReal]

lemma inner_eq_inner_e1_qmulR (u v : EuclideanVec 4) :
    ⟪u, v⟫_ℝ = ⟪h4VecToReal (z4, z0, z0, z0), qmulR (qconjR u) v⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp [Fin.sum_univ_four, qmulR, qconjR, h4VecToReal, z4, z0, z5ToReal]
  ring

lemma reflOrth_eq_neg_qmulR {u : EuclideanVec 4} (hu : ‖u‖ = 1) (v : EuclideanVec 4) :
    orthApply (reflOrth u hu) v = -(qmulR u (qmulR (qconjR v) u)) := by
  have hu2 : u 0 * u 0 + u 1 * u 1 + u 2 * u 2 + u 3 * u 3 = 1 := by
    have h := real_inner_self_eq_norm_sq u
    rw [hu, one_pow, PiLp.inner_apply] at h
    simp only [Fin.sum_univ_four, RCLike.inner_apply, conj_trivial] at h
    linarith
  rw [reflOrth_apply, PiLp.inner_apply]
  ext j
  fin_cases j
  · change v 0 - 2 * (∑ i : Fin 4, v i * u i) * u 0 =
      -(u 0 * (v 0 * u 0 - -v 1 * u 1 - -v 2 * u 2 - -v 3 * u 3) -
        u 1 * (v 0 * u 1 + -v 1 * u 0 + -v 2 * u 3 - -v 3 * u 2) -
        u 2 * (v 0 * u 2 - -v 1 * u 3 + -v 2 * u 0 + -v 3 * u 1) -
        u 3 * (v 0 * u 3 + -v 1 * u 2 - -v 2 * u 1 + -v 3 * u 0))
    simp only [Fin.sum_univ_four]
    linear_combination -v 0 * hu2
  · change v 1 - 2 * (∑ i : Fin 4, v i * u i) * u 1 =
      -(u 0 * (v 0 * u 1 + -v 1 * u 0 + -v 2 * u 3 - -v 3 * u 2) +
        u 1 * (v 0 * u 0 - -v 1 * u 1 - -v 2 * u 2 - -v 3 * u 3) +
        u 2 * (v 0 * u 3 + -v 1 * u 2 - -v 2 * u 1 + -v 3 * u 0) -
        u 3 * (v 0 * u 2 - -v 1 * u 3 + -v 2 * u 0 + -v 3 * u 1))
    simp only [Fin.sum_univ_four]
    linear_combination -v 1 * hu2
  · change v 2 - 2 * (∑ i : Fin 4, v i * u i) * u 2 =
      -(u 0 * (v 0 * u 2 - -v 1 * u 3 + -v 2 * u 0 + -v 3 * u 1) -
        u 1 * (v 0 * u 3 + -v 1 * u 2 - -v 2 * u 1 + -v 3 * u 0) +
        u 2 * (v 0 * u 0 - -v 1 * u 1 - -v 2 * u 2 - -v 3 * u 3) +
        u 3 * (v 0 * u 1 + -v 1 * u 0 + -v 2 * u 3 - -v 3 * u 2))
    simp only [Fin.sum_univ_four]
    linear_combination -v 2 * hu2
  · change v 3 - 2 * (∑ i : Fin 4, v i * u i) * u 3 =
      -(u 0 * (v 0 * u 3 + -v 1 * u 2 - -v 2 * u 1 + -v 3 * u 0) +
        u 1 * (v 0 * u 2 - -v 1 * u 3 + -v 2 * u 0 + -v 3 * u 1) -
        u 2 * (v 0 * u 1 + -v 1 * u 0 + -v 2 * u 3 - -v 3 * u 2) +
        u 3 * (v 0 * u 0 - -v 1 * u 1 - -v 2 * u 2 - -v 3 * u 3))
    simp only [Fin.sum_univ_four]
    linear_combination -v 3 * hu2

/-- Exact scaled quaternion multiplication `u * v / 4` in `4 Φ(H_4)`. -/
def qmul4 (u v : Vec4) : Vec4 :=
  let (a, b, c, d) := u
  let (e, f, g, h) := v
  let w0 := a * e - b * f - c * g - d * h
  let w1 := a * f + b * e + c * h - d * g
  let w2 := a * g - b * h + c * e + d * f
  let w3 := a * h + b * g - c * f + d * e
  (⟨w0.a / 4, w0.b / 4⟩, ⟨w1.a / 4, w1.b / 4⟩, ⟨w2.a / 4, w2.b / 4⟩, ⟨w3.a / 4, w3.b / 4⟩)

def qmul4Exact (u v : Vec4) : Bool :=
  let (a, b, c, d) := u
  let (e, f, g, h) := v
  let w0 := a * e - b * f - c * g - d * h
  let w1 := a * f + b * e + c * h - d * g
  let w2 := a * g - b * h + c * e + d * f
  let w3 := a * h + b * g - c * f + d * e
  let d4 (z : Z5) := z.a % 4 == 0 && z.b % 4 == 0
  d4 w0 && d4 w1 && d4 w2 && d4 w3

def h4Gen0 : Vec4 := (z2, z2, z2, z2)
def h4Gen1 : Vec4 := (z0, z2, zPhi2, zInvPhi2)

def evalH4WordFuel : Nat → Nat → Vec4
  | 0, _ => (z4, z0, z0, z0)
  | fuel + 1, n =>
    if n ≤ 1 then (z4, z0, z0, z0)
    else
      let r := evalH4WordFuel fuel (n / 2)
      if n % 2 == 1 then qmul4 h4Gen1 r else qmul4 h4Gen0 r

def evalH4WordNat (n : Nat) : Vec4 := evalH4WordFuel 16 n

def h4WordNats : List Nat :=
  [1, 7, 2647, 661, 105, 423, 2379, 594, 2, 1623, 1355, 843, 1191, 1173, 679, 19,
   4, 169, 4695, 297, 210, 338, 405, 11, 3, 83, 75, 74, 84, 55, 39, 51,
   43, 73, 82, 85, 101, 2643, 2347, 1323, 1619, 1175, 53, 50, 41, 107, 148, 87,
   9381, 6738, 3237, 1172, 663, 811, 6, 5, 147, 809, 1684, 1189, 842, 677, 10571, 587,
   599, 25, 171, 151, 211, 421, 5287, 6475, 2345, 2711, 2642, 146, 149, 103, 42, 37,
   52, 1687, 1321, 1618, 3369, 5285, 12951, 4691, 165, 202, 27, 23, 36, 3239, 4690, 4759,
   407, 660, 586, 330, 404, 293, 215, 203, 167, 26, 595, 21, 15, 20, 18, 299,
   339, 13, 9, 12, 10, 295, 331, 343]

private theorem h4Gen_closed_and_exact :
    h4RootsList.all (fun v =>
      qmul4Exact h4Gen0 v && isH4Root4 (qmul4 h4Gen0 v) &&
      qmul4Exact h4Gen1 v && isH4Root4 (qmul4 h4Gen1 v)) = true := by
  decide

private theorem h4WordNats_eq_h4RootsList :
    h4WordNats.map evalH4WordNat = h4RootsList := by
  decide

private lemma h4VecToReal_qmul4 {u v : Vec4} (hex : qmul4Exact u v = true) :
    h4VecToReal (qmul4 u v) = qmulR (h4VecToReal u) (h4VecToReal v) := by
  have hdiv4 : ∀ z : Z5, (z.a % 4 == 0 && z.b % 4 == 0) = true →
      z5ToReal ⟨z.a / 4, z.b / 4⟩ = z5ToReal z / 4 := by
    intro z hz
    simp only [Bool.and_eq_true, beq_iff_eq] at hz
    rw [z5ToReal, z5ToReal]
    dsimp
    have h1 : ((z.a / 4 : ℤ) : ℝ) * 4 = (z.a : ℝ) := by
      exact_mod_cast Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero hz.1)
    have h2 : ((z.b / 4 : ℤ) : ℝ) * 4 = (z.b : ℝ) := by
      exact_mod_cast Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero hz.2)
    rw [← h1, ← h2]; ring
  rcases u with ⟨a, b, c, d⟩
  rcases v with ⟨e, f, g, h⟩
  simp only [qmul4Exact, Bool.and_eq_true] at hex
  rcases hex with ⟨⟨⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩, ⟨h2a, h2b⟩⟩, ⟨h3a, h3b⟩⟩
  have hw0 := hdiv4 (a * e - b * f - c * g - d * h) (Bool.and_eq_true _ _ |>.mpr ⟨h0a, h0b⟩)
  have hw1 := hdiv4 (a * f + b * e + c * h - d * g) (Bool.and_eq_true _ _ |>.mpr ⟨h1a, h1b⟩)
  have hw2 := hdiv4 (a * g - b * h + c * e + d * f) (Bool.and_eq_true _ _ |>.mpr ⟨h2a, h2b⟩)
  have hw3 := hdiv4 (a * h + b * g - c * f + d * e) (Bool.and_eq_true _ _ |>.mpr ⟨h3a, h3b⟩)
  ext j
  fin_cases j
  · change z5ToReal ⟨(a * e - b * f - c * g - d * h).a / 4, _⟩ / 4 = _
    rw [hw0]; simp only [qmulR, h4VecToReal, z5ToReal_sub, z5ToReal_mul]; dsimp; ring
  · change z5ToReal ⟨(a * f + b * e + c * h - d * g).a / 4, _⟩ / 4 = _
    rw [hw1]; simp only [qmulR, h4VecToReal, z5ToReal_add, z5ToReal_sub, z5ToReal_mul]; dsimp; ring
  · change z5ToReal ⟨(a * g - b * h + c * e + d * f).a / 4, _⟩ / 4 = _
    rw [hw2]; simp only [qmulR, h4VecToReal, z5ToReal_add, z5ToReal_sub, z5ToReal_mul]; dsimp; ring
  · change z5ToReal ⟨(a * h + b * g - c * f + d * e).a / 4, _⟩ / 4 = _
    rw [hw3]; simp only [qmulR, h4VecToReal, z5ToReal_add, z5ToReal_sub, z5ToReal_mul]; dsimp; ring

private lemma H4UnitRoots_qmul_gen0 {x : EuclideanVec 4} (hx : x ∈ H4UnitRoots) :
    qmulR (h4VecToReal h4Gen0) x ∈ H4UnitRoots := by
  rcases hx with ⟨v, hv, rfl⟩
  have h := List.all_eq_true.mp h4Gen_closed_and_exact v hv
  simp only [Bool.and_eq_true] at h
  exact ⟨qmul4 h4Gen0 v, isH4Root4_imp_mem _ h.1.1.2, (h4VecToReal_qmul4 h.1.1.1).symm⟩

private lemma H4UnitRoots_qmul_gen1 {x : EuclideanVec 4} (hx : x ∈ H4UnitRoots) :
    qmulR (h4VecToReal h4Gen1) x ∈ H4UnitRoots := by
  rcases hx with ⟨v, hv, rfl⟩
  have h := List.all_eq_true.mp h4Gen_closed_and_exact v hv
  simp only [Bool.and_eq_true] at h
  exact ⟨qmul4 h4Gen1 v, isH4Root4_imp_mem _ h.2, (h4VecToReal_qmul4 h.1.2).symm⟩

private lemma evalH4WordFuel_mem_and_closed :
    ∀ fuel n : ℕ, evalH4WordFuel fuel n ∈ h4RootsList ∧
      ∀ x ∈ H4UnitRoots, qmulR (h4VecToReal (evalH4WordFuel fuel n)) x ∈ H4UnitRoots := by
  intro fuel
  induction fuel with
  | zero =>
    intro n
    refine ⟨show (z4, z0, z0, z0) ∈ h4RootsList by decide, fun x hx => ?_⟩
    simpa [evalH4WordFuel, qmulR_one_left] using hx
  | succ fuel ih =>
    intro n
    unfold evalH4WordFuel
    split_ifs with hle hodd
    · refine ⟨show (z4, z0, z0, z0) ∈ h4RootsList by decide, fun x hx => ?_⟩
      simpa [qmulR_one_left] using hx
    · obtain ⟨hr_mem, hr_closed⟩ := ih (n / 2)
      have hgen := List.all_eq_true.mp h4Gen_closed_and_exact _ hr_mem
      simp only [Bool.and_eq_true] at hgen
      refine ⟨isH4Root4_imp_mem _ hgen.2, fun x hx => ?_⟩
      rw [h4VecToReal_qmul4 hgen.1.2, qmulR_assoc]
      exact H4UnitRoots_qmul_gen1 (hr_closed x hx)
    · obtain ⟨hr_mem, hr_closed⟩ := ih (n / 2)
      have hgen := List.all_eq_true.mp h4Gen_closed_and_exact _ hr_mem
      simp only [Bool.and_eq_true] at hgen
      refine ⟨isH4Root4_imp_mem _ hgen.1.1.2, fun x hx => ?_⟩
      rw [h4VecToReal_qmul4 hgen.1.1.1, qmulR_assoc]
      exact H4UnitRoots_qmul_gen0 (hr_closed x hx)

lemma H4UnitRoots_qmul_closed {u v : EuclideanVec 4}
    (hu : u ∈ H4UnitRoots) (hv : v ∈ H4UnitRoots) :
    qmulR u v ∈ H4UnitRoots := by
  rcases hu with ⟨a, ha, rfl⟩
  rw [← h4WordNats_eq_h4RootsList, List.mem_map] at ha
  rcases ha with ⟨w, _, rfl⟩
  exact (evalH4WordFuel_mem_and_closed 16 w).2 v hv

lemma H4UnitRoots_qconj_closed {u : EuclideanVec 4} (hu : u ∈ H4UnitRoots) :
    qconjR u ∈ H4UnitRoots := by
  rcases hu with ⟨a, ha, rfl⟩
  have hconj : h4RootsList.all (fun v => isH4Root4 (v.1, -v.2.1, -v.2.2.1, -v.2.2.2)) = true := by
    decide
  have hm := isH4Root4_imp_mem _ (List.all_eq_true.mp hconj a ha)
  refine ⟨(a.1, -a.2.1, -a.2.2.1, -a.2.2.2), hm, ?_⟩
  ext j; fin_cases j <;> simp [qconjR, h4VecToReal, z5ToReal_neg] <;> ring

lemma H4UnitRoots_neg_closed {u : EuclideanVec 4} (hu : u ∈ H4UnitRoots) :
    -u ∈ H4UnitRoots := by
  rcases hu with ⟨a, ha, rfl⟩
  have hneg : h4RootsList.all (fun v => isH4Root4 (-v.1, -v.2.1, -v.2.2.1, -v.2.2.2)) = true := by
    decide
  have hm := isH4Root4_imp_mem _ (List.all_eq_true.mp hneg a ha)
  refine ⟨(-a.1, -a.2.1, -a.2.2.1, -a.2.2.2), hm, ?_⟩
  ext j; fin_cases j <;> simp [h4VecToReal, z5ToReal_neg] <;> ring

lemma H4UnitRoots_finite : H4UnitRoots.Finite := by
  refine (h4RootsList.toFinset.finite_toSet.image h4VecToReal).subset ?_
  rintro _ ⟨v, hv, rfl⟩
  exact ⟨v, List.mem_toFinset.mpr hv, rfl⟩

lemma H4UnitRoots_span : Submodule.span ℝ H4UnitRoots = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hbasis : ∀ i : Fin 4, stdBasisVec i ∈ Submodule.span ℝ H4UnitRoots := by
    intro i
    fin_cases i
    · have hm : h4VecToReal (z4, z0, z0, z0) ∈ H4UnitRoots := ⟨(z4, z0, z0, z0), by decide, rfl⟩
      have heq : h4VecToReal (z4, z0, z0, z0) = stdBasisVec (0 : Fin 4) := by
        ext j; fin_cases j <;> simp [h4VecToReal, stdBasisVec, z4, z0, z5ToReal]
      change stdBasisVec (0 : Fin 4) ∈ _; rw [← heq]; exact Submodule.subset_span hm
    · have hm : h4VecToReal (z0, z4, z0, z0) ∈ H4UnitRoots := ⟨(z0, z4, z0, z0), by decide, rfl⟩
      have heq : h4VecToReal (z0, z4, z0, z0) = stdBasisVec (1 : Fin 4) := by
        ext j; fin_cases j <;> simp [h4VecToReal, stdBasisVec, z4, z0, z5ToReal]
      change stdBasisVec (1 : Fin 4) ∈ _; rw [← heq]; exact Submodule.subset_span hm
    · have hm : h4VecToReal (z0, z0, z4, z0) ∈ H4UnitRoots := ⟨(z0, z0, z4, z0), by decide, rfl⟩
      have heq : h4VecToReal (z0, z0, z4, z0) = stdBasisVec (2 : Fin 4) := by
        ext j; fin_cases j <;> simp [h4VecToReal, stdBasisVec, z4, z0, z5ToReal]
      change stdBasisVec (2 : Fin 4) ∈ _; rw [← heq]; exact Submodule.subset_span hm
    · have hm : h4VecToReal (z0, z0, z0, z4) ∈ H4UnitRoots := ⟨(z0, z0, z0, z4), by decide, rfl⟩
      have heq : h4VecToReal (z0, z0, z0, z4) = stdBasisVec (3 : Fin 4) := by
        ext j; fin_cases j <;> simp [h4VecToReal, stdBasisVec, z4, z0, z5ToReal]
      change stdBasisVec (3 : Fin 4) ∈ _; rw [← heq]; exact Submodule.subset_span hm
  have hx : x = ∑ i : Fin 4, x i • stdBasisVec i := by
    ext j; fin_cases j <;> simp [stdBasisVec, Fin.sum_univ_four]
  rw [hx]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hbasis i)

lemma H4UnitRoots_refl_closed :
    ∀ r ∈ H4UnitRoots, ∀ hr : ‖r‖ = 1, ∀ x ∈ H4UnitRoots,
      orthApply (reflOrth r hr) x ∈ H4UnitRoots := by
  intro r hr hnorm x hx
  rw [reflOrth_eq_neg_qmulR hnorm x]
  exact H4UnitRoots_neg_closed (H4UnitRoots_qmul_closed hr (H4UnitRoots_qmul_closed (H4UnitRoots_qconj_closed hx) hr))

lemma H4UnitRoots_dot_sq {u v : EuclideanVec 4} (hu : u ∈ H4UnitRoots) (hv : v ∈ H4UnitRoots) :
    ⟪u, v⟫_ℝ ^ 2 ∈ ({0, 1 / 4, (3 - Real.sqrt 5) / 8, (3 + Real.sqrt 5) / 8, 1} : Set ℝ) := by
  have hw : qmulR (qconjR u) v ∈ H4UnitRoots :=
    H4UnitRoots_qmul_closed (H4UnitRoots_qconj_closed hu) hv
  rcases hw with ⟨c, hc, hcw⟩
  rw [inner_eq_inner_e1_qmulR, hcw, inner_h4VecToReal]
  have hsq : (z5ToReal (dot4 (z4, z0, z0, z0) c) / 16) ^ 2 =
      z5ToReal (Z5.sq (dot4 (z4, z0, z0, z0) c)) / 256 := by
    rw [z5ToReal_sq]; ring
  rw [hsq]
  have hH4 := List.all_eq_true.mp lemma6_1_H4_dot_e1 c hc
  have hmem : Z5.sq (dot4 (z4, z0, z0, z0) c) ∈ allowedDotSq256 :=
    List.contains_iff_mem.mp hH4
  simp only [allowedDotSq256, List.mem_cons, List.not_mem_nil, or_false] at hmem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases hmem with h | h | h | h | h
  · left; rw [h]; simp [z5ToReal]
  · right; left; rw [h]; simp [z5ToReal]; ring
  · right; right; left; rw [h]; simp [z5ToReal]; ring
  · right; right; right; left; rw [h]; simp [z5ToReal]; ring
  · right; right; right; right; rw [h]; simp [z5ToReal]

end RootSystems

/-! ## Section 4: Lemma 6.1 (Root Angle Classification) -/

section Lemma61

lemma inner_sq_lt_one_of_unit_ne_pm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hne1 : u ≠ v) (hne2 : u ≠ -v) :
    ⟪u, v⟫_ℝ ^ 2 < 1 := by
  have h1 : 0 < ‖u - v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne1))
  have h2 : 0 < ‖u + v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (by
    intro heq; exact hne2 (eq_neg_of_add_eq_zero_left heq)))
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu, hv, real_inner_comm u v] at h1
  rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu, hv, real_inner_comm u v] at h2
  simp only [one_pow] at h1 h2
  nlinarith

/-- **Lemma 6.1** (Pairwise squared cosines of reflection normals in a finite irreducible
    reflection group in `O(d)`, `d ≥ 3`). -/
theorem lemma_6_1_root_angles
    (hCox : ReflectionNormalAlternatives)
    {d : ℕ} (hd : 3 ≤ d) (S : Set (EuclideanVec d)) (hS : ∀ u ∈ S, ‖u‖ = 1)
    (hfin : Set.Finite (reflectionSubgroup S hS : Set (OrthGroup (EuclideanVec d))))
    (hirr : ActsIrreducibly (reflectionSubgroup S hS)) :
    (∀ u ∈ S, ∀ v ∈ S, u ≠ v → u ≠ -v → ⟪u, v⟫_ℝ ^ 2 ∈ ({0, 1 / 4, 1 / 2} : Set ℝ)) ∨
    ((d = 3 ∨ d = 4) ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → u ≠ -v →
        ⟪u, v⟫_ℝ ^ 2 ∈
          ({0, 1 / 4, (3 - Real.sqrt 5) / 8, (3 + Real.sqrt 5) / 8} : Set ℝ)) := by
  rcases hCox d hd S hS hfin hirr with hcryst | ⟨h3, hH3⟩ | ⟨h4, hH4⟩
  · left
    rcases hcryst with ⟨Φ, _, hΦ_ne0, hΦ_cartan, hΦ_refl⟩
    intro u hu v hv hne1 hne2
    obtain ⟨α, hα, c₁, hc₁, rfl⟩ := hΦ_refl u (hS u hu) (reflOrth_mem_reflectionSubgroup hu)
    obtain ⟨β, hβ, c₂, hc₂, rfl⟩ := hΦ_refl v (hS v hv) (reflOrth_mem_reflectionSubgroup hv)
    obtain ⟨⟨n, hn⟩, hratio⟩ := hΦ_cartan (c₁ • u) hα (c₂ • v) hβ
    obtain ⟨⟨m, hm⟩, _⟩ := hΦ_cartan (c₂ • v) hβ (c₁ • u) hα
    have huu : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hS u hu]; norm_num
    have hvv : ⟪v, v⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hS v hv]; norm_num
    have hαα : ⟪c₁ • u, c₁ • u⟫_ℝ = c₁ ^ 2 := by
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, huu]; ring
    have hββ : ⟪c₂ • v, c₂ • v⟫_ℝ = c₂ ^ 2 := by
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, hvv]; ring
    have hαβ : ⟪c₁ • u, c₂ • v⟫_ℝ = c₁ * c₂ * ⟪u, v⟫_ℝ := by
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring
    rw [real_inner_comm (c₁ • u) (c₂ • v)] at hm
    rw [hαα, hαβ] at hn
    rw [hββ, hαβ] at hm
    rw [hαα, hββ] at hratio
    have hc12 : 0 < c₁ ^ 2 * c₂ ^ 2 := mul_pos (sq_pos_of_ne_zero hc₁) (sq_pos_of_ne_zero hc₂)
    have h4sq : 4 * ⟪u, v⟫_ℝ ^ 2 = ((n * m : ℤ) : ℝ) := by
      have hmul : (2 * (c₁ * c₂ * ⟪u, v⟫_ℝ)) * (2 * (c₁ * c₂ * ⟪u, v⟫_ℝ)) =
          ((n : ℝ) * c₁ ^ 2) * ((m : ℝ) * c₂ ^ 2) := congr_arg₂ (· * ·) hn hm
      have hdiff : (4 * ⟪u, v⟫_ℝ ^ 2 - (n : ℝ) * (m : ℝ)) * (c₁ ^ 2 * c₂ ^ 2) = 0 := by
        linear_combination hmul
      simp only [Int.cast_mul]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right (ne_of_gt hc12))
    have hlt1 : ⟪u, v⟫_ℝ ^ 2 < 1 := inner_sq_lt_one_of_unit_ne_pm (hS u hu) (hS v hv) hne1 hne2
    have hge0 : (0 : ℝ) ≤ ⟪u, v⟫_ℝ ^ 2 := sq_nonneg _
    have hnm_ge : (0 : ℤ) ≤ n * m := by
      have : ((0 : ℤ) : ℝ) ≤ ((n * m : ℤ) : ℝ) := by simp only [Int.cast_zero]; linarith
      exact Int.cast_le.mp this
    have hnm_lt : n * m < 4 := by
      have hlt4 : ((n * m : ℤ) : ℝ) < ((4 : ℤ) : ℝ) := by
        rw [← h4sq]; push_cast; linarith
      exact Int.cast_lt.mp hlt4
    have hnm_ne3 : n * m ≠ 3 := by
      intro h3eq
      have hEq : (n : ℝ) * c₁ ^ 2 = (m : ℝ) * c₂ ^ 2 := by linarith
      rcases hratio with h | h | h
      · have hdiff : ((n : ℝ) - (m : ℝ)) * c₁ ^ 2 = 0 := by rw [← h] at hEq; linear_combination hEq
        have hnmR : (n : ℝ) = (m : ℝ) :=
          sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right (ne_of_gt (sq_pos_of_ne_zero hc₁)))
        have hnm : n = m := Int.cast_injective hnmR
        subst hnm
        have : n = 0 ∨ n = 1 ∨ n = -1 ∨ n ≥ 2 ∨ n ≤ -2 := by omega
        rcases this with rfl | rfl | rfl | h2 | h2 <;> nlinarith
      · have hdiff : ((2 * n : ℝ) - (m : ℝ)) * c₂ ^ 2 = 0 := by
          rw [h] at hEq; linear_combination hEq
        have hnmR : ((2 * n : ℤ) : ℝ) = (m : ℝ) := by
          push_cast
          exact sub_eq_zero.mp
            ((mul_eq_zero.mp hdiff).resolve_right (ne_of_gt (sq_pos_of_ne_zero hc₂)))
        have h2n : 2 * n = m := Int.cast_injective hnmR
        have heven : 2 * (n * n) = 3 := by rw [← h2n] at h3eq; linear_combination h3eq
        omega
      · have hdiff : ((n : ℝ) - (2 * m : ℝ)) * c₁ ^ 2 = 0 := by
          rw [← h] at hEq; linear_combination hEq
        have hnmR : (n : ℝ) = ((2 * m : ℤ) : ℝ) := by
          push_cast
          exact sub_eq_zero.mp
            ((mul_eq_zero.mp hdiff).resolve_right (ne_of_gt (sq_pos_of_ne_zero hc₁)))
        have h2m : n = 2 * m := Int.cast_injective hnmR
        have heven : 2 * (m * m) = 3 := by rw [h2m] at h3eq; linear_combination h3eq
        omega
    have hcases : n * m = 0 ∨ n * m = 1 ∨ n * m = 2 := by omega
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases hcases with h | h | h
    · left; rw [h] at h4sq; simp only [Int.cast_zero] at h4sq; linarith
    · right; left; rw [h] at h4sq; simp only [Int.cast_one] at h4sq; linarith
    · right; right; rw [h] at h4sq; norm_num at h4sq; linarith
  · subst h3
    right
    refine ⟨Or.inl rfl, fun u hu v hv hne1 hne2 => ?_⟩
    rcases hH3 with ⟨g, hg⟩
    have hgu : orthApply g u ∈ H3UnitRoots := hg u (hS u hu) (reflOrth_mem_reflectionSubgroup hu)
    have hgv : orthApply g v ∈ H3UnitRoots := hg v (hS v hv) (reflOrth_mem_reflectionSubgroup hv)
    have hdot := H3UnitRoots_dot_sq hgu hgv
    rw [inner_orthApply] at hdot
    have hlt1 : ⟪u, v⟫_ℝ ^ 2 < 1 := inner_sq_lt_one_of_unit_ne_pm (hS u hu) (hS v hv) hne1 hne2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hdot ⊢
    rcases hdot with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · linarith
  · subst h4
    right
    refine ⟨Or.inr rfl, fun u hu v hv hne1 hne2 => ?_⟩
    rcases hH4 with ⟨g, hg⟩
    have hgu : orthApply g u ∈ H4UnitRoots := hg u (hS u hu) (reflOrth_mem_reflectionSubgroup hu)
    have hgv : orthApply g v ∈ H4UnitRoots := hg v (hS v hv) (reflOrth_mem_reflectionSubgroup hv)
    have hdot := H4UnitRoots_dot_sq hgu hgv
    rw [inner_orthApply] at hdot
    have hlt1 : ⟪u, v⟫_ℝ ^ 2 < 1 := inner_sq_lt_one_of_unit_ne_pm (hS u hu) (hS v hv) hne1 hne2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hdot ⊢
    rcases hdot with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · linarith

/-- Transfer of Lemma 6.1 to any finite-dimensional real inner product space `E` of dimension `d ≥ 3`. -/
theorem lemma_6_1_root_angles_space
    (hCox : ReflectionNormalAlternatives)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {d : ℕ} (hd : 3 ≤ d) (hdim : Module.finrank ℝ E = d)
    (S : Set E) (hS : ∀ u ∈ S, ‖u‖ = 1)
    (hfin : Set.Finite (reflectionSubgroup S hS : Set (OrthGroup E)))
    (hirr : ActsIrreducibly (reflectionSubgroup S hS)) :
    (∀ u ∈ S, ∀ v ∈ S, u ≠ v → u ≠ -v → ⟪u, v⟫_ℝ ^ 2 ∈ ({0, 1 / 4, 1 / 2} : Set ℝ)) ∨
    ((d = 3 ∨ d = 4) ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → u ≠ -v →
        ⟪u, v⟫_ℝ ^ 2 ∈
          ({0, 1 / 4, (3 - Real.sqrt 5) / 8, (3 + Real.sqrt 5) / 8} : Set ℝ)) := by
  let e : E ≃ₗᵢ[ℝ] EuclideanVec d := ((stdOrthonormalBasis ℝ E).reindex (finCongr hdim)).repr
  let S' : Set (EuclideanVec d) := e '' S
  have hS' : ∀ u ∈ S', ‖u‖ = 1 := by
    rintro _ ⟨u, hu, rfl⟩; rw [e.norm_map, hS u hu]
  have hmap := orthGroupCongr_reflectionSubgroup e S hS
  have hfin' : Set.Finite (reflectionSubgroup S' hS' : Set (OrthGroup (EuclideanVec d))) := by
    rw [← hmap]
    exact hfin.image (orthGroupCongr e)
  have hirr' : ActsIrreducibly (reflectionSubgroup S' hS') := by
    intro W hW
    let W₁ : Submodule ℝ E := W.comap e.toLinearEquiv.toLinearMap
    have hW₁ : ∀ g ∈ reflectionSubgroup S hS, ∀ w ∈ W₁, orthApply g w ∈ W₁ := by
      intro g hg w hw
      have hg' : orthGroupCongr e g ∈ reflectionSubgroup S' hS' := by
        rw [← hmap]; exact ⟨g, hg, rfl⟩
      have := hW (orthGroupCongr e g) hg' (e w) hw
      simpa [W₁, orthApply_orthGroupCongr] using this
    rcases hirr W₁ hW₁ with hbot | htop
    · left
      rw [Submodule.eq_bot_iff]
      intro y hy
      have hmem : e.symm y ∈ W₁ := by simpa [W₁] using hy
      rw [hbot, Submodule.mem_bot] at hmem
      simpa using congr_arg e hmem
    · right
      rw [eq_top_iff]
      intro y _
      have hmem : e.symm y ∈ W₁ := by rw [htop]; trivial
      simpa [W₁] using hmem
  rcases lemma_6_1_root_angles hCox hd S' hS' hfin' hirr' with hcryst | ⟨hd34, hnon⟩
  · left
    intro u hu v hv hne1 hne2
    have h := hcryst (e u) ⟨u, hu, rfl⟩ (e v) ⟨v, hv, rfl⟩
      (fun h => hne1 (e.injective h))
      (fun h => hne2 (e.injective (by simpa [map_neg] using h)))
    rwa [e.inner_map_map] at h
  · right
    refine ⟨hd34, fun u hu v hv hne1 hne2 => ?_⟩
    have h := hnon (e u) ⟨u, hu, rfl⟩ (e v) ⟨v, hv, rfl⟩
      (fun h => hne1 (e.injective h))
      (fun h => hne2 (e.injective (by simpa [map_neg] using h)))
    rwa [e.inner_map_map] at h

end Lemma61

/-! ## Section 5: Unit-Norm Lemmas, Reflection Groups, Inner Products, and Automatic Irreducibility -/

section NormalsAndIrreducibility

lemma stdBasisVec_apply {N : ℕ} (k j : Fin N) :
    stdBasisVec k j = if j = k then (1 : ℝ) else 0 := by
  simp [stdBasisVec, PiLp.single_apply, eq_comm]

lemma stdBasisVec_norm {N : ℕ} (k : Fin N) : ‖stdBasisVec k‖ = 1 := by
  simp [stdBasisVec]

lemma inner_stdBasisVec_right {N : ℕ} (x : EuclideanVec N) (k : Fin N) :
    ⟪x, stdBasisVec k⟫_ℝ = x k := by
  rw [PiLp.inner_apply]
  simp [stdBasisVec_apply]

lemma inner_stdBasisVec_left {N : ℕ} (k : Fin N) (x : EuclideanVec N) :
    ⟪stdBasisVec k, x⟫_ℝ = x k := by
  rw [real_inner_comm, inner_stdBasisVec_right]

lemma inner_stdBasisVec_stdBasisVec {N : ℕ} (k j : Fin N) :
    ⟪stdBasisVec k, stdBasisVec j⟫_ℝ = if k = j then 1 else 0 := by
  rw [inner_stdBasisVec_right, stdBasisVec_apply]
  by_cases h : k = j
  · simp [h]
  · simp [h, Ne.symm h]

/-- Unit norm of all `N + 1` facet normals of the `[0, 1]` hard-point gas simplex. -/
theorem intervalNormals_norm {N : ℕ} (hN : 1 ≤ N) (M : MassTuple N) :
    ∀ i : Fin (N + 1), ‖intervalNormals hN M i‖ = 1 := by
  intro i
  unfold intervalNormals
  split_ifs with h0 hlast
  · exact stdBasisVec_norm _
  · rw [norm_neg]; exact stdBasisVec_norm _
  · set k : Fin N := ⟨i.val - 1, by omega⟩
    set k1 : Fin N := ⟨i.val, by omega⟩
    have hne : k ≠ k1 := by intro h; have := congr_arg Fin.val h; dsimp [k, k1] at this; omega
    have hpos : 0 < M.m k + M.m k1 := add_pos (M.pos k) (M.pos k1)
    have hsq : ‖(Real.sqrt (M.m k + M.m k1))⁻¹ •
        ((-Real.sqrt (M.m k1)) • stdBasisVec k + (Real.sqrt (M.m k)) • stdBasisVec k1)‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, inner_stdBasisVec_stdBasisVec, ↓reduceIte, hne, hne.symm]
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

/-- Reflection group `W(m_1, ..., m_N) ≤ O(ℝ^N)` of the `[0, 1]` hard-point gas. -/
noncomputable def intervalReflectionGroup {N : ℕ} (hN : 1 ≤ N) (M : MassTuple N) :
    Subgroup (OrthGroup (EuclideanVec N)) :=
  reflectionSubgroup (Set.range (intervalNormals hN M)) (by
    rintro _ ⟨i, rfl⟩
    exact intervalNormals_norm hN M i)

/-- Every ring collision normal lies in the center-of-mass hyperplane `H_0`. -/
theorem ringNormalAmbient_mem {N : ℕ} (hN : 2 ≤ N) (M : MassTuple N) :
    ∀ k : Fin N, ringNormalAmbient (by omega) M k ∈ RelativeHyperplane M := by
  intro k
  rw [RelativeHyperplane, Submodule.mem_orthogonal_singleton_iff_inner_right]
  unfold ringNormalAmbient
  simp only [inner_smul_right, inner_add_right, inner_stdBasisVec_right]
  ring

/-- Unit norm of every ring collision normal for `N ≥ 2`. -/
theorem ringNormalAmbient_norm {N : ℕ} (hN : 2 ≤ N) (M : MassTuple N) :
    ∀ k : Fin N, ‖ringNormalAmbient (by omega) M k‖ = 1 := by
  intro k
  unfold ringNormalAmbient
  set k1 : Fin N := ⟨(k.val + 1) % N, Nat.mod_lt _ (by omega)⟩
  have hne : k ≠ k1 := by
    intro h
    have hv := congr_arg Fin.val h
    dsimp [k1] at hv
    by_cases hlt : k.val + 1 < N
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have hk : k.val + 1 = N := by omega
      rw [hk, Nat.mod_self] at hv; omega
  have hpos : 0 < M.m k + M.m k1 := add_pos (M.pos k) (M.pos k1)
  have hsq : ‖(Real.sqrt (M.m k + M.m k1))⁻¹ •
      ((-Real.sqrt (M.m k1)) • stdBasisVec k + (Real.sqrt (M.m k)) • stdBasisVec k1)‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, inner_stdBasisVec_stdBasisVec, ↓reduceIte, hne, hne.symm]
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

/-- Ring collision normal viewed as an element of `RelativeHyperplane M`. -/
noncomputable def ringNormalSub {N : ℕ} (hN : 2 ≤ N) (M : MassTuple N) (k : Fin N) :
    RelativeHyperplane M :=
  ⟨ringNormalAmbient (by omega) M k, ringNormalAmbient_mem hN M k⟩

/-- Reflection group `W_{S^1}(m_1, ..., m_N) ≤ O(H_0)` of the ring hard-point gas. -/
noncomputable def ringReflectionGroup {N : ℕ} (hN : 2 ≤ N) (M : MassTuple N) :
    Subgroup (OrthGroup (RelativeHyperplane M)) :=
  reflectionSubgroup (Set.range (ringNormalSub hN M)) (by
    rintro _ ⟨k, rfl⟩
    exact ringNormalAmbient_norm hN M k)

/-! ### Inner product formulas and spanning/basis lemmas -/

lemma intervalNormals_inner_adj_zero {N : ℕ} (hN : 2 ≤ N) (M : MassTuple N) :
    ⟪intervalNormals (by omega) M ⟨0, by omega⟩, intervalNormals (by omega) M ⟨1, by omega⟩⟫_ℝ =
      -Real.sqrt (M.m ⟨1, by omega⟩ / (M.m ⟨0, by omega⟩ + M.m ⟨1, by omega⟩)) := by
  have h1ne : (1 : ℕ) ≠ 0 := by omega
  have h1neN : (1 : ℕ) ≠ N := by omega
  simp only [intervalNormals, ↓reduceDIte, h1ne, h1neN, inner_smul_right, inner_add_right,
    inner_stdBasisVec_stdBasisVec]
  have h01 : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := by
    intro h; have := congr_arg Fin.val h; dsimp at this; omega
  simp only [h01, ↓reduceIte, mul_zero, add_zero]
  rw [Real.sqrt_div (le_of_lt (M.pos _))]
  ring

lemma intervalNormals_inner_adj_mid {N : ℕ} (hN : 3 ≤ N) (M : MassTuple N)
    (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < N) :
    ⟪intervalNormals (by omega) M ⟨i, by omega⟩, intervalNormals (by omega) M ⟨i + 1, by omega⟩⟫_ℝ =
      -Real.sqrt ((M.m ⟨i - 1, by omega⟩ / (M.m ⟨i - 1, by omega⟩ + M.m ⟨i, by omega⟩)) *
                  (M.m ⟨i + 1, by omega⟩ / (M.m ⟨i, by omega⟩ + M.m ⟨i + 1, by omega⟩))) := by
  have hia : i ≠ 0 := by omega
  have hib : i ≠ N := by omega
  have hic : i + 1 ≠ 0 := by omega
  have hid : i + 1 ≠ N := by omega
  simp only [intervalNormals, hia, hib, hic, hid, ↓reduceDIte]
  simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
    RCLike.conj_to_real, inner_stdBasisVec_stdBasisVec]
  have h1 : (⟨i - 1, by omega⟩ : Fin N) ≠ ⟨i, by omega⟩ := by
    intro h; have := congr_arg Fin.val h; dsimp at this; omega
  have h2 : (⟨i - 1, by omega⟩ : Fin N) ≠ ⟨i + 1, by omega⟩ := by
    intro h; have := congr_arg Fin.val h; dsimp at this; omega
  have h3 : (⟨i, by omega⟩ : Fin N) ≠ ⟨i + 1, by omega⟩ := by
    intro h; have := congr_arg Fin.val h; dsimp at this; omega
  have heq : (⟨i + 1 - 1, by omega⟩ : Fin N) = ⟨i, by omega⟩ := rfl
  simp only [heq, h1, h2, h3, ↓reduceIte, mul_zero, add_zero, zero_add, mul_one]
  rw [Real.sqrt_mul (div_nonneg (le_of_lt (M.pos _)) (le_of_lt (add_pos (M.pos _) (M.pos _)))),
    Real.sqrt_div (le_of_lt (M.pos _)), Real.sqrt_div (le_of_lt (M.pos _))]
  ring

lemma intervalNormals_inner_adj_last {N : ℕ} (hN : 2 ≤ N) (M : MassTuple N) :
    ⟪intervalNormals (by omega) M ⟨N - 1, by omega⟩, intervalNormals (by omega) M ⟨N, by omega⟩⟫_ℝ =
      -Real.sqrt (M.m ⟨N - 2, by omega⟩ / (M.m ⟨N - 2, by omega⟩ + M.m ⟨N - 1, by omega⟩)) := by
  have ha : N - 1 ≠ 0 := by omega
  have hb : N - 1 ≠ N := by omega
  have hc : N ≠ 0 := by omega
  simp only [intervalNormals, ha, hb, hc, ↓reduceDIte, inner_neg_right, inner_smul_left,
    inner_add_left, RCLike.conj_to_real, inner_stdBasisVec_stdBasisVec]
  have heq : (⟨N - 1 - 1, by omega⟩ : Fin N) = ⟨N - 2, by omega⟩ := by ext; dsimp; omega
  have hne : (⟨N - 2, by omega⟩ : Fin N) ≠ ⟨N - 1, by omega⟩ := by
    intro h; have := congr_arg Fin.val h; dsimp at this; omega
  rw [heq]
  simp only [hne, ↓reduceIte, mul_zero, zero_add, mul_one]
  rw [Real.sqrt_div (le_of_lt (M.pos _))]
  ring

lemma intervalNormals_inner_nonadj {N : ℕ} (hN : 2 ≤ N) (M : MassTuple N)
    (i j : Fin (N + 1)) (h : i.val + 2 ≤ j.val) :
    ⟪intervalNormals (by omega) M i, intervalNormals (by omega) M j⟫_ℝ = 0 := by
  unfold intervalNormals
  split_ifs with h0i hli h0j hlj h0j' hlj' h0j'' hlj'' <;> try omega
  · simp only [inner_neg_right, inner_stdBasisVec_stdBasisVec]
    have hne : (⟨0, by omega⟩ : Fin N) ≠ ⟨N - 1, by omega⟩ := by
      intro h'; have := congr_arg Fin.val h'; dsimp at this; omega
    simp [hne]
  · simp only [inner_smul_right, inner_add_right, inner_stdBasisVec_stdBasisVec]
    have h1 : (⟨0, by omega⟩ : Fin N) ≠ ⟨j.val - 1, by omega⟩ := by
      intro h'; have := congr_arg Fin.val h'; dsimp at this; omega
    have h2 : (⟨0, by omega⟩ : Fin N) ≠ ⟨j.val, by omega⟩ := by
      intro h'; have := congr_arg Fin.val h'; dsimp at this; omega
    simp [h1, h2]
  · simp only [inner_neg_right, inner_smul_left, inner_add_left, RCLike.conj_to_real,
      inner_stdBasisVec_stdBasisVec]
    have h1 : (⟨i.val - 1, by omega⟩ : Fin N) ≠ ⟨N - 1, by omega⟩ := by
      intro h'; have := congr_arg Fin.val h'; dsimp at this; omega
    have h2 : (⟨i.val, by omega⟩ : Fin N) ≠ ⟨N - 1, by omega⟩ := by
      intro h'; have := congr_arg Fin.val h'; dsimp at this; omega
    simp [h1, h2]
  · simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
      RCLike.conj_to_real, inner_stdBasisVec_stdBasisVec]
    have h1 : (⟨i.val - 1, by omega⟩ : Fin N) ≠ ⟨j.val - 1, by omega⟩ := by
      intro h'; have := congr_arg Fin.val h'; dsimp at this; omega
    have h2 : (⟨i.val - 1, by omega⟩ : Fin N) ≠ ⟨j.val, by omega⟩ := by
      intro h'; have := congr_arg Fin.val h'; dsimp at this; omega
    have h3 : (⟨i.val, by omega⟩ : Fin N) ≠ ⟨j.val - 1, by omega⟩ := by
      intro h'; have := congr_arg Fin.val h'; dsimp at this; omega
    have h4 : (⟨i.val, by omega⟩ : Fin N) ≠ ⟨j.val, by omega⟩ := by
      intro h'; have := congr_arg Fin.val h'; dsimp at this; omega
    simp [h1, h2, h3, h4]

lemma intervalNormals_inner_adj_neg {N : ℕ} (hN : 2 ≤ N) (M : MassTuple N) (i : Fin N) :
    ⟪intervalNormals (by omega) M i.castSucc, intervalNormals (by omega) M i.succ⟫_ℝ < 0 := by
  by_cases hi0 : i.val = 0
  · have h0 : i.castSucc = ⟨0, by omega⟩ := by ext; exact hi0
    have h1 : i.succ = ⟨1, by omega⟩ := by ext; simp [hi0]
    rw [h0, h1, intervalNormals_inner_adj_zero hN M]
    exact neg_neg_of_pos (Real.sqrt_pos.mpr (div_pos (M.pos _) (add_pos (M.pos _) (M.pos _))))
  · by_cases hilast : i.val = N - 1
    · have ha : i.castSucc = ⟨N - 1, by omega⟩ := by ext; exact hilast
      have hb : i.succ = ⟨N, by omega⟩ := by ext; simp [hilast]; omega
      rw [ha, hb, intervalNormals_inner_adj_last hN M]
      exact neg_neg_of_pos (Real.sqrt_pos.mpr (div_pos (M.pos _) (add_pos (M.pos _) (M.pos _))))
    · have ha : i.castSucc = ⟨i.val, by omega⟩ := by ext; rfl
      have hb : i.succ = ⟨i.val + 1, by omega⟩ := by ext; rfl
      rw [ha, hb, intervalNormals_inner_adj_mid (by omega) M i.val (by omega) (by omega)]
      exact neg_neg_of_pos (Real.sqrt_pos.mpr (mul_pos
        (div_pos (M.pos _) (add_pos (M.pos _) (M.pos _)))
        (div_pos (M.pos _) (add_pos (M.pos _) (M.pos _)))))

private lemma eq_top_of_orthogonal_eq_bot
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Submodule ℝ E} (hK : Kᗮ = ⊥) : K = ⊤ := by
  rw [← Submodule.orthogonal_orthogonal K, hK, eq_top_iff]
  intro x _
  rw [Submodule.mem_orthogonal]
  intro y hy
  simp only [Submodule.mem_bot] at hy
  rw [hy, inner_zero_left]

lemma intervalNormals_first_span {N : ℕ} (hN : 1 ≤ N) (M : MassTuple N) :
    Submodule.span ℝ (Set.range (fun i : Fin N => intervalNormals hN M i.castSucc)) = ⊤ := by
  let K := Submodule.span ℝ (Set.range (fun i : Fin N => intervalNormals hN M i.castSucc))
  change K = ⊤
  refine eq_top_of_orthogonal_eq_bot ?_
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hmem : ∀ i : Fin N, ⟪intervalNormals hN M i.castSucc, x⟫_ℝ = 0 := fun i =>
    (Submodule.mem_orthogonal K x).mp hx _ (Submodule.subset_span ⟨i, rfl⟩)
  have hzero : ∀ k : ℕ, ∀ hk : k < N, x ⟨k, hk⟩ = 0 := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0 := hmem ⟨0, hk⟩
      simp only [Fin.castSucc_mk, intervalNormals, ↓reduceDIte, inner_stdBasisVec_left] at h0
      exact h0
    | succ k ih =>
      intro hk
      have hprev : x ⟨k, by omega⟩ = 0 := ih (by omega)
      have hstep := hmem ⟨k + 1, hk⟩
      have h1 : k + 1 ≠ 0 := by omega
      have h2 : k + 1 ≠ N := by omega
      simp only [Fin.castSucc_mk, intervalNormals, h1, h2, ↓reduceDIte, inner_smul_left,
        inner_add_left, RCLike.conj_to_real, inner_stdBasisVec_left] at hstep
      have hsub : (⟨k + 1 - 1, by omega⟩ : Fin N) = ⟨k, by omega⟩ := by ext; simp
      rw [hsub, hprev] at hstep
      have hpos1 : Real.sqrt (M.m ⟨k, by omega⟩ + M.m ⟨k + 1, hk⟩) ≠ 0 :=
        ne_of_gt (Real.sqrt_pos.mpr (add_pos (M.pos _) (M.pos _)))
      have hpos2 : Real.sqrt (M.m ⟨k, by omega⟩) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (M.pos _))
      have : (Real.sqrt (M.m ⟨k, by omega⟩ + M.m ⟨k + 1, hk⟩))⁻¹ *
          (Real.sqrt (M.m ⟨k, by omega⟩) * x ⟨k + 1, hk⟩) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact absurd (inv_eq_zero.mp h) hpos1
      · rcases mul_eq_zero.mp h with h' | h'
        · exact absurd h' hpos2
        · exact h'
  ext k
  exact hzero k.val k.isLt

/-- Cyclic successor `k ↦ k + 1 mod N` on `Fin N` for `2 ≤ N`. -/
def finNext {N : ℕ} (hN : 2 ≤ N) (k : Fin N) : Fin N :=
  k + ⟨1, by omega⟩

lemma finNext_val {N : ℕ} (hN : 2 ≤ N) (k : Fin N) :
    (finNext hN k).val = (k.val + 1) % N := by
  simp [finNext, Fin.val_add]

lemma ringNormalAmbient_eq_finNext {N : ℕ} (hN : 2 ≤ N) (M : MassTuple N) (k : Fin N) :
    ringNormalAmbient (by omega) M k =
      (Real.sqrt (M.m k + M.m (finNext hN k)))⁻¹ •
        ((-Real.sqrt (M.m (finNext hN k))) • stdBasisVec k +
          (Real.sqrt (M.m k)) • stdBasisVec (finNext hN k)) := by
  unfold ringNormalAmbient
  have h1 : (⟨(k.val + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = finNext hN k := by
    ext; exact (finNext_val hN k).symm
  rw [h1]

lemma ringNormalSub_inner_adj {N : ℕ} (hN : 3 ≤ N) (M : MassTuple N) (k : Fin N) :
    ⟪ringNormalSub (by omega) M k, ringNormalSub (by omega) M (finNext (by omega) k)⟫_ℝ =
      -Real.sqrt ((M.m k / (M.m k + M.m (finNext (by omega) k))) *
        (M.m (finNext (by omega) (finNext (by omega) k)) /
          (M.m (finNext (by omega) k) + M.m (finNext (by omega) (finNext (by omega) k))))) := by
  change ⟪ringNormalAmbient (by omega) M k, ringNormalAmbient (by omega) M (finNext (by omega) k)⟫_ℝ = _
  rw [ringNormalAmbient_eq_finNext (by omega) M k,
    ringNormalAmbient_eq_finNext (by omega) M (finNext (by omega) k)]
  have hk01 : k ≠ finNext (by omega) k := by
    intro h
    have hv := congr_arg Fin.val h
    rw [finNext_val (by omega)] at hv
    by_cases hlt : k.val + 1 < N
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have : k.val + 1 = N := by omega
      rw [this, Nat.mod_self] at hv; omega
  have hk12 : finNext (by omega) k ≠ finNext (by omega) (finNext (by omega) k) := by
    intro h; exact hk01 (add_right_cancel h)
  have hk02 : k ≠ finNext (by omega) (finNext (by omega) k) := by
    intro h
    have hv := congr_arg Fin.val h
    rw [finNext_val (by omega), finNext_val (by omega)] at hv
    have hmod : ((k.val + 1) % N + 1) % N = (k.val + 2) % N := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hmod] at hv
    by_cases hlt : k.val + 2 < N
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have : (k.val + 2) % N = k.val + 2 - N := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [this] at hv; omega
  simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
    RCLike.conj_to_real, inner_stdBasisVec_stdBasisVec, hk01, hk12, hk02, ↓reduceIte,
    mul_zero, add_zero, zero_add, mul_one]
  rw [Real.sqrt_mul (div_nonneg (le_of_lt (M.pos _)) (le_of_lt (add_pos (M.pos _) (M.pos _)))),
    Real.sqrt_div (le_of_lt (M.pos _)), Real.sqrt_div (le_of_lt (M.pos _))]
  ring

lemma ringNormalSub_inner_nonadj {N : ℕ} (hN : 4 ≤ N) (M : MassTuple N) (j k : Fin N)
    (hjk : j ≠ k) (hjk1 : finNext (by omega) j ≠ k) (hkj1 : finNext (by omega) k ≠ j) :
    ⟪ringNormalSub (by omega) M j, ringNormalSub (by omega) M k⟫_ℝ = 0 := by
  change ⟪ringNormalAmbient (by omega) M j, ringNormalAmbient (by omega) M k⟫_ℝ = 0
  rw [ringNormalAmbient_eq_finNext (by omega) M j,
    ringNormalAmbient_eq_finNext (by omega) M k]
  have h1 : finNext (by omega) j ≠ finNext (by omega) k := fun h => hjk (add_right_cancel h)
  simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
    RCLike.conj_to_real, inner_stdBasisVec_stdBasisVec, hjk, hjk1, hkj1.symm, h1, ↓reduceIte]
  ring

lemma finrank_relativeHyperplane {N : ℕ} (hN : 1 ≤ N) (M : MassTuple N) :
    Module.finrank ℝ (RelativeHyperplane M) = N - 1 := by
  let w : EuclideanVec N := WithLp.toLp 2 (fun k : Fin N => Real.sqrt (M.m k))
  have hw : w ≠ 0 := by
    intro h
    have h0 := congr_fun (congr_arg WithLp.ofLp h) ⟨0, by omega⟩
    dsimp [w] at h0
    exact ne_of_gt (Real.sqrt_pos.mpr (M.pos ⟨0, by omega⟩)) h0
  have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ w)
  have hE : Module.finrank ℝ (EuclideanVec N) = N := finrank_euclideanSpace_fin
  have hw1 : Module.finrank ℝ (ℝ ∙ w) = 1 := finrank_span_singleton hw
  change Module.finrank ℝ (ℝ ∙ w)ᗮ = N - 1
  omega

lemma ringNormalSub_first_span {N : ℕ} (hN : 2 ≤ N) (M : MassTuple N) :
    Submodule.span ℝ
      (Set.range (fun i : Fin (N - 1) => ringNormalSub hN M ⟨i.val, by omega⟩)) = ⊤ := by
  let K := Submodule.span ℝ
    (Set.range (fun i : Fin (N - 1) => ringNormalSub hN M ⟨i.val, by omega⟩))
  change K = ⊤
  refine eq_top_of_orthogonal_eq_bot ?_
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hmem : ∀ i : Fin (N - 1),
      ⟪ringNormalAmbient (by omega) M ⟨i.val, by omega⟩, x.1⟫_ℝ = 0 := fun i =>
    (Submodule.mem_orthogonal K x).mp hx _ (Submodule.subset_span ⟨i, rfl⟩)
  set c : ℝ := x.1 ⟨0, by omega⟩ / Real.sqrt (M.m ⟨0, by omega⟩)
  have hratio : ∀ k : ℕ, ∀ hk : k < N, x.1 ⟨k, hk⟩ = c * Real.sqrt (M.m ⟨k, hk⟩) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hs : Real.sqrt (M.m ⟨0, hk⟩) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (M.pos _))
      dsimp [c]; field_simp
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hstep := hmem ⟨k, by omega⟩
      unfold ringNormalAmbient at hstep
      have hk1 : (⟨(k + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = ⟨k + 1, hk⟩ := by
        ext; exact Nat.mod_eq_of_lt hk
      simp only [hk1, inner_smul_left, inner_add_left, RCLike.conj_to_real,
        inner_stdBasisVec_left] at hstep
      have hpos1 : Real.sqrt (M.m ⟨k, by omega⟩ + M.m ⟨k + 1, hk⟩) ≠ 0 :=
        ne_of_gt (Real.sqrt_pos.mpr (add_pos (M.pos _) (M.pos _)))
      have hpos2 : Real.sqrt (M.m ⟨k, by omega⟩) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (M.pos _))
      have hlin : (-Real.sqrt (M.m ⟨k + 1, hk⟩)) * x.1 ⟨k, by omega⟩ +
          Real.sqrt (M.m ⟨k, by omega⟩) * x.1 ⟨k + 1, hk⟩ = 0 := by
        rcases mul_eq_zero.mp hstep with h | h
        · exact absurd (inv_eq_zero.mp h) hpos1
        · exact h
      rw [hprev] at hlin
      have : Real.sqrt (M.m ⟨k, by omega⟩) * (x.1 ⟨k + 1, hk⟩ - c * Real.sqrt (M.m ⟨k + 1, hk⟩)) = 0 := by
        linarith
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hpos2
      · linarith
  have hxH0 : ⟪WithLp.toLp 2 (fun k : Fin N => Real.sqrt (M.m k)), x.1⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal_singleton_iff_inner_right).mp x.2
  rw [PiLp.inner_apply] at hxH0
  have hsum : ∑ k : Fin N, x.1 k * Real.sqrt (M.m k) = c * ∑ k : Fin N, M.m k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk_eq : x.1 k = c * Real.sqrt (M.m k) := hratio k.val k.isLt
    rw [hk_eq]
    have hsq : Real.sqrt (M.m k) * Real.sqrt (M.m k) = M.m k :=
      Real.mul_self_sqrt (le_of_lt (M.pos k))
    rw [mul_assoc, hsq]
  have hsum_pos : 0 < ∑ k : Fin N, M.m k :=
    Finset.sum_pos (fun k _ => M.pos k) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hsum0 : c * ∑ k : Fin N, M.m k = 0 := by
    rw [← hsum]
    simpa [RCLike.inner_apply, conj_trivial] using hxH0
  have hc0 : c = 0 := (mul_eq_zero.mp hsum0).resolve_right (ne_of_gt hsum_pos)
  apply Subtype.ext
  ext k
  rw [hratio k.val k.isLt, hc0, zero_mul]
  rfl

/-! ### Step 1: Automatic Irreducibility -/

private lemma mem_or_mem_orthogonal_of_reflOrth_inv
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W : Submodule ℝ E} {u : E} (hu : ‖u‖ = 1)
    (hinv : ∀ w ∈ W, orthApply (reflOrth u hu) w ∈ W) :
    u ∈ W ∨ u ∈ Wᗮ := by
  by_cases h : u ∈ Wᗮ
  · exact Or.inr h
  · left
    rw [Submodule.mem_orthogonal] at h
    push Not at h
    rcases h with ⟨w, hw, hne⟩
    have hsub : w - orthApply (reflOrth u hu) w ∈ W := W.sub_mem hw (hinv w hw)
    rw [reflOrth_apply, sub_sub_cancel] at hsub
    have h2 : 2 * ⟪u, w⟫_ℝ ≠ 0 := by
      rw [real_inner_comm]; exact mul_ne_zero (by norm_num) hne
    have hu' : (2 * ⟪u, w⟫_ℝ)⁻¹ • ((2 * ⟪u, w⟫_ℝ) • u) ∈ W := W.smul_mem _ hsub
    rwa [inv_smul_smul₀ h2] at hu'

private lemma same_side_of_inner_ne_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W : Submodule ℝ E} {u v : E}
    (hv : v ∈ W ∨ v ∈ Wᗮ) (hne : ⟪u, v⟫_ℝ ≠ 0) :
    (u ∈ W → v ∈ W) ∧ (u ∈ Wᗮ → v ∈ Wᗮ) := by
  constructor
  · intro huW
    rcases hv with hvW | hvO
    · exact hvW
    · exact absurd ((Submodule.mem_orthogonal W v).mp hvO u huW) hne
  · intro huO
    rcases hv with hvW | hvO
    · exact absurd (by rw [real_inner_comm]; exact (Submodule.mem_orthogonal W u).mp huO v hvW) hne
    · exact hvO

private lemma eq_bot_of_orthogonal_eq_top
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W : Submodule ℝ E} (hW : Wᗮ = ⊤) : W = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hxO : x ∈ Wᗮ := by rw [hW]; trivial
  have h0 : ⟪x, x⟫_ℝ = 0 := (Submodule.mem_orthogonal W x).mp hxO x hx
  exact inner_self_eq_zero.mp h0

/-- **Step 1 (Interval):** The `[0, 1]` hard-point gas reflection group acts irreducibly on `ℝ^N`
    for every `N ≥ 2` and every positive mass tuple `M`. -/
theorem interval_reflection_group_irreducible {N : ℕ} (hN : 2 ≤ N) (M : MassTuple N) :
    ActsIrreducibly (intervalReflectionGroup (by omega) M) := by
  intro W hW
  have hmem : ∀ i : Fin (N + 1),
      intervalNormals (by omega) M i ∈ W ∨ intervalNormals (by omega) M i ∈ Wᗮ := fun i =>
    mem_or_mem_orthogonal_of_reflOrth_inv (intervalNormals_norm (by omega) M i)
      (hW _ (reflOrth_mem_reflectionSubgroup (Set.mem_range_self i)))
  rcases hmem ⟨0, by omega⟩ with h0W | h0O
  · right
    have hall : ∀ k : ℕ, ∀ hk : k < N + 1, intervalNormals (by omega) M ⟨k, hk⟩ ∈ W := by
      intro k
      induction k with
      | zero => intro _; exact h0W
      | succ k ih =>
        intro hk
        have hprev := ih (by omega)
        have hadj := intervalNormals_inner_adj_neg hN M ⟨k, by omega⟩
        exact (same_side_of_inner_ne_zero (hmem ⟨k + 1, hk⟩) (ne_of_lt hadj)).1 hprev
    have hle : Submodule.span ℝ (Set.range (fun i : Fin N =>
        intervalNormals (by omega) M i.castSucc)) ≤ W := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact hall i.val (by omega)
    rw [intervalNormals_first_span (by omega) M] at hle
    exact top_unique hle
  · left
    have hall : ∀ k : ℕ, ∀ hk : k < N + 1, intervalNormals (by omega) M ⟨k, hk⟩ ∈ Wᗮ := by
      intro k
      induction k with
      | zero => intro _; exact h0O
      | succ k ih =>
        intro hk
        have hprev := ih (by omega)
        have hadj := intervalNormals_inner_adj_neg hN M ⟨k, by omega⟩
        exact (same_side_of_inner_ne_zero (hmem ⟨k + 1, hk⟩) (ne_of_lt hadj)).2 hprev
    have hle : Submodule.span ℝ (Set.range (fun i : Fin N =>
        intervalNormals (by omega) M i.castSucc)) ≤ Wᗮ := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact hall i.val (by omega)
    rw [intervalNormals_first_span (by omega) M] at hle
    exact eq_bot_of_orthogonal_eq_top (top_unique hle)

/-- **Step 1 (Ring):** The `S^1` hard-point gas reflection group acts irreducibly on
    `RelativeHyperplane M` for every `N ≥ 3` and every positive mass tuple `M`. -/
theorem ring_reflection_group_irreducible {N : ℕ} (hN : 3 ≤ N) (M : MassTuple N) :
    ActsIrreducibly (ringReflectionGroup (by omega) M) := by
  intro W hW
  have hmem : ∀ k : Fin N,
      ringNormalSub (by omega) M k ∈ W ∨ ringNormalSub (by omega) M k ∈ Wᗮ := fun k =>
    mem_or_mem_orthogonal_of_reflOrth_inv (ringNormalAmbient_norm (by omega) M k)
      (hW _ (reflOrth_mem_reflectionSubgroup (Set.mem_range_self k)))
  have hadj_ne : ∀ k : ℕ, ∀ hk : k + 1 < N,
      ⟪ringNormalSub (by omega) M ⟨k, by omega⟩,
        ringNormalSub (by omega) M ⟨k + 1, hk⟩⟫_ℝ ≠ 0 := by
    intro k hk
    have h1 : finNext (by omega) (⟨k, by omega⟩ : Fin N) = ⟨k + 1, hk⟩ := by
      ext; rw [finNext_val (by omega)]; exact Nat.mod_eq_of_lt hk
    rw [← h1, ringNormalSub_inner_adj hN M]
    exact ne_of_lt (neg_neg_of_pos (Real.sqrt_pos.mpr (mul_pos
      (div_pos (M.pos _) (add_pos (M.pos _) (M.pos _)))
      (div_pos (M.pos _) (add_pos (M.pos _) (M.pos _))))))
  rcases hmem ⟨0, by omega⟩ with h0W | h0O
  · right
    have hall : ∀ k : ℕ, ∀ hk : k < N, ringNormalSub (by omega) M ⟨k, hk⟩ ∈ W := by
      intro k
      induction k with
      | zero => intro _; exact h0W
      | succ k ih =>
        intro hk
        exact (same_side_of_inner_ne_zero (hmem ⟨k + 1, hk⟩) (hadj_ne k hk)).1 (ih (by omega))
    have hle : Submodule.span ℝ (Set.range (fun i : Fin (N - 1) =>
        ringNormalSub (by omega) M ⟨i.val, by omega⟩)) ≤ W := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact hall i.val (by omega)
    rw [ringNormalSub_first_span (by omega) M] at hle
    exact top_unique hle
  · left
    have hall : ∀ k : ℕ, ∀ hk : k < N, ringNormalSub (by omega) M ⟨k, hk⟩ ∈ Wᗮ := by
      intro k
      induction k with
      | zero => intro _; exact h0O
      | succ k ih =>
        intro hk
        exact (same_side_of_inner_ne_zero (hmem ⟨k + 1, hk⟩) (hadj_ne k hk)).2 (ih (by omega))
    have hle : Submodule.span ℝ (Set.range (fun i : Fin (N - 1) =>
        ringNormalSub (by omega) M ⟨i.val, by omega⟩)) ≤ Wᗮ := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact hall i.val (by omega)
    rw [ringNormalSub_first_span (by omega) M] at hle
    exact eq_bot_of_orthogonal_eq_top (top_unique hle)

end NormalsAndIrreducibility

/-! ## Section 6: Theorem 1.4 — Interval Reflection-Group Classification (`[0, 1]`) -/

section Theorem14

private lemma eq_of_sq_eq_of_neg {a b : ℝ} (ha : a < 0) (hb : b < 0) (hsq : a ^ 2 = b ^ 2) :
    a = b := by
  nlinarith

private lemma intervalNormals_inner_sq_zero {N : ℕ} (hN : 2 ≤ N) (M : MassTuple N) :
    ⟪intervalNormals (by omega) M ⟨0, by omega⟩, intervalNormals (by omega) M ⟨1, by omega⟩⟫_ℝ ^ 2 =
      M.m ⟨1, by omega⟩ / (M.m ⟨0, by omega⟩ + M.m ⟨1, by omega⟩) := by
  rw [intervalNormals_inner_adj_zero hN M, neg_sq,
    Real.sq_sqrt (div_nonneg (le_of_lt (M.pos _)) (le_of_lt (add_pos (M.pos _) (M.pos _))))]

private lemma intervalNormals_inner_sq_mid {N : ℕ} (hN : 3 ≤ N) (M : MassTuple N)
    (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < N) :
    ⟪intervalNormals (by omega) M ⟨i, by omega⟩, intervalNormals (by omega) M ⟨i + 1, by omega⟩⟫_ℝ ^ 2 =
      (M.m ⟨i - 1, by omega⟩ / (M.m ⟨i - 1, by omega⟩ + M.m ⟨i, by omega⟩)) *
      (M.m ⟨i + 1, by omega⟩ / (M.m ⟨i, by omega⟩ + M.m ⟨i + 1, by omega⟩)) := by
  rw [intervalNormals_inner_adj_mid hN M i hi1 hi2, neg_sq,
    Real.sq_sqrt (mul_nonneg
      (div_nonneg (le_of_lt (M.pos _)) (le_of_lt (add_pos (M.pos _) (M.pos _))))
      (div_nonneg (le_of_lt (M.pos _)) (le_of_lt (add_pos (M.pos _) (M.pos _)))))]

private lemma intervalNormals_inner_sq_last {N : ℕ} (hN : 2 ≤ N) (M : MassTuple N) :
    ⟪intervalNormals (by omega) M ⟨N - 1, by omega⟩, intervalNormals (by omega) M ⟨N, by omega⟩⟫_ℝ ^ 2 =
      M.m ⟨N - 2, by omega⟩ / (M.m ⟨N - 2, by omega⟩ + M.m ⟨N - 1, by omega⟩) := by
  rw [intervalNormals_inner_adj_last hN M, neg_sq,
    Real.sq_sqrt (div_nonneg (le_of_lt (M.pos _)) (le_of_lt (add_pos (M.pos _) (M.pos _))))]

/-- Equal-mass necessity on `[0, 1]`: `intervalReflectionGroup` preserves `{± e_k}` (`B_N`). -/
private lemma interval_finite_of_equal_masses {N : ℕ} (hN : 2 ≤ N) (M : MassTuple N)
    (heq : MassProportional (fun _ => (1 : ℝ)) M.m) :
    Set.Finite (intervalReflectionGroup (by omega) M : Set (OrthGroup (EuclideanVec N))) := by
  rcases heq with ⟨c, hc, hMc⟩
  have hM : ∀ k : Fin N, M.m k = c := fun k => by simpa using hMc k
  let F : Set (EuclideanVec N) :=
    Set.range (fun p : Fin N × Bool => if p.2 then stdBasisVec p.1 else -(stdBasisVec p.1))
  have hF_fin : F.Finite := Set.finite_range _
  have hF_span : Submodule.span ℝ F = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x = ∑ k : Fin N, x k • stdBasisVec k := by
      ext j
      have hsum : (∑ k : Fin N, x k • stdBasisVec k) j = ∑ k : Fin N, x k * stdBasisVec k j := by
        simp
      rw [hsum]
      simp only [stdBasisVec_apply]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Ne.symm hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hx]
    refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨(k, true), rfl⟩
  refine finite_of_preserves_spanning_finite_set _ hF_fin hF_span ?_
  rintro _ ⟨i, rfl⟩ _ ⟨⟨j, b⟩, rfl⟩
  suffices hpos : orthApply (reflOrth (intervalNormals (by omega) M i)
      (intervalNormals_norm (by omega) M i)) (stdBasisVec j) ∈ F by
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [orthApply_neg]
      rcases hpos with ⟨⟨k, b'⟩, hk⟩
      refine ⟨(k, !b'), ?_⟩
      rw [← hk]
      cases b' <;> simp
    · exact hpos
  unfold intervalNormals
  split_ifs with h0 hlast
  · rw [reflOrth_apply, inner_stdBasisVec_stdBasisVec]
    by_cases hj : (⟨0, by omega⟩ : Fin N) = j
    · subst hj; simp only [↓reduceIte, mul_one]
      refine ⟨(⟨0, by omega⟩, false), ?_⟩; simp; module
    · simp only [hj, ↓reduceIte, mul_zero, zero_smul, sub_zero]
      exact ⟨(j, true), rfl⟩
  · rw [reflOrth_apply, inner_neg_left, inner_stdBasisVec_stdBasisVec]
    by_cases hj : (⟨N - 1, by omega⟩ : Fin N) = j
    · subst hj; simp only [↓reduceIte, mul_neg, mul_one, neg_smul, smul_neg, sub_neg_eq_add]
      refine ⟨(⟨N - 1, by omega⟩, false), ?_⟩; simp; module
    · simp only [hj, ↓reduceIte, neg_zero, mul_zero, zero_smul, sub_zero]
      exact ⟨(j, true), rfl⟩
  · dsimp only
    set k : Fin N := ⟨i.val - 1, by omega⟩
    set k1 : Fin N := ⟨i.val, by omega⟩
    have hne : k ≠ k1 := by intro h; have := congr_arg Fin.val h; dsimp [k, k1] at this; omega
    have hsqrt2 : Real.sqrt (c + c) = Real.sqrt 2 * Real.sqrt c := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
    have hsc : Real.sqrt c ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hc)
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    rw [reflOrth_apply, hM k, hM k1, hsqrt2]
    have hinn_k : ⟪(Real.sqrt 2 * Real.sqrt c)⁻¹ •
        ((-Real.sqrt c) • stdBasisVec k + (Real.sqrt c) • stdBasisVec k1), stdBasisVec j⟫_ℝ =
        (Real.sqrt 2 * Real.sqrt c)⁻¹ *
          ((-Real.sqrt c) * (if k = j then 1 else 0) +
           (Real.sqrt c) * (if k1 = j then 1 else 0)) := by
      simp only [inner_smul_left, inner_add_left, RCLike.conj_to_real, inner_stdBasisVec_stdBasisVec]
    rw [hinn_k]
    by_cases hkj : k = j
    · subst hkj
      simp only [↓reduceIte, hne.symm, mul_one, mul_zero, add_zero]
      refine ⟨(k1, true), ?_⟩
      change stdBasisVec k1 = _
      have hcoeff : 2 * ((Real.sqrt 2 * Real.sqrt c)⁻¹ * -Real.sqrt c) *
          (Real.sqrt 2 * Real.sqrt c)⁻¹ * -Real.sqrt c = 1 := by
        field_simp; nlinarith
      have hcoeff2 : 2 * ((Real.sqrt 2 * Real.sqrt c)⁻¹ * -Real.sqrt c) *
          (Real.sqrt 2 * Real.sqrt c)⁻¹ * Real.sqrt c = -1 := by
        field_simp; nlinarith
      rw [smul_smul, smul_add, smul_smul, smul_smul, hcoeff, hcoeff2]
      module
    · by_cases hk1j : k1 = j
      · subst hk1j
        simp only [↓reduceIte, hne, mul_one, mul_zero, zero_add]
        refine ⟨(k, true), ?_⟩
        change stdBasisVec k = _
        have hcoeff : 2 * ((Real.sqrt 2 * Real.sqrt c)⁻¹ * Real.sqrt c) *
            (Real.sqrt 2 * Real.sqrt c)⁻¹ * -Real.sqrt c = -1 := by
          field_simp; nlinarith
        have hcoeff2 : 2 * ((Real.sqrt 2 * Real.sqrt c)⁻¹ * Real.sqrt c) *
            (Real.sqrt 2 * Real.sqrt c)⁻¹ * Real.sqrt c = 1 := by
          field_simp; nlinarith
        rw [smul_smul, smul_add, smul_smul, smul_smul, hcoeff, hcoeff2]
        module
      · simp only [hkj, hk1j, ↓reduceIte, mul_zero, add_zero, zero_smul, sub_zero]
        exact ⟨(j, true), rfl⟩

/-- Helper: build finiteness of `intervalReflectionGroup` at `N = 4` from a 5-tuple of unit vectors
    in a reflection-closed finite spanning set `F ⊂ ℝ^4` with matching adjacent squared cosines. -/
private lemma interval_N4_finite_of_root_path
    (M : MassTuple 4)
    {F : Set (EuclideanVec 4)} (hF : F.Finite) (hspan : Submodule.span ℝ F = ⊤)
    (hclosed : ∀ r ∈ F, ∀ hr : ‖r‖ = 1, ∀ x ∈ F, orthApply (reflOrth r hr) x ∈ F)
    (r : Fin 5 → EuclideanVec 4)
    (hr_mem : ∀ i : Fin 5, r i ∈ F)
    (hr_norm : ∀ i : Fin 5, ‖r i‖ = 1)
    (hr_nonadj : ∀ i j : Fin 5, i.val + 2 ≤ j.val → ⟪r i, r j⟫_ℝ = 0)
    (hr_adj_neg : ∀ i : Fin 4, ⟪r i.castSucc, r i.succ⟫_ℝ < 0)
    (hr_adj_sq : ∀ i : Fin 4,
      ⟪intervalNormals (by omega) M i.castSucc, intervalNormals (by omega) M i.succ⟫_ℝ ^ 2 =
        ⟪r i.castSucc, r i.succ⟫_ℝ ^ 2) :
    Set.Finite (intervalReflectionGroup (by omega) M : Set (OrthGroup (EuclideanVec 4))) := by
  have hgram : ∀ i j : Fin 5,
      ⟪intervalNormals (by omega) M i, intervalNormals (by omega) M j⟫_ℝ = ⟪r i, r j⟫_ℝ := by
    have hle : ∀ i j : Fin 5, i.val ≤ j.val →
        ⟪intervalNormals (by omega) M i, intervalNormals (by omega) M j⟫_ℝ = ⟪r i, r j⟫_ℝ := by
      intro i j hij
      by_cases heq : i.val = j.val
      · have : i = j := Fin.ext heq
        subst this
        rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
          intervalNormals_norm, hr_norm]
      · by_cases hadj : i.val + 1 = j.val
        · let k : Fin 4 := ⟨i.val, by omega⟩
          have hi : i = k.castSucc := by ext; rfl
          have hj : j = k.succ := by ext; exact hadj.symm
          rw [hi, hj]
          exact eq_of_sq_eq_of_neg (intervalNormals_inner_adj_neg (by omega) M k)
            (hr_adj_neg k) (hr_adj_sq k)
        · rw [intervalNormals_inner_nonadj (by omega) M i j (by omega),
            hr_nonadj i j (by omega)]
    intro i j
    rcases le_total i.val j.val with hij | hji
    · exact hle i j hij
    · rw [real_inner_comm, real_inner_comm (r j) (r i)]
      exact hle j i hji
  obtain ⟨T, hT⟩ := linearIsometryEquivOfGramEq
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4))
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4))
    (fun i : Fin 4 => intervalNormals (by omega) M i.castSucc)
    (intervalNormals_first_span (by omega) M)
    (fun i : Fin 4 => r i.castSucc)
    (fun i j => hgram i.castSucc j.castSucc)
  have hT4 : T (intervalNormals (by omega) M 4) = r 4 :=
    linearIsometryEquiv_eq_on_extra T
      (fun i : Fin 4 => intervalNormals (by omega) M i.castSucc)
      (intervalNormals_first_span (by omega) M)
      (fun i : Fin 4 => r i.castSucc) hT
      (intervalNormals (by omega) M 4) (r 4)
      (fun i => hgram 4 i.castSucc)
  refine finite_of_linearIsometryEquiv_into_closed_finite_set T _ hF hspan hclosed ?_
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · dsimp only; exact (hT 0).symm ▸ hr_mem 0
  · dsimp only; exact (hT 1).symm ▸ hr_mem 1
  · dsimp only; exact (hT 2).symm ▸ hr_mem 2
  · dsimp only; exact (hT 3).symm ▸ hr_mem 3
  · dsimp only; exact hT4.symm ▸ hr_mem 4

/-- `F_4` necessity for `(6, 2, 1, 3)` and `(3, 1, 2, 6)`. -/
private lemma interval_N4_finite_of_f4 (M : MassTuple 4)
    {t : Fin 4 → ℝ} (ht : t ∈ f4IntervalTuples) (hprop : MassProportional t M.m) :
    Set.Finite (intervalReflectionGroup (by omega) M : Set (OrthGroup (EuclideanVec 4))) := by
  rcases hprop with ⟨c, hc, hMc⟩
  have hrat1 : ∀ i j : Fin 4, M.m i / (M.m i + M.m j) = t i / (t i + t j) := fun i j => by
    rw [hMc i, hMc j, ← mul_add, mul_div_mul_left _ _ (ne_of_gt hc)]
  have hrat2 : ∀ i j : Fin 4, M.m j / (M.m i + M.m j) = t j / (t i + t j) := fun i j => by
    rw [hMc i, hMc j, ← mul_add, mul_div_mul_left _ _ (ne_of_gt hc)]
  simp only [f4IntervalTuples, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · let raw : Fin 5 → IVec4 :=
      ![(2, 0, 0, 0), (-1, 1, 1, 1), (0, -2, 0, 0), (0, 2, -2, 0), (0, 0, 2, -2)]
    have hraw_mem : ∀ i : Fin 5, raw i ∈ f4RootsList := by intro i; fin_cases i <;> decide
    refine interval_N4_finite_of_root_path M F4UnitRoots_finite F4UnitRoots_span
      F4UnitRoots_refl_closed (fun i => f4UnitVec (raw i))
      (fun i => ⟨raw i, hraw_mem i, rfl⟩)
      (fun i => f4UnitVec_norm (hraw_mem i)) ?_ ?_ ?_
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [raw, inner_f4UnitVec, idot4]
    · intro i
      fin_cases i <;>
        (dsimp only; simp only [raw, inner_f4UnitVec, idot4];
         exact div_neg_of_neg_of_pos (by norm_num) (by norm_num))
    · intro i
      fin_cases i
      · dsimp only
        rw [show (⟨0, by omega⟩ : Fin 4).castSucc = ⟨0, by omega⟩ from rfl,
          show (⟨0, by omega⟩ : Fin 4).succ = ⟨1, by omega⟩ from rfl,
          intervalNormals_inner_sq_zero (by omega) M, hrat2]
        simp only [raw, inner_f4UnitVec, idot4]; norm_num
      · dsimp only
        rw [show (⟨1, by omega⟩ : Fin 4).castSucc = ⟨1, by omega⟩ from rfl,
          show (⟨1, by omega⟩ : Fin 4).succ = ⟨2, by omega⟩ from rfl,
          intervalNormals_inner_sq_mid (by omega) M 1 (by omega) (by omega), hrat1, hrat2]
        simp only [raw, inner_f4UnitVec, idot4]; norm_num
      · dsimp only
        rw [show (⟨2, by omega⟩ : Fin 4).castSucc = ⟨2, by omega⟩ from rfl,
          show (⟨2, by omega⟩ : Fin 4).succ = ⟨3, by omega⟩ from rfl,
          intervalNormals_inner_sq_mid (by omega) M 2 (by omega) (by omega), hrat1, hrat2]
        simp only [raw, inner_f4UnitVec, idot4]
        rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
        norm_num
      · dsimp only
        rw [show (⟨3, by omega⟩ : Fin 4).castSucc = ⟨3, by omega⟩ from rfl,
          show (⟨3, by omega⟩ : Fin 4).succ = ⟨4, by omega⟩ from rfl,
          intervalNormals_inner_sq_last (by omega) M, hrat1]
        simp only [raw, inner_f4UnitVec, idot4]
        rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
  · let raw : Fin 5 → IVec4 :=
      ![(0, 0, 2, -2), (0, 2, -2, 0), (0, -2, 0, 0), (-1, 1, 1, 1), (2, 0, 0, 0)]
    have hraw_mem : ∀ i : Fin 5, raw i ∈ f4RootsList := by intro i; fin_cases i <;> decide
    refine interval_N4_finite_of_root_path M F4UnitRoots_finite F4UnitRoots_span
      F4UnitRoots_refl_closed (fun i => f4UnitVec (raw i))
      (fun i => ⟨raw i, hraw_mem i, rfl⟩)
      (fun i => f4UnitVec_norm (hraw_mem i)) ?_ ?_ ?_
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [raw, inner_f4UnitVec, idot4]
    · intro i
      fin_cases i <;>
        (dsimp only; simp only [raw, inner_f4UnitVec, idot4];
         exact div_neg_of_neg_of_pos (by norm_num) (by norm_num))
    · intro i
      fin_cases i
      · dsimp only
        rw [show (⟨0, by omega⟩ : Fin 4).castSucc = ⟨0, by omega⟩ from rfl,
          show (⟨0, by omega⟩ : Fin 4).succ = ⟨1, by omega⟩ from rfl,
          intervalNormals_inner_sq_zero (by omega) M, hrat2]
        simp only [raw, inner_f4UnitVec, idot4]
        rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      · dsimp only
        rw [show (⟨1, by omega⟩ : Fin 4).castSucc = ⟨1, by omega⟩ from rfl,
          show (⟨1, by omega⟩ : Fin 4).succ = ⟨2, by omega⟩ from rfl,
          intervalNormals_inner_sq_mid (by omega) M 1 (by omega) (by omega), hrat1, hrat2]
        simp only [raw, inner_f4UnitVec, idot4]
        rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
        norm_num
      · dsimp only
        rw [show (⟨2, by omega⟩ : Fin 4).castSucc = ⟨2, by omega⟩ from rfl,
          show (⟨2, by omega⟩ : Fin 4).succ = ⟨3, by omega⟩ from rfl,
          intervalNormals_inner_sq_mid (by omega) M 2 (by omega) (by omega), hrat1, hrat2]
        simp only [raw, inner_f4UnitVec, idot4]; norm_num
      · dsimp only
        rw [show (⟨3, by omega⟩ : Fin 4).castSucc = ⟨3, by omega⟩ from rfl,
          show (⟨3, by omega⟩ : Fin 4).succ = ⟨4, by omega⟩ from rfl,
          intervalNormals_inner_sq_last (by omega) M, hrat1]
        simp only [raw, inner_f4UnitVec, idot4]; norm_num

private lemma checkH4Path_iff (r0 r1 r2 r3 r4 : Vec4) (c0 c1 c2 c3 : HVal) :
    checkH4Path [r0, r1, r2, r3, r4] [c0, c1, c2, c3] = true ↔
      (isH4Root4 r0 = true ∧ dot4 r0 r0 = Z5.ofInt 16) ∧
      (isH4Root4 r1 = true ∧ dot4 r1 r1 = Z5.ofInt 16) ∧
      (isH4Root4 r2 = true ∧ dot4 r2 r2 = Z5.ofInt 16) ∧
      (isH4Root4 r3 = true ∧ dot4 r3 r3 = Z5.ofInt 16) ∧
      (isH4Root4 r4 = true ∧ dot4 r4 r4 = Z5.ofInt 16) ∧
      dot4 r0 r1 = -(Z5.scale 4 c0.s4) ∧
      dot4 r1 r2 = -(Z5.scale 4 c1.s4) ∧
      dot4 r2 r3 = -(Z5.scale 4 c2.s4) ∧
      dot4 r3 r4 = -(Z5.scale 4 c3.s4) ∧
      dot4 r0 r2 = z0 ∧ dot4 r0 r3 = z0 ∧ dot4 r0 r4 = z0 ∧
      dot4 r1 r3 = z0 ∧ dot4 r1 r4 = z0 ∧ dot4 r2 r4 = z0 := by
  simp only [checkH4Path, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    beq_iff_eq]
  tauto

/-- `H_4` necessity helper: given `checkH4Path [r0,r1,r2,r3,r4] [c0,c1,c2,c3] = true` matching
    the squared adjacent cosines of `M`, `intervalReflectionGroup` embeds into `H4UnitRoots`. -/
private lemma interval_N4_finite_of_checkH4Path (M : MassTuple 4)
    (r0 r1 r2 r3 r4 : Vec4) (c0 c1 c2 c3 : HVal)
    (hcheck : checkH4Path [r0, r1, r2, r3, r4] [c0, c1, c2, c3] = true)
    (hc0 : ⟪intervalNormals (by omega) M ⟨0, by omega⟩, intervalNormals (by omega) M ⟨1, by omega⟩⟫_ℝ ^ 2 = q5ToReal c0.c2)
    (hc1 : ⟪intervalNormals (by omega) M ⟨1, by omega⟩, intervalNormals (by omega) M ⟨2, by omega⟩⟫_ℝ ^ 2 = q5ToReal c1.c2)
    (hc2 : ⟪intervalNormals (by omega) M ⟨2, by omega⟩, intervalNormals (by omega) M ⟨3, by omega⟩⟫_ℝ ^ 2 = q5ToReal c2.c2)
    (hc3 : ⟪intervalNormals (by omega) M ⟨3, by omega⟩, intervalNormals (by omega) M ⟨4, by omega⟩⟫_ℝ ^ 2 = q5ToReal c3.c2) :
    Set.Finite (intervalReflectionGroup (by omega) M : Set (OrthGroup (EuclideanVec 4))) := by
  obtain ⟨hr0, hr1, hr2, hr3, hr4, hd01, hd12, hd23, hd34, hd02, hd03, hd04, hd13, hd14, hd24⟩ :=
    (checkH4Path_iff r0 r1 r2 r3 r4 c0 c1 c2 c3).mp hcheck
  let r : Fin 5 → Vec4 := ![r0, r1, r2, r3, r4]
  have hr_mem : ∀ i : Fin 5, r i ∈ h4RootsList := by
    intro i; fin_cases i
    · exact isH4Root4_imp_mem _ hr0.1
    · exact isH4Root4_imp_mem _ hr1.1
    · exact isH4Root4_imp_mem _ hr2.1
    · exact isH4Root4_imp_mem _ hr3.1
    · exact isH4Root4_imp_mem _ hr4.1
  have hr_dot_self : ∀ i : Fin 5, dot4 (r i) (r i) = Z5.ofInt 16 := by
    intro i; fin_cases i
    · exact hr0.2
    · exact hr1.2
    · exact hr2.2
    · exact hr3.2
    · exact hr4.2
  refine interval_N4_finite_of_root_path M H4UnitRoots_finite H4UnitRoots_span
    H4UnitRoots_refl_closed (fun i => h4VecToReal (r i))
    (fun i => ⟨r i, hr_mem i, rfl⟩) ?_ ?_ ?_ ?_
  · intro i
    have hsq : ‖h4VecToReal (r i)‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, inner_h4VecToReal, hr_dot_self i, z5ToReal_ofInt]
      norm_num
    nlinarith [norm_nonneg (h4VecToReal (r i))]
  · intro i j hij
    rw [inner_h4VecToReal]
    fin_cases i <;> fin_cases j <;> simp_all [r, z0, z5ToReal]
  · intro i
    rw [inner_h4VecToReal]
    fin_cases i
    · change z5ToReal (dot4 r0 r1) / 16 < 0
      rw [hd01, z5ToReal_neg, z5ToReal_scale]; norm_num; linarith [hval_s4_pos c0]
    · change z5ToReal (dot4 r1 r2) / 16 < 0
      rw [hd12, z5ToReal_neg, z5ToReal_scale]; norm_num; linarith [hval_s4_pos c1]
    · change z5ToReal (dot4 r2 r3) / 16 < 0
      rw [hd23, z5ToReal_neg, z5ToReal_scale]; norm_num; linarith [hval_s4_pos c2]
    · change z5ToReal (dot4 r3 r4) / 16 < 0
      rw [hd34, z5ToReal_neg, z5ToReal_scale]; norm_num; linarith [hval_s4_pos c3]
  · intro i
    fin_cases i
    · dsimp only
      rw [show (⟨0, by omega⟩ : Fin 4).castSucc = ⟨0, by omega⟩ from rfl,
        show (⟨0, by omega⟩ : Fin 4).succ = ⟨1, by omega⟩ from rfl, hc0, inner_h4VecToReal]
      change q5ToReal c0.c2 = (z5ToReal (dot4 r0 r1) / 16) ^ 2
      rw [hd01, z5ToReal_neg, z5ToReal_scale, ← hval_s4_sq c0]; norm_num; ring
    · dsimp only
      rw [show (⟨1, by omega⟩ : Fin 4).castSucc = ⟨1, by omega⟩ from rfl,
        show (⟨1, by omega⟩ : Fin 4).succ = ⟨2, by omega⟩ from rfl, hc1, inner_h4VecToReal]
      change q5ToReal c1.c2 = (z5ToReal (dot4 r1 r2) / 16) ^ 2
      rw [hd12, z5ToReal_neg, z5ToReal_scale, ← hval_s4_sq c1]; norm_num; ring
    · dsimp only
      rw [show (⟨2, by omega⟩ : Fin 4).castSucc = ⟨2, by omega⟩ from rfl,
        show (⟨2, by omega⟩ : Fin 4).succ = ⟨3, by omega⟩ from rfl, hc2, inner_h4VecToReal]
      change q5ToReal c2.c2 = (z5ToReal (dot4 r2 r3) / 16) ^ 2
      rw [hd23, z5ToReal_neg, z5ToReal_scale, ← hval_s4_sq c2]; norm_num; ring
    · dsimp only
      rw [show (⟨3, by omega⟩ : Fin 4).castSucc = ⟨3, by omega⟩ from rfl,
        show (⟨3, by omega⟩ : Fin 4).succ = ⟨4, by omega⟩ from rfl, hc3, inner_h4VecToReal]
      change q5ToReal c3.c2 = (z5ToReal (dot4 r3 r4) / 16) ^ 2
      rw [hd34, z5ToReal_neg, z5ToReal_scale, ← hval_s4_sq c3]; norm_num; ring

private def hvalConj : HVal → HVal
  | .minus => .plus
  | .zero  => .zero
  | .plus  => .minus

private def flipSignH : HVal → Int
  | .zero => 1
  | _     => -1

private def scaleVec4 (s : Int) (v : Vec4) : Vec4 :=
  (Z5.scale s v.1, Z5.scale s v.2.1, Z5.scale s v.2.2.1, Z5.scale s v.2.2.2)

private lemma checkH4Path_rev (a0 a1 a2 a3 a4 : Vec4) (d0 d1 d2 d3 : HVal)
    (h : checkH4Path [a0, a1, a2, a3, a4] [d0, d1, d2, d3] = true) :
    checkH4Path [a4, a3, a2, a1, a0] [d3, d2, d1, d0] = true := by
  have hdot_comm : ∀ u v : Vec4, dot4 u v = dot4 v u := by
    rintro ⟨u1, u2, u3, u4⟩ ⟨v1, v2, v3, v4⟩
    have hmul_comm : ∀ x y : Z5, x * y = y * x := by
      rintro ⟨xa, xb⟩ ⟨ya, yb⟩
      change Z5.mk _ _ = Z5.mk _ _
      congr 1 <;> ring
    simp only [dot4, hmul_comm u1 v1, hmul_comm u2 v2, hmul_comm u3 v3, hmul_comm u4 v4]
  obtain ⟨h0, h1, h2, h3, h4, h01, h12, h23, h34, h02, h03, h04, h13, h14, h24⟩ :=
    (checkH4Path_iff a0 a1 a2 a3 a4 d0 d1 d2 d3).mp h
  refine (checkH4Path_iff a4 a3 a2 a1 a0 d3 d2 d1 d0).mpr ?_
  refine ⟨h4, h3, h2, h1, h0,
    by rw [hdot_comm]; exact h34, by rw [hdot_comm]; exact h23,
    by rw [hdot_comm]; exact h12, by rw [hdot_comm]; exact h01,
    by rw [hdot_comm]; exact h24, by rw [hdot_comm]; exact h14,
    by rw [hdot_comm]; exact h04, by rw [hdot_comm]; exact h13,
    by rw [hdot_comm]; exact h03, by rw [hdot_comm]; exact h02⟩

private lemma checkH4Path_conj (a0 a1 a2 a3 a4 : Vec4) (d0 d1 d2 d3 : HVal)
    (h : checkH4Path [a0, a1, a2, a3, a4] [d0, d1, d2, d3] = true) :
    let s0 : Int := 1
    let s1 : Int := s0 * flipSignH d0
    let s2 : Int := s1 * flipSignH d1
    let s3 : Int := s2 * flipSignH d2
    let s4 : Int := s3 * flipSignH d3
    checkH4Path
      [scaleVec4 s0 (tauSigma a0), scaleVec4 s1 (tauSigma a1), scaleVec4 s2 (tauSigma a2),
       scaleVec4 s3 (tauSigma a3), scaleVec4 s4 (tauSigma a4)]
      [hvalConj d0, hvalConj d1, hvalConj d2, hvalConj d3] = true := by
  have hts : ∀ v : Vec4, isH4Root4 v = true → ∀ s : Int, (s = 1 ∨ s = -1) →
      isH4Root4 (scaleVec4 s (tauSigma v)) = true ∧
      dot4 (scaleVec4 s (tauSigma v)) (scaleVec4 s (tauSigma v)) = Z5.ofInt 16 := by
    intro v hv s hs
    have hmemv := isH4Root4_imp_mem v hv
    have hinv := List.all_eq_true.mp h4_tau_sigma_invariance v hmemv
    simp only [Bool.and_eq_true, beq_iff_eq] at hinv
    have hmemt := isH4Root4_imp_mem _ hinv.2
    have hneg_all : h4RootsList.all (fun u =>
        isH4Root4 (scaleVec4 (-1) u) &&
          (dot4 (scaleVec4 (-1) u) (scaleVec4 (-1) u) == Z5.ofInt 16)) = true := by decide
    have hpos_all : h4RootsList.all (fun u =>
        isH4Root4 (scaleVec4 1 u) &&
          (dot4 (scaleVec4 1 u) (scaleVec4 1 u) == Z5.ofInt 16)) = true := by decide
    rcases hs with rfl | rfl
    · have hp := List.all_eq_true.mp hpos_all _ hmemt
      simp only [Bool.and_eq_true, beq_iff_eq] at hp; exact hp
    · have hn := List.all_eq_true.mp hneg_all _ hmemt
      simp only [Bool.and_eq_true, beq_iff_eq] at hn; exact hn
  have hdot_ts : ∀ (s t : Int) (u v : Vec4),
      dot4 (scaleVec4 s (tauSigma u)) (scaleVec4 t (tauSigma v)) =
        Z5.scale (s * t) (Z5.conj (dot4 u v)) := by
    intro s t ⟨u1, u2, u3, u4⟩ ⟨v1, v2, v3, v4⟩
    rcases u1 with ⟨u1a, u1b⟩; rcases u2 with ⟨u2a, u2b⟩
    rcases u3 with ⟨u3a, u3b⟩; rcases u4 with ⟨u4a, u4b⟩
    rcases v1 with ⟨v1a, v1b⟩; rcases v2 with ⟨v2a, v2b⟩
    rcases v3 with ⟨v3a, v3b⟩; rcases v4 with ⟨v4a, v4b⟩
    have ha : (dot4 (scaleVec4 s (tauSigma (⟨u1a, u1b⟩, ⟨u2a, u2b⟩, ⟨u3a, u3b⟩, ⟨u4a, u4b⟩)))
        (scaleVec4 t (tauSigma (⟨v1a, v1b⟩, ⟨v2a, v2b⟩, ⟨v3a, v3b⟩, ⟨v4a, v4b⟩)))).a =
      (Z5.scale (s * t) (Z5.conj (dot4 (⟨u1a, u1b⟩, ⟨u2a, u2b⟩, ⟨u3a, u3b⟩, ⟨u4a, u4b⟩)
        (⟨v1a, v1b⟩, ⟨v2a, v2b⟩, ⟨v3a, v3b⟩, ⟨v4a, v4b⟩)))).a := by
      change ((((s * u1a) * (t * v1a) + 5 * (s * -u1b) * (t * -v1b)) +
               ((s * u2a) * (t * v2a) + 5 * (s * -u2b) * (t * -v2b))) +
              ((s * u4a) * (t * v4a) + 5 * (s * -u4b) * (t * -v4b))) +
             ((s * u3a) * (t * v3a) + 5 * (s * -u3b) * (t * -v3b)) =
        (s * t) * ((((u1a * v1a + 5 * u1b * v1b) + (u2a * v2a + 5 * u2b * v2b)) +
                   (u3a * v3a + 5 * u3b * v3b)) + (u4a * v4a + 5 * u4b * v4b))
      ring
    have hb : (dot4 (scaleVec4 s (tauSigma (⟨u1a, u1b⟩, ⟨u2a, u2b⟩, ⟨u3a, u3b⟩, ⟨u4a, u4b⟩)))
        (scaleVec4 t (tauSigma (⟨v1a, v1b⟩, ⟨v2a, v2b⟩, ⟨v3a, v3b⟩, ⟨v4a, v4b⟩)))).b =
      (Z5.scale (s * t) (Z5.conj (dot4 (⟨u1a, u1b⟩, ⟨u2a, u2b⟩, ⟨u3a, u3b⟩, ⟨u4a, u4b⟩)
        (⟨v1a, v1b⟩, ⟨v2a, v2b⟩, ⟨v3a, v3b⟩, ⟨v4a, v4b⟩)))).b := by
      change ((((s * u1a) * (t * -v1b) + (s * -u1b) * (t * v1a)) +
               ((s * u2a) * (t * -v2b) + (s * -u2b) * (t * v2a))) +
              ((s * u4a) * (t * -v4b) + (s * -u4b) * (t * v4a))) +
             ((s * u3a) * (t * -v3b) + (s * -u3b) * (t * v3a)) =
        (s * t) * -((((u1a * v1b + u1b * v1a) + (u2a * v2b + u2b * v2a)) +
                    (u3a * v3b + u3b * v3a)) + (u4a * v4b + u4b * v4a))
      ring
    cases h1 : dot4 (scaleVec4 s (tauSigma (⟨u1a, u1b⟩, ⟨u2a, u2b⟩, ⟨u3a, u3b⟩, ⟨u4a, u4b⟩)))
        (scaleVec4 t (tauSigma (⟨v1a, v1b⟩, ⟨v2a, v2b⟩, ⟨v3a, v3b⟩, ⟨v4a, v4b⟩)))
    cases h2 : Z5.scale (s * t) (Z5.conj (dot4 (⟨u1a, u1b⟩, ⟨u2a, u2b⟩, ⟨u3a, u3b⟩, ⟨u4a, u4b⟩)
        (⟨v1a, v1b⟩, ⟨v2a, v2b⟩, ⟨v3a, v3b⟩, ⟨v4a, v4b⟩)))
    rw [h1, h2] at ha hb
    dsimp at ha hb
    rw [ha, hb]
  have hstep : ∀ (s : Int) (d : HVal), (s = 1 ∨ s = -1) →
      (s * flipSignH d = 1 ∨ s * flipSignH d = -1) ∧
      Z5.scale (s * (s * flipSignH d)) (Z5.conj (-(Z5.scale 4 d.s4))) =
        -(Z5.scale 4 (hvalConj d).s4) := by
    intro s d hs
    rcases hs with rfl | rfl <;> cases d <;> decide
  have hzero_sc : ∀ k : Int, Z5.scale k (Z5.conj z0) = z0 := fun k => by
    simp only [Z5.scale, Z5.conj, z0]
    congr 1 <;> ring
  obtain ⟨h0, h1, h2, h3, h4, h01, h12, h23, h34, h02, h03, h04, h13, h14, h24⟩ :=
    (checkH4Path_iff a0 a1 a2 a3 a4 d0 d1 d2 d3).mp h
  have hs0 : (1 : Int) = 1 ∨ (1 : Int) = -1 := Or.inl rfl
  obtain ⟨hs1, heq01⟩ := hstep 1 d0 hs0
  obtain ⟨hs2, heq12⟩ := hstep (1 * flipSignH d0) d1 hs1
  obtain ⟨hs3, heq23⟩ := hstep (1 * flipSignH d0 * flipSignH d1) d2 hs2
  obtain ⟨hs4, heq34⟩ := hstep (1 * flipSignH d0 * flipSignH d1 * flipSignH d2) d3 hs3
  refine (checkH4Path_iff _ _ _ _ _ _ _ _ _).mpr ?_
  refine ⟨hts a0 h0.1 _ hs0, hts a1 h1.1 _ hs1, hts a2 h2.1 _ hs2,
    hts a3 h3.1 _ hs3, hts a4 h4.1 _ hs4,
    by rw [hdot_ts, h01]; exact heq01,
    by rw [hdot_ts, h12]; exact heq12,
    by rw [hdot_ts, h23]; exact heq23,
    by rw [hdot_ts, h34]; exact heq34,
    by rw [hdot_ts, h02, hzero_sc],
    by rw [hdot_ts, h03, hzero_sc],
    by rw [hdot_ts, h04, hzero_sc],
    by rw [hdot_ts, h13, hzero_sc],
    by rw [hdot_ts, h14, hzero_sc],
    by rw [hdot_ts, h24, hzero_sc]⟩

/-- All 10 `H_4` interval paths derived from the 4 orbits in `explicit_H4_interval_embeddings_verified`
    via path reversal and `tauSigma` Galois conjugation. -/
private lemma exists_checkH4Path_all10 (c0 c1 c2 c3 : HVal)
    (hmem : (c0, c1, c2, c3) ∈ h4IntervalList) :
    ∃ r0 r1 r2 r3 r4 : Vec4, checkH4Path [r0, r1, r2, r3, r4] [c0, c1, c2, c3] = true := by
  have horb := explicit_H4_interval_embeddings_verified
  simp only [Bool.and_eq_true] at horb
  have ho1 := horb.1.1.1
  have ho2 := horb.1.1.2
  have ho3 := horb.1.2
  have ho4 := of_decide_eq_true horb.2
  have ho2_c := checkH4Path_conj _ _ _ _ _ _ _ _ _ ho2
  have ho4_c := checkH4Path_conj _ _ _ _ _ _ _ _ _ ho4
  simp only [h4IntervalList, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨_, _, _, _, _, ho1⟩
  · exact ⟨_, _, _, _, _, checkH4Path_rev _ _ _ _ _ _ _ _ _ ho1⟩
  · exact ⟨_, _, _, _, _, ho2⟩
  · exact ⟨_, _, _, _, _, ho3⟩
  · exact ⟨_, _, _, _, _, ho4⟩
  · exact ⟨_, _, _, _, _, checkH4Path_rev _ _ _ _ _ _ _ _ _ ho2_c⟩
  · exact ⟨_, _, _, _, _, checkH4Path_rev _ _ _ _ _ _ _ _ _ ho2⟩
  · exact ⟨_, _, _, _, _, ho4_c⟩
  · exact ⟨_, _, _, _, _, checkH4Path_rev _ _ _ _ _ _ _ _ _ ho3⟩
  · exact ⟨_, _, _, _, _, ho2_c⟩

/-- Exact real closed form of `F_val a b` for all 9 pairs `(a, b) : HVal × HVal`. -/
private lemma q5ToReal_F_val_cases (a b : HVal) :
    q5ToReal (F_val a b) = match a, b with
      | .minus, .minus => 2 * Real.sqrt 5 / 5
      | .minus, .zero  => (5 + Real.sqrt 5) / 10
      | .minus, .plus  => (5 - Real.sqrt 5) / 10
      | .zero,  .minus => (3 + Real.sqrt 5) / 6
      | .zero,  .zero  => 2 / 3
      | .zero,  .plus  => (3 - Real.sqrt 5) / 6
      | .plus,  .minus => (5 + Real.sqrt 5) / 10
      | .plus,  .zero  => (5 - Real.sqrt 5) / 10
      | .plus,  .plus  => -2 * Real.sqrt 5 / 5 := by
  have ht := table_F_exact
  simp only [Bool.and_eq_true] at ht
  have h1 := (q5ToReal_eq_iff (F_val_den_pos .minus .minus) (by decide)).mp ht.1.1.1.1.1.1.1.1
  have h2 := (q5ToReal_eq_iff (F_val_den_pos .minus .zero)  (by decide)).mp ht.1.1.1.1.1.1.1.2
  have h3 := (q5ToReal_eq_iff (F_val_den_pos .minus .plus)  (by decide)).mp ht.1.1.1.1.1.1.2
  have h4 := (q5ToReal_eq_iff (F_val_den_pos .zero  .minus) (by decide)).mp ht.1.1.1.1.1.2
  have h5 := (q5ToReal_eq_iff (F_val_den_pos .zero  .zero)  (by decide)).mp ht.1.1.1.1.2
  have h6 := (q5ToReal_eq_iff (F_val_den_pos .zero  .plus)  (by decide)).mp ht.1.1.1.2
  have h7 := (q5ToReal_eq_iff (F_val_den_pos .plus  .minus) (by decide)).mp ht.1.1.2
  have h8 := (q5ToReal_eq_iff (F_val_den_pos .plus  .zero)  (by decide)).mp ht.1.2
  have h9 := (q5ToReal_eq_iff (F_val_den_pos .plus  .plus)  (by decide)).mp (of_decide_eq_true ht.2)
  cases a <;> cases b
  · rw [h1]; simp [q5ToReal, Q5.mk', z5ToReal]
  · rw [h2]; simp [q5ToReal, Q5.mk', z5ToReal]
  · rw [h3]; simp [q5ToReal, Q5.mk', z5ToReal]; ring
  · rw [h4]; simp [q5ToReal, Q5.mk', z5ToReal]
  · rw [h5]; simp [q5ToReal, Q5.mk', z5ToReal]
  · rw [h6]; simp [q5ToReal, Q5.mk', z5ToReal]; ring
  · rw [h7]; simp [q5ToReal, Q5.mk', z5ToReal]
  · rw [h8]; simp [q5ToReal, Q5.mk', z5ToReal]; ring
  · rw [h9]; simp [q5ToReal, Q5.mk', z5ToReal]

/-- `H_4` necessity for all 10 tuples in `h4IntervalTuples`. -/
private lemma interval_N4_finite_of_h4 (M : MassTuple 4)
    {t : Fin 4 → ℝ} (ht : t ∈ h4IntervalTuples) (hprop : MassProportional t M.m) :
    Set.Finite (intervalReflectionGroup (by omega) M : Set (OrthGroup (EuclideanVec 4))) := by
  rcases hprop with ⟨c, hc, hMc⟩
  have hrat1 : ∀ i j : Fin 4, M.m i / (M.m i + M.m j) = t i / (t i + t j) := fun i j => by
    rw [hMc i, hMc j, ← mul_add, mul_div_mul_left _ _ (ne_of_gt hc)]
  have hrat2 : ∀ i j : Fin 4, M.m j / (M.m i + M.m j) = t j / (t i + t j) := fun i j => by
    rw [hMc i, hMc j, ← mul_add, mul_div_mul_left _ _ (ne_of_gt hc)]
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_3 : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by rw [pow_succ, hs5]
  have hs5_gt : (2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs5_lt : Real.sqrt 5 < 47 / 21 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hcheck_tuple : ∀ (c0 c1 c2 c3 : HVal), (c0, c1, c2, c3) ∈ h4IntervalList →
      0 < t 0 + t 1 → 0 < t 1 + t 2 → 0 < t 2 + t 3 →
      t 1 = q5ToReal c0.c2 * (t 0 + t 1) →
      t 0 * t 2 = q5ToReal c1.c2 * ((t 0 + t 1) * (t 1 + t 2)) →
      t 1 * t 3 = q5ToReal c2.c2 * ((t 1 + t 2) * (t 2 + t 3)) →
      t 2 = q5ToReal c3.c2 * (t 2 + t 3) →
      Set.Finite (intervalReflectionGroup (by omega) M : Set (OrthGroup (EuclideanVec 4))) := by
    intro c0 c1 c2 c3 hmem hp01 hp12 hp23 h0 h1 h2 h3
    obtain ⟨r0, r1, r2, r3, r4, hr⟩ := exists_checkH4Path_all10 c0 c1 c2 c3 hmem
    refine interval_N4_finite_of_checkH4Path M r0 r1 r2 r3 r4 c0 c1 c2 c3 hr ?_ ?_ ?_ ?_
    · rw [intervalNormals_inner_sq_zero (by omega) M, hrat2]
      change t 1 / (t 0 + t 1) = q5ToReal c0.c2
      rw [div_eq_iff (ne_of_gt hp01)]; exact h0
    · rw [intervalNormals_inner_sq_mid (by omega) M 1 (by omega) (by omega), hrat1, hrat2]
      change (t 0 / (t 0 + t 1)) * (t 2 / (t 1 + t 2)) = q5ToReal c1.c2
      rw [div_mul_div_comm, div_eq_iff (ne_of_gt (mul_pos hp01 hp12))]; exact h1
    · rw [intervalNormals_inner_sq_mid (by omega) M 2 (by omega) (by omega), hrat1, hrat2]
      change (t 1 / (t 1 + t 2)) * (t 3 / (t 2 + t 3)) = q5ToReal c2.c2
      rw [div_mul_div_comm, div_eq_iff (ne_of_gt (mul_pos hp12 hp23))]; exact h2
    · rw [intervalNormals_inner_sq_last (by omega) M, hrat1]
      change t 2 / (t 2 + t 3) = q5ToReal c3.c2
      rw [div_eq_iff (ne_of_gt hp23)]; exact h3
  simp only [h4IntervalTuples, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine hcheck_tuple .zero .minus .plus .zero (by decide)
      (by simp [Fin.isValue]; linarith only [hs5_gt, hs5_lt])
      (by simp [Fin.isValue]; linarith only [hs5_gt, hs5_lt])
      (by simp [Fin.isValue]; linarith only [hs5_gt, hs5_lt])
      (by simp [hval_c2_toReal, Fin.isValue]; ring)
      (by simp [hval_c2_toReal, Fin.isValue]; ring_nf; rw [hs5]; ring)
      (by simp [hval_c2_toReal, Fin.isValue]; ring_nf; rw [hs5_3, hs5]; ring)
      (by simp [hval_c2_toReal, Fin.isValue]; ring)
  · refine hcheck_tuple .zero .plus .minus .zero (by decide)
      (by simp [Fin.isValue]; linarith only [hs5_gt, hs5_lt])
      (by simp [Fin.isValue]; linarith only [hs5_gt, hs5_lt])
      (by simp [Fin.isValue]; linarith only [hs5_gt, hs5_lt])
      (by simp [hval_c2_toReal, Fin.isValue]; ring)
      (by simp [hval_c2_toReal, Fin.isValue]; ring_nf; rw [hs5]; ring)
      (by simp [hval_c2_toReal, Fin.isValue]; ring_nf; rw [hs5_3, hs5]; ring)
      (by simp [hval_c2_toReal, Fin.isValue]; ring)
  · refine hcheck_tuple .minus .zero .zero .plus (by decide)
      (by simp [Fin.isValue]; linarith only [hs5_gt, hs5_lt])
      (by simp [Fin.isValue]; linarith only [hs5_gt, hs5_lt])
      (by simp [Fin.isValue]; linarith only [hs5_gt, hs5_lt]) ?_ ?_ ?_ ?_ <;>
      (simp [hval_c2_toReal, Fin.isValue]; ring_nf; (repeat rw [hs5]); ring_nf)
  · refine hcheck_tuple .plus .zero .zero .minus (by decide)
      (by simp [Fin.isValue]; linarith only [hs5_gt, hs5_lt])
      (by simp [Fin.isValue]; linarith only [hs5_gt, hs5_lt])
      (by simp [Fin.isValue]; linarith only [hs5_gt, hs5_lt]) ?_ ?_ ?_ ?_ <;>
      (simp [hval_c2_toReal, Fin.isValue]; ring_nf; (repeat rw [hs5]); ring_nf)
  · refine hcheck_tuple .minus .zero .plus .minus (by decide)
      (by simp [Fin.isValue]; linarith only [hs5_gt, hs5_lt])
      (by simp [Fin.isValue]; linarith only [hs5_gt, hs5_lt])
      (by simp [Fin.isValue]; linarith only [hs5_gt, hs5_lt]) ?_ ?_ ?_ ?_ <;>
      (simp [hval_c2_toReal, Fin.isValue]; ring_nf; (repeat rw [hs5_3]); (repeat rw [hs5]); ring_nf)
  · refine hcheck_tuple .plus .zero .minus .plus (by decide)
      (by simp [Fin.isValue]; linarith only [hs5_gt, hs5_lt])
      (by simp [Fin.isValue]; linarith only [hs5_gt, hs5_lt])
      (by simp [Fin.isValue]; linarith only [hs5_gt, hs5_lt]) ?_ ?_ ?_ ?_ <;>
      (simp [hval_c2_toReal, Fin.isValue]; ring_nf; (repeat rw [hs5_3]); (repeat rw [hs5]); ring_nf)
  · refine hcheck_tuple .minus .plus .zero .minus (by decide)
      (by simp [Fin.isValue]; linarith only [hs5_gt, hs5_lt])
      (by simp [Fin.isValue]; linarith only [hs5_gt, hs5_lt])
      (by simp [Fin.isValue]; linarith only [hs5_gt, hs5_lt]) ?_ ?_ ?_ ?_ <;>
      (simp [hval_c2_toReal, Fin.isValue]; ring_nf; (repeat rw [hs5_3]); (repeat rw [hs5]); ring_nf)
  · refine hcheck_tuple .plus .minus .zero .plus (by decide)
      (by simp [Fin.isValue]; linarith only [hs5_gt, hs5_lt])
      (by simp [Fin.isValue]; linarith only [hs5_gt, hs5_lt])
      (by simp [Fin.isValue]; linarith only [hs5_gt, hs5_lt]) ?_ ?_ ?_ ?_ <;>
      (simp [hval_c2_toReal, Fin.isValue]; ring_nf; (repeat rw [hs5_3]); (repeat rw [hs5]); ring_nf)
  · refine hcheck_tuple .minus .plus .minus .plus (by decide)
      (by simp [Fin.isValue]; linarith only [hs5_gt, hs5_lt])
      (by simp [Fin.isValue]; linarith only [hs5_gt, hs5_lt])
      (by simp [Fin.isValue]; linarith only [hs5_gt, hs5_lt]) ?_ ?_ ?_ ?_ <;>
      (simp [hval_c2_toReal, Fin.isValue]; ring_nf; (repeat rw [hs5_3]); (repeat rw [hs5]); ring_nf)
  · refine hcheck_tuple .plus .minus .plus .minus (by decide)
      (by simp [Fin.isValue]; linarith only [hs5_gt, hs5_lt])
      (by simp [Fin.isValue]; linarith only [hs5_gt, hs5_lt])
      (by simp [Fin.isValue]; linarith only [hs5_gt, hs5_lt]) ?_ ?_ ?_ ?_ <;>
      (simp [hval_c2_toReal, Fin.isValue]; ring_nf; (repeat rw [hs5_3]); (repeat rw [hs5]); ring_nf)

/-- **Necessity of Theorem 1.4:** every exceptional mass tuple on `[0, 1]` yields a finite
    reflection group. -/
private lemma interval_finite_of_exceptional {N : ℕ} (hN : 3 ≤ N) (M : MassTuple N)
    (hexc : IsExceptionalIntervalMass N M.m) :
    Set.Finite (intervalReflectionGroup (by omega) M : Set (OrthGroup (EuclideanVec N))) := by
  rcases hexc with heq | ⟨h4, t, ht, hprop⟩
  · exact interval_finite_of_equal_masses (by omega) M heq
  · subst h4
    rw [List.mem_append] at ht
    rcases ht with hf4 | hh4
    · exact interval_N4_finite_of_f4 M hf4 hprop
    · exact interval_N4_finite_of_h4 M hh4 hprop

/-- Helper to recover `M.m (k + 1)` from `p_k = M.m k / (M.m k + M.m (k + 1))`. -/
private lemma mass_next_of_p {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    (h : a / (a + b) = r) : b = a * ((1 - r) / r) := by
  have hab : a + b ≠ 0 := ne_of_gt (add_pos ha hb)
  have hrne : r ≠ 0 := ne_of_gt hr
  have h1 : a = r * (a + b) := (div_eq_iff hab).mp h
  field_simp
  linarith

/-- **Sufficiency of Theorem 1.4:** a finite interval reflection group (`N ≥ 3`) implies
    `IsExceptionalIntervalMass N M.m`. -/
private lemma interval_exceptional_of_finite
    (hCox : ReflectionNormalAlternatives)
    {N : ℕ} (hN : 3 ≤ N) (M : MassTuple N)
    (hfin : Set.Finite (intervalReflectionGroup (by omega) M : Set (OrthGroup (EuclideanVec N)))) :
    IsExceptionalIntervalMass N M.m := by
  have hirr := interval_reflection_group_irreducible (by omega) M
  let p : ∀ k : ℕ, k + 1 < N → ℝ := fun k hk =>
    M.m ⟨k, by omega⟩ / (M.m ⟨k, by omega⟩ + M.m ⟨k + 1, hk⟩)
  have hp_pos : ∀ k hk, 0 < p k hk := fun k hk =>
    div_pos (M.pos _) (add_pos (M.pos _) (M.pos _))
  have hp_lt1 : ∀ k hk, p k hk < 1 := fun k hk => by
    dsimp [p]
    rw [div_lt_one (add_pos (M.pos _) (M.pos _))]
    linarith [M.pos ⟨k + 1, hk⟩]
  have hp_sub : ∀ k hk, 1 - p k hk = M.m ⟨k + 1, hk⟩ / (M.m ⟨k, by omega⟩ + M.m ⟨k + 1, hk⟩) := by
    intro k hk; dsimp [p]
    have hpos : M.m ⟨k, by omega⟩ + M.m ⟨k + 1, hk⟩ ≠ 0 := ne_of_gt (add_pos (M.pos _) (M.pos _))
    field_simp; ring
  let c2 : Fin N → ℝ := fun i =>
    ⟪intervalNormals (by omega) M i.castSucc, intervalNormals (by omega) M i.succ⟫_ℝ ^ 2
  have hc2_0 : c2 ⟨0, by omega⟩ = 1 - p 0 (by omega) := by
    change ⟪intervalNormals (by omega) M ⟨0, by omega⟩,
      intervalNormals (by omega) M ⟨1, by omega⟩⟫_ℝ ^ 2 = 1 - p 0 (by omega)
    rw [intervalNormals_inner_sq_zero (by omega) M, hp_sub]
  have hc2_mid : ∀ k (hk1 : 1 ≤ k) (hk2 : k + 1 < N),
      c2 ⟨k, by omega⟩ = p (k - 1) (by omega) * (1 - p k hk2) := by
    intro k hk1 hk2
    change ⟪intervalNormals (by omega) M ⟨k, by omega⟩,
      intervalNormals (by omega) M ⟨k + 1, by omega⟩⟫_ℝ ^ 2 = _
    rw [intervalNormals_inner_sq_mid hN M k hk1 hk2, hp_sub]
    dsimp only [p]
    have hidx : (⟨k - 1 + 1, by omega⟩ : Fin N) = ⟨k, by omega⟩ := by ext; dsimp; omega
    rw [hidx]
  have hc2_last : c2 ⟨N - 1, by omega⟩ = p (N - 2) (by omega) := by
    have h2 : (⟨N - 1, by omega⟩ : Fin N).succ = ⟨N, by omega⟩ := by ext; dsimp; omega
    have h1 : (⟨N - 1, by omega⟩ : Fin N).castSucc = ⟨N - 1, by omega⟩ := rfl
    dsimp only [c2, p]
    rw [h1, h2]
    have hidx : (⟨N - 2 + 1, by omega⟩ : Fin N) = ⟨N - 1, by omega⟩ := by ext; dsimp; omega
    rw [hidx]
    exact intervalNormals_inner_sq_last (by omega) M
  have hc2_pos : ∀ i : Fin N, 0 < c2 i := fun i =>
    sq_pos_of_neg (intervalNormals_inner_adj_neg (by omega) M i)
  have hc2_lt1 : ∀ i : Fin N, c2 i < 1 := by
    intro i
    by_cases h0 : i.val = 0
    · have : i = ⟨0, by omega⟩ := Fin.ext h0
      rw [this, hc2_0]; linarith [hp_pos 0 (by omega)]
    · by_cases hlast : i.val = N - 1
      · have : i = ⟨N - 1, by omega⟩ := Fin.ext hlast
        rw [this, hc2_last]; exact hp_lt1 (N - 2) (by omega)
      · have : i = ⟨i.val, i.isLt⟩ := rfl
        rw [this, hc2_mid i.val (by omega) (by omega)]
        have h1 := hp_lt1 (i.val - 1) (by omega)
        have h2 : 1 - p i.val (by omega) < 1 := by linarith [hp_pos i.val (by omega)]
        nlinarith [hp_pos (i.val - 1) (by omega), hp_lt1 i.val (by omega)]
  have hadj_ne : ∀ i : Fin N,
      intervalNormals (by omega) M i.castSucc ≠ intervalNormals (by omega) M i.succ ∧
      intervalNormals (by omega) M i.castSucc ≠ -(intervalNormals (by omega) M i.succ) := by
    intro i
    have hlt := hc2_lt1 i
    dsimp [c2] at hlt
    constructor
    · intro h
      rw [h, real_inner_self_eq_norm_sq, intervalNormals_norm] at hlt
      norm_num at hlt
    · intro h
      rw [h, inner_neg_left, real_inner_self_eq_norm_sq, intervalNormals_norm] at hlt
      norm_num at hlt
  rcases lemma_6_1_root_angles hCox hN _ _ hfin hirr with hcryst | ⟨hN34, hnon⟩
  · -- Crystallographic case: `c2 i ∈ {1/4, 1/2}`
    have hc2_cryst : ∀ i : Fin N, c2 i = 1 / 4 ∨ c2 i = 1 / 2 := by
      intro i
      have h := hcryst _ (Set.mem_range_self i.castSucc) _ (Set.mem_range_self i.succ)
        (hadj_ne i).1 (hadj_ne i).2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with h0 | hq | hh
      · linarith [hc2_pos i]
      · exact Or.inl hq
      · exact Or.inr hh
    rcases hc2_cryst ⟨0, by omega⟩ with h0_quarter | h0_half
    · -- `c_0^2 = 1/4`, so `p_0 = 3/4`
      have hp0 : p 0 (by omega) = 3 / 4 := by linarith [hc2_0]
      let P : ℕ → Prop := fun k => ∃ hk : k + 1 < N, 1 ≤ k ∧ c2 ⟨k, by omega⟩ = 1 / 2
      have hind_step : ∀ k (hk : k + 1 < N),
          (∀ m (_hm1 : 1 ≤ m) (hm2 : m ≤ k), c2 ⟨m, by omega⟩ = 1 / 4) →
          p k hk = ((k : ℝ) + 3) / (2 * ((k : ℝ) + 2)) := by
        intro k
        induction k with
        | zero =>
          intro _ _; rw [hp0]; norm_num
        | succ k ih =>
          intro hk hq
          have hprev : p k (by omega) = ((k : ℝ) + 3) / (2 * ((k : ℝ) + 2)) :=
            ih (by omega) (fun m hm1 hm2 => hq m hm1 (by omega))
          have hck : c2 ⟨k + 1, by omega⟩ = 1 / 4 := hq (k + 1) (by omega) (le_refl _)
          have hmid := hc2_mid (k + 1) (by omega) hk
          have hpeq : p (k + 1 - 1) (by omega) = p k (by omega) := rfl
          rw [hpeq, hprev] at hmid
          rw [hmid] at hck
          have hne1 : (k : ℝ) + 2 ≠ 0 := by positivity
          have hne2 : (k : ℝ) + 3 ≠ 0 := by positivity
          push_cast
          field_simp at hck ⊢
          linarith
      by_cases hex : ∃ k, P k
      · classical
        obtain ⟨j, ⟨hj_lt, hj_ge1, hj_half⟩, hj_min'⟩ : ∃ j, P j ∧ ∀ m < j, ¬ P m :=
          ⟨Nat.find hex, Nat.find_spec hex, fun m => Nat.find_min hex⟩
        have hj_min : ∀ m (_hm1 : 1 ≤ m) (hm2 : m < j), c2 ⟨m, by omega⟩ = 1 / 4 := by
          intro m hm1 hm2
          have hnot : ¬ P m := hj_min' m hm2
          rcases hc2_cryst ⟨m, by omega⟩ with hq | hh
          · exact hq
          · exact absurd ⟨by omega, hm1, hh⟩ hnot
        have hp_prev : p (j - 1) (by omega) = ((j : ℝ) + 2) / (2 * ((j : ℝ) + 1)) := by
          have h := hind_step (j - 1) (by omega) (fun m hm1 hm2 => hj_min m hm1 (by omega))
          have hj1 : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by simpa using Nat.cast_sub hj_ge1
          rw [hj1] at h
          linarith [show ((j : ℝ) - 1 + 3) / (2 * ((j : ℝ) - 1 + 2)) =
            ((j : ℝ) + 2) / (2 * ((j : ℝ) + 1)) by ring]
        have hp_j : p j hj_lt = 1 / ((j : ℝ) + 2) := by
          have hcj := hj_half
          rw [hc2_mid j hj_ge1 hj_lt, hp_prev] at hcj
          have hne1 : (j : ℝ) + 1 ≠ 0 := by positivity
          have hne2 : (j : ℝ) + 2 ≠ 0 := by positivity
          field_simp at hcj ⊢
          linarith
        by_cases hj_last : j + 2 = N
        · have hN4 : N = 4 := by
            have hlast := hc2_last
            have heq_idx : p (N - 2) (by omega) = p j hj_lt := by congr 1; omega
            rw [heq_idx, hp_j] at hlast
            have hjR : (j : ℝ) + 2 = (N : ℝ) := by exact_mod_cast hj_last
            rw [hjR] at hlast
            rcases hc2_cryst ⟨N - 1, by omega⟩ with hq | hh
            · have : (1 : ℝ) / (N : ℝ) = 1 / 4 := by linarith
              have hNne : (N : ℝ) ≠ 0 := by positivity
              have : (N : ℝ) = 4 := by field_simp at this; linarith
              exact_mod_cast this
            · have : (1 : ℝ) / (N : ℝ) = 1 / 2 := by linarith
              have hNne : (N : ℝ) ≠ 0 := by positivity
              have : (N : ℝ) = 2 := by field_simp at this; linarith
              have : N = 2 := by exact_mod_cast this
              omega
          subst hN4
          have hj2 : j = 2 := by omega
          have hp0' : M.m 0 / (M.m 0 + M.m 1) = 3 / 4 := hp0
          have hp1' : M.m 1 / (M.m 1 + M.m 2) = 2 / 3 := by
            have := hp_prev
            simp only [hj2] at this
            norm_num at this
            exact this
          have hp2' : M.m 2 / (M.m 2 + M.m 3) = 1 / 4 := by
            have := hp_j
            simp only [hj2] at this
            norm_num at this
            exact this
          have hm1 : M.m 1 = M.m 0 / 3 := by
            have := mass_next_of_p (M.pos 0) (M.pos 1) (by norm_num) hp0'; linarith
          have hm2 : M.m 2 = M.m 0 / 6 := by
            have := mass_next_of_p (M.pos 1) (M.pos 2) (by norm_num) hp1'; linarith
          have hm3 : M.m 3 = M.m 0 / 2 := by
            have := mass_next_of_p (M.pos 2) (M.pos 3) (by norm_num) hp2'; linarith
          right
          refine ⟨rfl, ![6, 2, 1, 3], by simp [f4IntervalTuples], M.m 0 / 6,
            div_pos (M.pos 0) (by norm_num), fun i => ?_⟩
          fin_cases i <;> simp [hm1, hm2, hm3] <;> ring
        · -- `j + 2 < N`, so `j + 1` is an interior index
          have hj_lt2 : j + 2 < N := by omega
          have hcj1 : c2 ⟨j + 1, by omega⟩ = p j hj_lt * (1 - p (j + 1) hj_lt2) := by
            have hmid := hc2_mid (j + 1) (by omega) hj_lt2
            have hpeq : p (j + 1 - 1) (by omega) = p j hj_lt := rfl
            rw [hpeq] at hmid
            exact hmid
          have hcj1_lt : c2 ⟨j + 1, by omega⟩ < 1 / ((j : ℝ) + 2) := by
            rw [hcj1, hp_j]
            have hlt1 : 1 - p (j + 1) hj_lt2 < 1 := by linarith [hp_pos (j + 1) hj_lt2]
            have hpos : (0 : ℝ) < 1 / ((j : ℝ) + 2) := by positivity
            nlinarith
          have hj1 : j = 1 := by
            by_contra hne
            have hjge2 : 2 ≤ j := by omega
            have hle : 1 / ((j : ℝ) + 2) ≤ 1 / 4 := by
              have : (4 : ℝ) ≤ (j : ℝ) + 2 := by exact_mod_cast (show 4 ≤ j + 2 by omega)
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]
              linarith
            rcases hc2_cryst ⟨j + 1, by omega⟩ with hq | hh <;> linarith
          subst hj1
          have hp1 : p 1 hj_lt = 1 / 3 := by rw [hp_j]; norm_num
          have hcj1_q : c2 ⟨2, by omega⟩ = 1 / 4 := by
            rcases hc2_cryst ⟨2, by omega⟩ with hq | hh
            · exact hq
            · norm_num at hcj1_lt; linarith
          have hp2 : p 2 hj_lt2 = 1 / 4 := by
            rw [hcj1, hp1] at hcj1_q
            linarith
          have hN4 : N = 4 := by
            by_contra hne
            have h3 : 3 + 1 < N := by omega
            have hc3 := hc2_mid 3 (by omega) h3
            have hc3_lt : c2 ⟨3, by omega⟩ < 1 / 4 := by
              rw [hc3]
              have : p 2 (by omega) = 1 / 4 := hp2
              rw [this]
              linarith [hp_pos 3 h3]
            rcases hc2_cryst ⟨3, by omega⟩ with hq | hh <;> linarith
          subst hN4
          have hm1 : M.m 1 = M.m 0 / 3 := by
            have := mass_next_of_p (M.pos 0) (M.pos 1) (by norm_num) hp0; linarith
          have hm2 : M.m 2 = 2 * M.m 0 / 3 := by
            have := mass_next_of_p (M.pos 1) (M.pos 2) (by norm_num) hp1; linarith
          have hm3 : M.m 3 = 2 * M.m 0 := by
            have := mass_next_of_p (M.pos 2) (M.pos 3) (by norm_num) hp2; linarith
          right
          refine ⟨rfl, ![3, 1, 2, 6], by simp [f4IntervalTuples], M.m 0 / 3,
            div_pos (M.pos 0) (by norm_num), fun i => ?_⟩
          fin_cases i <;> simp [hm1, hm2, hm3] <;> ring
      · -- No interior `k` has `c_k^2 = 1/2`: contradiction at last wall!
        have hall_q : ∀ m (_hm1 : 1 ≤ m) (hm2 : m ≤ N - 2), c2 ⟨m, by omega⟩ = 1 / 4 := by
          intro m hm1 hm2
          rcases hc2_cryst ⟨m, by omega⟩ with hq | hh
          · exact hq
          · exact absurd ⟨m, by omega, hm1, hh⟩ hex
        have hplast := hind_step (N - 2) (by omega) hall_q
        rw [← hc2_last] at hplast
        have hN2 : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := Nat.cast_sub (by omega)
        rw [hN2] at hplast
        have hNne : (N : ℝ) ≠ 0 := by positivity
        have hNge : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        have hsimp : ((N : ℝ) - 2 + 3) / (2 * ((N : ℝ) - 2 + 2)) = ((N : ℝ) + 1) / (2 * (N : ℝ)) := by
          ring
        rw [hsimp] at hplast
        rcases hc2_cryst ⟨N - 1, by omega⟩ with hq | hh
        · rw [hq] at hplast; field_simp at hplast; linarith
        · rw [hh] at hplast; field_simp at hplast; linarith
    · -- `c_0^2 = 1/2`, so `p_0 = 1/2`, and by induction `p_k = 1/2` (equal masses!)
      have hp_half : ∀ k (hk : k + 1 < N), p k hk = 1 / 2 := by
        intro k
        induction k with
        | zero => intro _; linarith [hc2_0]
        | succ k ih =>
          intro hk
          have hprev := ih (by omega)
          have hck := hc2_mid (k + 1) (by omega) hk
          have hpeq : p (k + 1 - 1) (by omega) = p k (by omega) := rfl
          rw [hpeq, hprev] at hck
          have hlt : c2 ⟨k + 1, by omega⟩ < 1 / 2 := by linarith [hp_pos (k + 1) hk]
          rcases hc2_cryst ⟨k + 1, by omega⟩ with hq | hh
          · linarith
          · linarith
      have hM_eq : ∀ k : ℕ, ∀ hk : k < N, M.m ⟨k, hk⟩ = M.m ⟨0, by omega⟩ := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ k ih =>
          intro hk
          have hprev := ih (by omega)
          have hpk := hp_half k hk
          have hnext := mass_next_of_p (M.pos ⟨k, by omega⟩) (M.pos ⟨k + 1, hk⟩) (by norm_num) hpk
          rw [hprev] at hnext
          linarith
      left
      refine ⟨M.m ⟨0, by omega⟩, M.pos _, fun k => ?_⟩
      simpa using hM_eq k.val k.isLt
  · -- Non-crystallographic case: `N = 3 ∨ N = 4` and `c2 i ∈ {c_-, c_0, c_+}`
    have hc2_hval : ∀ i : Fin N, ∃ h : HVal, c2 i = q5ToReal h.c2 := by
      intro i
      have h := hnon _ (Set.mem_range_self i.castSucc) _ (Set.mem_range_self i.succ)
        (hadj_ne i).1 (hadj_ne i).2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with h0 | hq | hm | hp
      · linarith [hc2_pos i]
      · exact ⟨.zero, by rw [hval_c2_toReal]; exact hq⟩
      · exact ⟨.minus, by rw [hval_c2_toReal]; exact hm⟩
      · exact ⟨.plus, by rw [hval_c2_toReal]; exact hp⟩
    rcases hN34 with rfl | rfl
    · -- `N = 3`: ruled out by `HardPointClassification.interval_N3_H3_empty`!
      obtain ⟨h0, hh0⟩ := hc2_hval ⟨0, by omega⟩
      obtain ⟨h1, hh1⟩ := hc2_hval ⟨1, by omega⟩
      obtain ⟨h2, hh2⟩ := hc2_hval ⟨2, by omega⟩
      have hp0 : p 0 (by omega) = 1 - q5ToReal h0.c2 := by linarith [hc2_0, hh0]
      have hp0_ne : 1 - q5ToReal h0.c2 ≠ 0 := by linarith [hp_pos 0 (by omega)]
      have hp1_a : p 1 (by omega) = q5ToReal (F_val h0 h1) := by
        rw [q5ToReal_F_val]
        have hmid := hc2_mid 1 (by omega) (by omega)
        rw [hp0, hh1] at hmid
        field_simp at hmid ⊢
        linarith
      have hp1_b : p 1 (by omega) = q5ToReal h2.c2 := by
        rw [← hc2_last]; exact hh2
      have heqQ : Q5.eqQ (F_val h0 h1) h2.c2 = true :=
        (q5ToReal_eq_iff (F_val_den_pos h0 h1) (hval_c2_den_pos h2)).mpr (hp1_a.symm.trans hp1_b)
      have hemp := HardPointClassification.interval_N3_H3_empty h0 h1 h2
      rw [hemp] at heqQ
      exact absurd heqQ (by decide)
    · -- `N = 4`: classified by `HardPointClassification.interval_N4_H4_classification`!
      obtain ⟨h0, hh0⟩ := hc2_hval ⟨0, by omega⟩
      obtain ⟨h1, hh1⟩ := hc2_hval ⟨1, by omega⟩
      obtain ⟨h2, hh2⟩ := hc2_hval ⟨2, by omega⟩
      obtain ⟨h3, hh3⟩ := hc2_hval ⟨3, by omega⟩
      have hp0 : p 0 (by omega) = 1 - q5ToReal h0.c2 := by linarith [hc2_0, hh0]
      have hp0_ne : 1 - q5ToReal h0.c2 ≠ 0 := by linarith [hp_pos 0 (by omega)]
      have hp1_eq : p 1 (by omega) = q5ToReal (F_val h0 h1) := by
        rw [q5ToReal_F_val]
        have hmid := hc2_mid 1 (by omega) (by omega)
        rw [hp0, hh1] at hmid
        field_simp at hmid ⊢
        linarith
      have hp2 : p 2 (by omega) = q5ToReal h3.c2 := by rw [← hc2_last]; exact hh3
      have h1p2_ne : 1 - q5ToReal h3.c2 ≠ 0 := by linarith [hp_lt1 2 (by omega)]
      have hq2_eq : 1 - p 1 (by omega) = q5ToReal (F_val h3 h2) := by
        rw [q5ToReal_F_val]
        have hmid := hc2_mid 2 (by omega) (by omega)
        rw [hp2, hh2] at hmid
        field_simp at hmid ⊢
        linarith
      have hsol : isH4IntervalSol h0 h1 h2 h3 = true := by
        unfold isH4IntervalSol
        simp only [Bool.and_eq_true]
        refine ⟨⟨(q5ToReal_pos_iff (F_val_den_pos h0 h1)).mp (by rw [← hp1_eq]; exact hp_pos 1 (by omega)),
          (q5ToReal_pos_iff (F_val_den_pos h3 h2)).mp (by rw [← hq2_eq]; linarith [hp_lt1 1 (by omega)])⟩,
          (q5ToReal_eq_iff (mul_pos (F_val_den_pos h0 h1) (F_val_den_pos h3 h2)) (by decide)).mpr ?_⟩
        rw [q5ToReal_add (F_val_den_pos h0 h1) (F_val_den_pos h3 h2), q5ToReal_ofInt,
          ← hp1_eq, ← hq2_eq]
        norm_num
      have hmem := (HardPointClassification.interval_N4_H4_classification h0 h1 h2 h3).mp hsol
      have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      have hmatch : ∀ (t : Fin 4 → ℝ), t ∈ h4IntervalTuples →
          t 0 = 1 →
          t 1 * (1 - q5ToReal h0.c2) = q5ToReal h0.c2 →
          t 2 * q5ToReal (F_val h0 h1) = t 1 * (1 - q5ToReal (F_val h0 h1)) →
          t 3 * q5ToReal h3.c2 = t 2 * (1 - q5ToReal h3.c2) →
          IsExceptionalIntervalMass 4 M.m := by
        intro t ht ht0 ht1 ht2 ht3
        have hp1_ne : q5ToReal (F_val h0 h1) ≠ 0 := by rw [← hp1_eq]; exact ne_of_gt (hp_pos 1 (by omega))
        have hp2_ne : q5ToReal h3.c2 ≠ 0 := by rw [← hp2]; exact ne_of_gt (hp_pos 2 (by omega))
        have hm1 : M.m 1 = M.m 0 * t 1 := by
          have := mass_next_of_p (M.pos 0) (M.pos 1) (hp_pos 0 (by omega)) rfl
          rw [hp0] at this
          have ht1' : t 1 = q5ToReal h0.c2 / (1 - q5ToReal h0.c2) := eq_div_of_mul_eq hp0_ne ht1
          rw [this, ht1']; ring
        have hm2 : M.m 2 = M.m 0 * t 2 := by
          have := mass_next_of_p (M.pos 1) (M.pos 2) (hp_pos 1 (by omega)) rfl
          rw [hp1_eq, hm1] at this
          have ht2' : t 2 = t 1 * ((1 - q5ToReal (F_val h0 h1)) / q5ToReal (F_val h0 h1)) := by
            rw [mul_div_assoc']; exact eq_div_of_mul_eq hp1_ne ht2
          rw [this, ht2']; ring
        have hm3 : M.m 3 = M.m 0 * t 3 := by
          have := mass_next_of_p (M.pos 2) (M.pos 3) (hp_pos 2 (by omega)) rfl
          rw [hp2, hm2] at this
          have ht3' : t 3 = t 2 * ((1 - q5ToReal h3.c2) / q5ToReal h3.c2) := by
            rw [mul_div_assoc']; exact eq_div_of_mul_eq hp2_ne ht3
          rw [this, ht3']; ring
        right
        refine ⟨rfl, t, List.mem_append_right _ ht, M.m 0, M.pos 0, fun i => ?_⟩
        fin_cases i
        · simp [ht0]
        · exact hm1
        · exact hm2
        · exact hm3
      simp only [h4IntervalList, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · refine hmatch ![1, 1/3, 7/6 - Real.sqrt 5 / 2, 7/2 - 3 * Real.sqrt 5 / 2]
          (by simp [h4IntervalTuples]) rfl ?_ ?_ ?_ <;>
          (simp [q5ToReal_F_val_cases, hval_c2_toReal, Fin.isValue]; nlinarith only [hs5])
      · refine hmatch ![1, 1/3, 7/6 + Real.sqrt 5 / 2, 7/2 + 3 * Real.sqrt 5 / 2]
          (by simp [h4IntervalTuples]) rfl ?_ ?_ ?_ <;>
          (simp [q5ToReal_F_val_cases, hval_c2_toReal, Fin.isValue]; nlinarith only [hs5])
      · refine hmatch ![1, 1 - 2 * Real.sqrt 5 / 5, 5/2 - 11 * Real.sqrt 5 / 10, 3/2 - Real.sqrt 5 / 2]
          (by simp [h4IntervalTuples]) rfl ?_ ?_ ?_ <;>
          (simp [q5ToReal_F_val_cases, hval_c2_toReal, Fin.isValue]; nlinarith only [hs5])
      · refine hmatch ![1, 1 - 2 * Real.sqrt 5 / 5, 5/2 - 11 * Real.sqrt 5 / 10, 47/2 - 21 * Real.sqrt 5 / 2]
          (by simp [h4IntervalTuples]) rfl ?_ ?_ ?_ <;>
          (simp [q5ToReal_F_val_cases, hval_c2_toReal, Fin.isValue]; nlinarith only [hs5])
      · refine hmatch ![1, 1 + 2 * Real.sqrt 5 / 5, 1/2 + Real.sqrt 5 / 10, 7/2 + 3 * Real.sqrt 5 / 2]
          (by simp [h4IntervalTuples]) rfl ?_ ?_ ?_ <;>
          (simp [q5ToReal_F_val_cases, hval_c2_toReal, Fin.isValue]; nlinarith only [hs5])
      · refine hmatch ![1, 1 + 2 * Real.sqrt 5 / 5, 1/2 + Real.sqrt 5 / 10, 3/2 - Real.sqrt 5 / 2]
          (by simp [h4IntervalTuples]) rfl ?_ ?_ ?_ <;>
          (simp [q5ToReal_F_val_cases, hval_c2_toReal, Fin.isValue]; nlinarith only [hs5])
      · refine hmatch ![1, 1 - 2 * Real.sqrt 5 / 5, 1/2 - Real.sqrt 5 / 10, 3/2 + Real.sqrt 5 / 2]
          (by simp [h4IntervalTuples]) rfl ?_ ?_ ?_ <;>
          (simp [q5ToReal_F_val_cases, hval_c2_toReal, Fin.isValue]; nlinarith only [hs5])
      · refine hmatch ![1, 1 - 2 * Real.sqrt 5 / 5, 1/2 - Real.sqrt 5 / 10, 7/2 - 3 * Real.sqrt 5 / 2]
          (by simp [h4IntervalTuples]) rfl ?_ ?_ ?_ <;>
          (simp [q5ToReal_F_val_cases, hval_c2_toReal, Fin.isValue]; nlinarith only [hs5])
      · refine hmatch ![1, 1 + 2 * Real.sqrt 5 / 5, 5/2 + 11 * Real.sqrt 5 / 10, 47/2 + 21 * Real.sqrt 5 / 2]
          (by simp [h4IntervalTuples]) rfl ?_ ?_ ?_ <;>
          (simp [q5ToReal_F_val_cases, hval_c2_toReal, Fin.isValue]; nlinarith only [hs5])
      · refine hmatch ![1, 1 + 2 * Real.sqrt 5 / 5, 5/2 + 11 * Real.sqrt 5 / 10, 3/2 + Real.sqrt 5 / 2]
          (by simp [h4IntervalTuples]) rfl ?_ ?_ ?_ <;>
          (simp [q5ToReal_F_val_cases, hval_c2_toReal, Fin.isValue]; nlinarith only [hs5])

/-- **Theorem 1.4 (Interval Hard-Point Gas Reflection-Group Classification):**
    For `N ≥ 3`, the reflection group of the `[0, 1]` hard-point gas is infinite if and only if
    the mass tuple is not exceptional (equal masses, `F_4`, or one of the 10 `H_4` tuples). -/
theorem theorem_1_4_interval_group_classification
    (hCox : ReflectionNormalAlternatives)
    {N : ℕ} (hN : 3 ≤ N) (M : MassTuple N) :
    Set.Infinite (intervalReflectionGroup (by omega) M : Set (OrthGroup (EuclideanVec N))) ↔
      ¬ IsExceptionalIntervalMass N M.m := by
  change ¬ Set.Finite _ ↔ ¬ IsExceptionalIntervalMass N M.m
  exact not_congr ⟨interval_exceptional_of_finite hCox hN M,
    interval_finite_of_exceptional hN M⟩

end Theorem14

/-! ## Section 7: Corollary 1.5 — Alternating Diatomic Hard-Point Gases -/

section Corollary15

/-- **Corollary 1.5:** Every alternating diatomic hard-point gas on `[0, 1]` with `N ≥ 3`
    has an infinite reflection group. -/
theorem corollary_1_5_diatomic_infinite
    (hCox : ReflectionNormalAlternatives)
    {N : ℕ} (hN : 3 ≤ N) (M : MassTuple N) (hdiat : IsAlternatingDiatomic M.m) :
    Set.Infinite (intervalReflectionGroup (by omega) M : Set (OrthGroup (EuclideanVec N))) := by
  rw [theorem_1_4_interval_group_classification hCox hN M]
  rcases hdiat with ⟨a, b, hab, hM⟩
  rintro (⟨c, _, hMc⟩ | ⟨h4, t, ht, c, hc, hMc⟩)
  · have h0 := hM ⟨0, by omega⟩
    have h1 := hM ⟨1, by omega⟩
    have h0' := hMc ⟨0, by omega⟩
    have h1' := hMc ⟨1, by omega⟩
    simp only [Nat.zero_mod, ↓reduceIte, mul_one] at h0 h0'
    simp only [Nat.one_mod, one_ne_zero, ↓reduceIte, mul_one] at h1 h1'
    exact hab (by linarith)
  · subst h4
    have h02 : M.m 0 = M.m 2 := by
      rw [hM 0, hM 2]; norm_num
    have ht02 : t 0 = t 2 := by
      have h0' : M.m 0 = c * t 0 := hMc 0
      have h2' : M.m 2 = c * t 2 := hMc 2
      have hdiff : c * (t 0 - t 2) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (ne_of_gt hc))
    have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    simp only [f4IntervalTuples, h4IntervalTuples, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [Fin.isValue] at ht02
    · simp [Fin.isValue] at ht02
    · simp [Fin.isValue] at ht02; nlinarith only [hs5, ht02]
    · simp [Fin.isValue] at ht02; nlinarith only [hs5, ht02]
    · simp [Fin.isValue] at ht02; nlinarith only [hs5, ht02]
    · simp [Fin.isValue] at ht02; nlinarith only [hs5, ht02]
    · simp [Fin.isValue] at ht02; nlinarith only [hs5, ht02]
    · simp [Fin.isValue] at ht02; nlinarith only [hs5, ht02]
    · simp [Fin.isValue] at ht02; nlinarith only [hs5, ht02]
    · simp [Fin.isValue] at ht02; nlinarith only [hs5, ht02]
    · simp [Fin.isValue] at ht02; nlinarith only [hs5, ht02]
    · simp [Fin.isValue] at ht02; nlinarith only [hs5, ht02]

end Corollary15

/-! ## Section 8: Theorem 1.6 — Ring Reflection-Group Classification (`S^1`) -/

section Theorem16

private lemma goldenPhi_pos : 0 < goldenPhi := by
  unfold goldenPhi
  have : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  linarith

private lemma goldenPhi_sq : goldenPhi ^ 2 = goldenPhi + 1 := by
  unfold goldenPhi
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma goldenPhi_cube : goldenPhi ^ 3 = 2 * goldenPhi + 1 := by
  have h2 := goldenPhi_sq
  nlinarith

/-- Equal-mass necessity on `S^1`: `ringReflectionGroup` permutes the projected basis vectors
    `P(e_k) ∈ H_0` (symmetric group `S_N`). -/
private lemma ring_finite_of_equal_masses {N : ℕ} (hN : 3 ≤ N) (M : MassTuple N)
    (heq : MassProportional (fun _ => (1 : ℝ)) M.m) :
    Set.Finite (ringReflectionGroup (by omega) M : Set (OrthGroup (RelativeHyperplane M))) := by
  rcases heq with ⟨c, hc, hMc⟩
  have hM : ∀ k : Fin N, M.m k = c := fun k => by simpa using hMc k
  have hNne : (N : ℝ) ≠ 0 := by positivity
  let ones : EuclideanVec N := WithLp.toLp 2 (fun _ : Fin N => (1 : ℝ))
  let uAmb : Fin N → EuclideanVec N := fun k => stdBasisVec k - (1 / (N : ℝ)) • ones
  have huMem : ∀ k : Fin N, uAmb k ∈ RelativeHyperplane M := by
    intro k
    rw [RelativeHyperplane, Submodule.mem_orthogonal_singleton_iff_inner_right]
    dsimp only [uAmb]
    rw [inner_sub_right, inner_smul_right, inner_stdBasisVec_right, PiLp.inner_apply]
    simp only [ones, hM, RCLike.inner_apply, conj_trivial, one_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    change Real.sqrt c - 1 / (N : ℝ) * ((N : ℝ) * Real.sqrt c) = 0
    field_simp
    ring
  let u : Fin N → RelativeHyperplane M := fun k => ⟨uAmb k, huMem k⟩
  have hF_fin : (Set.range u).Finite := Set.finite_range u
  have hF_span : Submodule.span ℝ (Set.range u) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx_sum : ∑ k : Fin N, x.1 k = 0 := by
      have h0 := (Submodule.mem_orthogonal_singleton_iff_inner_right).mp x.2
      rw [PiLp.inner_apply] at h0
      have h0' : ∑ k : Fin N, x.1 k * Real.sqrt c = 0 := by
        simpa [hM, RCLike.inner_apply, conj_trivial] using h0
      rw [← Finset.sum_mul] at h0'
      exact (mul_eq_zero.mp h0').resolve_right (ne_of_gt (Real.sqrt_pos.mpr hc))
    have hx_eq : x = ∑ k : Fin N, x.1 k • u k := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      ext j
      have hsum : (∑ k : Fin N, (x.1 k • u k).1) j =
          ∑ k : Fin N, x.1 k * (stdBasisVec k j - 1 / (N : ℝ)) := by
        simp [u, uAmb, ones]
      rw [hsum]
      simp only [stdBasisVec_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        hx_sum, zero_mul, sub_zero]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Ne.symm hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hx_eq]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  refine finite_of_preserves_spanning_finite_set _ hF_fin hF_span ?_
  rintro _ ⟨j, rfl⟩ _ ⟨k, rfl⟩
  have hjne : j ≠ finNext (by omega) j := by
    intro h
    have hv := congr_arg Fin.val h
    rw [finNext_val (by omega)] at hv
    by_cases hlt : j.val + 1 < N
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have : j.val + 1 = N := by omega
      rw [this, Nat.mod_self] at hv; omega
  have hsqrt2 : Real.sqrt (c + c) = Real.sqrt 2 * Real.sqrt c := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
  have hsc : Real.sqrt c ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hc)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hinn_ones : ⟪ringNormalAmbient (by omega) M j, ones⟫_ℝ = 0 := by
    rw [ringNormalAmbient_eq_finNext (by omega) M j, hM j, hM (finNext (by omega) j)]
    simp only [inner_smul_left, inner_add_left, RCLike.conj_to_real, inner_stdBasisVec_left]
    change (Real.sqrt (c + c))⁻¹ * (-Real.sqrt c * 1 + Real.sqrt c * 1) = 0
    ring
  have hinn : ∀ m : Fin N, ⟪ringNormalSub (by omega) M j, u m⟫_ℝ =
      (Real.sqrt 2)⁻¹ * ((if finNext (by omega) j = m then 1 else 0) -
        (if j = m then 1 else 0)) := by
    intro m
    change ⟪ringNormalAmbient (by omega) M j, uAmb m⟫_ℝ = _
    dsimp only [uAmb]
    rw [inner_sub_right, inner_smul_right, hinn_ones, mul_zero, sub_zero,
      ringNormalAmbient_eq_finNext (by omega) M j, hM j, hM (finNext (by omega) j), hsqrt2]
    simp only [inner_smul_left, inner_add_left, RCLike.conj_to_real, inner_stdBasisVec_stdBasisVec]
    field_simp
    ring
  by_cases hjk : j = k
  · subst hjk
    refine ⟨finNext (by omega) j, ?_⟩
    apply Subtype.ext
    rw [reflOrth_apply, hinn j]
    simp only [hjne.symm, ↓reduceIte, zero_sub, Submodule.coe_sub, SetLike.val_smul]
    change uAmb (finNext (by omega) j) = uAmb j - (2 * ((Real.sqrt 2)⁻¹ * -1)) • ringNormalAmbient (by omega) M j
    dsimp only [uAmb]
    rw [ringNormalAmbient_eq_finNext (by omega) M j, hM j, hM (finNext (by omega) j), hsqrt2]
    have hc1 : 2 * ((Real.sqrt 2)⁻¹ * -1) * (Real.sqrt 2 * Real.sqrt c)⁻¹ * -Real.sqrt c = 1 := by
      field_simp; nlinarith
    have hc2 : 2 * ((Real.sqrt 2)⁻¹ * -1) * (Real.sqrt 2 * Real.sqrt c)⁻¹ * Real.sqrt c = -1 := by
      field_simp; nlinarith
    rw [smul_smul, smul_add, smul_smul, smul_smul, hc1, hc2]
    module
  · by_cases hj1k : finNext (by omega) j = k
    · subst hj1k
      refine ⟨j, ?_⟩
      apply Subtype.ext
      rw [reflOrth_apply, hinn (finNext (by omega) j)]
      simp only [hjne, ↓reduceIte, sub_zero, Submodule.coe_sub, SetLike.val_smul]
      change uAmb j = uAmb (finNext (by omega) j) - (2 * ((Real.sqrt 2)⁻¹ * 1)) • ringNormalAmbient (by omega) M j
      dsimp only [uAmb]
      rw [ringNormalAmbient_eq_finNext (by omega) M j, hM j, hM (finNext (by omega) j), hsqrt2]
      have hc1 : 2 * ((Real.sqrt 2)⁻¹ * 1) * (Real.sqrt 2 * Real.sqrt c)⁻¹ * -Real.sqrt c = -1 := by
        field_simp; nlinarith
      have hc2 : 2 * ((Real.sqrt 2)⁻¹ * 1) * (Real.sqrt 2 * Real.sqrt c)⁻¹ * Real.sqrt c = 1 := by
        field_simp; nlinarith
      rw [smul_smul, smul_add, smul_smul, smul_smul, hc1, hc2]
      module
    · refine ⟨k, ?_⟩
      apply Subtype.ext
      rw [reflOrth_apply, hinn k]
      simp [hjk, hj1k]

/-- General helper for ring necessity at `N ≥ 4`: embed `ringNormalSub` into a finite spanning
    reflection-closed root system `F ⊂ ℝ^{N - 1}` with matching Gram matrix. -/
private lemma ring_finite_of_root_cycle {N : ℕ} (hN : 4 ≤ N) (M : MassTuple N)
    {F : Set (EuclideanVec (N - 1))} (hF : F.Finite) (hspan : Submodule.span ℝ F = ⊤)
    (hclosed : ∀ r ∈ F, ∀ hr : ‖r‖ = 1, ∀ x ∈ F, orthApply (reflOrth r hr) x ∈ F)
    (r : Fin N → EuclideanVec (N - 1))
    (hr_mem : ∀ k : Fin N, r k ∈ F)
    (hgram : ∀ j k : Fin N,
      ⟪ringNormalSub (by omega) M j, ringNormalSub (by omega) M k⟫_ℝ = ⟪r j, r k⟫_ℝ) :
    Set.Finite (ringReflectionGroup (by omega) M : Set (OrthGroup (RelativeHyperplane M))) := by
  obtain ⟨T, hT⟩ := linearIsometryEquivOfGramEq
    (finrank_relativeHyperplane (by omega) M)
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := N - 1))
    (fun i : Fin (N - 1) => ringNormalSub (by omega) M ⟨i.val, by omega⟩)
    (ringNormalSub_first_span (by omega) M)
    (fun i : Fin (N - 1) => r ⟨i.val, by omega⟩)
    (fun i j => hgram ⟨i.val, by omega⟩ ⟨j.val, by omega⟩)
  have hTlast : T (ringNormalSub (by omega) M ⟨N - 1, by omega⟩) = r ⟨N - 1, by omega⟩ :=
    linearIsometryEquiv_eq_on_extra T
      (fun i : Fin (N - 1) => ringNormalSub (by omega) M ⟨i.val, by omega⟩)
      (ringNormalSub_first_span (by omega) M)
      (fun i : Fin (N - 1) => r ⟨i.val, by omega⟩) hT
      (ringNormalSub (by omega) M ⟨N - 1, by omega⟩) (r ⟨N - 1, by omega⟩)
      (fun i => hgram ⟨N - 1, by omega⟩ ⟨i.val, by omega⟩)
  refine finite_of_linearIsometryEquiv_into_closed_finite_set T _ hF hspan hclosed ?_
  rintro _ ⟨k, rfl⟩
  by_cases hlt : k.val < N - 1
  · have hk : k = ⟨(⟨k.val, hlt⟩ : Fin (N - 1)).val, by omega⟩ := by ext; rfl
    rw [hk, hT ⟨k.val, hlt⟩]
    exact hr_mem _
  · have hkval : k.val = N - 1 := by have := k.isLt; omega
    have hk : k = ⟨N - 1, by omega⟩ := Fin.ext hkval
    rw [hk, hTlast]
    exact hr_mem _

/-- `H_3` necessity on the ring (`N = 4`, cyclic orbit of `(1, φ^3, φ^3, φ^3)`). -/
private lemma ring_N4_finite_of_h3 (M : MassTuple 4)
    (hcyc : MassCyclicProportional ![1, goldenPhi ^ 3, goldenPhi ^ 3, goldenPhi ^ 3] M.m) :
    Set.Finite (ringReflectionGroup (by omega) M : Set (OrthGroup (RelativeHyperplane M))) := by
  rcases hcyc with ⟨shift, c, hc, hMc⟩
  let m0 : Fin 4 → ℝ := ![1, goldenPhi ^ 3, goldenPhi ^ 3, goldenPhi ^ 3]
  have hm0_pos : ∀ k : Fin 4, 0 < m0 k := by
    intro k; fin_cases k <;> simp [m0, Fin.isValue, goldenPhi_pos]
  have hrat1 : ∀ j k : Fin 4, M.m j / (M.m j + M.m k) = m0 (j + shift) / (m0 (j + shift) + m0 (k + shift)) :=
    fun j k => by rw [hMc j, hMc k, ← mul_add, mul_div_mul_left _ _ (ne_of_gt hc)]
  have hrat2 : ∀ j k : Fin 4, M.m k / (M.m j + M.m k) = m0 (k + shift) / (m0 (j + shift) + m0 (k + shift)) :=
    fun j k => by rw [hMc j, hMc k, ← mul_add, mul_div_mul_left _ _ (ne_of_gt hc)]
  let r1 : Vec3 := (z4, z0, z0)
  let r2 : Vec3 := (-zPhi2, -zInvPhi2, -z2)
  let r3 : Vec3 := (z0, z4, z0)
  let r4 : Vec3 := (-zInvPhi2, -z2, zPhi2)
  let rBase : Fin 4 → Vec3 := ![r2, r3, r4, r1]
  have hrBase_mem : ∀ k : Fin 4, rBase k ∈ h3RootsList := by
    intro k; refine isH3Root4_imp_mem _ ?_; fin_cases k <;> decide
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_gt : (2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hadj_dot : ∀ a : Fin 4, dot3 (rBase a) (rBase (finNext (by omega) a)) =
      match a with
      | ⟨0, _⟩ => -(Z5.scale 4 HVal.minus.s4)
      | ⟨1, _⟩ => -(Z5.scale 4 HVal.zero.s4)
      | ⟨2, _⟩ => -(Z5.scale 4 HVal.minus.s4)
      | ⟨3, _⟩ => -(Z5.scale 4 HVal.plus.s4) := by
    intro a; fin_cases a <;> decide
  have hadj_base : ∀ a : Fin 4,
      -Real.sqrt ((m0 a / (m0 a + m0 (finNext (by omega) a))) *
        (m0 (finNext (by omega) (finNext (by omega) a)) /
          (m0 (finNext (by omega) a) + m0 (finNext (by omega) (finNext (by omega) a))))) =
        ⟪h3VecToReal (rBase a), h3VecToReal (rBase (finNext (by omega) a))⟫_ℝ := by
    intro a
    have hprod_pos : 0 < (m0 a / (m0 a + m0 (finNext (by omega) a))) *
        (m0 (finNext (by omega) (finNext (by omega) a)) /
          (m0 (finNext (by omega) a) + m0 (finNext (by omega) (finNext (by omega) a)))) :=
      mul_pos (div_pos (hm0_pos _) (add_pos (hm0_pos _) (hm0_pos _)))
        (div_pos (hm0_pos _) (add_pos (hm0_pos _) (hm0_pos _)))
    refine eq_of_sq_eq_of_neg (neg_neg_of_pos (Real.sqrt_pos.mpr hprod_pos)) ?_ ?_
    · rw [inner_h3VecToReal, hadj_dot a]
      fin_cases a
      · dsimp only; rw [z5ToReal_neg, z5ToReal_scale, hval_s4_toReal]; norm_num; linarith only [hs5_gt]
      · dsimp only; rw [z5ToReal_neg, z5ToReal_scale, hval_s4_toReal]; norm_num
      · dsimp only; rw [z5ToReal_neg, z5ToReal_scale, hval_s4_toReal]; norm_num; linarith only [hs5_gt]
      · dsimp only; rw [z5ToReal_neg, z5ToReal_scale, hval_s4_toReal]; norm_num; linarith only [hs5_gt]
    · rw [neg_sq, Real.sq_sqrt (le_of_lt hprod_pos), inner_h3VecToReal, hadj_dot a]
      have hs5_3 : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by rw [pow_succ, hs5]
      have hs5_4 : Real.sqrt 5 ^ 4 = 25 := by
        rw [pow_succ, hs5_3]; nlinarith only [hs5]
      have hphi3 : goldenPhi ^ 3 = 2 + Real.sqrt 5 := by
        unfold goldenPhi; ring_nf; simp only [hs5, hs5_3]; ring
      fin_cases a
      · dsimp only
        rw [z5ToReal_neg, z5ToReal_scale, hval_s4_toReal, div_mul_div_comm,
          div_eq_iff (ne_of_gt (by simp [m0, finNext, hphi3, Fin.isValue]; nlinarith only [hs5_gt]))]
        simp [m0, finNext, hphi3, Fin.isValue]; ring_nf; rw [hs5_4, hs5_3, hs5]; ring
      · dsimp only
        rw [z5ToReal_neg, z5ToReal_scale, hval_s4_toReal, div_mul_div_comm,
          div_eq_iff (ne_of_gt (by simp [m0, finNext, hphi3, Fin.isValue]; nlinarith only [hs5_gt]))]
        simp [m0, finNext, hphi3, Fin.isValue]; ring
      · dsimp only
        rw [z5ToReal_neg, z5ToReal_scale, hval_s4_toReal, div_mul_div_comm,
          div_eq_iff (ne_of_gt (by simp [m0, finNext, hphi3, Fin.isValue]; nlinarith only [hs5_gt]))]
        simp [m0, finNext, hphi3, Fin.isValue]; ring_nf; rw [hs5_4, hs5_3, hs5]; ring
      · dsimp only
        rw [z5ToReal_neg, z5ToReal_scale, hval_s4_toReal, div_mul_div_comm,
          div_eq_iff (ne_of_gt (by simp [m0, finNext, hphi3, Fin.isValue]; nlinarith only [hs5_gt]))]
        simp [m0, finNext, hphi3, Fin.isValue]; ring_nf; rw [hs5_4, hs5_3, hs5]; ring
  refine ring_finite_of_root_cycle (by omega) M H3UnitRoots_finite H3UnitRoots_span
    H3UnitRoots_refl_closed (fun k => h3VecToReal (rBase (k + shift)))
    (fun k => ⟨rBase (k + shift), hrBase_mem (k + shift), rfl⟩) ?_
  intro j k
  by_cases hjk : j = k
  · subst hjk
    rw [real_inner_self_eq_norm_sq]
    change ‖ringNormalAmbient (by omega) M j‖ ^ 2 = _
    rw [ringNormalAmbient_norm (by omega) M j, one_pow, inner_h3VecToReal]
    have hd : dot3 (rBase (j + shift)) (rBase (j + shift)) = Z5.ofInt 16 := by
      generalize j + shift = a; fin_cases a <;> decide
    rw [hd, z5ToReal_ofInt]; norm_num
  · by_cases h1 : finNext (by omega) j = k
    · subst h1
      rw [ringNormalSub_inner_adj (by omega) M j, hrat1, hrat2]
      have hsh1 : finNext (by omega) j + shift = finNext (by omega) (j + shift) := by
        simp only [finNext]; abel
      have hsh2 : finNext (by omega) (finNext (by omega) j) + shift =
          finNext (by omega) (finNext (by omega) (j + shift)) := by
        simp only [finNext]; abel
      rw [hsh1, hsh2]
      exact hadj_base (j + shift)
    · by_cases h2 : finNext (by omega) k = j
      · subst h2
        rw [real_inner_comm, real_inner_comm (h3VecToReal (rBase (k + shift))),
          ringNormalSub_inner_adj (by omega) M k, hrat1, hrat2]
        have hsh1 : finNext (by omega) k + shift = finNext (by omega) (k + shift) := by
          simp only [finNext]; abel
        have hsh2 : finNext (by omega) (finNext (by omega) k) + shift =
            finNext (by omega) (finNext (by omega) (k + shift)) := by
          simp only [finNext]; abel
        rw [hsh1, hsh2]
        exact hadj_base (k + shift)
      · rw [ringNormalSub_inner_nonadj (by omega) M j k hjk h1 h2, inner_h3VecToReal]
        have hne1 : j + shift ≠ k + shift := fun h => hjk (add_right_cancel h)
        have hne2 : finNext (by omega) (j + shift) ≠ k + shift := by
          intro h; apply h1; apply add_right_cancel (b := shift)
          simpa only [finNext, add_right_comm] using h
        have hne3 : finNext (by omega) (k + shift) ≠ j + shift := by
          intro h; apply h2; apply add_right_cancel (b := shift)
          simpa only [finNext, add_right_comm] using h
        have hd : dot3 (rBase (j + shift)) (rBase (k + shift)) = z0 := by
          generalize j + shift = a at hne1 hne2 hne3 ⊢
          generalize k + shift = b at hne1 hne2 hne3 ⊢
          fin_cases a <;> fin_cases b <;> simp_all [finNext] <;> decide
        rw [hd]; simp [z0, z5ToReal]

/-- `H_4` necessity on the ring (`N = 5`, cyclic orbit of `(1, φ^3, φ^3, φ^3, φ^3)`). -/
private lemma ring_N5_finite_of_h4 (M : MassTuple 5)
    (hcyc : MassCyclicProportional
      ![1, goldenPhi ^ 3, goldenPhi ^ 3, goldenPhi ^ 3, goldenPhi ^ 3] M.m) :
    Set.Finite (ringReflectionGroup (by omega) M : Set (OrthGroup (RelativeHyperplane M))) := by
  rcases hcyc with ⟨shift, c, hc, hMc⟩
  let m0 : Fin 5 → ℝ := ![1, goldenPhi ^ 3, goldenPhi ^ 3, goldenPhi ^ 3, goldenPhi ^ 3]
  have hm0_pos : ∀ k : Fin 5, 0 < m0 k := by
    intro k; fin_cases k <;> simp [m0, Fin.isValue, goldenPhi_pos]
  have hrat1 : ∀ j k : Fin 5, M.m j / (M.m j + M.m k) = m0 (j + shift) / (m0 (j + shift) + m0 (k + shift)) :=
    fun j k => by rw [hMc j, hMc k, ← mul_add, mul_div_mul_left _ _ (ne_of_gt hc)]
  have hrat2 : ∀ j k : Fin 5, M.m k / (M.m j + M.m k) = m0 (k + shift) / (m0 (j + shift) + m0 (k + shift)) :=
    fun j k => by rw [hMc j, hMc k, ← mul_add, mul_div_mul_left _ _ (ne_of_gt hc)]
  let r1 : Vec4 := (z4, z0, z0, z0)
  let r2 : Vec4 := (-zPhi2, -z2, -zInvPhi2, z0)
  let r3 : Vec4 := (z0, z0, z4, z0)
  let r4 : Vec4 := (z0, zInvPhi2, -z2, -zPhi2)
  let r5 : Vec4 := (-zInvPhi2, z2, z0, zPhi2)
  let rBase : Fin 5 → Vec4 := ![r2, r3, r4, r5, r1]
  have hrBase_mem : ∀ k : Fin 5, rBase k ∈ h4RootsList := by
    intro k; refine isH4Root4_imp_mem _ ?_; fin_cases k <;> decide
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_gt : (2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hadj_dot : ∀ a : Fin 5, dot4 (rBase a) (rBase (finNext (by omega) a)) =
      match a with
      | ⟨0, _⟩ => -(Z5.scale 4 HVal.minus.s4)
      | ⟨1, _⟩ => -(Z5.scale 4 HVal.zero.s4)
      | ⟨2, _⟩ => -(Z5.scale 4 HVal.zero.s4)
      | ⟨3, _⟩ => -(Z5.scale 4 HVal.minus.s4)
      | ⟨4, _⟩ => -(Z5.scale 4 HVal.plus.s4) := by
    intro a; fin_cases a <;> decide
  have hadj_base : ∀ a : Fin 5,
      -Real.sqrt ((m0 a / (m0 a + m0 (finNext (by omega) a))) *
        (m0 (finNext (by omega) (finNext (by omega) a)) /
          (m0 (finNext (by omega) a) + m0 (finNext (by omega) (finNext (by omega) a))))) =
        ⟪h4VecToReal (rBase a), h4VecToReal (rBase (finNext (by omega) a))⟫_ℝ := by
    intro a
    have hprod_pos : 0 < (m0 a / (m0 a + m0 (finNext (by omega) a))) *
        (m0 (finNext (by omega) (finNext (by omega) a)) /
          (m0 (finNext (by omega) a) + m0 (finNext (by omega) (finNext (by omega) a)))) :=
      mul_pos (div_pos (hm0_pos _) (add_pos (hm0_pos _) (hm0_pos _)))
        (div_pos (hm0_pos _) (add_pos (hm0_pos _) (hm0_pos _)))
    refine eq_of_sq_eq_of_neg (neg_neg_of_pos (Real.sqrt_pos.mpr hprod_pos)) ?_ ?_
    · rw [inner_h4VecToReal, hadj_dot a]
      fin_cases a
      · dsimp only; rw [z5ToReal_neg, z5ToReal_scale, hval_s4_toReal]; norm_num; linarith only [hs5_gt]
      · dsimp only; rw [z5ToReal_neg, z5ToReal_scale, hval_s4_toReal]; norm_num
      · dsimp only; rw [z5ToReal_neg, z5ToReal_scale, hval_s4_toReal]; norm_num
      · dsimp only; rw [z5ToReal_neg, z5ToReal_scale, hval_s4_toReal]; norm_num; linarith only [hs5_gt]
      · dsimp only; rw [z5ToReal_neg, z5ToReal_scale, hval_s4_toReal]; norm_num; linarith only [hs5_gt]
    · rw [neg_sq, Real.sq_sqrt (le_of_lt hprod_pos), inner_h4VecToReal, hadj_dot a]
      have hs5_3 : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by rw [pow_succ, hs5]
      have hs5_4 : Real.sqrt 5 ^ 4 = 25 := by
        rw [pow_succ, hs5_3]; nlinarith only [hs5]
      have hphi3 : goldenPhi ^ 3 = 2 + Real.sqrt 5 := by
        unfold goldenPhi; ring_nf; simp only [hs5, hs5_3]; ring
      fin_cases a
      · dsimp only
        rw [z5ToReal_neg, z5ToReal_scale, hval_s4_toReal, div_mul_div_comm,
          div_eq_iff (ne_of_gt (by simp [m0, finNext, hphi3, Fin.isValue]; nlinarith only [hs5_gt]))]
        simp [m0, finNext, hphi3, Fin.isValue]; ring_nf; rw [hs5_4, hs5_3, hs5]; ring
      · dsimp only
        rw [z5ToReal_neg, z5ToReal_scale, hval_s4_toReal, div_mul_div_comm,
          div_eq_iff (ne_of_gt (by simp [m0, finNext, hphi3, Fin.isValue]; nlinarith only [hs5_gt]))]
        simp [m0, finNext, hphi3, Fin.isValue]; ring
      · dsimp only
        rw [z5ToReal_neg, z5ToReal_scale, hval_s4_toReal, div_mul_div_comm,
          div_eq_iff (ne_of_gt (by simp [m0, finNext, hphi3, Fin.isValue]; nlinarith only [hs5_gt]))]
        simp [m0, finNext, hphi3, Fin.isValue]; ring
      · dsimp only
        rw [z5ToReal_neg, z5ToReal_scale, hval_s4_toReal, div_mul_div_comm,
          div_eq_iff (ne_of_gt (by simp [m0, finNext, hphi3, Fin.isValue]; nlinarith only [hs5_gt]))]
        simp [m0, finNext, hphi3, Fin.isValue]; ring_nf; rw [hs5_4, hs5_3, hs5]; ring
      · dsimp only
        rw [z5ToReal_neg, z5ToReal_scale, hval_s4_toReal, div_mul_div_comm,
          div_eq_iff (ne_of_gt (by simp [m0, finNext, hphi3, Fin.isValue]; nlinarith only [hs5_gt]))]
        simp [m0, finNext, hphi3, Fin.isValue]; ring_nf; rw [hs5_4, hs5_3, hs5]; ring
  refine ring_finite_of_root_cycle (by omega) M H4UnitRoots_finite H4UnitRoots_span
    H4UnitRoots_refl_closed (fun k => h4VecToReal (rBase (k + shift)))
    (fun k => ⟨rBase (k + shift), hrBase_mem (k + shift), rfl⟩) ?_
  intro j k
  by_cases hjk : j = k
  · subst hjk
    rw [real_inner_self_eq_norm_sq]
    change ‖ringNormalAmbient (by omega) M j‖ ^ 2 = _
    rw [ringNormalAmbient_norm (by omega) M j, one_pow, inner_h4VecToReal]
    have hd : dot4 (rBase (j + shift)) (rBase (j + shift)) = Z5.ofInt 16 := by
      generalize j + shift = a; fin_cases a <;> decide
    rw [hd, z5ToReal_ofInt]; norm_num
  · by_cases h1 : finNext (by omega) j = k
    · subst h1
      rw [ringNormalSub_inner_adj (by omega) M j, hrat1, hrat2]
      have hsh1 : finNext (by omega) j + shift = finNext (by omega) (j + shift) := by
        simp only [finNext]; abel
      have hsh2 : finNext (by omega) (finNext (by omega) j) + shift =
          finNext (by omega) (finNext (by omega) (j + shift)) := by
        simp only [finNext]; abel
      rw [hsh1, hsh2]
      exact hadj_base (j + shift)
    · by_cases h2 : finNext (by omega) k = j
      · subst h2
        rw [real_inner_comm, real_inner_comm (h4VecToReal (rBase (k + shift))),
          ringNormalSub_inner_adj (by omega) M k, hrat1, hrat2]
        have hsh1 : finNext (by omega) k + shift = finNext (by omega) (k + shift) := by
          simp only [finNext]; abel
        have hsh2 : finNext (by omega) (finNext (by omega) k) + shift =
            finNext (by omega) (finNext (by omega) (k + shift)) := by
          simp only [finNext]; abel
        rw [hsh1, hsh2]
        exact hadj_base (k + shift)
      · rw [ringNormalSub_inner_nonadj (by omega) M j k hjk h1 h2, inner_h4VecToReal]
        have hne1 : j + shift ≠ k + shift := fun h => hjk (add_right_cancel h)
        have hne2 : finNext (by omega) (j + shift) ≠ k + shift := by
          intro h; apply h1; apply add_right_cancel (b := shift)
          simpa only [finNext, add_right_comm] using h
        have hne3 : finNext (by omega) (k + shift) ≠ j + shift := by
          intro h; apply h2; apply add_right_cancel (b := shift)
          simpa only [finNext, add_right_comm] using h
        have hd : dot4 (rBase (j + shift)) (rBase (k + shift)) = z0 := by
          generalize j + shift = a at hne1 hne2 hne3 ⊢
          generalize k + shift = b at hne1 hne2 hne3 ⊢
          fin_cases a <;> fin_cases b <;> simp_all [finNext] <;> decide
        rw [hd]; simp [z0, z5ToReal]

/-- **Necessity of Theorem 1.6:** every exceptional mass tuple on `S^1` yields a finite
    reflection group. -/
private lemma ring_finite_of_exceptional {N : ℕ} (hN : 4 ≤ N) (M : MassTuple N)
    (hexc : IsExceptionalRingMass N M.m) :
    Set.Finite (ringReflectionGroup (by omega) M : Set (OrthGroup (RelativeHyperplane M))) := by
  rcases hexc with heq | ⟨h4, hcyc⟩ | ⟨h5, hcyc⟩
  · exact ring_finite_of_equal_masses (by omega) M heq
  · subst h4; exact ring_N4_finite_of_h3 M hcyc
  · subst h5; exact ring_N5_finite_of_h4 M hcyc

private lemma prod_le_prod_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f g : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hps : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hih := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hih hps (le_trans hfa hga)

private lemma prod_lt_prod_of_pos {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f g : ι → ℝ) (hf : ∀ i ∈ s, 0 < f i) (hfg : ∀ i ∈ s, f i ≤ g i)
    {k₀ : ι} (hk₀ : k₀ ∈ s) (hlt : f k₀ < g k₀) :
    ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  rw [← Finset.mul_prod_erase s f hk₀, ← Finset.mul_prod_erase s g hk₀]
  have h1 : ∏ i ∈ s.erase k₀, f i ≤ ∏ i ∈ s.erase k₀, g i :=
    prod_le_prod_nonneg (s.erase k₀) f g
      (fun i hi => le_of_lt (hf i (Finset.mem_of_mem_erase hi)))
      (fun i hi => hfg i (Finset.mem_of_mem_erase hi))
  have hpos : 0 < ∏ i ∈ s.erase k₀, f i :=
    Finset.prod_pos fun i hi => hf i (Finset.mem_of_mem_erase hi)
  have hgpos : 0 < g k₀ := lt_trans (hf k₀ hk₀) hlt
  calc f k₀ * ∏ i ∈ s.erase k₀, f i
      < g k₀ * ∏ i ∈ s.erase k₀, f i := mul_lt_mul_of_pos_right hlt hpos
    _ ≤ g k₀ * ∏ i ∈ s.erase k₀, g i := mul_le_mul_of_nonneg_left h1 (le_of_lt hgpos)

/-- AM-GM equal-masses lemma on the ring: if every cyclic adjacent squared cosine `c_k^2 ≥ 1/4`,
    then all masses are equal. -/
private lemma ring_equal_masses_of_c2_ge_quarter {N : ℕ} (hN : 3 ≤ N) (M : MassTuple N)
    (hge : ∀ k : Fin N,
      (1 : ℝ) / 4 ≤ ⟪ringNormalSub (by omega) M k,
        ringNormalSub (by omega) M (finNext (by omega) k)⟫_ℝ ^ 2) :
    MassProportional (fun _ => (1 : ℝ)) M.m := by
  have _ : NeZero N := ⟨by omega⟩
  let p : Fin N → ℝ := fun k => M.m k / (M.m k + M.m (finNext (by omega) k))
  have hp_pos : ∀ k : Fin N, 0 < p k := fun k =>
    div_pos (M.pos _) (add_pos (M.pos _) (M.pos _))
  have hp_lt1 : ∀ k : Fin N, p k < 1 := fun k => by
    dsimp [p]; rw [div_lt_one (add_pos (M.pos _) (M.pos _))]; linarith [M.pos (finNext (by omega) k)]
  have hp_sub : ∀ k : Fin N, 1 - p k =
      M.m (finNext (by omega) k) / (M.m k + M.m (finNext (by omega) k)) := fun k => by
    dsimp [p]
    have hpos : M.m k + M.m (finNext (by omega) k) ≠ 0 := ne_of_gt (add_pos (M.pos _) (M.pos _))
    field_simp; ring
  have hc2 : ∀ k : Fin N,
      ⟪ringNormalSub (by omega) M k, ringNormalSub (by omega) M (finNext (by omega) k)⟫_ℝ ^ 2 =
        p k * (1 - p (finNext (by omega) k)) := fun k => by
    rw [ringNormalSub_inner_adj hN M k, neg_sq,
      Real.sq_sqrt (mul_nonneg
        (div_nonneg (le_of_lt (M.pos _)) (le_of_lt (add_pos (M.pos _) (M.pos _))))
        (div_nonneg (le_of_lt (M.pos _)) (le_of_lt (add_pos (M.pos _) (M.pos _))))), hp_sub]
  have hprod_eq : ∏ k : Fin N, (p k * (1 - p (finNext (by omega) k))) =
      ∏ k : Fin N, (p k * (1 - p k)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    congr 1
    exact Equiv.prod_comp (Equiv.addRight (⟨1, by omega⟩ : Fin N)) (fun k => 1 - p k)
  have hprod_ge : ∏ _k : Fin N, ((1 : ℝ) / 4) ≤ ∏ k : Fin N, (p k * (1 - p k)) := by
    rw [← hprod_eq]
    refine prod_le_prod_nonneg Finset.univ _ _ (fun _ _ => by norm_num) (fun k _ => ?_)
    rw [← hc2 k]
    exact hge k
  have hp_half : ∀ k : Fin N, p k = 1 / 2 := by
    intro k₀
    by_contra hne
    have hlt_k0 : p k₀ * (1 - p k₀) < 1 / 4 := by
      have hsq : 0 < (p k₀ - 1 / 2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
      nlinarith
    have hprod_lt : ∏ k : Fin N, (p k * (1 - p k)) < ∏ _k : Fin N, ((1 : ℝ) / 4) :=
      prod_lt_prod_of_pos Finset.univ _ _
        (fun k _ => mul_pos (hp_pos k) (by linarith [hp_lt1 k]))
        (fun k _ => by nlinarith [sq_nonneg (p k - 1 / 2)])
        (Finset.mem_univ k₀) hlt_k0
    linarith
  have hM_step : ∀ k : Fin N, M.m (finNext (by omega) k) = M.m k := by
    intro k
    have hpk := hp_half k
    have := mass_next_of_p (M.pos k) (M.pos (finNext (by omega) k)) (by norm_num) hpk
    linarith
  have hM_eq : ∀ k : ℕ, ∀ hk : k < N, M.m ⟨k, hk⟩ = M.m ⟨0, by omega⟩ := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have h1 : finNext (by omega) (⟨k, by omega⟩ : Fin N) = ⟨k + 1, hk⟩ := by
        ext; rw [finNext_val (by omega)]; exact Nat.mod_eq_of_lt hk
      rw [← h1, hM_step, ih (by omega)]
  refine ⟨M.m ⟨0, by omega⟩, M.pos _, fun k => ?_⟩
  simpa using hM_eq k.val k.isLt

/-- Positive null-vector equations and exact mass-recovery formula on the ring `S^1`. -/
private lemma ring_null_vector_system {N : ℕ} (hN : 4 ≤ N) (M : MassTuple N) :
    let v : Fin N → ℝ := fun k =>
      Real.sqrt (M.m k + M.m (finNext (by omega) k)) /
        (Real.sqrt (M.m k) * Real.sqrt (M.m (finNext (by omega) k)))
    let c : Fin N → ℝ := fun k =>
      -⟪ringNormalSub (by omega) M k, ringNormalSub (by omega) M (finNext (by omega) k)⟫_ℝ
    (∀ k : Fin N, 0 < v k) ∧
    (∀ k : Fin N, c k * v k * v (finNext (by omega) k) = (M.m (finNext (by omega) k))⁻¹) ∧
    (∀ j : Fin N,
      v (finNext (by omega) j) - c (finNext (by omega) j) * v (finNext (by omega) (finNext (by omega) j)) -
        c j * v j = 0) := by
  intro v c
  have _ : NeZero N := ⟨by omega⟩
  have hv_pos : ∀ k : Fin N, 0 < v k := fun k =>
    div_pos (Real.sqrt_pos.mpr (add_pos (M.pos _) (M.pos _)))
      (mul_pos (Real.sqrt_pos.mpr (M.pos _)) (Real.sqrt_pos.mpr (M.pos _)))
  have hrec : ∀ k : Fin N, c k * v k * v (finNext (by omega) k) = (M.m (finNext (by omega) k))⁻¹ := by
    intro k
    dsimp only [c, v]
    rw [ringNormalSub_inner_adj (by omega) M k, neg_neg,
      Real.sqrt_mul (div_nonneg (le_of_lt (M.pos _)) (le_of_lt (add_pos (M.pos _) (M.pos _)))),
      Real.sqrt_div (le_of_lt (M.pos _)), Real.sqrt_div (le_of_lt (M.pos _))]
    have hs1 : Real.sqrt (M.m k) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (M.pos _))
    have hs2 : Real.sqrt (M.m (finNext (by omega) k)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (M.pos _))
    have hs3 : Real.sqrt (M.m (finNext (by omega) (finNext (by omega) k))) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (M.pos _))
    have hs12 : Real.sqrt (M.m k + M.m (finNext (by omega) k)) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (add_pos (M.pos _) (M.pos _)))
    have hs23 : Real.sqrt (M.m (finNext (by omega) k) + M.m (finNext (by omega) (finNext (by omega) k))) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (add_pos (M.pos _) (M.pos _)))
    have hsq2 : Real.sqrt (M.m (finNext (by omega) k)) ^ 2 = M.m (finNext (by omega) k) :=
      Real.sq_sqrt (le_of_lt (M.pos _))
    have hm2_ne : M.m (finNext (by omega) k) ≠ 0 := ne_of_gt (M.pos _)
    field_simp
    rw [hsq2]
  have hsum_zero : ∑ k : Fin N, v k • ringNormalAmbient (by omega) M k = 0 := by
    have hterm : ∀ k : Fin N, v k • ringNormalAmbient (by omega) M k =
        (Real.sqrt (M.m (finNext (by omega) k)))⁻¹ • stdBasisVec (finNext (by omega) k) -
        (Real.sqrt (M.m k))⁻¹ • stdBasisVec k := by
      intro k
      dsimp only [v]
      rw [ringNormalAmbient_eq_finNext (by omega) M k, smul_smul, smul_add, smul_smul, smul_smul]
      have hs1 : Real.sqrt (M.m k) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (M.pos _))
      have hs2 : Real.sqrt (M.m (finNext (by omega) k)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (M.pos _))
      have hs12 : Real.sqrt (M.m k + M.m (finNext (by omega) k)) ≠ 0 :=
        ne_of_gt (Real.sqrt_pos.mpr (add_pos (M.pos _) (M.pos _)))
      have hc1 : Real.sqrt (M.m k + M.m (finNext (by omega) k)) /
          (Real.sqrt (M.m k) * Real.sqrt (M.m (finNext (by omega) k))) *
          (Real.sqrt (M.m k + M.m (finNext (by omega) k)))⁻¹ *
          -Real.sqrt (M.m (finNext (by omega) k)) = -(Real.sqrt (M.m k))⁻¹ := by
        field_simp
      have hc2 : Real.sqrt (M.m k + M.m (finNext (by omega) k)) /
          (Real.sqrt (M.m k) * Real.sqrt (M.m (finNext (by omega) k))) *
          (Real.sqrt (M.m k + M.m (finNext (by omega) k)))⁻¹ *
          Real.sqrt (M.m k) = (Real.sqrt (M.m (finNext (by omega) k)))⁻¹ := by
        field_simp
      rw [hc1, hc2, neg_smul, add_comm, sub_eq_add_neg]
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib]
    have hshift : ∑ k : Fin N,
        (Real.sqrt (M.m (finNext (by omega) k)))⁻¹ • stdBasisVec (finNext (by omega) k) =
        ∑ k : Fin N, (Real.sqrt (M.m k))⁻¹ • stdBasisVec k :=
      Equiv.sum_comp (Equiv.addRight (⟨1, by omega⟩ : Fin N))
        (fun k => (Real.sqrt (M.m k))⁻¹ • stdBasisVec k)
    rw [hshift, sub_self]
  refine ⟨hv_pos, hrec, fun j => ?_⟩
  set j1 := finNext (by omega) j
  set j2 := finNext (by omega) j1
  have hinner0 : ⟪ringNormalAmbient (by omega) M j1,
      ∑ k : Fin N, v k • ringNormalAmbient (by omega) M k⟫_ℝ = 0 := by
    rw [hsum_zero, inner_zero_right]
  rw [inner_sum] at hinner0
  simp only [inner_smul_right] at hinner0
  have hj01 : j ≠ j1 := by
    intro h; have hv := congr_arg Fin.val h; dsimp [j1] at hv; rw [finNext_val (by omega)] at hv
    have hjlt := j.isLt
    by_cases hlt : j.val + 1 < N
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have hN1 : j.val + 1 = N := by omega
      rw [hN1, Nat.mod_self] at hv; omega
  have hj12 : j1 ≠ j2 := fun h => hj01 (add_right_cancel h)
  have hj02 : j ≠ j2 := by
    intro h; have hv := congr_arg Fin.val h
    have hjlt := j.isLt
    dsimp [j2, j1] at hv; rw [finNext_val (by omega), finNext_val (by omega)] at hv
    have hmod : ((j.val + 1) % N + 1) % N = (j.val + 2) % N := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hmod] at hv
    by_cases hlt : j.val + 2 < N
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have : (j.val + 2) % N = j.val + 2 - N := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [this] at hv; omega
  have hterm_zero : ∀ k : Fin N, k ∉ ({j, j1, j2} : Finset (Fin N)) →
      v k * ⟪ringNormalAmbient (by omega) M j1, ringNormalAmbient (by omega) M k⟫_ℝ = 0 := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have h1 : j1 ≠ k := Ne.symm hk.2.1
    have h2 : finNext (by omega) j1 ≠ k := Ne.symm hk.2.2
    have h3 : finNext (by omega) k ≠ j1 := fun h => hk.1 (add_right_cancel h)
    have h0 : ⟪ringNormalAmbient (by omega) M j1, ringNormalAmbient (by omega) M k⟫_ℝ = 0 :=
      ringNormalSub_inner_nonadj hN M j1 k h1 h2 h3
    rw [h0, mul_zero]
  have hsum_red : ∑ k : Fin N, v k * ⟪ringNormalAmbient (by omega) M j1, ringNormalAmbient (by omega) M k⟫_ℝ =
      ∑ k ∈ ({j, j1, j2} : Finset (Fin N)),
        v k * ⟪ringNormalAmbient (by omega) M j1, ringNormalAmbient (by omega) M k⟫_ℝ :=
    (Finset.sum_subset (Finset.subset_univ _) (fun k _ hk => hterm_zero k hk)).symm
  rw [hsum_red] at hinner0
  rw [Finset.sum_insert (by simp [hj01, hj02]), Finset.sum_insert (by simp [hj12]),
    Finset.sum_singleton] at hinner0
  have hd11 : ⟪ringNormalAmbient (by omega) M j1, ringNormalAmbient (by omega) M j1⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, ringNormalAmbient_norm (by omega) M j1]; norm_num
  have hd10 : ⟪ringNormalAmbient (by omega) M j1, ringNormalAmbient (by omega) M j⟫_ℝ = -c j := by
    rw [real_inner_comm]; dsimp [c, j1]; simp [ringNormalSub]
  have hd12 : ⟪ringNormalAmbient (by omega) M j1, ringNormalAmbient (by omega) M j2⟫_ℝ = -c j1 := by
    dsimp [c, j2]; simp [ringNormalSub]
  rw [hd11, hd10, hd12] at hinner0
  linarith

/-- **Sufficiency of Theorem 1.6:** a finite ring reflection group (`N ≥ 4`) implies
    `IsExceptionalRingMass N M.m`. -/
private lemma ring_exceptional_of_finite
    (hCox : ReflectionNormalAlternatives)
    {N : ℕ} (hN : 4 ≤ N) (M : MassTuple N)
    (hfin : Set.Finite (ringReflectionGroup (by omega) M : Set (OrthGroup (RelativeHyperplane M)))) :
    IsExceptionalRingMass N M.m := by
  have hirr := ring_reflection_group_irreducible (by omega) M
  let c : Fin N → ℝ := fun k =>
    -⟪ringNormalSub (by omega) M k, ringNormalSub (by omega) M (finNext (by omega) k)⟫_ℝ
  have hc_pos : ∀ k : Fin N, 0 < c k := fun k => by
    change 0 < -⟪ringNormalSub (by omega) M k, ringNormalSub (by omega) M (finNext (by omega) k)⟫_ℝ
    rw [ringNormalSub_inner_adj (by omega) M k, neg_neg]
    exact Real.sqrt_pos.mpr (mul_pos
      (div_pos (M.pos _) (add_pos (M.pos _) (M.pos _)))
      (div_pos (M.pos _) (add_pos (M.pos _) (M.pos _))))
  have hc_lt1 : ∀ k : Fin N, c k ^ 2 < 1 := fun k => by
    change (-⟪ringNormalSub (by omega) M k, ringNormalSub (by omega) M (finNext (by omega) k)⟫_ℝ) ^ 2 < 1
    rw [ringNormalSub_inner_adj (by omega) M k, neg_neg,
      Real.sq_sqrt (mul_nonneg
        (div_nonneg (le_of_lt (M.pos _)) (le_of_lt (add_pos (M.pos _) (M.pos _))))
        (div_nonneg (le_of_lt (M.pos _)) (le_of_lt (add_pos (M.pos _) (M.pos _)))))]
    have h1 : M.m k / (M.m k + M.m (finNext (by omega) k)) < 1 := by
      rw [div_lt_one (add_pos (M.pos _) (M.pos _))]; linarith [M.pos (finNext (by omega) k)]
    have h2 : M.m (finNext (by omega) (finNext (by omega) k)) /
        (M.m (finNext (by omega) k) + M.m (finNext (by omega) (finNext (by omega) k))) < 1 := by
      rw [div_lt_one (add_pos (M.pos _) (M.pos _))]; linarith [M.pos (finNext (by omega) k)]
    nlinarith [div_pos (M.pos k) (add_pos (M.pos k) (M.pos (finNext (by omega) k))),
      div_pos (M.pos (finNext (by omega) (finNext (by omega) k)))
        (add_pos (M.pos (finNext (by omega) k)) (M.pos (finNext (by omega) (finNext (by omega) k))))]
  have hadj_ne : ∀ k : Fin N,
      ringNormalSub (by omega) M k ≠ ringNormalSub (by omega) M (finNext (by omega) k) ∧
      ringNormalSub (by omega) M k ≠ -(ringNormalSub (by omega) M (finNext (by omega) k)) := by
    intro k
    have hlt : ⟪ringNormalSub (by omega) M k, ringNormalSub (by omega) M (finNext (by omega) k)⟫_ℝ ^ 2 < 1 := by
      simpa only [c, neg_sq] using hc_lt1 k
    constructor
    · intro h
      rw [h, real_inner_self_eq_norm_sq] at hlt
      change (‖ringNormalAmbient (by omega) M _‖ ^ 2) ^ 2 < 1 at hlt
      rw [ringNormalAmbient_norm (by omega) M] at hlt
      norm_num at hlt
    · intro h
      rw [h, inner_neg_left, neg_sq, real_inner_self_eq_norm_sq] at hlt
      change (‖ringNormalAmbient (by omega) M _‖ ^ 2) ^ 2 < 1 at hlt
      rw [ringNormalAmbient_norm (by omega) M] at hlt
      norm_num at hlt
  rcases lemma_6_1_root_angles_space hCox (by omega : 3 ≤ N - 1)
      (finrank_relativeHyperplane (by omega) M) _ _ hfin hirr with hcryst | ⟨hN34, hnon⟩
  · -- Crystallographic case: AM-GM forces equal masses for all `N ≥ 4`!
    left
    refine ring_equal_masses_of_c2_ge_quarter (by omega) M fun k => ?_
    have h := hcryst _ (Set.mem_range_self k) _ (Set.mem_range_self (finNext (by omega) k))
      (hadj_ne k).1 (hadj_ne k).2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with h0 | hq | hh
    · have : c k ^ 2 = 0 := by
        change (-⟪ringNormalSub (by omega) M k, ringNormalSub (by omega) M (finNext (by omega) k)⟫_ℝ) ^ 2 = 0
        rw [neg_sq]; exact h0
      nlinarith [hc_pos k]
    · linarith
    · linarith
  · -- Non-crystallographic case: `N - 1 ∈ {3, 4}`, so `N = 4 ∨ N = 5`
    have hc_hval : ∀ k : Fin N, ∃ h : HVal, c k = z5ToReal h.s4 / 4 := by
      intro k
      have h := hnon _ (Set.mem_range_self k) _ (Set.mem_range_self (finNext (by omega) k))
        (hadj_ne k).1 (hadj_ne k).2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      have hsq_eq : ⟪ringNormalSub (by omega) M k,
          ringNormalSub (by omega) M (finNext (by omega) k)⟫_ℝ ^ 2 = c k ^ 2 := by
        dsimp [c]; ring
      rw [hsq_eq] at h
      have hpick : ∀ hv : HVal, c k ^ 2 = q5ToReal hv.c2 → c k = z5ToReal hv.s4 / 4 := by
        intro hv hq
        have hpos1 := hc_pos k
        have hpos2 : 0 < z5ToReal hv.s4 / 4 := div_pos (hval_s4_pos hv) (by norm_num)
        have hsq := hval_s4_sq hv
        nlinarith
      rcases h with h0 | hq | hm | hp
      · nlinarith [hc_pos k]
      · exact ⟨.zero, hpick .zero (by rw [hval_c2_toReal]; exact hq)⟩
      · exact ⟨.minus, hpick .minus (by rw [hval_c2_toReal]; exact hm)⟩
      · exact ⟨.plus, hpick .plus (by rw [hval_c2_toReal]; exact hp)⟩
    have hN45 : N = 4 ∨ N = 5 := by omega
    rcases hN45 with rfl | rfl
    · -- `N = 4` (`H_3`)
      obtain ⟨h0, hh0⟩ := hc_hval 0
      obtain ⟨h1, hh1⟩ := hc_hval 1
      obtain ⟨h2, hh2⟩ := hc_hval 2
      obtain ⟨h3, hh3⟩ := hc_hval 3
      obtain ⟨hv_pos, hrec, heqn⟩ := ring_null_vector_system (by omega) M
      set v : Fin 4 → ℝ := fun k =>
        Real.sqrt (M.m k + M.m (finNext (by omega) k)) /
          (Real.sqrt (M.m k) * Real.sqrt (M.m (finNext (by omega) k)))
      have heqn' : ∀ j : Fin 4,
          v (finNext (by omega) j) - c (finNext (by omega) j) *
            v (finNext (by omega) (finNext (by omega) j)) - c j * v j = 0 := heqn
      have hrec' : ∀ k : Fin 4,
          c k * v k * v (finNext (by omega) k) = (M.m (finNext (by omega) k))⁻¹ := hrec
      have E0 : v 0 - c 0 * v 1 - c 3 * v 3 = 0 := by
        have h := heqn' 3
        rwa [show finNext (by omega) (3 : Fin 4) = 0 from rfl,
          show finNext (by omega) (0 : Fin 4) = 1 from rfl] at h
      have E1 : v 1 - c 1 * v 2 - c 0 * v 0 = 0 := by
        have h := heqn' 0
        rwa [show finNext (by omega) (0 : Fin 4) = 1 from rfl,
          show finNext (by omega) (1 : Fin 4) = 2 from rfl] at h
      have E2 : v 2 - c 2 * v 3 - c 1 * v 1 = 0 := by
        have h := heqn' 1
        rwa [show finNext (by omega) (1 : Fin 4) = 2 from rfl,
          show finNext (by omega) (2 : Fin 4) = 3 from rfl] at h
      have E3 : v 3 - c 3 * v 0 - c 2 * v 2 = 0 := by
        have h := heqn' 2
        rwa [show finNext (by omega) (2 : Fin 4) = 3 from rfl,
          show finNext (by omega) (3 : Fin 4) = 0 from rfl] at h
      have hdet4_v0 : (1 - (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 + c 3 ^ 2) +
          (c 0 ^ 2 * c 2 ^ 2 + c 1 ^ 2 * c 3 ^ 2) - 2 * c 0 * c 1 * c 2 * c 3) * v 0 = 0 := by
        linear_combination (1 - c 1 ^ 2 - c 2 ^ 2) * E0 +
          (c 0 * (1 - c 2 ^ 2) + c 1 * c 2 * c 3) * E1 +
          (c 0 * c 1 + c 2 * c 3) * E2 +
          (c 3 * (1 - c 1 ^ 2) + c 0 * c 1 * c 2) * E3
      have hdet4 : 1 - (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 + c 3 ^ 2) +
          (c 0 ^ 2 * c 2 ^ 2 + c 1 ^ 2 * c 3 ^ 2) - 2 * c 0 * c 1 * c 2 * c 3 = 0 :=
        (mul_eq_zero.mp hdet4_v0).resolve_right (ne_of_gt (hv_pos 0))
      have hdet4Z : z5ToReal (detG4Scaled h0 h1 h2 h3) = 0 := by
        unfold detG4Scaled
        simp only [z5ToReal_sub, z5ToReal_add, z5ToReal_ofInt, z5ToReal_scale, z5ToReal_mul,
          HVal.c2_16, z5ToReal_sq]
        have hs0 : z5ToReal h0.s4 = 4 * c 0 := by linarith [hh0]
        have hs1 : z5ToReal h1.s4 = 4 * c 1 := by linarith [hh1]
        have hs2 : z5ToReal h2.s4 = 4 * c 2 := by linarith [hh2]
        have hs3 : z5ToReal h3.s4 = 4 * c 3 := by linarith [hh3]
        rw [hs0, hs1, hs2, hs3]
        linear_combination 256 * hdet4
      have hmem := (HardPointClassification.ring_N4_H3_detG_classification h0 h1 h2 h3).mp
        ((z5ToReal_eq_zero_iff _).mp hdet4Z)
      have hcanon : ∀ s : Fin 4,
          c (0 + s) = z5ToReal HVal.plus.s4 / 4 →
          c (1 + s) = z5ToReal HVal.minus.s4 / 4 →
          c (2 + s) = z5ToReal HVal.zero.s4 / 4 →
          c (3 + s) = z5ToReal HVal.minus.s4 / 4 →
          IsExceptionalRingMass 4 M.m := by
        intro s hc0s hc1s hc2s hc3s
        have hsh : ∀ a : Fin 4, finNext (by omega) (a + s) = (a + 1) + s := fun a => by
          simp only [finNext]; abel
        have hF0 : v (0 + s) - c (0 + s) * v (1 + s) - c (3 + s) * v (3 + s) = 0 := by
          have h := heqn' (3 + s)
          rw [hsh 3, show (3 : Fin 4) + 1 = 0 from rfl, hsh 0,
            show (0 : Fin 4) + 1 = 1 from rfl] at h
          exact h
        have hF1 : v (1 + s) - c (1 + s) * v (2 + s) - c (0 + s) * v (0 + s) = 0 := by
          have h := heqn' (0 + s)
          rw [hsh 0, show (0 : Fin 4) + 1 = 1 from rfl, hsh 1,
            show (1 : Fin 4) + 1 = 2 from rfl] at h
          exact h
        have hF2 : v (2 + s) - c (2 + s) * v (3 + s) - c (1 + s) * v (1 + s) = 0 := by
          have h := heqn' (1 + s)
          rw [hsh 1, show (1 : Fin 4) + 1 = 2 from rfl, hsh 2,
            show (2 : Fin 4) + 1 = 3 from rfl] at h
          exact h
        have hF3 : v (3 + s) - c (3 + s) * v (0 + s) - c (2 + s) * v (2 + s) = 0 := by
          have h := heqn' (2 + s)
          rw [hsh 2, show (2 : Fin 4) + 1 = 3 from rfl, hsh 3,
            show (3 : Fin 4) + 1 = 0 from rfl] at h
          exact h
        rw [hc0s, hc3s] at hF0
        rw [hc1s, hc0s] at hF1
        rw [hc2s, hc1s] at hF2
        rw [hc3s, hc2s] at hF3
        simp only [hval_s4_toReal] at hF0 hF1 hF2 hF3
        have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
        have hs5_3 : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by rw [pow_succ, hs5]
        have hs5_gt : (2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
        have hv1_of : v (1 + s) = (1 + Real.sqrt 5) * v (2 + s) - (1 + Real.sqrt 5) / 2 * v (3 + s) := by
          linear_combination -(1 + Real.sqrt 5) * hF2 - (v (1 + s) / 4) * hs5
        have hv0_of : v (0 + s) = (1 + Real.sqrt 5) * v (3 + s) - (1 + Real.sqrt 5) / 2 * v (2 + s) := by
          linear_combination -(1 + Real.sqrt 5) * hF3 - (v (0 + s) / 4) * hs5
        have hv23 : v (2 + s) = v (3 + s) := by
          have hF1' := hF1
          rw [hv1_of, hv0_of] at hF1'
          ring_nf at hF1'
          rw [hs5] at hF1'
          have hcomb : (2 + Real.sqrt 5) * (v (2 + s) - v (3 + s)) = 0 := by linarith only [hF1']
          exact sub_eq_zero.mp ((mul_eq_zero.mp hcomb).resolve_left (by linarith only [hs5_gt]))
        have hv0 : v (0 + s) = goldenPhi * v (2 + s) := by
          rw [hv0_of, ← hv23]; unfold goldenPhi; ring
        have hv1 : v (1 + s) = goldenPhi * v (2 + s) := by
          rw [hv1_of, ← hv23]; unfold goldenPhi; ring
        have hm0inv : (M.m (0 + s))⁻¹ = (1 / 2) * v (2 + s) ^ 2 := by
          have h := hrec' (3 + s)
          rw [hsh 3, show (3 : Fin 4) + 1 = 0 from rfl, hc3s, hval_s4_toReal, ← hv23, hv0] at h
          unfold goldenPhi at h
          rw [← h]; ring_nf; rw [hs5]; ring
        have hm1inv : (M.m (1 + s))⁻¹ = (goldenPhi ^ 3 / 2) * v (2 + s) ^ 2 := by
          have h := hrec' (0 + s)
          rw [hsh 0, show (0 : Fin 4) + 1 = 1 from rfl, hc0s, hval_s4_toReal, hv0, hv1] at h
          unfold goldenPhi at h ⊢
          rw [← h]; ring_nf
        have hm2inv : (M.m (2 + s))⁻¹ = (1 / 2) * v (2 + s) ^ 2 := by
          have h := hrec' (1 + s)
          rw [hsh 1, show (1 : Fin 4) + 1 = 2 from rfl, hc1s, hval_s4_toReal, hv1] at h
          unfold goldenPhi at h
          rw [← h]; ring_nf; rw [hs5]; ring
        have hm3inv : (M.m (3 + s))⁻¹ = (1 / 2) * v (2 + s) ^ 2 := by
          have h := hrec' (2 + s)
          rw [hsh 2, show (2 : Fin 4) + 1 = 3 from rfl, hc2s, hval_s4_toReal, ← hv23] at h
          rw [← h]; ring
        have hphi3_ne : goldenPhi ^ 3 ≠ 0 := pow_ne_zero 3 (ne_of_gt goldenPhi_pos)
        have hm_eq : ∀ k : Fin 4, M.m (k + s) =
            M.m (1 + s) * (if k = 1 then 1 else goldenPhi ^ 3) := by
          have hinv_to_eq : ∀ a : Fin 4, (M.m (a + s))⁻¹ = (1 / 2) * v (2 + s) ^ 2 →
              M.m (a + s) = M.m (1 + s) * goldenPhi ^ 3 := by
            intro a ha
            have h1 : (M.m (a + s))⁻¹ * goldenPhi ^ 3 = (M.m (1 + s))⁻¹ := by
              rw [ha, hm1inv]; ring
            have h2 := congr_arg Inv.inv h1
            simp only [mul_inv, inv_inv] at h2
            rw [← h2, mul_assoc, inv_mul_cancel₀ hphi3_ne, mul_one]
          intro k; fin_cases k
          · dsimp only; change M.m (0 + s) = M.m (1 + s) * (if (0 : Fin 4) = 1 then 1 else goldenPhi ^ 3)
            rw [hinv_to_eq 0 hm0inv]; simp
          · dsimp only; change M.m (1 + s) = M.m (1 + s) * (if (1 : Fin 4) = 1 then 1 else goldenPhi ^ 3)
            simp
          · dsimp only; change M.m (2 + s) = M.m (1 + s) * (if (2 : Fin 4) = 1 then 1 else goldenPhi ^ 3)
            rw [hinv_to_eq 2 hm2inv]; simp
          · dsimp only; change M.m (3 + s) = M.m (1 + s) * (if (3 : Fin 4) = 1 then 1 else goldenPhi ^ 3)
            rw [hinv_to_eq 3 hm3inv]; simp
        right; left
        refine ⟨rfl, -(1 + s), M.m (1 + s), M.pos _, fun k => ?_⟩
        dsimp only
        simp only [Fin.cast_refl, id_eq]
        have hks : k = (k - s) + s := (sub_add_cancel k s).symm
        rw [hks, hm_eq (k - s)]
        have hidx : (k - s) + s + -(1 + s) = (k - s) - 1 := by abel
        rw [hidx]
        generalize k - s = a
        fin_cases a <;> simp
      simp only [ringN4Allowed, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · left
        refine ring_equal_masses_of_c2_ge_quarter (by omega) M fun k => ?_
        have hsqc : ∀ j : Fin 4,
            ⟪ringNormalSub (by omega) M j, ringNormalSub (by omega) M (finNext (by omega) j)⟫_ℝ ^ 2 =
              c j ^ 2 := fun j => by dsimp [c]; ring
        rw [hsqc k]
        fin_cases k
        · dsimp only; rw [show (⟨0, by omega⟩ : Fin 4) = 0 from rfl, hh0, hval_s4_toReal]; norm_num
        · dsimp only; rw [show (⟨1, by omega⟩ : Fin 4) = 1 from rfl, hh1, hval_s4_toReal]; norm_num
        · dsimp only; rw [show (⟨2, by omega⟩ : Fin 4) = 2 from rfl, hh2, hval_s4_toReal]; norm_num
        · dsimp only; rw [show (⟨3, by omega⟩ : Fin 4) = 3 from rfl, hh3, hval_s4_toReal]; norm_num
      · exact hcanon 0 hh0 hh1 hh2 hh3
      · exact hcanon 3 hh3 hh0 hh1 hh2
      · exact hcanon 2 hh2 hh3 hh0 hh1
      · exact hcanon 1 hh1 hh2 hh3 hh0
    · -- `N = 5` (`H_4`)
      obtain ⟨h0, hh0⟩ := hc_hval 0
      obtain ⟨h1, hh1⟩ := hc_hval 1
      obtain ⟨h2, hh2⟩ := hc_hval 2
      obtain ⟨h3, hh3⟩ := hc_hval 3
      obtain ⟨h4, hh4⟩ := hc_hval 4
      obtain ⟨hv_pos, hrec, heqn⟩ := ring_null_vector_system (by omega) M
      set v : Fin 5 → ℝ := fun k =>
        Real.sqrt (M.m k + M.m (finNext (by omega) k)) /
          (Real.sqrt (M.m k) * Real.sqrt (M.m (finNext (by omega) k)))
      have heqn' : ∀ j : Fin 5,
          v (finNext (by omega) j) - c (finNext (by omega) j) *
            v (finNext (by omega) (finNext (by omega) j)) - c j * v j = 0 := heqn
      have hrec' : ∀ k : Fin 5,
          c k * v k * v (finNext (by omega) k) = (M.m (finNext (by omega) k))⁻¹ := hrec
      have E0 : v 0 - c 0 * v 1 - c 4 * v 4 = 0 := by
        have h := heqn' 4
        rwa [show finNext (by omega) (4 : Fin 5) = 0 from rfl,
          show finNext (by omega) (0 : Fin 5) = 1 from rfl] at h
      have E1 : v 1 - c 1 * v 2 - c 0 * v 0 = 0 := by
        have h := heqn' 0
        rwa [show finNext (by omega) (0 : Fin 5) = 1 from rfl,
          show finNext (by omega) (1 : Fin 5) = 2 from rfl] at h
      have E2 : v 2 - c 2 * v 3 - c 1 * v 1 = 0 := by
        have h := heqn' 1
        rwa [show finNext (by omega) (1 : Fin 5) = 2 from rfl,
          show finNext (by omega) (2 : Fin 5) = 3 from rfl] at h
      have E3 : v 3 - c 3 * v 4 - c 2 * v 2 = 0 := by
        have h := heqn' 2
        rwa [show finNext (by omega) (2 : Fin 5) = 3 from rfl,
          show finNext (by omega) (3 : Fin 5) = 4 from rfl] at h
      have E4 : v 4 - c 4 * v 0 - c 3 * v 3 = 0 := by
        have h := heqn' 3
        rwa [show finNext (by omega) (3 : Fin 5) = 4 from rfl,
          show finNext (by omega) (4 : Fin 5) = 0 from rfl] at h
      have hdet5_v0 : (1 - (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 + c 3 ^ 2 + c 4 ^ 2) +
          (c 0 ^ 2 * c 2 ^ 2 + c 0 ^ 2 * c 3 ^ 2 + c 1 ^ 2 * c 3 ^ 2 +
            c 1 ^ 2 * c 4 ^ 2 + c 2 ^ 2 * c 4 ^ 2) -
          2 * c 0 * c 1 * c 2 * c 3 * c 4) * v 0 = 0 := by
        linear_combination (1 - c 1 ^ 2 - c 2 ^ 2 - c 3 ^ 2 + c 1 ^ 2 * c 3 ^ 2) * E0 +
          (c 0 * (1 - c 2 ^ 2 - c 3 ^ 2) + c 1 * c 2 * c 3 * c 4) * E1 +
          (c 0 * c 1 * (1 - c 3 ^ 2) + c 2 * c 3 * c 4) * E2 +
          (c 0 * c 1 * c 2 + c 3 * c 4 * (1 - c 1 ^ 2)) * E3 +
          (c 4 * (1 - c 1 ^ 2 - c 2 ^ 2) + c 0 * c 1 * c 2 * c 3) * E4
      have hdet5 : 1 - (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 + c 3 ^ 2 + c 4 ^ 2) +
          (c 0 ^ 2 * c 2 ^ 2 + c 0 ^ 2 * c 3 ^ 2 + c 1 ^ 2 * c 3 ^ 2 +
            c 1 ^ 2 * c 4 ^ 2 + c 2 ^ 2 * c 4 ^ 2) -
          2 * c 0 * c 1 * c 2 * c 3 * c 4 = 0 :=
        (mul_eq_zero.mp hdet5_v0).resolve_right (ne_of_gt (hv_pos 0))
      have hdet5Z : z5ToReal (detG5Scaled h0 h1 h2 h3 h4) = 0 := by
        unfold detG5Scaled
        simp only [z5ToReal_sub, z5ToReal_add, z5ToReal_ofInt, z5ToReal_scale, z5ToReal_mul,
          HVal.c2_16, z5ToReal_sq]
        have hs0 : z5ToReal h0.s4 = 4 * c 0 := by linarith [hh0]
        have hs1 : z5ToReal h1.s4 = 4 * c 1 := by linarith [hh1]
        have hs2 : z5ToReal h2.s4 = 4 * c 2 := by linarith [hh2]
        have hs3 : z5ToReal h3.s4 = 4 * c 3 := by linarith [hh3]
        have hs4 : z5ToReal h4.s4 = 4 * c 4 := by linarith [hh4]
        rw [hs0, hs1, hs2, hs3, hs4]
        linear_combination 1024 * hdet5
      have hmem := (HardPointClassification.ring_N5_H4_detG_classification h0 h1 h2 h3 h4).mp
        ((z5ToReal_eq_zero_iff _).mp hdet5Z)
      have hcanon : ∀ s : Fin 5,
          c (0 + s) = z5ToReal HVal.plus.s4 / 4 →
          c (1 + s) = z5ToReal HVal.minus.s4 / 4 →
          c (2 + s) = z5ToReal HVal.zero.s4 / 4 →
          c (3 + s) = z5ToReal HVal.zero.s4 / 4 →
          c (4 + s) = z5ToReal HVal.minus.s4 / 4 →
          IsExceptionalRingMass 5 M.m := by
        intro s hc0s hc1s hc2s hc3s hc4s
        have hsh : ∀ a : Fin 5, finNext (by omega) (a + s) = (a + 1) + s := fun a => by
          simp only [finNext]; abel
        have hF0 : v (0 + s) - c (0 + s) * v (1 + s) - c (4 + s) * v (4 + s) = 0 := by
          have h := heqn' (4 + s)
          rw [hsh 4, show (4 : Fin 5) + 1 = 0 from rfl, hsh 0,
            show (0 : Fin 5) + 1 = 1 from rfl] at h
          exact h
        have hF1 : v (1 + s) - c (1 + s) * v (2 + s) - c (0 + s) * v (0 + s) = 0 := by
          have h := heqn' (0 + s)
          rw [hsh 0, show (0 : Fin 5) + 1 = 1 from rfl, hsh 1,
            show (1 : Fin 5) + 1 = 2 from rfl] at h
          exact h
        have hF2 : v (2 + s) - c (2 + s) * v (3 + s) - c (1 + s) * v (1 + s) = 0 := by
          have h := heqn' (1 + s)
          rw [hsh 1, show (1 : Fin 5) + 1 = 2 from rfl, hsh 2,
            show (2 : Fin 5) + 1 = 3 from rfl] at h
          exact h
        have hF3 : v (3 + s) - c (3 + s) * v (4 + s) - c (2 + s) * v (2 + s) = 0 := by
          have h := heqn' (2 + s)
          rw [hsh 2, show (2 : Fin 5) + 1 = 3 from rfl, hsh 3,
            show (3 : Fin 5) + 1 = 4 from rfl] at h
          exact h
        have hF4 : v (4 + s) - c (4 + s) * v (0 + s) - c (3 + s) * v (3 + s) = 0 := by
          have h := heqn' (3 + s)
          rw [hsh 3, show (3 : Fin 5) + 1 = 4 from rfl, hsh 4,
            show (4 : Fin 5) + 1 = 0 from rfl] at h
          exact h
        rw [hc0s, hc4s] at hF0
        rw [hc1s, hc0s] at hF1
        rw [hc2s, hc1s] at hF2
        rw [hc3s, hc2s] at hF3
        rw [hc4s, hc3s] at hF4
        simp only [hval_s4_toReal] at hF0 hF1 hF2 hF3 hF4
        have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
        have hs5_3 : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by rw [pow_succ, hs5]
        have hs5_gt : (2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
        have hv4_expr : v (4 + s) = 2 * v (3 + s) - v (2 + s) := by linarith only [hF3]
        have hv1_expr : v (1 + s) = goldenPhi * (2 * v (2 + s) - v (3 + s)) := by
          unfold goldenPhi
          linear_combination -(1 + Real.sqrt 5) * hF2 - (v (1 + s) / 4) * hs5
        have hv0_expr : v (0 + s) = goldenPhi * (3 * v (3 + s) - 2 * v (2 + s)) := by
          unfold goldenPhi
          linear_combination -(1 + Real.sqrt 5) * hF4 - (v (0 + s) / 4) * hs5 +
            (1 + Real.sqrt 5) * hv4_expr
        have hv23 : v (3 + s) = v (2 + s) := by
          have hF0' := hF0
          rw [hv0_expr, hv1_expr, hv4_expr] at hF0'
          unfold goldenPhi at hF0'
          ring_nf at hF0'
          rw [hs5] at hF0'
          have hcomb : (5 * goldenPhi + 3) * (v (3 + s) - v (2 + s)) = 0 := by
            unfold goldenPhi; linarith only [hF0']
          exact sub_eq_zero.mp ((mul_eq_zero.mp hcomb).resolve_left (by linarith only [goldenPhi_pos]))
        have hv4 : v (4 + s) = v (2 + s) := by linarith only [hv4_expr, hv23]
        have hv1 : v (1 + s) = goldenPhi * v (2 + s) := by rw [hv1_expr, hv23]; ring
        have hv0 : v (0 + s) = goldenPhi * v (2 + s) := by rw [hv0_expr, hv23]; ring
        have hm0inv : (M.m (0 + s))⁻¹ = (1 / 2) * v (2 + s) ^ 2 := by
          have h := hrec' (4 + s)
          rw [hsh 4, show (4 : Fin 5) + 1 = 0 from rfl, hc4s, hval_s4_toReal, hv4, hv0] at h
          unfold goldenPhi at h
          rw [← h]; ring_nf; rw [hs5]; ring
        have hm1inv : (M.m (1 + s))⁻¹ = (goldenPhi ^ 3 / 2) * v (2 + s) ^ 2 := by
          have h := hrec' (0 + s)
          rw [hsh 0, show (0 : Fin 5) + 1 = 1 from rfl, hc0s, hval_s4_toReal, hv0, hv1] at h
          unfold goldenPhi at h ⊢
          rw [← h]; ring_nf
        have hm2inv : (M.m (2 + s))⁻¹ = (1 / 2) * v (2 + s) ^ 2 := by
          have h := hrec' (1 + s)
          rw [hsh 1, show (1 : Fin 5) + 1 = 2 from rfl, hc1s, hval_s4_toReal, hv1] at h
          unfold goldenPhi at h
          rw [← h]; ring_nf; rw [hs5]; ring
        have hm3inv : (M.m (3 + s))⁻¹ = (1 / 2) * v (2 + s) ^ 2 := by
          have h := hrec' (2 + s)
          rw [hsh 2, show (2 : Fin 5) + 1 = 3 from rfl, hc2s, hval_s4_toReal, hv23] at h
          rw [← h]; ring
        have hm4inv : (M.m (4 + s))⁻¹ = (1 / 2) * v (2 + s) ^ 2 := by
          have h := hrec' (3 + s)
          rw [hsh 3, show (3 : Fin 5) + 1 = 4 from rfl, hc3s, hval_s4_toReal, hv23, hv4] at h
          rw [← h]; ring
        have hphi3_ne : goldenPhi ^ 3 ≠ 0 := pow_ne_zero 3 (ne_of_gt goldenPhi_pos)
        have hm_eq : ∀ k : Fin 5, M.m (k + s) =
            M.m (1 + s) * (if k = 1 then 1 else goldenPhi ^ 3) := by
          have hinv_to_eq : ∀ a : Fin 5, (M.m (a + s))⁻¹ = (1 / 2) * v (2 + s) ^ 2 →
              M.m (a + s) = M.m (1 + s) * goldenPhi ^ 3 := by
            intro a ha
            have h1 : (M.m (a + s))⁻¹ * goldenPhi ^ 3 = (M.m (1 + s))⁻¹ := by
              rw [ha, hm1inv]; ring
            have h2 := congr_arg Inv.inv h1
            simp only [mul_inv, inv_inv] at h2
            rw [← h2, mul_assoc, inv_mul_cancel₀ hphi3_ne, mul_one]
          intro k; fin_cases k
          · dsimp only; change M.m (0 + s) = M.m (1 + s) * (if (0 : Fin 5) = 1 then 1 else goldenPhi ^ 3)
            rw [hinv_to_eq 0 hm0inv]; simp
          · dsimp only; change M.m (1 + s) = M.m (1 + s) * (if (1 : Fin 5) = 1 then 1 else goldenPhi ^ 3)
            simp
          · dsimp only; change M.m (2 + s) = M.m (1 + s) * (if (2 : Fin 5) = 1 then 1 else goldenPhi ^ 3)
            rw [hinv_to_eq 2 hm2inv]; simp
          · dsimp only; change M.m (3 + s) = M.m (1 + s) * (if (3 : Fin 5) = 1 then 1 else goldenPhi ^ 3)
            rw [hinv_to_eq 3 hm3inv]; simp
          · dsimp only; change M.m (4 + s) = M.m (1 + s) * (if (4 : Fin 5) = 1 then 1 else goldenPhi ^ 3)
            rw [hinv_to_eq 4 hm4inv]; simp
        right; right
        refine ⟨rfl, -(1 + s), M.m (1 + s), M.pos _, fun k => ?_⟩
        dsimp only
        simp only [Fin.cast_refl, id_eq]
        have hks : k = (k - s) + s := (sub_add_cancel k s).symm
        rw [hks, hm_eq (k - s)]
        have hidx : (k - s) + s + -(1 + s) = (k - s) - 1 := by abel
        rw [hidx]
        generalize k - s = a
        fin_cases a <;> simp
      simp only [ringN5Allowed, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
      · left
        refine ring_equal_masses_of_c2_ge_quarter (by omega) M fun k => ?_
        have hsqc : ∀ j : Fin 5,
            ⟪ringNormalSub (by omega) M j, ringNormalSub (by omega) M (finNext (by omega) j)⟫_ℝ ^ 2 =
              c j ^ 2 := fun j => by dsimp [c]; ring
        rw [hsqc k]
        fin_cases k
        · dsimp only; rw [show (⟨0, by omega⟩ : Fin 5) = 0 from rfl, hh0, hval_s4_toReal]; norm_num
        · dsimp only; rw [show (⟨1, by omega⟩ : Fin 5) = 1 from rfl, hh1, hval_s4_toReal]; norm_num
        · dsimp only; rw [show (⟨2, by omega⟩ : Fin 5) = 2 from rfl, hh2, hval_s4_toReal]; norm_num
        · dsimp only; rw [show (⟨3, by omega⟩ : Fin 5) = 3 from rfl, hh3, hval_s4_toReal]; norm_num
        · dsimp only; rw [show (⟨4, by omega⟩ : Fin 5) = 4 from rfl, hh4, hval_s4_toReal]; norm_num
      · exact hcanon 0 hh0 hh1 hh2 hh3 hh4
      · exact hcanon 4 hh4 hh0 hh1 hh2 hh3
      · exact hcanon 3 hh3 hh4 hh0 hh1 hh2
      · exact hcanon 2 hh2 hh3 hh4 hh0 hh1
      · exact hcanon 1 hh1 hh2 hh3 hh4 hh0

/-- **Theorem 1.6 (Ring Hard-Point Gas Reflection-Group Classification):**
    For `N ≥ 4`, the reflection group of the ring hard-point gas on `S^1` is infinite if and
    only if the mass tuple is not exceptional (equal masses, `(1, φ³, φ³, φ³)` at `N = 4`, or
    `(1, φ³, φ³, φ³, φ³)` at `N = 5` up to cyclic shift and positive scaling). -/
theorem theorem_1_6_ring_group_classification
    (hCox : ReflectionNormalAlternatives)
    {N : ℕ} (hN : 4 ≤ N) (M : MassTuple N) :
    Set.Infinite (ringReflectionGroup (by omega) M : Set (OrthGroup (RelativeHyperplane M))) ↔
      ¬ IsExceptionalRingMass N M.m := by
  change ¬ Set.Finite _ ↔ ¬ IsExceptionalRingMass N M.m
  exact not_congr ⟨ring_exceptional_of_finite hCox hN M,
    ring_finite_of_exceptional hN M⟩

end Theorem16

end PolyhedralBilliards

end
