-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Lie-Algebraic Density Criterion for Reflection Subgroups (Theorem 5.3)

Formalizes the complete linear-algebraic and Lie-algebraic core of Theorem 5.3 (`sec5_cocycle.tex`):
If `S ⊆ S^{d-1}` is a set of unit vectors in a finite-dimensional real inner product space `E`
(`dim E ≥ 2`) whose hyperplane reflections `r_u = I - 2 u uᵀ` act irreducibly on `E`, and
`g ⊆ so(E)` is a nonzero Lie subalgebra normalized by `Ad(r_u)` for every `u ∈ S`, then `g = so(E)`.

All proofs are completely machine-checked using only Lean's standard foundations.
-/

namespace PolyhedralBilliards.LieDensity

open scoped BigOperators InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Skew-adjointness on `E`, defining `so(E)`. -/
def isSkew (X : E →ₗ[ℝ] E) : Prop :=
  ∀ x y : E, ⟪X x, y⟫_ℝ = -⟪x, X y⟫_ℝ

lemma isSkew_self_inner {X : E →ₗ[ℝ] E} (hX : isSkew X) (x : E) : ⟪X x, x⟫_ℝ = 0 := by
  have h := hX x x
  have hc : ⟪X x, x⟫_ℝ = ⟪x, X x⟫_ℝ := real_inner_comm _ _
  linarith

/-- Rank-2 skew-adjoint wedge operator `(a ∧ b)(w) = ⟨b, w⟩ a - ⟨a, w⟩ b`. -/
noncomputable def wedge (a b : E) : E →ₗ[ℝ] E where
  toFun w := ⟪b, w⟫_ℝ • a - ⟪a, w⟫_ℝ • b
  map_add' x y := by
    simp only [inner_add_right, add_smul]
    abel
  map_smul' c x := by
    simp only [inner_smul_right, RingHom.id_apply, smul_sub, smul_smul]

@[simp] lemma wedge_apply (a b w : E) :
    wedge a b w = ⟪b, w⟫_ℝ • a - ⟪a, w⟫_ℝ • b := rfl

lemma wedge_isSkew (a b : E) : isSkew (wedge a b) := by
  intro x y
  simp only [wedge_apply, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real]
  rw [real_inner_comm b x, real_inner_comm a x]
  ring

lemma wedge_self (a : E) : wedge a a = 0 := by
  ext w; simp [wedge_apply]

lemma wedge_antisymm (a b : E) : wedge a b = -wedge b a := by
  ext w; simp [wedge_apply]

lemma wedge_add_left (a₁ a₂ b : E) : wedge (a₁ + a₂) b = wedge a₁ b + wedge a₂ b := by
  ext w
  simp only [wedge_apply, LinearMap.add_apply, inner_add_left, smul_add, add_smul]
  abel

lemma wedge_sub_left (a₁ a₂ b : E) : wedge (a₁ - a₂) b = wedge a₁ b - wedge a₂ b := by
  ext w
  simp only [wedge_apply, LinearMap.sub_apply, inner_sub_left, smul_sub, sub_smul]
  abel

lemma wedge_add_right (a b₁ b₂ : E) : wedge a (b₁ + b₂) = wedge a b₁ + wedge a b₂ := by
  ext w
  simp only [wedge_apply, LinearMap.add_apply, inner_add_left, smul_add, add_smul]
  abel

lemma wedge_smul_left (c : ℝ) (a b : E) : wedge (c • a) b = c • wedge a b := by
  ext w
  simp only [wedge_apply, LinearMap.smul_apply, inner_smul_left, RCLike.conj_to_real,
    smul_sub, smul_smul, mul_comm]

lemma wedge_smul_right (c : ℝ) (a b : E) : wedge a (c • b) = c • wedge a b := by
  ext w
  simp only [wedge_apply, LinearMap.smul_apply, inner_smul_left, RCLike.conj_to_real,
    smul_sub, smul_smul, mul_comm]

/-- Hyperplane reflection `r_u(w) = w - 2 ⟨u, w⟩ u`. -/
noncomputable def refl (u : E) : E →ₗ[ℝ] E where
  toFun w := w - (2 * ⟪u, w⟫_ℝ) • u
  map_add' x y := by
    simp only [inner_add_right, mul_add, add_smul]
    abel
  map_smul' c x := by
    simp only [inner_smul_right, RingHom.id_apply, smul_sub, smul_smul]
    congr 2
    ring

@[simp] lemma refl_apply (u w : E) : refl u w = w - (2 * ⟪u, w⟫_ℝ) • u := rfl

/-- Step 1 exact Lie-algebraic identity: for any unit vector `u` and skew-adjoint `X`,
    `Ad(r_u)(X) - X = r_u ∘ X ∘ r_u - X = 2 (u ∧ X u)`. -/
theorem ad_refl_sub_eq_two_wedge {u : E} (hu : ‖u‖ = 1) {X : E →ₗ[ℝ] E} (hX : isSkew X) :
    (refl u).comp (X.comp (refl u)) - X = (2 : ℝ) • wedge u (X u) := by
  ext w
  have huu : ⟪u, u⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have huXu : ⟪u, X u⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact isSkew_self_inner hX u
  have huXw : ⟪u, X w⟫_ℝ = -⟪X u, w⟫_ℝ := by
    have := hX u w
    linarith
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, refl_apply,
    wedge_apply, map_sub, map_smul, huXu, huXw, mul_zero, zero_smul, sub_zero, smul_sub, smul_smul]
  have h1 : 2 * -⟪X u, w⟫_ℝ = -(2 * ⟪X u, w⟫_ℝ) := by ring
  rw [h1, neg_smul]
  abel

/-- Step 3 Lie bracket identity: for pairwise orthogonal `w_perp, z, e` with `‖e‖ = 1`,
    `[w_perp ∧ e, z ∧ e] = z ∧ w_perp`. -/
theorem bracket_wedge_wedge {w_perp z e : E}
    (he : ‖e‖ = 1) (hwe : ⟪w_perp, e⟫_ℝ = 0) (hze : ⟪z, e⟫_ℝ = 0) (hwz : ⟪w_perp, z⟫_ℝ = 0) :
    (wedge w_perp e).comp (wedge z e) - (wedge z e).comp (wedge w_perp e) = wedge z w_perp := by
  ext w
  have hee : ⟪e, e⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, he]; norm_num
  have hew : ⟪e, w_perp⟫_ℝ = 0 := by rw [real_inner_comm]; exact hwe
  have hez : ⟪e, z⟫_ℝ = 0 := by rw [real_inner_comm]; exact hze
  have hzw : ⟪z, w_perp⟫_ℝ = 0 := by rw [real_inner_comm]; exact hwz
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, wedge_apply,
    inner_sub_right, inner_smul_right, hee, hwe, hze, hwz, hew, hez, hzw]
  simp only [mul_zero, mul_one, zero_sub, sub_zero, zero_smul, neg_smul, sub_neg_eq_add]
  abel

/-- Subspace predicate `so(W) ⊆ g`, equivalently `a ∧ b ∈ g` for all `a, b ∈ W`. -/
def hasSO (g : Submodule ℝ (E →ₗ[ℝ] E)) (W : Submodule ℝ E) : Prop :=
  ∀ a ∈ W, ∀ b ∈ W, wedge a b ∈ g

/-- Step 2 helper: if `u₀ ∧ v₀ ∈ g`, then `so(span {u₀, v₀}) ⊆ g`. -/
lemma hasSO_span_pair {g : Submodule ℝ (E →ₗ[ℝ] E)} {u₀ v₀ : E} (h : wedge u₀ v₀ ∈ g) :
    hasSO g (Submodule.span ℝ ({u₀, v₀} : Set E)) := by
  intro a ha b hb
  rw [Submodule.mem_span_pair] at ha hb
  obtain ⟨c₁, c₂, rfl⟩ := ha
  obtain ⟨d₁, d₂, rfl⟩ := hb
  rw [wedge_add_left, wedge_add_right, wedge_add_right,
    wedge_smul_left, wedge_smul_right, wedge_smul_left, wedge_smul_right,
    wedge_smul_left, wedge_smul_right, wedge_smul_left, wedge_smul_right,
    wedge_self, wedge_self, wedge_antisymm v₀ u₀]
  simp only [smul_zero, add_zero, zero_add, smul_neg]
  exact g.add_mem (g.smul_mem c₁ (g.smul_mem d₂ h)) (g.neg_mem (g.smul_mem c₂ (g.smul_mem d₁ h)))

/-- Every skew-adjoint operator on a finite-dimensional real inner product space lies in the
    subspace spanned by `wedge a b` (`a, b ∈ E`). -/
theorem mem_of_isSkew_of_hasSO_top [FiniteDimensional ℝ E]
    {g : Submodule ℝ (E →ₗ[ℝ] E)} (hg : hasSO g ⊤)
    {Y : E →ₗ[ℝ] E} (hY : isSkew Y) : Y ∈ g := by
  let b := stdOrthonormalBasis ℝ E
  have hYeq : Y = ∑ i, ∑ j, ((1 / 2 : ℝ) * ⟪b i, Y (b j)⟫_ℝ) • wedge (b i) (b j) := by
    apply b.toBasis.ext
    intro k
    simp only [OrthonormalBasis.coe_toBasis, LinearMap.sum_apply, LinearMap.smul_apply,
      wedge_apply]
    have hsum1 : ∑ i, ∑ j, ((1 / 2 : ℝ) * ⟪b i, Y (b j)⟫_ℝ) • (⟪b j, b k⟫_ℝ • b i - ⟪b i, b k⟫_ℝ • b j) =
        (∑ i, ∑ j, (((1 / 2 : ℝ) * ⟪b i, Y (b j)⟫_ℝ) * ⟪b j, b k⟫_ℝ) • b i) -
        (∑ i, ∑ j, (((1 / 2 : ℝ) * ⟪b i, Y (b j)⟫_ℝ) * ⟪b i, b k⟫_ℝ) • b j) := by
      simp only [smul_sub, smul_smul, Finset.sum_sub_distrib]
    rw [hsum1]
    have hbkk : ⟪b k, b k⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, b.orthonormal.1 k]; norm_num
    have hterm1 : (∑ i, ∑ j, (((1 / 2 : ℝ) * ⟪b i, Y (b j)⟫_ℝ) * ⟪b j, b k⟫_ℝ) • b i) =
        (1 / 2 : ℝ) • Y (b k) := by
      have hinner : ∀ i, ∑ j, (((1 / 2 : ℝ) * ⟪b i, Y (b j)⟫_ℝ) * ⟪b j, b k⟫_ℝ) • b i =
          ((1 / 2 : ℝ) * ⟪b i, Y (b k)⟫_ℝ) • b i := by
        intro i
        rw [Finset.sum_eq_single k]
        · rw [hbkk, mul_one]
        · intro j _ hjk
          rw [b.orthonormal.2 hjk, mul_zero, zero_smul]
        · intro hk; exact (hk (Finset.mem_univ k)).elim
      simp_rw [hinner, mul_smul, ← Finset.smul_sum]
      congr 1
      exact b.sum_repr' (Y (b k))
    have hterm2 : (∑ i, ∑ j, (((1 / 2 : ℝ) * ⟪b i, Y (b j)⟫_ℝ) * ⟪b i, b k⟫_ℝ) • b j) =
        -((1 / 2 : ℝ) • Y (b k)) := by
      rw [Finset.sum_comm]
      have hinner : ∀ j, ∑ i, (((1 / 2 : ℝ) * ⟪b i, Y (b j)⟫_ℝ) * ⟪b i, b k⟫_ℝ) • b j =
          ((1 / 2 : ℝ) * ⟪b k, Y (b j)⟫_ℝ) • b j := by
        intro j
        rw [Finset.sum_eq_single k]
        · rw [hbkk, mul_one]
        · intro i _ hik
          rw [b.orthonormal.2 hik, mul_zero, zero_smul]
        · intro hk; exact (hk (Finset.mem_univ k)).elim
      simp_rw [hinner]
      have hskew : ∀ j, ((1 / 2 : ℝ) * ⟪b k, Y (b j)⟫_ℝ) • b j =
          -(((1 / 2 : ℝ) * ⟪b j, Y (b k)⟫_ℝ) • b j) := by
        intro j
        have h1 : ⟪b k, Y (b j)⟫_ℝ = -⟪b j, Y (b k)⟫_ℝ := by
          have h2 := hY (b k) (b j)
          have h3 : ⟪b j, Y (b k)⟫_ℝ = ⟪Y (b k), b j⟫_ℝ := real_inner_comm _ _
          linarith
        rw [h1, mul_neg, neg_smul]
      simp_rw [hskew, Finset.sum_neg_distrib, mul_smul, ← Finset.smul_sum]
      congr 2
      exact b.sum_repr' (Y (b k))
    rw [hterm1, hterm2, sub_neg_eq_add, ← add_smul]
    norm_num
  rw [hYeq]
  exact g.sum_mem fun i _ => g.sum_mem fun j _ => g.smul_mem _ (hg (b i) trivial (b j) trivial)

/-- Main Theorem (Theorem 5.3 Lie-algebraic density core):
    Let `E` be a finite-dimensional real inner product space with `dim E ≥ 2`, `S ⊆ S(E)` a set of
    unit vectors whose reflections act irreducibly on `E`, and `g ⊆ so(E)` a nonzero Lie subalgebra
    invariant under `Ad(r_u)` for every `u ∈ S`. Then `g = so(E)`. -/
theorem lie_density_reflection_subgroup [FiniteDimensional ℝ E]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (S : Set E)
    (hunit : ∀ u ∈ S, ‖u‖ = 1)
    (hirred : ∀ W : Submodule ℝ E, (∀ u ∈ S, ∀ w ∈ W, refl u w ∈ W) → W = ⊥ ∨ W = ⊤)
    (g : Submodule ℝ (E →ₗ[ℝ] E))
    (hskew : ∀ X ∈ g, isSkew X)
    (hlie : ∀ X ∈ g, ∀ Y ∈ g, X.comp Y - Y.comp X ∈ g)
    (had : ∀ u ∈ S, ∀ X ∈ g, (refl u).comp (X.comp (refl u)) ∈ g)
    (hne : ∃ X ∈ g, X ≠ 0) :
    ∀ Y : E →ₗ[ℝ] E, isSkew Y → Y ∈ g := by
  -- Step 1 closure: `u ∈ S`, `X ∈ g` implies `u ∧ (X u) ∈ g`.
  have hstep1 : ∀ u ∈ S, ∀ X ∈ g, wedge u (X u) ∈ g := by
    intro u hu X hXg
    have h2 : (2 : ℝ) • wedge u (X u) ∈ g := by
      rw [← ad_refl_sub_eq_two_wedge (hunit u hu) (hskew X hXg)]
      exact g.sub_mem (had u hu X hXg) hXg
    have hinv := g.smul_mem (1 / 2 : ℝ) h2
    rwa [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at hinv
  -- Step 2: `span S = ⊤`, hence there exists a 2D subspace `W₀` with `hasSO g W₀`.
  have hspanS : Submodule.span ℝ S = ⊤ := by
    have hinv : ∀ u ∈ S, ∀ w ∈ Submodule.span ℝ S, refl u w ∈ Submodule.span ℝ S := by
      intro u hu w hw
      rw [refl_apply]
      exact Submodule.sub_mem _ hw (Submodule.smul_mem _ _ (Submodule.subset_span hu))
    rcases hirred (Submodule.span ℝ S) hinv with hbot | htop
    · -- If `span S = ⊥`, then `S = ∅` (since `‖u‖ = 1`), contradicting irreducibility for `dim ≥ 2`.
      exfalso
      have hSempty : S = ∅ := by
        ext u; simp only [Set.mem_empty_iff_false, iff_false]
        intro hu
        have hmem : u ∈ (⊥ : Submodule ℝ E) := hbot ▸ Submodule.subset_span hu
        rw [Submodule.mem_bot] at hmem
        have := hunit u hu
        rw [hmem, norm_zero] at this
        norm_num at this
      let v : E := (stdOrthonormalBasis ℝ E) ⟨0, by omega⟩
      have hv : v ≠ 0 := by
        intro h
        have h1 := (stdOrthonormalBasis ℝ E).orthonormal.1 ⟨0, by omega⟩
        change ‖v‖ = 1 at h1
        rw [h, norm_zero] at h1
        norm_num at h1
      have hv_inv : ∀ u ∈ S, ∀ w ∈ Submodule.span ℝ ({v} : Set E),
          refl u w ∈ Submodule.span ℝ ({v} : Set E) := by
        intro u hu; rw [hSempty] at hu; exact hu.elim
      rcases hirred (Submodule.span ℝ ({v} : Set E)) hv_inv with h1 | h1
      · have hmem : v ∈ (⊥ : Submodule ℝ E) := h1 ▸ Submodule.subset_span (Set.mem_singleton v)
        rw [Submodule.mem_bot] at hmem
        exact hv hmem
      · have hfr : Module.finrank ℝ (Submodule.span ℝ ({v} : Set E)) = 1 :=
          finrank_span_singleton hv
        rw [h1, finrank_top] at hfr
        omega
    · exact htop
  obtain ⟨X₀, hX₀g, hX₀ne⟩ := hne
  have hex_u₀ : ∃ u₀ ∈ S, X₀ u₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hX₀ne
    ext x
    have hx : x ∈ Submodule.span ℝ S := hspanS ▸ trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · intro u hu; exact hall u hu
    · simp
    · intro a b _ _ ha hb; simp [ha, hb]
    · intro c a _ ha; simp [ha]
  obtain ⟨u₀, hu₀S, hv₀ne⟩ := hex_u₀
  set v₀ := X₀ u₀
  have hu₀v₀_orth : ⟪u₀, v₀⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact isSkew_self_inner (hskew X₀ hX₀g) u₀
  have hu₀ne : u₀ ≠ 0 := by
    intro h; have := hunit u₀ hu₀S; rw [h, norm_zero] at this; norm_num at this
  have hW₀_has : hasSO g (Submodule.span ℝ ({u₀, v₀} : Set E)) :=
    hasSO_span_pair (hstep1 u₀ hu₀S X₀ hX₀g)
  have hW₀_dim : 2 ≤ Module.finrank ℝ (Submodule.span ℝ ({u₀, v₀} : Set E)) := by
    have hli : LinearIndependent ℝ ![u₀, v₀] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
      have h1 : ⟪u₀, c 0 • u₀ + c 1 • v₀⟫_ℝ = 0 := by rw [hc, inner_zero_right]
      have h2 : ⟪v₀, c 0 • u₀ + c 1 • v₀⟫_ℝ = 0 := by rw [hc, inner_zero_right]
      simp only [inner_add_right, inner_smul_right, hu₀v₀_orth,
        show ⟪v₀, u₀⟫_ℝ = 0 by rw [real_inner_comm]; exact hu₀v₀_orth,
        mul_zero, add_zero, zero_add] at h1 h2
      have huu : ⟪u₀, u₀⟫_ℝ ≠ 0 := inner_self_ne_zero.mpr hu₀ne
      have hvv : ⟪v₀, v₀⟫_ℝ ≠ 0 := inner_self_ne_zero.mpr hv₀ne
      intro i
      fin_cases i
      · exact (mul_eq_zero.mp h1).resolve_right huu
      · exact (mul_eq_zero.mp h2).resolve_right hvv
    have hspan_eq : Submodule.span ℝ (Set.range ![u₀, v₀]) = Submodule.span ℝ ({u₀, v₀} : Set E) := by
      congr 1; ext x; simp; tauto
    rw [← hspan_eq, finrank_span_eq_card hli, Fintype.card_fin]
  -- Step 3: Pick `W` of maximal dimension with `hasSO g W`.
  let P : ℕ → Prop := fun k => ∃ W : Submodule ℝ E, Module.finrank ℝ W = k ∧ hasSO g W
  classical
  let kmax := Nat.findGreatest P (Module.finrank ℝ E)
  have hk_ex : P (Module.finrank ℝ (Submodule.span ℝ ({u₀, v₀} : Set E))) :=
    ⟨Submodule.span ℝ ({u₀, v₀} : Set E), rfl, hW₀_has⟩
  have hk_le : Module.finrank ℝ (Submodule.span ℝ ({u₀, v₀} : Set E)) ≤ Module.finrank ℝ E :=
    Submodule.finrank_le _
  have hkmax_ge : Module.finrank ℝ (Submodule.span ℝ ({u₀, v₀} : Set E)) ≤ kmax :=
    Nat.le_findGreatest hk_le hk_ex
  have hkmax_P : P kmax :=
    Nat.findGreatest_spec (m := Module.finrank ℝ (Submodule.span ℝ ({u₀, v₀} : Set E)))
      hk_le hk_ex
  obtain ⟨W, hWdim, hWhas⟩ := hkmax_P
  have hW_ge2 : 2 ≤ Module.finrank ℝ W := by omega
  have hW_max : ∀ W' : Submodule ℝ E, hasSO g W' → Module.finrank ℝ W' ≤ Module.finrank ℝ W := by
    intro W' hW'
    have hle : Module.finrank ℝ W' ≤ Module.finrank ℝ E := Submodule.finrank_le W'
    have hP' : P (Module.finrank ℝ W') := ⟨W', rfl, hW'⟩
    have := Nat.le_findGreatest hle hP'
    omega
  -- Prove every `u ∈ S` lies in `W` or `Wᗮ`.
  have hW_split : ∀ u ∈ S, u ∈ W ∨ u ∈ Wᗮ := by
    intro u huS
    let w : E := W.starProjection u
    let w_perp : E := u - w
    have hw_mem : w ∈ W := W.starProjection_apply_mem u
    have hwp_orth : w_perp ∈ Wᗮ := Submodule.sub_starProjection_mem_orthogonal u
    have hu_eq : u = w + w_perp := by simp [w_perp]
    by_cases hwp0 : w_perp = 0
    · left; rw [hu_eq, hwp0, add_zero]; exact hw_mem
    · by_cases hw0 : w = 0
      · right; rw [hu_eq, hw0, zero_add]; exact hwp_orth
      · -- Contradiction: extend `W` to `W ⊔ span {w_perp}`!
        exfalso
        -- Pick unit vector `e ∈ W` orthogonal to `w`.
        have he_exists : ∃ e ∈ W, ⟪e, w⟫_ℝ = 0 ∧ ‖e‖ = 1 := by
          let L : Submodule ℝ W := Submodule.span ℝ ({(⟨w, hw_mem⟩ : W)} : Set W)
          have hw_sub_ne : (⟨w, hw_mem⟩ : W) ≠ 0 := by
            intro h; exact hw0 (congrArg Subtype.val h)
          have hL_eq : Module.finrank ℝ L = 1 := finrank_span_singleton hw_sub_ne
          have hL_orth_dim : 1 ≤ Module.finrank ℝ (Lᗮ : Submodule ℝ W) := by
            have hadd := Submodule.finrank_add_finrank_orthogonal L
            omega
          have hL_ne : (Lᗮ : Submodule ℝ W) ≠ ⊥ := by
            intro hbot
            rw [hbot, finrank_bot] at hL_orth_dim
            omega
          obtain ⟨e₀, he₀_mem, he₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL_ne
          have he₀_norm_pos : 0 < ‖(e₀ : E)‖ := by
            rw [norm_pos_iff]
            intro h; exact he₀_ne (Subtype.ext h)
          refine ⟨‖(e₀ : E)‖⁻¹ • (e₀ : E), W.smul_mem _ e₀.2, ?_, ?_⟩
          · rw [inner_smul_left, RCLike.conj_to_real]
            have horth : ⟪(⟨w, hw_mem⟩ : W), e₀⟫_ℝ = 0 :=
              he₀_mem ⟨w, hw_mem⟩ (Submodule.subset_span (Set.mem_singleton _))
            have horthE : ⟪w, (e₀ : E)⟫_ℝ = 0 := horth
            rw [real_inner_comm, horthE, mul_zero]
          · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr he₀_norm_pos),
              inv_mul_cancel₀ he₀_norm_pos.ne']
        obtain ⟨e, heW, hew, he_norm⟩ := he_exists
        have hwe : ⟪w, e⟫_ℝ = 0 := by rw [real_inner_comm]; exact hew
        have hwpe : ⟪w_perp, e⟫_ℝ = 0 := by
          rw [real_inner_comm]; exact hwp_orth e heW
        have hwpw : ⟪w_perp, w⟫_ℝ = 0 := by
          rw [real_inner_comm]; exact hwp_orth w hw_mem
        -- `X = w ∧ e ∈ g`, and `X u = -‖w‖^2 • e`.
        have hXg : wedge w e ∈ g := hWhas w hw_mem e heW
        have hXu : wedge w e u = (-⟪w, w⟫_ℝ) • e := by
          rw [wedge_apply, hu_eq, inner_add_right, inner_add_right,
            show ⟪e, w_perp⟫_ℝ = 0 by rw [real_inner_comm]; exact hwpe,
            show ⟪w, w_perp⟫_ℝ = 0 by rw [real_inner_comm]; exact hwpw,
            hew, add_zero, add_zero, zero_smul, zero_sub, neg_smul]
        have hu_wedge_e : wedge u e ∈ g := by
          have h1 := hstep1 u huS (wedge w e) hXg
          rw [hXu, wedge_smul_right] at h1
          have hww_ne : (-⟪w, w⟫_ℝ) ≠ 0 := neg_ne_zero.mpr (inner_self_ne_zero.mpr hw0)
          have h2 := g.smul_mem (-⟪w, w⟫_ℝ)⁻¹ h1
          rwa [smul_smul, inv_mul_cancel₀ hww_ne, one_smul] at h2
        have hwp_wedge_e : wedge w_perp e ∈ g := by
          have : w_perp = u - w := rfl
          rw [this, wedge_sub_left]
          exact g.sub_mem hu_wedge_e hXg
        -- For every `y ∈ W`, `w_perp ∧ y ∈ g`.
        have hwp_wedge_W : ∀ y ∈ W, wedge w_perp y ∈ g := by
          intro y hyW
          let c := ⟪e, y⟫_ℝ
          let z := y - c • e
          have hzW : z ∈ W := W.sub_mem hyW (W.smul_mem c heW)
          have hze : ⟪z, e⟫_ℝ = 0 := by
            have hee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he_norm]; norm_num
            simp only [z, inner_sub_left, inner_smul_left, RCLike.conj_to_real, hee, mul_one, c]
            rw [real_inner_comm]
            ring
          have hwpz : ⟪w_perp, z⟫_ℝ = 0 := by
            rw [real_inner_comm]; exact hwp_orth z hzW
          have hbr : wedge z w_perp ∈ g := by
            rw [← bracket_wedge_wedge he_norm hwpe hze hwpz]
            exact hlie _ hwp_wedge_e _ (hWhas z hzW e heW)
          have hwp_z : wedge w_perp z ∈ g := by
            rw [wedge_antisymm w_perp z]
            exact g.neg_mem hbr
          have hy_eq : y = c • e + z := by simp [z]
          rw [hy_eq, wedge_add_right, wedge_smul_right]
          exact g.add_mem (g.smul_mem c hwp_wedge_e) hwp_z
        -- Therefore `hasSO g (W ⊔ span {w_perp})`.
        have hW'_has : hasSO g (W ⊔ Submodule.span ℝ ({w_perp} : Set E)) := by
          intro a ha b hb
          rw [Submodule.mem_sup] at ha hb
          obtain ⟨y₁, hy₁W, x₁, hx₁, rfl⟩ := ha
          obtain ⟨y₂, hy₂W, x₂, hx₂, rfl⟩ := hb
          rw [Submodule.mem_span_singleton] at hx₁ hx₂
          obtain ⟨α₁, rfl⟩ := hx₁
          obtain ⟨α₂, rfl⟩ := hx₂
          rw [wedge_add_left, wedge_add_right, wedge_add_right,
            wedge_smul_left, wedge_smul_right, wedge_smul_left, wedge_smul_right,
            wedge_self, smul_zero, smul_zero, add_zero]
          have h1 : wedge y₁ y₂ ∈ g := hWhas y₁ hy₁W y₂ hy₂W
          have h2 : wedge y₁ w_perp ∈ g := by
            rw [wedge_antisymm]; exact g.neg_mem (hwp_wedge_W y₁ hy₁W)
          have h3 : wedge w_perp y₂ ∈ g := hwp_wedge_W y₂ hy₂W
          exact g.add_mem (g.add_mem h1 (g.smul_mem α₂ h2)) (g.smul_mem α₁ h3)
        -- Strict dimension increase contradicts maximality of `W`.
        have hW_lt : W < W ⊔ Submodule.span ℝ ({w_perp} : Set E) := by
          rw [lt_iff_le_and_ne]
          refine ⟨le_sup_left, ?_⟩
          intro heq
          have hmem : w_perp ∈ W := heq ▸ Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
          have hzero : ⟪w_perp, w_perp⟫_ℝ = 0 := hwp_orth w_perp hmem
          exact hwp0 (inner_self_eq_zero.mp hzero)
        have hdim_lt : Module.finrank ℝ W <
            Module.finrank ℝ ↥(W ⊔ Submodule.span ℝ ({w_perp} : Set E)) :=
          Submodule.finrank_lt_finrank_of_lt hW_lt
        have hdim_le := hW_max _ hW'_has
        omega
  -- `W` is `r_u`-invariant for every `u ∈ S`, hence `W = ⊤` by irreducibility.
  have hW_inv : ∀ u ∈ S, ∀ w ∈ W, refl u w ∈ W := by
    intro u huS w hwW
    rw [refl_apply]
    rcases hW_split u huS with huW | huOrth
    · exact W.sub_mem hwW (W.smul_mem _ huW)
    · have : ⟪u, w⟫_ℝ = 0 := by rw [real_inner_comm]; exact huOrth w hwW
      rw [this, mul_zero, zero_smul, sub_zero]
      exact hwW
  have hW_ne_bot : W ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hW_ge2
    omega
  have hW_top : W = ⊤ := (hirred W hW_inv).resolve_left hW_ne_bot
  rw [hW_top] at hWhas
  intro Y hY
  exact mem_of_isSkew_of_hasSO_top hWhas hY

end PolyhedralBilliards.LieDensity

-- Axiom audit: verify only standard Lean/Mathlib axioms are used.

end
