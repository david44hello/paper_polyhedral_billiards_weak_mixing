-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.Defs
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Section 2.4 & Section 5.2: Polytope Metric Double Dynamics and Deduction of Theorem 1.3

Formalization of the dynamical and group-theoretic core of Proposition 2.6 and the complete proof
of Theorem 1.3 (`thm:polytope-wm`, Section 5.2):

1. Measure-preserving factors inherit ergodicity, weak mixing, and embed `L^2` eigenspaces
   isometrically.
2. Index-2 orientation-preserving subgroup `Γ^+(Q) = Γ(Q) ∩ SO(d)`, determinant `±1` on `O(E)`,
   `orthDet (reflOrth u hu) = -1`, pair-product generation `Γ^+ = ⟨R_i R_j⟩`, and density transfer
   `Dense Γ → clos(Γ^+) = SO(E)`.
3. Compactness of `O(E)`, transitivity of `SO(d)` on `S^{d-1}`, closure invariance in
   `L^2(S^{d-1}, σ)`, and explicit nonconstant continuous invariant functions on `S^{d-1}` when `Γ`
   is finite, reducible, or closed non-transitive.
4. Euclidean metric double gluing algebra (Proposition 2.6(b)–(c)) and the simplex automatic
   irreducibility lemma (§1.2).
5. Complete assembly of Theorem 1.3(a)–(b) from Theorem 1.2, Proposition 2.6, and Theorem 5.3.
-/

@[expose] public section

namespace PolyhedralBilliards

open scoped BigOperators InnerProductSpace ENNReal Topology Pointwise
open MeasureTheory Set Metric Filter

/-! ## 1. Measure-Preserving Factor Dynamics -/

namespace MeasurePreservingFlow

section FactorDynamics

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- A measure-preserving factor of an ergodic flow is ergodic. -/
theorem isErgodic_of_factor (Φ_X : MeasurePreservingFlow X μ) (Φ_Y : MeasurePreservingFlow Y ν)
    (π : X → Y) (hπ : MeasurePreserving π μ ν)
    (hcomm : ∀ t : ℝ, π ∘ Φ_X.flow t =ᵐ[μ] Φ_Y.flow t ∘ π)
    (hErg : Φ_X.IsErgodic) : Φ_Y.IsErgodic := by
  intro A hA hinv
  have hB_meas : MeasurableSet (π ⁻¹' A) := hA.preimage hπ.measurable
  have hB_inv : ∀ t : ℝ, (Φ_X.flow t ⁻¹' (π ⁻¹' A) : Set X) =ᵐ[μ] (π ⁻¹' A : Set X) := by
    intro t
    have h1 := hcomm t
    have h2 : ∀ᵐ x ∂μ, (π x ∈ Φ_Y.flow t ⁻¹' A) ↔ (π x ∈ A) := by
      filter_upwards [hπ.quasiMeasurePreserving.ae (hinv t)] with x hx
      exact hx
    filter_upwards [h1, h2] with x hx1 hx2
    change (π (Φ_X.flow t x) ∈ A) ↔ (π x ∈ A)
    change π (Φ_X.flow t x) = Φ_Y.flow t (π x) at hx1
    rw [hx1]
    exact hx2
  rcases hErg (π ⁻¹' A) hB_meas hB_inv with h0 | hc0
  · left
    rw [← hπ.measure_preimage hA.nullMeasurableSet]
    exact h0
  · right
    rw [← hπ.measure_preimage hA.compl.nullMeasurableSet]
    simpa [Set.preimage_compl] using hc0

/-- A measure-preserving factor of a weakly mixing flow is weakly mixing. -/
theorem isWeaklyMixing_of_factor (Φ_X : MeasurePreservingFlow X μ) (Φ_Y : MeasurePreservingFlow Y ν)
    (π : X → Y) (hπ : MeasurePreserving π μ ν)
    (hcomm : ∀ t : ℝ, π ∘ Φ_X.flow t =ᵐ[μ] Φ_Y.flow t ∘ π)
    (hWM : Φ_X.IsWeaklyMixing) : Φ_Y.IsWeaklyMixing := by
  refine isErgodic_of_factor Φ_X.prodSelf Φ_Y.prodSelf (Prod.map π π) (hπ.prod hπ) ?_ hWM
  intro t
  have h1 := Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ) |>.ae (hcomm t)
  have h2 := Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ) |>.ae (hcomm t)
  filter_upwards [h1, h2] with p hp1 hp2
  exact Prod.ext hp1 hp2

/-- Weak mixing implies ergodicity (via the first-coordinate factor `Prod.fst`). -/
theorem isErgodic_of_isWeaklyMixing (Φ : MeasurePreservingFlow X μ) (hWM : Φ.IsWeaklyMixing) :
    Φ.IsErgodic :=
  isErgodic_of_factor Φ.prodSelf Φ Prod.fst MeasureTheory.measurePreserving_fst
    (fun _ => Filter.EventuallyEq.rfl) hWM

/-- Isometric pullback `f ↦ f ∘ π` on `L^2` induced by a measure-preserving map `π`. -/
noncomputable def lpPullback (π : X → Y) (hπ : MeasurePreserving π μ ν) :
    Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 μ where
  toFun := Lp.compMeasurePreserving π hπ
  map_add' f g := (Lp.compMeasurePreserving π hπ).map_add f g
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (c • f) hπ,
      Lp.coeFn_smul c (Lp.compMeasurePreserving π hπ f),
      hπ.quasiMeasurePreserving.ae (Lp.coeFn_smul c f),
      Lp.coeFn_compMeasurePreserving f hπ] with x h1 h2 h3 h4
    simp only [RingHom.id_apply, Pi.smul_apply, Function.comp_apply] at h1 h2 h3 h4 ⊢
    rw [h1, h2, h3, h4]
  norm_map' f := Lp.norm_compMeasurePreserving f hπ

/-- `lpPullback` intertwines the Koopman operators `U_t`. -/
lemma koopmanOp_lpPullback (Φ_X : MeasurePreservingFlow X μ) (Φ_Y : MeasurePreservingFlow Y ν)
    (π : X → Y) (hπ : MeasurePreserving π μ ν)
    (hcomm : ∀ t : ℝ, π ∘ Φ_X.flow t =ᵐ[μ] Φ_Y.flow t ∘ π)
    (t : ℝ) (f : Lp ℂ 2 ν) :
    Φ_X.koopmanOp t (lpPullback π hπ f) = lpPullback π hπ (Φ_Y.koopmanOp t f) := by
  apply Lp.ext
  have h1 := Lp.coeFn_compMeasurePreserving (lpPullback π hπ f) (Φ_X.measurePreserving t)
  have h2 := (Φ_X.measurePreserving t).quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving f hπ)
  have h3 := Lp.coeFn_compMeasurePreserving (Φ_Y.koopmanOp t f) hπ
  have h4 := hπ.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving f (Φ_Y.measurePreserving t))
  filter_upwards [h1, h2, h3, h4, hcomm t] with x hx1 hx2 hx3 hx4 hxc
  change (Φ_X.koopmanOp t (lpPullback π hπ f)) x = (lpPullback π hπ (Φ_Y.koopmanOp t f)) x
  have hL : (Φ_X.koopmanOp t (lpPullback π hπ f)) x = (lpPullback π hπ f) (Φ_X.flow t x) := hx1
  have hL2 : (lpPullback π hπ f) (Φ_X.flow t x) = f (π (Φ_X.flow t x)) := hx2
  have hR : (lpPullback π hπ (Φ_Y.koopmanOp t f)) x = (Φ_Y.koopmanOp t f) (π x) := hx3
  have hR2 : (Φ_Y.koopmanOp t f) (π x) = f (Φ_Y.flow t (π x)) := hx4
  rw [hL, hL2, hR, hR2]
  exact congrArg f hxc

/-- Pullback `f ↦ f ∘ π` restricts to a linear isometric embedding of `L^2` eigenspaces
    `E_λ(Φ_Y) →ₗᵢ[ℂ] E_λ(Φ_X)`. -/
noncomputable def eigenspace_pullback (Φ_X : MeasurePreservingFlow X μ)
    (Φ_Y : MeasurePreservingFlow Y ν) (π : X → Y) (hπ : MeasurePreserving π μ ν)
    (hcomm : ∀ t : ℝ, π ∘ Φ_X.flow t =ᵐ[μ] Φ_Y.flow t ∘ π) (lam : ℝ) :
    Φ_Y.eigenspace lam →ₗᵢ[ℂ] Φ_X.eigenspace lam where
  toFun f :=
    ⟨lpPullback π hπ f.1, by
      intro t
      rw [koopmanOp_lpPullback Φ_X Φ_Y π hπ hcomm t f.1, f.2 t, map_smul]⟩
  map_add' f g := Subtype.ext (map_add (lpPullback π hπ) f.1 g.1)
  map_smul' c f := Subtype.ext (map_smul (lpPullback π hπ) c f.1)
  norm_map' f := (lpPullback π hπ).norm_map f.1

/-- If `E_λ(Φ_X) = ⊥` on an extension, then `E_λ(Φ_Y) = ⊥` on any measure-preserving factor. -/
theorem eigenspace_eq_bot_of_factor (Φ_X : MeasurePreservingFlow X μ)
    (Φ_Y : MeasurePreservingFlow Y ν) (π : X → Y) (hπ : MeasurePreserving π μ ν)
    (hcomm : ∀ t : ℝ, π ∘ Φ_X.flow t =ᵐ[μ] Φ_Y.flow t ∘ π) (lam : ℝ)
    (hbot : Φ_X.eigenspace lam = ⊥) : Φ_Y.eigenspace lam = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  let emb := eigenspace_pullback Φ_X Φ_Y π hπ hcomm lam
  have him : (emb ⟨f, hf⟩).1 = 0 := by
    have hmem : (emb ⟨f, hf⟩).1 ∈ (⊥ : Submodule ℂ (Lp ℂ 2 μ)) := hbot ▸ (emb ⟨f, hf⟩).2
    exact hmem
  have hzero : emb ⟨f, hf⟩ = 0 := Subtype.ext him
  have hinj : (⟨f, hf⟩ : Φ_Y.eigenspace lam) = 0 := emb.injective (by simpa using hzero)
  exact congrArg Subtype.val hinj

/-- Any real-valued measurable flow-invariant function on an ergodic probability space is
    a.e. constant. -/
lemma ae_const_of_real_invariant_of_isErgodic (Φ : MeasurePreservingFlow X μ)
    (hErg : Φ.IsErgodic) {u : X → ℝ} (hu_meas : Measurable u)
    (hu_inv : ∀ t : ℝ, (fun x => u (Φ.flow t x)) =ᵐ[μ] u) :
    ∃ a : ℝ, u =ᵐ[μ] fun _ => a := by
  let S : Set ℝ := { r : ℝ | μ { x | u x ≤ r } = 1 }
  have h01 : ∀ r : ℝ, μ { x | u x ≤ r } = 0 ∨ μ { x | u x ≤ r } = 1 := by
    intro r
    have hA_meas : MeasurableSet { x | u x ≤ r } := hu_meas measurableSet_Iic
    have hA_inv : ∀ t : ℝ, (Φ.flow t ⁻¹' { x | u x ≤ r } : Set X) =ᵐ[μ] { x | u x ≤ r } := by
      intro t
      filter_upwards [hu_inv t] with x hx
      change (u (Φ.flow t x) ≤ r) ↔ (u x ≤ r)
      rw [hx]
    rcases hErg _ hA_meas hA_inv with h0 | hc0
    · left; exact h0
    · right
      have hsum : μ { x | u x ≤ r } + μ { x | u x ≤ r }ᶜ = μ Set.univ :=
        measure_add_measure_compl hA_meas
      rw [hc0, add_zero, measure_univ] at hsum
      exact hsum
  have hS_nonempty : S.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have hall0 : ∀ n : ℕ, μ { x | u x ≤ (n : ℝ) } = 0 := by
      intro n
      rcases h01 (n : ℝ) with h0 | h1
      · exact h0
      · exfalso
        have : (n : ℝ) ∈ S := h1
        rw [hne] at this
        exact this
    have hunion : (⋃ n : ℕ, { x | u x ≤ (n : ℝ) }) = Set.univ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact exists_nat_ge (u x)
    have hzero : μ Set.univ = 0 := by
      rw [← hunion]
      exact measure_iUnion_null hall0
    rw [measure_univ] at hzero
    exact one_ne_zero hzero
  have hS_bddBelow : BddBelow S := by
    by_contra hnb
    have hall1 : ∀ n : ℕ, μ { x | u x ≤ -(n : ℝ) } = 1 := by
      intro n
      have hlt : ∃ r ∈ S, r < -(n : ℝ) := by
        by_contra h
        push Not at h
        exact hnb ⟨-(n : ℝ), fun r hr => h r hr⟩
      rcases hlt with ⟨r, hr, hrlt⟩
      have hle : μ { x | u x ≤ r } ≤ μ { x | u x ≤ -(n : ℝ) } :=
        measure_mono (fun x hx => le_trans hx hrlt.le)
      have htop : μ { x | u x ≤ -(n : ℝ) } ≤ 1 := by
        simpa [measure_univ] using measure_mono (μ := μ) (Set.subset_univ { x | u x ≤ -(n : ℝ) })
      rw [hr] at hle
      exact le_antisymm htop hle
    have hcompl0 : ∀ n : ℕ, μ { x | -(n : ℝ) < u x } = 0 := by
      intro n
      have hmeas : MeasurableSet { x | u x ≤ -(n : ℝ) } := hu_meas measurableSet_Iic
      have hsum := measure_add_measure_compl (μ := μ) hmeas
      rw [hall1 n, measure_univ] at hsum
      have hceq : { x | u x ≤ -(n : ℝ) }ᶜ = { x | -(n : ℝ) < u x } := by
        ext x; simp [not_le]
      rw [hceq] at hsum
      exact ENNReal.add_right_inj (ENNReal.one_ne_top) |>.mp (by simpa using hsum)
    have hunion : (⋃ n : ℕ, { x | -(n : ℝ) < u x }) = Set.univ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_gt (-u x)
      exact ⟨n, by linarith⟩
    have hzero : μ Set.univ = 0 := by
      rw [← hunion]
      exact measure_iUnion_null hcompl0
    rw [measure_univ] at hzero
    exact one_ne_zero hzero
  let a : ℝ := sInf S
  refine ⟨a, ?_⟩
  have hle_a : ∀ᵐ x ∂μ, u x ≤ a := by
    have hstep : ∀ n : ℕ, ∀ᵐ x ∂μ, u x ≤ a + 1 / ((n : ℝ) + 1) := by
      intro n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      obtain ⟨r, hrS, hrlt⟩ := Real.lt_sInf_add_pos hS_nonempty hpos
      have hcompl0 : μ { x | u x ≤ r }ᶜ = 0 := by
        have hmeas : MeasurableSet { x | u x ≤ r } := hu_meas measurableSet_Iic
        have hsum := measure_add_measure_compl (μ := μ) hmeas
        rw [hrS, measure_univ] at hsum
        exact ENNReal.add_right_inj ENNReal.one_ne_top |>.mp (by simpa using hsum)
      have hae_r : ∀ᵐ x ∂μ, u x ≤ r := by
        rw [ae_iff]
        simpa [Set.compl_def] using hcompl0
      filter_upwards [hae_r] with x hx
      linarith
    filter_upwards [ae_all_iff.mpr hstep] with x hx
    by_contra hgt
    push Not at hgt
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
    have hxn := hx n
    linarith
  have hge_a : ∀ᵐ x ∂μ, a ≤ u x := by
    have hstep : ∀ n : ℕ, ∀ᵐ x ∂μ, a - 1 / ((n : ℝ) + 1) < u x := by
      intro n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hnotS : a - 1 / ((n : ℝ) + 1) ∉ S := fun hmem => by
        have hle := csInf_le hS_bddBelow hmem
        linarith
      have h0 : μ { x | u x ≤ a - 1 / ((n : ℝ) + 1) } = 0 := by
        rcases h01 (a - 1 / ((n : ℝ) + 1)) with h | h
        · exact h
        · exact absurd h hnotS
      rw [ae_iff]
      simpa [not_lt] using h0
    filter_upwards [ae_all_iff.mpr hstep] with x hx
    by_contra hlt
    push Not at hlt
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
    have hxn := hx n
    linarith
  filter_upwards [hle_a, hge_a] with x h1 h2
  exact le_antisymm h1 h2

/-- If `Φ` is ergodic, every `f ∈ E_0(Φ)` is a.e. constant. -/
theorem ae_const_of_mem_eigenspace_zero_of_isErgodic (Φ : MeasurePreservingFlow X μ)
    (hErg : Φ.IsErgodic) {f : Lp ℂ 2 μ} (hf : f ∈ Φ.eigenspace 0) :
    ∃ c : ℂ, f =ᵐ[μ] fun _ => c := by
  have hinv_f : ∀ t : ℝ, (fun x => f (Φ.flow t x)) =ᵐ[μ] f := by
    intro t
    have hft := hf t
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_smul] at hft
    have hcoe := Lp.coeFn_compMeasurePreserving f (Φ.measurePreserving t)
    have hcoe2 : (Φ.koopmanOp t f : X → ℂ) =ᵐ[μ] (f : X → ℂ) := by
      rw [hft]
    filter_upwards [hcoe, hcoe2] with x hx1 hx2
    rw [← hx2]
    exact hx1.symm
  have haes : AEStronglyMeasurable f μ := Lp.aestronglyMeasurable f
  let g : X → ℂ := haes.mk f
  have hg_meas : Measurable g := haes.stronglyMeasurable_mk.measurable
  have hfg : f =ᵐ[μ] g := haes.ae_eq_mk
  have hg_inv : ∀ t : ℝ, (fun x => g (Φ.flow t x)) =ᵐ[μ] g := by
    intro t
    have h1 := (Φ.measurePreserving t).quasiMeasurePreserving.ae hfg
    filter_upwards [hinv_f t, hfg, h1] with x hx1 hx2 hx3
    rw [← hx3, hx1, hx2]
  have hre_inv : ∀ t : ℝ, (fun x => (g (Φ.flow t x)).re) =ᵐ[μ] (fun x => (g x).re) := by
    intro t
    filter_upwards [hg_inv t] with x hx
    exact congrArg Complex.re hx
  have him_inv : ∀ t : ℝ, (fun x => (g (Φ.flow t x)).im) =ᵐ[μ] (fun x => (g x).im) := by
    intro t
    filter_upwards [hg_inv t] with x hx
    exact congrArg Complex.im hx
  obtain ⟨a, ha⟩ := ae_const_of_real_invariant_of_isErgodic Φ hErg
    (Complex.continuous_re.measurable.comp hg_meas) hre_inv
  obtain ⟨b, hb⟩ := ae_const_of_real_invariant_of_isErgodic Φ hErg
    (Complex.continuous_im.measurable.comp hg_meas) him_inv
  refine ⟨⟨a, b⟩, ?_⟩
  filter_upwards [hfg, ha, hb] with x h1 h2 h3
  rw [h1]
  exact Complex.ext h2 h3

end FactorDynamics

end MeasurePreservingFlow

/-! ## 2. Orientation-Preserving Subgroup `Γ^+(Q) = Γ(Q) ∩ SO(d)` and Density Transfer -/

section OrientPreserving

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `O(E)` is a topological group (as a closed subgroup of `(E →L[ℝ] E)ˣ`). -/
instance instIsTopologicalGroup_orthGroup : IsTopologicalGroup (OrthGroup E) :=
  inferInstanceAs (IsTopologicalGroup (OrthGroup E).toSubgroup)

/-- Orientation-preserving subgroup `Γ^+ = Γ ∩ SO(E)` of a subgroup `Γ ≤ O(E)`. -/
noncomputable def orientPreservingSubgroup [FiniteDimensional ℝ E]
    (Γ : Subgroup (OrthGroup E)) : Subgroup (OrthGroup E) :=
  Γ ⊓ SpecialOrthGroup E

@[simp] lemma orthApply_one (x : E) : orthApply (1 : OrthGroup E) x = x := rfl

@[simp] lemma orthApply_mul (g h : OrthGroup E) (x : E) :
    orthApply (g * h) x = orthApply g (orthApply h x) := rfl

@[simp] lemma orthApply_inv_apply (g : OrthGroup E) (x : E) :
    orthApply g⁻¹ (orthApply g x) = x := by
  change (g.1⁻¹ * g.1).val x = x
  simp

@[simp] lemma orthApply_apply_inv (g : OrthGroup E) (x : E) :
    orthApply g (orthApply g⁻¹ x) = x := by
  change (g.1 * g.1⁻¹).val x = x
  simp

lemma orthApply_norm (g : OrthGroup E) (x : E) : ‖orthApply g x‖ = ‖x‖ :=
  g.2 x

lemma orthApply_inner (g : OrthGroup E) (x y : E) :
    ⟪orthApply g x, orthApply g y⟫_ℝ = ⟪x, y⟫_ℝ :=
  (orthToLinearIsometryEquiv g).inner_map_map x y

lemma isometry_orthApply (g : OrthGroup E) : Isometry (orthApply g) :=
  (orthToLinearIsometryEquiv g).isometry

lemma orthApply_map_add (g : OrthGroup E) (x y : E) :
    orthApply g (x + y) = orthApply g x + orthApply g y :=
  g.1.val.map_add x y

lemma orthApply_map_sub (g : OrthGroup E) (x y : E) :
    orthApply g (x - y) = orthApply g x - orthApply g y :=
  g.1.val.map_sub x y

lemma orthApply_map_smul (g : OrthGroup E) (c : ℝ) (x : E) :
    orthApply g (c • x) = c • orthApply g x :=
  g.1.val.map_smul c x

@[simp] lemma reflOrth_apply {u : E} (hu : ‖u‖ = 1) (w : E) :
    orthApply (reflOrth u hu) w = w - (2 * ⟪u, w⟫_ℝ) • u :=
  reflCLM_apply u w

@[simp] lemma double_reflOrth_mul_self {u : E} (hu : ‖u‖ = 1) :
    reflOrth u hu * reflOrth u hu = 1 := by
  ext x
  change (reflCLM u).comp (reflCLM u) x = x
  rw [reflCLM_comp_self hu]
  rfl

@[simp] lemma reflOrth_inv {u : E} (hu : ‖u‖ = 1) :
    (reflOrth u hu)⁻¹ = reflOrth u hu := by
  rw [inv_eq_iff_mul_eq_one]
  exact double_reflOrth_mul_self hu

section FiniteDimDet

variable [FiniteDimensional ℝ E]

@[simp] lemma orthDet_one : orthDet (1 : OrthGroup E) = 1 := by
  simp [orthDet]

lemma orthDet_mul (a b : OrthGroup E) : orthDet (a * b) = orthDet a * orthDet b := by
  change LinearMap.det (a.1.val.toLinearMap.comp b.1.val.toLinearMap) =
    LinearMap.det a.1.val.toLinearMap * LinearMap.det b.1.val.toLinearMap
  exact LinearMap.det_comp _ _

lemma orthDet_inv (a : OrthGroup E) : orthDet a⁻¹ = (orthDet a)⁻¹ := by
  have h : orthDet a * orthDet a⁻¹ = 1 := by
    rw [← orthDet_mul, mul_inv_cancel, orthDet_one]
  exact eq_inv_of_mul_eq_one_right h

/-- Continuity of `orthDet : O(E) → ℝ` on finite-dimensional `E`. -/
lemma continuous_orthDet : Continuous (orthDet : OrthGroup E → ℝ) := by
  let b := stdOrthonormalBasis ℝ E
  have heq : (orthDet : OrthGroup E → ℝ) =
      fun g => (LinearMap.toMatrix b.toBasis b.toBasis g.1.val.toLinearMap).det := by
    funext g
    exact (LinearMap.det_toMatrix b.toBasis g.1.val.toLinearMap).symm
  rw [heq]
  refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
  have hcoord : (fun g : OrthGroup E =>
      LinearMap.toMatrix b.toBasis b.toBasis g.1.val.toLinearMap i j) =
      fun g => (b.repr (g.1.val (b j))) i := by
    funext g
    simp [LinearMap.toMatrix_apply]
  rw [hcoord]
  have h1 : Continuous (fun g : OrthGroup E => g.1.val (b j)) :=
    (ContinuousLinearMap.apply ℝ E (b j)).continuous.comp
      (Units.continuous_val.comp continuous_subtypeVal)
  have h2 : Continuous (fun v : E => (b.repr v) i) :=
    (EuclideanSpace.proj i).continuous.comp b.repr.continuous
  exact h2.comp h1

lemma isClosed_specialOrthGroup : IsClosed (SpecialOrthGroup E : Set (OrthGroup E)) := by
  change IsClosed { g : OrthGroup E | orthDet g = 1 }
  exact isClosed_eq continuous_orthDet continuous_const

/-- Every hyperplane reflection has determinant `-1`. -/
theorem reflOrth_det_neg_one {u : E} (hu : ‖u‖ = 1) :
    orthDet (reflOrth u hu) = -1 := by
  have hu_ne : u ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hu
    norm_num at hu
  let K : Submodule ℝ E := ℝ ∙ u
  have hcompl : IsCompl K Kᗮ := K.isCompl_orthogonal
  let bK : Module.Basis Unit ℝ K :=
    (Module.Basis.singleton Unit ℝ).map
      (LinearEquiv.toSpanNonzeroSingleton ℝ E u hu_ne)
  let bW : Module.Basis (Fin (Module.finrank ℝ Kᗮ)) ℝ Kᗮ := Module.finBasis ℝ Kᗮ
  let e : (K × Kᗮ) ≃ₗ[ℝ] E := Submodule.prodEquivOfIsCompl K Kᗮ hcompl
  let b : Module.Basis (Unit ⊕ Fin (Module.finrank ℝ Kᗮ)) ℝ E := (bK.prod bW).map e
  have hb_inl : b (Sum.inl ()) = u := by
    simp only [b, bK, e, Submodule.prodEquivOfIsCompl]
    simp
    change (1 : ℝ) • u + 0 = u
    simp
  have hb_inr : ∀ j, b (Sum.inr j) ∈ Kᗮ := by
    intro j
    have heq : b (Sum.inr j) = (bW j : E) := by
      simp only [b, e, Submodule.prodEquivOfIsCompl]
      simp
      change (0 : E) + (bW j : E) = (bW j : E)
      simp
    rw [heq]
    exact (bW j).2
  have hdiag : LinearMap.toMatrix b b (reflCLM u).toLinearMap =
      Matrix.diagonal (Sum.elim (fun _ => (-1 : ℝ)) (fun _ => (1 : ℝ))) := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    cases j with
    | inl x =>
      cases x
      have hmap : (reflCLM u).toLinearMap (b (Sum.inl ())) = (-1 : ℝ) • b (Sum.inl ()) := by
        rw [hb_inl]
        change reflCLM u u = (-1 : ℝ) • u
        have huu : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
        rw [reflCLM_apply, huu]
        module
      rw [hmap, map_smul, smul_apply, b.repr_self]
      by_cases hij : i = Sum.inl ()
      · subst hij; simp
      · simp [hij, Finsupp.single_eq_of_ne hij]
    | inr j =>
      have hinner : ⟪u, b (Sum.inr j)⟫_ℝ = 0 := by
        have hmem : b (Sum.inr j) ∈ Kᗮ := hb_inr j
        rw [Submodule.mem_orthogonal] at hmem
        exact hmem u (Submodule.mem_span_singleton_self u)
      have hmap : (reflCLM u).toLinearMap (b (Sum.inr j)) = (1 : ℝ) • b (Sum.inr j) := by
        change reflCLM u (b (Sum.inr j)) = (1 : ℝ) • b (Sum.inr j)
        rw [reflCLM_apply, hinner]
        simp
      rw [hmap, map_smul, smul_apply, b.repr_self]
      by_cases hij : i = Sum.inr j
      · subst hij; simp
      · simp [hij, Finsupp.single_eq_of_ne hij]
  change LinearMap.det (reflCLM u).toLinearMap = -1
  rw [← LinearMap.det_toMatrix b, hdiag, Matrix.det_diagonal]
  simp [Fintype.prod_sum_type]

/-- Every orthogonal transformation has determinant `1` or `-1`. -/
theorem double_orthDet_eq_pos_or_neg_one (g : OrthGroup E) :
    orthDet g = 1 ∨ orthDet g = -1 := by
  let b := stdOrthonormalBasis ℝ E
  let M := LinearMap.toMatrix b.toBasis b.toBasis g.1.val.toLinearMap
  have hMtM : M.transpose * M = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hentry : ∀ k l, M k l = ⟪b k, orthApply g (b l)⟫_ℝ := by
      intro k l
      simp only [M, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
        OrthonormalBasis.coe_toBasis_repr_apply]
      exact b.repr_apply_apply (orthApply g (b l)) k
    simp only [Matrix.transpose_apply, hentry]
    have hparseval : ∑ k, ⟪b k, orthApply g (b i)⟫_ℝ * ⟪b k, orthApply g (b j)⟫_ℝ =
        ⟪orthApply g (b i), orthApply g (b j)⟫_ℝ := by
      have hsum := b.sum_inner_mul_inner (orthApply g (b i)) (orthApply g (b j))
      simpa [real_inner_comm] using hsum
    rw [hparseval, orthApply_inner]
    exact orthonormal_iff_ite.mp b.orthonormal i j
  have hdet_sq : orthDet g * orthDet g = 1 := by
    have hMdet : M.det = orthDet g := LinearMap.det_toMatrix b.toBasis g.1.val.toLinearMap
    have h1 : (M.transpose * M).det = 1 := by rw [hMtM, Matrix.det_one]
    rw [Matrix.det_mul, Matrix.det_transpose, hMdet] at h1
    exact h1
  have hfac : (orthDet g - 1) * (orthDet g + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hfac with h1 | h2
  · left; linarith
  · right; linarith

/-- The orientation-preserving subgroup of a reflection subgroup `Γ = reflectionSubgroup S hS` is
    generated by all pairwise products `r_u * r_v` (`u, v ∈ S`). -/
theorem orientPreserving_eq_closure_pairs (S : Set E) (hS : ∀ u ∈ S, ‖u‖ = 1) :
    orientPreservingSubgroup (reflectionSubgroup S hS) =
      Subgroup.closure
        { g : OrthGroup E | ∃ u, ∃ hu : u ∈ S, ∃ v, ∃ hv : v ∈ S,
            g = reflOrth u (hS u hu) * reflOrth v (hS v hv) } := by
  let P := Subgroup.closure
    { g : OrthGroup E | ∃ u, ∃ hu : u ∈ S, ∃ v, ∃ hv : v ∈ S,
        g = reflOrth u (hS u hu) * reflOrth v (hS v hv) }
  apply le_antisymm
  · -- First show `P` is invariant under conjugation by any `r_u` (`u ∈ S`).
    have hP_conj : ∀ p ∈ P, ∀ u, ∀ hu : u ∈ S,
        reflOrth u (hS u hu) * p * reflOrth u (hS u hu) ∈ P := by
      intro p hp
      refine Subgroup.closure_induction
        (p := fun p _ => ∀ u, ∀ hu : u ∈ S, reflOrth u (hS u hu) * p * reflOrth u (hS u hu) ∈ P)
        ?_ ?_ ?_ ?_ hp
      · rintro _ ⟨a, ha, b, hb, rfl⟩ u hu
        have h1 : reflOrth u (hS u hu) * reflOrth a (hS a ha) ∈ P :=
          Subgroup.subset_closure ⟨u, hu, a, ha, rfl⟩
        have h2 : reflOrth b (hS b hb) * reflOrth u (hS u hu) ∈ P :=
          Subgroup.subset_closure ⟨b, hb, u, hu, rfl⟩
        have heq : reflOrth u (hS u hu) * (reflOrth a (hS a ha) * reflOrth b (hS b hb)) *
            reflOrth u (hS u hu) =
            (reflOrth u (hS u hu) * reflOrth a (hS a ha)) *
            (reflOrth b (hS b hb) * reflOrth u (hS u hu)) := by group
        rw [heq]
        exact P.mul_mem h1 h2
      · intro u hu
        simp [double_reflOrth_mul_self, P.one_mem]
      · intro x y _ _ hx hy u hu
        have heq : reflOrth u (hS u hu) * (x * y) * reflOrth u (hS u hu) =
            (reflOrth u (hS u hu) * x * reflOrth u (hS u hu)) *
            (reflOrth u (hS u hu) * y * reflOrth u (hS u hu)) := by
          calc reflOrth u (hS u hu) * (x * y) * reflOrth u (hS u hu)
              = reflOrth u (hS u hu) * x * (reflOrth u (hS u hu) * reflOrth u (hS u hu)) *
                  y * reflOrth u (hS u hu) := by rw [double_reflOrth_mul_self]; group
            _ = _ := by group
        rw [heq]
        exact P.mul_mem (hx u hu) (hy u hu)
      · intro x _ hx u hu
        have heq : reflOrth u (hS u hu) * x⁻¹ * reflOrth u (hS u hu) =
            (reflOrth u (hS u hu) * x * reflOrth u (hS u hu))⁻¹ := by
          simp [mul_assoc, reflOrth_inv]
        rw [heq]
        exact P.inv_mem (hx u hu)
    -- Now induct on `g ∈ reflectionSubgroup S hS`.
    have hind : ∀ g ∈ reflectionSubgroup S hS,
        (orthDet g = 1 → g ∈ P) ∧
        (orthDet g = -1 → ∀ u, ∀ hu : u ∈ S, reflOrth u (hS u hu) * g ∈ P) := by
      intro g hg
      refine Subgroup.closure_induction
        (p := fun g _ => (orthDet g = 1 → g ∈ P) ∧
          (orthDet g = -1 → ∀ u, ∀ hu : u ∈ S, reflOrth u (hS u hu) * g ∈ P))
        ?_ ?_ ?_ ?_ hg
      · rintro _ ⟨v, hv, rfl⟩
        refine ⟨fun h1 => ?_, fun _ u hu => Subgroup.subset_closure ⟨u, hu, v, hv, rfl⟩⟩
        rw [reflOrth_det_neg_one] at h1
        norm_num at h1
      · refine ⟨fun _ => P.one_mem, fun hneg => ?_⟩
        rw [orthDet_one] at hneg
        norm_num at hneg
      · intro x y hx_mem hy_mem hx hy
        rcases double_orthDet_eq_pos_or_neg_one x with hx1 | hxm
        · rcases double_orthDet_eq_pos_or_neg_one y with hy1 | hym
          · refine ⟨fun _ => P.mul_mem (hx.1 hx1) (hy.1 hy1), fun hneg => ?_⟩
            rw [orthDet_mul, hx1, hy1] at hneg; norm_num at hneg
          · refine ⟨fun h1 => ?_, fun _ u hu => ?_⟩
            · rw [orthDet_mul, hx1, hym] at h1; norm_num at h1
            · have h1 := hP_conj x (hx.1 hx1) u hu
              have h2 := hy.2 hym u hu
              have heq : reflOrth u (hS u hu) * (x * y) =
                  (reflOrth u (hS u hu) * x * reflOrth u (hS u hu)) *
                  (reflOrth u (hS u hu) * y) := by
                calc reflOrth u (hS u hu) * (x * y)
                    = reflOrth u (hS u hu) * x * (reflOrth u (hS u hu) * reflOrth u (hS u hu)) * y := by
                        rw [double_reflOrth_mul_self]; group
                  _ = _ := by group
              rw [heq]
              exact P.mul_mem h1 h2
        · rcases double_orthDet_eq_pos_or_neg_one y with hy1 | hym
          · refine ⟨fun h1 => ?_, fun _ u hu => ?_⟩
            · rw [orthDet_mul, hxm, hy1] at h1; norm_num at h1
            · rw [← mul_assoc]
              exact P.mul_mem (hx.2 hxm u hu) (hy.1 hy1)
          · refine ⟨fun _ => ?_, fun hneg => ?_⟩
            · have hSne : S.Nonempty := by
                by_contra hSempty
                rw [Set.not_nonempty_iff_eq_empty] at hSempty
                have hbot : reflectionSubgroup S hS = ⊥ := by
                  simp [reflectionSubgroup, hSempty]
                have hx_mem' : x ∈ reflectionSubgroup S hS := hx_mem
                rw [hbot] at hx_mem'
                have hx_one : x = 1 := hx_mem'
                rw [hx_one, orthDet_one] at hxm
                norm_num at hxm
              rcases hSne with ⟨u, hu⟩
              have h1 := hP_conj (reflOrth u (hS u hu) * x) (hx.2 hxm u hu) u hu
              have h2 := hy.2 hym u hu
              have heq : x * y =
                  (reflOrth u (hS u hu) * (reflOrth u (hS u hu) * x) * reflOrth u (hS u hu)) *
                  (reflOrth u (hS u hu) * y) := by
                calc x * y
                    = (reflOrth u (hS u hu) * reflOrth u (hS u hu)) * x *
                        (reflOrth u (hS u hu) * reflOrth u (hS u hu)) * y := by
                        rw [double_reflOrth_mul_self]; group
                  _ = _ := by group
              rw [heq]
              exact P.mul_mem h1 h2
            · rw [orthDet_mul, hxm, hym] at hneg; norm_num at hneg
      · intro x _ hx
        rcases double_orthDet_eq_pos_or_neg_one x with hx1 | hxm
        · refine ⟨fun _ => P.inv_mem (hx.1 hx1), fun hneg => ?_⟩
          rw [orthDet_inv, hx1] at hneg; norm_num at hneg
        · refine ⟨fun h1 => ?_, fun _ u hu => ?_⟩
          · rw [orthDet_inv, hxm] at h1; norm_num at h1
          · have hinv : (reflOrth u (hS u hu) * x)⁻¹ ∈ P := P.inv_mem (hx.2 hxm u hu)
            have hconj := hP_conj (reflOrth u (hS u hu) * x)⁻¹ hinv u hu
            have heq : reflOrth u (hS u hu) * x⁻¹ =
                reflOrth u (hS u hu) * (reflOrth u (hS u hu) * x)⁻¹ * reflOrth u (hS u hu) := by
              simp [mul_assoc, reflOrth_inv, double_reflOrth_mul_self]
            rw [heq]
            exact hconj
    intro g ⟨hgΓ, hgSO⟩
    exact (hind g hgΓ).1 hgSO
  · rw [Subgroup.closure_le]
    rintro _ ⟨u, hu, v, hv, rfl⟩
    refine ⟨?_, ?_⟩
    · exact (reflectionSubgroup S hS).mul_mem
        (Subgroup.subset_closure ⟨u, hu, rfl⟩)
        (Subgroup.subset_closure ⟨v, hv, rfl⟩)
    · change orthDet (reflOrth u (hS u hu) * reflOrth v (hS v hv)) = 1
      rw [orthDet_mul, reflOrth_det_neg_one, reflOrth_det_neg_one]
      norm_num

/-- **Density transfer to `SO(E)` (§5.2):** If `Γ ≤ O(E)` is dense in `O(E)` and contains
    an orientation-reversing element `r` (`orthDet r = -1`), then the closure of
    `Γ^+ = Γ ∩ SO(E)` equals `SO(E)`. -/
theorem dense_orientPreserving_of_dense (Γ : Subgroup (OrthGroup E))
    (hdense : Dense (Γ : Set (OrthGroup E)))
    (hrefl : ∃ r ∈ Γ, orthDet r = -1) :
    (orientPreservingSubgroup Γ).topologicalClosure = SpecialOrthGroup E := by
  let Γp := orientPreservingSubgroup Γ
  apply le_antisymm
  · intro g hg
    have hsub : (Γp : Set (OrthGroup E)) ⊆ (SpecialOrthGroup E : Set (OrthGroup E)) :=
      fun x hx => hx.2
    exact isClosed_specialOrthGroup.closure_subset_iff.mpr hsub hg
  · rcases hrefl with ⟨r, hrΓ, hrdet⟩
    have hcov : (Γ : Set (OrthGroup E)) ⊆
        (Γp : Set (OrthGroup E)) ∪ (fun x => r * x) '' (Γp : Set (OrthGroup E)) := by
      intro g hg
      rcases double_orthDet_eq_pos_or_neg_one g with h1 | hm1
      · left; exact ⟨hg, h1⟩
      · right
        refine ⟨r⁻¹ * g, ⟨Γ.mul_mem (Γ.inv_mem hrΓ) hg, ?_⟩, by simp⟩
        change orthDet (r⁻¹ * g) = 1
        rw [orthDet_mul, orthDet_inv, hrdet, hm1]
        norm_num
    have hclos : (Set.univ : Set (OrthGroup E)) ⊆
        closure (Γp : Set (OrthGroup E)) ∪
        (fun x => r * x) '' closure (Γp : Set (OrthGroup E)) := by
      rw [← hdense.closure_eq]
      calc closure (Γ : Set (OrthGroup E))
          ⊆ closure ((Γp : Set (OrthGroup E)) ∪ (fun x => r * x) '' (Γp : Set (OrthGroup E))) :=
            closure_mono hcov
        _ = closure (Γp : Set (OrthGroup E)) ∪
            closure ((fun x => r * x) '' (Γp : Set (OrthGroup E))) := closure_union
        _ = closure (Γp : Set (OrthGroup E)) ∪
            (fun x => r * x) '' closure (Γp : Set (OrthGroup E)) := by
            congr 1
            exact ((Homeomorph.mulLeft r).image_closure (Γp : Set (OrthGroup E))).symm
    intro g hgSO
    have hg_mem : g ∈ closure (Γp : Set (OrthGroup E)) ∪
        (fun x => r * x) '' closure (Γp : Set (OrthGroup E)) := hclos (Set.mem_univ g)
    rcases hg_mem with h1 | ⟨h, hh_clos, rfl⟩
    · exact h1
    · exfalso
      have hsub : (Γp : Set (OrthGroup E)) ⊆ (SpecialOrthGroup E : Set (OrthGroup E)) :=
        fun x hx => hx.2
      have hhSO : orthDet h = 1 :=
        isClosed_specialOrthGroup.closure_subset_iff.mpr hsub hh_clos
      have hg1 : orthDet (r * h) = 1 := hgSO
      rw [orthDet_mul, hrdet, hhSO] at hg1
      norm_num at hg1

/-- Any ambient facet normal of a bounded polytope yields a determinant `-1` element in `Γ(Q)`. -/
lemma exists_det_neg_one_of_facetNormal {d : ℕ} {hd : 2 ≤ d} (Q : BoundedPolytope d hd)
    {n₀ : EuclideanVec d} (hn₀ : IsAmbientFacetNormal Q n₀) :
    ∃ r ∈ facetReflectionGroup Q, orthDet r = -1 :=
  ⟨reflOrth n₀ hn₀.1, Subgroup.subset_closure ⟨n₀, hn₀, rfl⟩, reflOrth_det_neg_one hn₀.1⟩

end FiniteDimDet

end OrientPreserving

/-! ## 3. Compactness of `O(E)`, Sphere Measure, Transitivity, and Nonconstant Invariant Functions -/

section SphereInvariants

/-- On a finite-dimensional real inner product space, `O(E)` is compact. -/
instance instCompactSpace_orthGroup {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : CompactSpace (OrthGroup E) := by
  let f : OrthGroup E → (E →L[ℝ] E) × (E →L[ℝ] E)ᵐᵒᵖ :=
    Units.embedProduct (E →L[ℝ] E) ∘ Subtype.val
  have hf_emb : Topology.IsClosedEmbedding f :=
    (Units.isClosedEmbedding_embedProduct (α := E →L[ℝ] E)).comp
      (isClosed_orthSubgroup E).isClosedEmbedding_subtypeVal
  let K : Set ((E →L[ℝ] E) × (E →L[ℝ] E)ᵐᵒᵖ) :=
    Metric.closedBall (0 : E →L[ℝ] E) 1 ×ˢ
      (MulOpposite.op '' Metric.closedBall (0 : E →L[ℝ] E) 1)
  have hK_compact : IsCompact K :=
    (isCompact_closedBall (0 : E →L[ℝ] E) 1).prod
      ((isCompact_closedBall (0 : E →L[ℝ] E) 1).image MulOpposite.continuous_op)
  have hrange_sub : Set.range f ⊆ K := by
    rintro _ ⟨g, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by
        rw [one_mul]; exact (g.2 x).le)
    · refine ⟨g.1⁻¹.val, ?_, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by
        rw [one_mul]
        exact (g⁻¹.2 x).le)
  have hrange_compact : IsCompact (Set.range f) :=
    hK_compact.of_isClosed_subset hf_emb.isClosed_range hrange_sub
  rw [← isCompact_univ_iff]
  have huniv : (Set.univ : Set (OrthGroup E)) = f ⁻¹' (Set.range f) := by simp
  rw [huniv]
  exact hf_emb.isCompact_preimage hrange_compact

/-- Continuity of `orthApply` in the group element `g` for fixed `x`. -/
lemma continuous_orthApply_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : E) : Continuous (fun g : OrthGroup E => orthApply g x) :=
  (ContinuousLinearMap.apply ℝ E x).continuous.comp
    (Units.continuous_val.comp continuous_subtypeVal)

/-- `SO(d)` acts transitively on `S^{d-1}` for all `d ≥ 2`. -/
theorem actsTransitivelyOnSphere_specialOrthGroup {d : ℕ} (hd : 2 ≤ d) :
    ActsTransitivelyOnSphere (SpecialOrthGroup (EuclideanVec d)) := by
  intro v w
  have hv : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
  have hw : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
  by_cases hvw : v.1 = w.1
  · exact ⟨1, (SpecialOrthGroup (EuclideanVec d)).one_mem, hvw⟩
  · have hdiff_ne : v.1 - w.1 ≠ 0 := sub_ne_zero.mpr hvw
    have hdiff_norm_pos : 0 < ‖v.1 - w.1‖ := norm_pos_iff.mpr hdiff_ne
    let u : EuclideanVec d := ‖v.1 - w.1‖⁻¹ • (v.1 - w.1)
    have hu : ‖u‖ = 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ hdiff_norm_pos.ne']
    let r₁ : OrthGroup (EuclideanVec d) := reflOrth u hu
    have hr₁_map : orthApply r₁ v.1 = w.1 := by
      rw [reflOrth_apply]
      have hinner : ⟪v.1 - w.1, v.1⟫_ℝ = 1 - ⟪v.1, w.1⟫_ℝ := by
        rw [inner_sub_left, real_inner_self_eq_norm_sq, hv, real_inner_comm w.1 v.1]
        ring
      have hnorm_sq : ‖v.1 - w.1‖ ^ 2 = 2 * (1 - ⟪v.1, w.1⟫_ℝ) := by
        rw [norm_sub_sq_real, hv, hw]
        ring
      have hcoeff : 2 * ⟪u, v.1⟫_ℝ * ‖v.1 - w.1‖⁻¹ = 1 := by
        simp only [u, inner_smul_left, RCLike.conj_to_real, hinner]
        have hne : ‖v.1 - w.1‖ ≠ 0 := hdiff_norm_pos.ne'
        field_simp [hne]
        linarith
      simp only [u, smul_smul]
      have hsmul : 2 * ⟪‖v.1 - w.1‖⁻¹ • (v.1 - w.1), v.1⟫_ℝ * ‖v.1 - w.1‖⁻¹ = 1 := hcoeff
      rw [hsmul, one_smul]
      abel
    -- Choose a unit vector `z` orthogonal to `w.1` (exists since `d ≥ 2`).
    have hw_ne : w.1 ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hw
      norm_num at hw
    have horth_ne_bot : (ℝ ∙ w.1)ᗮ ≠ ⊥ := by
      intro hbot
      have hdim := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ w.1)
      rw [hbot, finrank_bot, add_zero, finrank_euclideanSpace_fin,
        finrank_span_singleton hw_ne] at hdim
      omega
    obtain ⟨z₀, hz₀_mem, hz₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne_bot
    let z : EuclideanVec d := ‖z₀‖⁻¹ • z₀
    have hz : ‖z‖ = 1 := by
      have hp : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀_ne
      simp [z, norm_smul, inv_mul_cancel₀ hp.ne']
    have hzw : ⟪z, w.1⟫_ℝ = 0 := by
      rw [Submodule.mem_orthogonal] at hz₀_mem
      have h0 : ⟪w.1, z₀⟫_ℝ = 0 := hz₀_mem w.1 (Submodule.mem_span_singleton_self w.1)
      simp only [z, inner_smul_left, RCLike.conj_to_real]
      rw [real_inner_comm, h0, mul_zero]
    let r₂ : OrthGroup (EuclideanVec d) := reflOrth z hz
    refine ⟨r₂ * r₁, ?_, ?_⟩
    · change orthDet (r₂ * r₁) = 1
      rw [orthDet_mul, reflOrth_det_neg_one, reflOrth_det_neg_one]
      norm_num
    · rw [orthApply_mul, hr₁_map, reflOrth_apply, hzw]
      simp

section SphereProbProps

/-- `sphereProbMeasure d` is a finite measure for every `d : ℕ`. -/
instance instIsFiniteMeasure_sphereProbMeasure (d : ℕ) :
    IsFiniteMeasure (sphereProbMeasure d) := by
  constructor
  by_cases hd : d = 0
  · subst hd
    have h0 : (volume : Measure (EuclideanVec 0)).toSphere = 0 := by
      rw [Measure.toSphere_eq_zero_iff_finrank, finrank_euclideanSpace_fin]
    simp [sphereProbMeasure, h0]
  · simp only [sphereProbMeasure, smul_apply, smul_eq_mul]
    rw [ENNReal.inv_mul_cancel (toSphere_univ_ne_zero (by omega)) (toSphere_univ_ne_top d)]
    exact ENNReal.one_lt_top

/-- `sphereProbMeasure d` assigns positive measure to every nonempty open set for `d ≥ 1`. -/
lemma isOpenPosMeasure_sphereProbMeasure {d : ℕ} (_hd : 1 ≤ d) :
    (sphereProbMeasure d).IsOpenPosMeasure := by
  constructor
  intro U hUo hUne
  simp only [sphereProbMeasure, smul_apply, smul_eq_mul]
  refine mul_ne_zero (ENNReal.inv_ne_zero.mpr (toSphere_univ_ne_top d)) ?_
  exact hUo.measure_ne_zero (volume : Measure (EuclideanVec d)).toSphere hUne

/-- `L^2` rotation unitary action `c ↦ c ∘ orthSphereMap g` on `L^2(S^{d-1}, σ)`. -/
noncomputable def sphereRotIsometry {d : ℕ} (g : OrthGroup (EuclideanVec d)) :
    Lp ℂ 2 (sphereProbMeasure d) →ₗᵢ[ℂ] Lp ℂ 2 (sphereProbMeasure d) :=
  MeasurePreservingFlow.lpPullback (orthSphereMap g) (measurePreserving_orthSphereMap g)

lemma isSphereInvariant_iff_sphereRotIsometry {d : ℕ}
    (Γ : Subgroup (OrthGroup (EuclideanVec d))) (c : Lp ℂ 2 (sphereProbMeasure d)) :
    IsSphereInvariant Γ c ↔ ∀ g ∈ Γ, sphereRotIsometry g c = c := by
  constructor
  · intro h g hg
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving c (measurePreserving_orthSphereMap g),
      h g hg] with v hv1 hv2
    exact hv1.trans hv2
  · intro h g hg
    have hcoe := Lp.coeFn_compMeasurePreserving c (measurePreserving_orthSphereMap g)
    have heq : (sphereRotIsometry g c : Metric.sphere (0 : EuclideanVec d) 1 → ℂ) =ᵐ[sphereProbMeasure d] c := by
      rw [h g hg]
    filter_upwards [hcoe, heq] with v hv1 hv2
    exact hv1.symm.trans hv2

/-- Strong continuity of `g ↦ sphereRotIsometry g c` for continuous functions on `S^{d-1}`. -/
lemma continuous_sphereRotIsometry_continuousMap {d : ℕ} (hd : 1 ≤ d)
    (f : C(Metric.sphere (0 : EuclideanVec d) 1, ℂ)) :
    Continuous (fun g : OrthGroup (EuclideanVec d) =>
      sphereRotIsometry g (ContinuousMap.toLp 2 (sphereProbMeasure d) ℂ f)) := by
  have : IsProbabilityMeasure (sphereProbMeasure d) := isProbabilityMeasure_sphereProbMeasure hd
  rw [continuous_iff_continuousAt]
  intro g₀
  rw [Metric.continuousAt_iff']
  intro ε hε
  have huc : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous f.continuous
  rw [Metric.uniformContinuous_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / 2) (half_pos hε)
  have hcont_val : Continuous (fun g : OrthGroup (EuclideanVec d) => g.1.val) :=
    Units.continuous_val.comp continuous_subtypeVal
  have hnhds : { g : OrthGroup (EuclideanVec d) | dist g.1.val g₀.1.val < δ } ∈ 𝓝 g₀ := by
    have hopen : IsOpen { g : OrthGroup (EuclideanVec d) | dist g.1.val g₀.1.val < δ } :=
      Metric.isOpen_ball.preimage hcont_val
    refine hopen.mem_nhds ?_
    simp [hδ_pos]
  filter_upwards [hnhds] with g hop_dist
  have hop : ‖g.1.val - g₀.1.val‖ < δ := by
    simpa [dist_eq_norm] using hop_dist
  have hpt : ∀ v : Metric.sphere (0 : EuclideanVec d) 1,
      ‖f (orthSphereMap g v) - f (orthSphereMap g₀ v)‖ ≤ ε / 2 := by
    intro v
    have hdist : dist (orthSphereMap g v) (orthSphereMap g₀ v) < δ := by
      change ‖orthApply g v.1 - orthApply g₀ v.1‖ < δ
      have hsub : orthApply g v.1 - orthApply g₀ v.1 = (g.1.val - g₀.1.val) v.1 := rfl
      rw [hsub]
      calc ‖(g.1.val - g₀.1.val) v.1‖
          ≤ ‖g.1.val - g₀.1.val‖ * ‖v.1‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖g.1.val - g₀.1.val‖ := by rw [mem_sphere_zero_iff_norm.mp v.2, mul_one]
        _ < δ := hop
    exact le_of_lt (by simpa [dist_eq_norm] using hδ hdist)
  have hdiff_ae : ∀ᵐ v ∂(sphereProbMeasure d),
      ‖(sphereRotIsometry g (ContinuousMap.toLp 2 (sphereProbMeasure d) ℂ f) -
        sphereRotIsometry g₀ (ContinuousMap.toLp 2 (sphereProbMeasure d) ℂ f)) v‖ ≤ ε / 2 := by
    have hsub := Lp.coeFn_sub
      (sphereRotIsometry g (ContinuousMap.toLp 2 (sphereProbMeasure d) ℂ f))
      (sphereRotIsometry g₀ (ContinuousMap.toLp 2 (sphereProbMeasure d) ℂ f))
    have hg1 := Lp.coeFn_compMeasurePreserving
      (ContinuousMap.toLp 2 (sphereProbMeasure d) ℂ f) (measurePreserving_orthSphereMap g)
    have hg0 := Lp.coeFn_compMeasurePreserving
      (ContinuousMap.toLp 2 (sphereProbMeasure d) ℂ f) (measurePreserving_orthSphereMap g₀)
    have hf_ae := ContinuousMap.coeFn_toLp (p := 2) (μ := sphereProbMeasure d) (𝕜 := ℂ) f
    have hfg := (measurePreserving_orthSphereMap g).quasiMeasurePreserving.ae hf_ae
    have hfg0 := (measurePreserving_orthSphereMap g₀).quasiMeasurePreserving.ae hf_ae
    filter_upwards [hsub, hg1, hg0, hfg, hfg0] with v h1 h2 h3 h4 h5
    simp only [Pi.sub_apply, Function.comp_apply] at h1 h2 h3 h4 h5
    rw [h1]
    change ‖(Lp.compMeasurePreserving (orthSphereMap g) (measurePreserving_orthSphereMap g)
        (ContinuousMap.toLp 2 (sphereProbMeasure d) ℂ f)) v -
      (Lp.compMeasurePreserving (orthSphereMap g₀) (measurePreserving_orthSphereMap g₀)
        (ContinuousMap.toLp 2 (sphereProbMeasure d) ℂ f)) v‖ ≤ ε / 2
    rw [h2, h3, h4, h5]
    exact hpt v
  have hnorm_le : ‖sphereRotIsometry g (ContinuousMap.toLp 2 (sphereProbMeasure d) ℂ f) -
      sphereRotIsometry g₀ (ContinuousMap.toLp 2 (sphereProbMeasure d) ℂ f)‖ ≤ ε / 2 := by
    have h1 := MeasureTheory.Lp.norm_le_of_ae_bound (le_of_lt (half_pos hε)) hdiff_ae
    have hprob : (measureUnivNNReal (sphereProbMeasure d) : ℝ) = 1 := by
      simp [measureUnivNNReal, measure_univ]
    simpa [hprob] using h1
  rw [dist_eq_norm]
  linarith

/-- Strong continuity of the orthogonal action on `L^2(S^{d-1}, σ)` (`d ≥ 1`). -/
lemma continuous_sphereRotIsometry {d : ℕ} (hd : 1 ≤ d)
    (c : Lp ℂ 2 (sphereProbMeasure d)) :
    Continuous (fun g : OrthGroup (EuclideanVec d) => sphereRotIsometry g c) := by
  have : IsProbabilityMeasure (sphereProbMeasure d) := isProbabilityMeasure_sphereProbMeasure hd
  have hdense : DenseRange
      (ContinuousMap.toLp 2 (sphereProbMeasure d) ℂ :
        C(Metric.sphere (0 : EuclideanVec d) 1, ℂ) →L[ℂ] Lp ℂ 2 (sphereProbMeasure d)) :=
    ContinuousMap.toLp_denseRange (E := ℂ) (p := 2) (μ := sphereProbMeasure d) (𝕜 := ℂ)
      (by norm_num)
  rw [continuous_iff_continuousAt]
  intro g₀
  rw [Metric.continuousAt_iff']
  intro ε hε
  have hε3 : 0 < ε / 3 := by linarith
  obtain ⟨f, hfdist⟩ := Metric.denseRange_iff.mp hdense c (ε / 3) hε3
  have hcf : ‖c - ContinuousMap.toLp 2 (sphereProbMeasure d) ℂ f‖ < ε / 3 := by
    simpa [dist_eq_norm, norm_sub_rev] using hfdist
  have hnhds := (Metric.continuousAt_iff'.mp
    ((continuous_sphereRotIsometry_continuousMap hd f).continuousAt (x := g₀))) (ε / 3) hε3
  filter_upwards [hnhds] with g hg
  rw [dist_eq_norm]
  let fc := ContinuousMap.toLp 2 (sphereProbMeasure d) ℂ f
  have h1 : ‖sphereRotIsometry g c - sphereRotIsometry g fc‖ = ‖c - fc‖ := by
    rw [← map_sub, (sphereRotIsometry g).norm_map]
  have h2 : ‖sphereRotIsometry g₀ fc - sphereRotIsometry g₀ c‖ = ‖c - fc‖ := by
    rw [← map_sub, (sphereRotIsometry g₀).norm_map, norm_sub_rev]
  have h3 : ‖sphereRotIsometry g fc - sphereRotIsometry g₀ fc‖ < ε / 3 := by
    simpa [dist_eq_norm] using hg
  calc ‖sphereRotIsometry g c - sphereRotIsometry g₀ c‖
      = ‖(sphereRotIsometry g c - sphereRotIsometry g fc) +
          (sphereRotIsometry g fc - sphereRotIsometry g₀ fc) +
          (sphereRotIsometry g₀ fc - sphereRotIsometry g₀ c)‖ := by
          congr 1; abel
    _ ≤ ‖sphereRotIsometry g c - sphereRotIsometry g fc‖ +
        ‖sphereRotIsometry g fc - sphereRotIsometry g₀ fc‖ +
        ‖sphereRotIsometry g₀ fc - sphereRotIsometry g₀ c‖ := by
        calc _ ≤ ‖(sphereRotIsometry g c - sphereRotIsometry g fc) +
                  (sphereRotIsometry g fc - sphereRotIsometry g₀ fc)‖ +
                  ‖sphereRotIsometry g₀ fc - sphereRotIsometry g₀ c‖ := norm_add_le _ _
          _ ≤ _ := add_le_add (norm_add_le _ _) le_rfl
    _ = ‖c - fc‖ + ‖sphereRotIsometry g fc - sphereRotIsometry g₀ fc‖ + ‖c - fc‖ := by
        rw [h1, h2]
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- `H`-invariance in `L^2(S^{d-1}, σ)` automatically upgrades to `clos(H)`-invariance (`d ≥ 1`). -/
theorem isSphereInvariant_topologicalClosure {d : ℕ} (hd : 1 ≤ d)
    (H : Subgroup (OrthGroup (EuclideanVec d))) {c : Lp ℂ 2 (sphereProbMeasure d)}
    (hc : IsSphereInvariant H c) :
    IsSphereInvariant H.topologicalClosure c := by
  rw [isSphereInvariant_iff_sphereRotIsometry] at hc ⊢
  have hclosed : IsClosed { g : OrthGroup (EuclideanVec d) | sphereRotIsometry g c = c } :=
    isClosed_eq (continuous_sphereRotIsometry hd c) continuous_const
  exact hclosed.closure_subset_iff.mpr hc

/-- If `Γ⁺ = Γ ∩ SO(d)` and `r₀ ∈ Γ` has `orthDet r₀ = -1`, then `Γ`-invariance in
    `L^2(S^{d-1}, σ)` is equivalent to `Γ⁺`-invariance together with `r₀`-invariance. -/
lemma isSphereInvariant_of_orientPreserving_and_refl {d : ℕ}
    (Γ : Subgroup (OrthGroup (EuclideanVec d)))
    {r₀ : OrthGroup (EuclideanVec d)} (hr₀ : r₀ ∈ Γ) (hr₀_det : orthDet r₀ = -1)
    {c : Lp ℂ 2 (sphereProbMeasure d)}
    (hΓp : IsSphereInvariant (orientPreservingSubgroup Γ) c)
    (hr₀_inv : ∀ᵐ v ∂(sphereProbMeasure d), c (orthSphereMap r₀ v) = c v) :
    IsSphereInvariant Γ c := by
  intro g hg
  rcases double_orthDet_eq_pos_or_neg_one g with h1 | hm1
  · exact hΓp g ⟨hg, h1⟩
  · let h : OrthGroup (EuclideanVec d) := r₀⁻¹ * g
    have hh_mem : h ∈ orientPreservingSubgroup Γ := by
      refine ⟨Γ.mul_mem (Γ.inv_mem hr₀) hg, ?_⟩
      change orthDet (r₀⁻¹ * g) = 1
      rw [orthDet_mul, orthDet_inv, hr₀_det, hm1]
      norm_num
    have hcomp : ∀ v, orthSphereMap g v = orthSphereMap r₀ (orthSphereMap h v) := by
      intro v
      apply Subtype.ext
      change orthApply g v.1 = orthApply r₀ (orthApply (r₀⁻¹ * g) v.1)
      rw [← orthApply_mul]
      simp
    have h1 := (measurePreserving_orthSphereMap h).quasiMeasurePreserving.ae hr₀_inv
    have h2 := hΓp h hh_mem
    filter_upwards [h1, h2] with v hv1 hv2
    rw [hcomp v, hv1, hv2]

/-- A continuous function on `S^{d-1}` (`d ≥ 1`) taking two distinct values is NOT a.e. constant
    with respect to `sphereProbMeasure d`. -/
lemma not_ae_const_of_continuous_of_ne {d : ℕ} (hd : 1 ≤ d)
    {h : Metric.sphere (0 : EuclideanVec d) 1 → ℂ} (hcont : Continuous h)
    {v₁ v₂ : Metric.sphere (0 : EuclideanVec d) 1} (hne : h v₁ ≠ h v₂) :
    ¬ ∃ c : ℂ, ∀ᵐ v ∂(sphereProbMeasure d), h v = c := by
  have : (sphereProbMeasure d).IsOpenPosMeasure := isOpenPosMeasure_sphereProbMeasure hd
  rintro ⟨c, hc⟩
  have hv₀ : ∃ v₀ : Metric.sphere (0 : EuclideanVec d) 1, h v₀ ≠ c := by
    by_cases h1 : h v₁ = c
    · exact ⟨v₂, fun h2 => hne (h1.trans h2.symm)⟩
    · exact ⟨v₁, h1⟩
  rcases hv₀ with ⟨v₀, hv₀_ne⟩
  have hopen : IsOpen { v : Metric.sphere (0 : EuclideanVec d) 1 | h v ≠ c } :=
    isOpen_ne.preimage hcont
  have hpos : sphereProbMeasure d { v | h v ≠ c } ≠ 0 :=
    hopen.measure_ne_zero (sphereProbMeasure d) ⟨v₀, hv₀_ne⟩
  rw [ae_iff] at hc
  exact hpos hc

/-- Distance to a `G`-orbit is `G`-invariant. -/
lemma infDist_orbit_orthApply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G : Subgroup (OrthGroup E)) (v₀ : E) {g : OrthGroup E} (hg : g ∈ G) (x : E) :
    Metric.infDist (orthApply g x) ((fun h : OrthGroup E => orthApply h v₀) '' (G : Set _)) =
    Metric.infDist x ((fun h : OrthGroup E => orthApply h v₀) '' (G : Set _)) := by
  let O : Set E := (fun h : OrthGroup E => orthApply h v₀) '' (G : Set _)
  have him : orthApply g '' O = O := by
    ext y
    constructor
    · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩
      exact ⟨g * h, G.mul_mem hg hh, rfl⟩
    · rintro ⟨h, hh, rfl⟩
      exact ⟨orthApply (g⁻¹ * h) v₀, ⟨g⁻¹ * h, G.mul_mem (G.inv_mem hg) hh, rfl⟩, by
        rw [← orthApply_mul]; simp⟩
  have := Metric.infDist_image (isometry_orthApply g) (x := x) (t := O)
  rw [him] at this
  exact this

/-- **Cone-manifold non-transitivity criterion (Theorem 1.2(c) contrapositive):**
    If `G ≤ O(ℝ^d)` is closed and does not act transitively on `S^{d-1}`, then there exists a
    continuous `G`-invariant function on `S^{d-1}` that is NOT a.e. constant with respect to
    `sphereProbMeasure d`. -/
theorem exists_nonconst_sphere_invariant_of_not_transitive {d : ℕ}
    (G : Subgroup (OrthGroup (EuclideanVec d)))
    (hclosed : IsClosed (G : Set (OrthGroup (EuclideanVec d))))
    (hnt : ¬ ActsTransitivelyOnSphere G) :
    ∃ h : Metric.sphere (0 : EuclideanVec d) 1 → ℂ,
      Continuous h ∧
      (∀ g ∈ G, ∀ v, h (orthSphereMap g v) = h v) ∧
      ¬ ∃ c : ℂ, ∀ᵐ v ∂(sphereProbMeasure d), h v = c := by
  unfold ActsTransitivelyOnSphere at hnt
  push Not at hnt
  obtain ⟨v₀, w₀, hw₀⟩ := hnt
  have hd1 : 1 ≤ d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    subst hd0
    have hnorm : ‖v₀.1‖ = 1 := mem_sphere_zero_iff_norm.mp v₀.2
    have hv0 : v₀.1 = 0 := Subsingleton.elim _ _
    rw [hv0, norm_zero] at hnorm
    norm_num at hnorm
  let O : Set (EuclideanVec d) :=
    (fun g : OrthGroup (EuclideanVec d) => orthApply g v₀.1) '' (G : Set _)
  have hO_compact : IsCompact O :=
    hclosed.isCompact.image (continuous_orthApply_left v₀.1)
  have hO_closed : IsClosed O := hO_compact.isClosed
  have hO_nonempty : O.Nonempty := ⟨v₀.1, 1, G.one_mem, orthApply_one v₀.1⟩
  let h : Metric.sphere (0 : EuclideanVec d) 1 → ℂ := fun v => (Metric.infDist v.1 O : ℂ)
  refine ⟨h, ?_, ?_, ?_⟩
  · exact Complex.continuous_ofReal.comp
      ((Metric.continuous_infDist_pt O).comp continuous_subtypeVal)
  · intro g hg v
    simp only [h, orthSphereMap]
    exact congrArg Complex.ofReal (infDist_orbit_orthApply G v₀.1 hg v.1)
  · have hv₀_mem : v₀.1 ∈ O := ⟨1, G.one_mem, orthApply_one v₀.1⟩
    have hv₀_val : h v₀ = 0 := by
      simp [h, Metric.infDist_zero_of_mem hv₀_mem]
    have hw₀_notMem : w₀.1 ∉ O := by
      rintro ⟨g, hg, hgv⟩
      exact hw₀ g hg hgv
    have hw₀_pos : 0 < Metric.infDist w₀.1 O :=
      (hO_closed.notMem_iff_infDist_pos hO_nonempty).mp hw₀_notMem
    have hne : h v₀ ≠ h w₀ := by
      rw [hv₀_val]
      intro heq
      have h0 : Metric.infDist w₀.1 O = 0 := Complex.ofReal_eq_zero.mp heq.symm
      linarith
    exact not_ae_const_of_continuous_of_ne hd1
      (Complex.continuous_ofReal.comp
        ((Metric.continuous_infDist_pt O).comp continuous_subtypeVal))
      hne

/-- The unit sphere `S^{d-1} ⊂ ℝ^d` is infinite for `d ≥ 2`. -/
lemma infinite_sphere {d : ℕ} (hd : 2 ≤ d) :
    (Set.univ : Set (Metric.sphere (0 : EuclideanVec d) 1)).Infinite := by
  let e0 : EuclideanVec d := stdBasisVec ⟨0, by omega⟩
  let e1 : EuclideanVec d := stdBasisVec ⟨1, by omega⟩
  have he0_norm : ‖e0‖ = 1 := by simp [e0, stdBasisVec]
  have he1_norm : ‖e1‖ = 1 := by simp [e1, stdBasisVec]
  have he01 : ⟪e0, e1⟫_ℝ = 0 := by
    simp [e0, e1, stdBasisVec, EuclideanSpace.inner_single_left]
  have he10 : ⟪e1, e0⟫_ℝ = 0 := by rw [real_inner_comm]; exact he01
  let γ : ℝ → Metric.sphere (0 : EuclideanVec d) 1 := fun θ =>
    ⟨Real.cos θ • e0 + Real.sin θ • e1, by
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖Real.cos θ • e0 + Real.sin θ • e1‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real, real_inner_self_eq_norm_sq, he0_norm, he1_norm, he01, he10]
        nlinarith [Real.sin_sq_add_cos_sq θ]
      nlinarith [norm_nonneg (Real.cos θ • e0 + Real.sin θ • e1)]⟩
  have hinj : Set.InjOn γ (Set.Ioo (0 : ℝ) Real.pi) := by
    intro a ha b hb hab
    have hinner : ∀ θ, ⟪e0, (γ θ).1⟫_ℝ = Real.cos θ := by
      intro θ
      simp [γ, inner_add_right, inner_smul_right, he0_norm, he01]
    have hcos : Real.cos a = Real.cos b := by
      rw [← hinner a, ← hinner b, hab]
    have ha' : a ∈ Set.Icc (0 : ℝ) Real.pi := ⟨ha.1.le, ha.2.le⟩
    have hb' : b ∈ Set.Icc (0 : ℝ) Real.pi := ⟨hb.1.le, hb.2.le⟩
    exact Real.injOn_cos ha' hb' hcos
  exact ((Set.Ioo_infinite Real.pi_pos).image hinj).mono (Set.subset_univ _)

/-- **Theorem 1.3(b) `(ii) ⇒ (iv)` (finite case):** If `d ≥ 2` and `Γ ≤ O(ℝ^d)` is finite,
    there exists a continuous `Γ`-invariant function on `S^{d-1}` that is NOT a.e. constant
    with respect to `sphereProbMeasure d`. -/
theorem exists_nonconst_sphere_invariant_of_finite {d : ℕ} (hd : 2 ≤ d)
    (Γ : Subgroup (OrthGroup (EuclideanVec d)))
    (hfin : Set.Finite (Γ : Set (OrthGroup (EuclideanVec d)))) :
    ∃ h : Metric.sphere (0 : EuclideanVec d) 1 → ℂ,
      Continuous h ∧
      (∀ g ∈ Γ, ∀ v, h (orthSphereMap g v) = h v) ∧
      ¬ ∃ c : ℂ, ∀ᵐ v ∂(sphereProbMeasure d), h v = c := by
  have hnt : ¬ ActsTransitivelyOnSphere Γ := by
    intro htrans
    let v₀ : Metric.sphere (0 : EuclideanVec d) 1 :=
      ⟨stdBasisVec ⟨0, by omega⟩, by simp [stdBasisVec]⟩
    have hsub : (Set.univ : Set (Metric.sphere (0 : EuclideanVec d) 1)) ⊆
        (fun g : OrthGroup (EuclideanVec d) => orthSphereMap g v₀) '' (Γ : Set _) := by
      intro w _
      obtain ⟨g, hg, hgv⟩ := htrans v₀ w
      exact ⟨g, hg, Subtype.ext hgv⟩
    exact (infinite_sphere hd) ((hfin.image _).subset hsub)
  exact exists_nonconst_sphere_invariant_of_not_transitive Γ hfin.isClosed hnt

/-- **Theorem 1.3(b) `(ii) ⇒ (iv)` (reducible case):** If `d ≥ 2` and `Γ ≤ O(ℝ^d)` acts reducibly,
    there exists a continuous `Γ`-invariant function `v ↦ ‖V.starProjection v‖²` on `S^{d-1}`
    that is NOT a.e. constant with respect to `sphereProbMeasure d`. -/
theorem exists_nonconst_sphere_invariant_of_reducible {d : ℕ} (hd : 2 ≤ d)
    (Γ : Subgroup (OrthGroup (EuclideanVec d)))
    (hred : ¬ ActsIrreducibly Γ) :
    ∃ h : Metric.sphere (0 : EuclideanVec d) 1 → ℂ,
      Continuous h ∧
      (∀ g ∈ Γ, ∀ v, h (orthSphereMap g v) = h v) ∧
      ¬ ∃ c : ℂ, ∀ᵐ v ∂(sphereProbMeasure d), h v = c := by
  unfold ActsIrreducibly at hred
  push Not at hred
  obtain ⟨V, hV_inv, hV_ne_bot, hV_ne_top⟩ := hred
  have hVperp_inv : ∀ g ∈ Γ, ∀ y ∈ Vᗮ, orthApply g y ∈ Vᗮ := by
    intro g hg y hy
    rw [Submodule.mem_orthogonal] at hy ⊢
    intro w hw
    have hgw : orthApply g⁻¹ w ∈ V := hV_inv g⁻¹ (Γ.inv_mem hg) w hw
    have h0 := hy (orthApply g⁻¹ w) hgw
    rw [← orthApply_inner g (orthApply g⁻¹ w) y, orthApply_apply_inv] at h0
    exact h0
  have hproj_comm : ∀ g ∈ Γ, ∀ x : EuclideanVec d,
      V.starProjection (orthApply g x) = orthApply g (V.starProjection x) := by
    intro g hg x
    refine Submodule.eq_starProjection_of_mem_orthogonal
      (hV_inv g hg _ (V.starProjection_apply_mem x)) ?_
    rw [← orthApply_map_sub]
    exact hVperp_inv g hg _ (V.sub_starProjection_mem_orthogonal x)
  let h : Metric.sphere (0 : EuclideanVec d) 1 → ℂ :=
    fun v => ((‖V.starProjection v.1‖ ^ 2 : ℝ) : ℂ)
  have hcont : Continuous h :=
    Complex.continuous_ofReal.comp
      ((continuous_pow 2).comp
        (continuous_norm.comp (V.starProjection.continuous.comp continuous_subtypeVal)))
  refine ⟨h, hcont, ?_, ?_⟩
  · intro g hg v
    simp only [h, orthSphereMap]
    rw [hproj_comm g hg v.1, orthApply_norm]
  · obtain ⟨x, hxV, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV_ne_bot
    have hVperp_ne_bot : Vᗮ ≠ ⊥ := by
      intro hbot
      have hsup := Submodule.sup_orthogonal_of_hasOrthogonalProjection (K := V)
      rw [hbot, sup_bot_eq] at hsup
      exact hV_ne_top hsup
    obtain ⟨y, hyVp, hy_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hVperp_ne_bot
    let v₁ : Metric.sphere (0 : EuclideanVec d) 1 :=
      ⟨‖x‖⁻¹ • x, by
        have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
        simp [norm_smul, inv_mul_cancel₀ hp.ne']⟩
    let v₂ : Metric.sphere (0 : EuclideanVec d) 1 :=
      ⟨‖y‖⁻¹ • y, by
        have hp : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
        simp [norm_smul, inv_mul_cancel₀ hp.ne']⟩
    have hv₁_mem : v₁.1 ∈ V := V.smul_mem _ hxV
    have hv₂_mem : v₂.1 ∈ Vᗮ := Vᗮ.smul_mem _ hyVp
    have hv₁_val : h v₁ = 1 := by
      simp only [h, Submodule.starProjection_eq_self_iff.mpr hv₁_mem,
        mem_sphere_zero_iff_norm.mp v₁.2]
      norm_num
    have hv₂_val : h v₂ = 0 := by
      have h0 : V.starProjection v₂.1 = 0 :=
        Submodule.eq_starProjection_of_mem_orthogonal V.zero_mem
          (by simpa using hv₂_mem)
      simp [h, h0]
    exact not_ae_const_of_continuous_of_ne (by omega) hcont (v₁ := v₁) (v₂ := v₂)
      (by rw [hv₁_val, hv₂_val]; exact one_ne_zero)

end SphereProbProps

end SphereInvariants

/-! ## 4. Euclidean Double Gluing Algebra (Prop. 2.6(b)–(c)) & Simplex Automatic Irreducibility (§1.2) -/

section DoubleGluingAndSimplex

/-- Affine reflection `τ_k(x) = R_k x + (2 h_k) n_k` across the hyperplane `{⟪n_k, x⟫ = h_k}`. -/
noncomputable def facetReflAffine {d : ℕ} (n : EuclideanVec d) (hn : ‖n‖ = 1) (h : ℝ)
    (x : EuclideanVec d) : EuclideanVec d :=
  orthApply (reflOrth n hn) x + (2 * h) • n

/-- Metric double gluing map `ψ_k(x) = J (R_k x + (2 h_k) n_k)` between the `+` and `-` sheets. -/
noncomputable def doubleGluingMap {d : ℕ} (u₀ n : EuclideanVec d) (hu₀ : ‖u₀‖ = 1) (hn : ‖n‖ = 1)
    (h : ℝ) (x : EuclideanVec d) : EuclideanVec d :=
  orthApply (reflOrth u₀ hu₀) (facetReflAffine n hn h x)

/-- Folding map `Π(y^-, w) = (J⁻¹ y, J⁻¹ w)` from the `-` sheet back to `Q × S^{d-1}`. -/
noncomputable def doubleFoldMinus {d : ℕ} (u₀ : EuclideanVec d) (hu₀ : ‖u₀‖ = 1)
    (p : EuclideanVec d × EuclideanVec d) : EuclideanVec d × EuclideanVec d :=
  (orthApply (reflOrth u₀ hu₀)⁻¹ p.1, orthApply (reflOrth u₀ hu₀)⁻¹ p.2)

/-- The linear part `J * R_k` of the gluing map `ψ_k` lies in `SO(d)`. -/
theorem doubleGluingMap_linear_part_mem_SO {d : ℕ} (u₀ n : EuclideanVec d)
    (hu₀ : ‖u₀‖ = 1) (hn : ‖n‖ = 1) :
    reflOrth u₀ hu₀ * reflOrth n hn ∈ SpecialOrthGroup (EuclideanVec d) := by
  change orthDet (reflOrth u₀ hu₀ * reflOrth n hn) = 1
  rw [orthDet_mul, reflOrth_det_neg_one hu₀, reflOrth_det_neg_one hn]
  norm_num

/-- Explicit affine decomposition `ψ_k(x) = (J * R_k) x + J((2 h_k) n_k)`. -/
theorem doubleGluingMap_eq_affine {d : ℕ} (u₀ n : EuclideanVec d)
    (hu₀ : ‖u₀‖ = 1) (hn : ‖n‖ = 1) (h : ℝ) (x : EuclideanVec d) :
    doubleGluingMap u₀ n hu₀ hn h x =
      orthApply (reflOrth u₀ hu₀ * reflOrth n hn) x + orthApply (reflOrth u₀ hu₀) ((2 * h) • n) := by
  simp only [doubleGluingMap, facetReflAffine, orthApply_map_add, orthApply_mul]

/-- The gluing map `ψ_k` is an isometry of `ℝ^d`. -/
theorem isometry_doubleGluingMap {d : ℕ} (u₀ n : EuclideanVec d)
    (hu₀ : ‖u₀‖ = 1) (hn : ‖n‖ = 1) (h : ℝ) :
    Isometry (doubleGluingMap u₀ n hu₀ hn h) := by
  have heq : doubleGluingMap u₀ n hu₀ hn h =
      (fun y => y + orthApply (reflOrth u₀ hu₀) ((2 * h) • n)) ∘
        orthApply (reflOrth u₀ hu₀ * reflOrth n hn) := by
    funext x
    exact doubleGluingMap_eq_affine u₀ n hu₀ hn h x
  rw [heq]
  exact (isometry_add_right _).comp (isometry_orthApply _)

/-- `ψ_k` maps every point `x` on the facet hyperplane `⟪n_k, x⟫ = h_k` to `J x`. -/
theorem doubleGluingMap_on_hyperplane {d : ℕ} (u₀ n : EuclideanVec d)
    (hu₀ : ‖u₀‖ = 1) (hn : ‖n‖ = 1) {h : ℝ} {x : EuclideanVec d} (hx : ⟪n, x⟫_ℝ = h) :
    doubleGluingMap u₀ n hu₀ hn h x = orthApply (reflOrth u₀ hu₀) x := by
  simp only [doubleGluingMap, facetReflAffine, reflOrth_apply, hx, sub_add_cancel]

/-- **Exact specular reflection intertwining (Proposition 2.6(b)):**
    Folding `(ψ_k(x), (J * R_k) v)` back from the `-` sheet via `Π` yields `(x, R_k v)`. -/
theorem doubleFoldMinus_intertwines_reflection {d : ℕ} (u₀ n : EuclideanVec d)
    (hu₀ : ‖u₀‖ = 1) (hn : ‖n‖ = 1) {h : ℝ} {x : EuclideanVec d} (hx : ⟪n, x⟫_ℝ = h)
    (v : EuclideanVec d) :
    doubleFoldMinus u₀ hu₀
      (doubleGluingMap u₀ n hu₀ hn h x, orthApply (reflOrth u₀ hu₀ * reflOrth n hn) v) =
    (x, orthApply (reflOrth n hn) v) := by
  simp only [doubleFoldMinus, doubleGluingMap_on_hyperplane u₀ n hu₀ hn hx,
    orthApply_inv_apply, Prod.mk.injEq, true_and]
  rw [← orthApply_mul, inv_mul_cancel_left]

/-- Exact straight-line geodesic folding on the `-` sheet: the free geodesic
    `t ↦ (ψ_k(x) + t • (J * R_k) v, (J * R_k) v)` folds to the reflected billiard ray
    `t ↦ (x + t • R_k v, R_k v)`. -/
theorem doubleFoldMinus_intertwines_geodesic {d : ℕ} (u₀ n : EuclideanVec d)
    (hu₀ : ‖u₀‖ = 1) (hn : ‖n‖ = 1) {h : ℝ} {x : EuclideanVec d} (hx : ⟪n, x⟫_ℝ = h)
    (v : EuclideanVec d) (t : ℝ) :
    doubleFoldMinus u₀ hu₀
      (doubleGluingMap u₀ n hu₀ hn h x + t • orthApply (reflOrth u₀ hu₀ * reflOrth n hn) v,
       orthApply (reflOrth u₀ hu₀ * reflOrth n hn) v) =
    (x + t • orthApply (reflOrth n hn) v, orthApply (reflOrth n hn) v) := by
  simp only [doubleFoldMinus, doubleGluingMap_on_hyperplane u₀ n hu₀ hn hx,
    orthApply_map_add, orthApply_map_smul, orthApply_inv_apply, Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · rw [← orthApply_mul, inv_mul_cancel_left]
  · rw [← orthApply_mul, inv_mul_cancel_left]

/-- **Two-facet linear holonomy (Proposition 2.6(c)):**
    Crossing from `+` to `-` through facet `k` (`J * R_k`) and returning from `-` to `+` through
    facet `l` (`(J * R_l)⁻¹`) produces linear holonomy `R_l * R_k ∈ SO(d)`. -/
theorem double_two_facet_holonomy {d : ℕ} (u₀ n_k n_l : EuclideanVec d)
    (hu₀ : ‖u₀‖ = 1) (hn_k : ‖n_k‖ = 1) (hn_l : ‖n_l‖ = 1) :
    (reflOrth u₀ hu₀ * reflOrth n_l hn_l)⁻¹ * (reflOrth u₀ hu₀ * reflOrth n_k hn_k) =
      reflOrth n_l hn_l * reflOrth n_k hn_k := by
  rw [mul_inv_rev, reflOrth_inv, reflOrth_inv]
  calc reflOrth n_l hn_l * reflOrth u₀ hu₀ * (reflOrth u₀ hu₀ * reflOrth n_k hn_k)
      = reflOrth n_l hn_l * (reflOrth u₀ hu₀ * reflOrth u₀ hu₀) * reflOrth n_k hn_k := by group
    _ = reflOrth n_l hn_l * reflOrth n_k hn_k := by rw [double_reflOrth_mul_self, mul_one]

/-- **Simplex automatic irreducibility (§1.2):**
    For any nondegenerate `d`-simplex whose unit facet normals `n_0, ..., n_d ∈ S^{d-1}` satisfy
    the Minkowski relation `∑ A_i • n_i = 0` with `A_i > 0` and any `d` of them linearly
    independent, the reflection subgroup `reflectionSubgroup (Set.range n)` acts irreducibly on
    `ℝ^d`. -/
theorem simplex_actsIrreducibly {d : ℕ}
    (n : Fin (d + 1) → EuclideanVec d) (hn : ∀ i, ‖n i‖ = 1)
    (A : Fin (d + 1) → ℝ) (hA_pos : ∀ i, 0 < A i)
    (hsum : ∑ i : Fin (d + 1), A i • n i = 0)
    (hindep : ∀ j : Fin (d + 1),
      LinearIndependent ℝ (fun k : { i : Fin (d + 1) // i ≠ j } => n k.1)) :
    ActsIrreducibly (reflectionSubgroup (Set.range n) (fun _ ⟨i, hi⟩ => hi ▸ hn i)) := by
  let Γ := reflectionSubgroup (Set.range n) (fun _ ⟨i, hi⟩ => hi ▸ hn i)
  intro W hW_inv
  -- Every reflection normal `n i` lies in either `W` or `Wᗮ`.
  have hmem_or_perp : ∀ i : Fin (d + 1), n i ∈ W ∨ n i ∈ Wᗮ := by
    intro i
    by_cases hperp : n i ∈ Wᗮ
    · exact Or.inr hperp
    · left
      rw [Submodule.mem_orthogonal] at hperp
      push Not at hperp
      obtain ⟨w, hwW, hne⟩ := hperp
      have hrefl_mem : reflOrth (n i) (hn i) ∈ Γ :=
        Subgroup.subset_closure ⟨n i, ⟨i, rfl⟩, rfl⟩
      have hrw : orthApply (reflOrth (n i) (hn i)) w ∈ W := hW_inv _ hrefl_mem w hwW
      rw [reflOrth_apply] at hrw
      have hsub : (2 * ⟪n i, w⟫_ℝ) • n i ∈ W := by
        have := W.sub_mem hwW hrw
        simpa using this
      have hsc_ne : 2 * ⟪n i, w⟫_ℝ ≠ 0 := by
        rw [real_inner_comm]
        exact mul_ne_zero two_ne_zero hne
      have hsm := W.smul_mem (2 * ⟪n i, w⟫_ℝ)⁻¹ hsub
      rw [smul_smul, inv_mul_cancel₀ hsc_ne, one_smul] at hsm
      exact hsm
  -- Span of `{n i | i ≠ 0}` is `⊤` since it consists of `d` linearly independent vectors in `ℝ^d`.
  have hspan_top : Submodule.span ℝ (Set.range n) = ⊤ := by
    by_cases hd0 : d = 0
    · subst hd0
      exact Subsingleton.elim _ _
    · let j0 : Fin (d + 1) := 0
      have : Nonempty { i : Fin (d + 1) // i ≠ j0 } :=
        ⟨⟨⟨1, by omega⟩, by simp [j0, Fin.ext_iff]⟩⟩
      have hind0 := hindep j0
      have hcard : Fintype.card { i : Fin (d + 1) // i ≠ j0 } = Module.finrank ℝ (EuclideanVec d) := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique,
          finrank_euclideanSpace_fin]
        omega
      have htop0 : Submodule.span ℝ (Set.range fun k : { i : Fin (d + 1) // i ≠ j0 } => n k.1) = ⊤ :=
        hind0.span_eq_top_of_card_eq_finrank hcard
      rw [eq_top_iff, ← htop0]
      exact Submodule.span_mono (by rintro _ ⟨k, rfl⟩; exact ⟨k.1, rfl⟩)
  classical
  let I : Finset (Fin (d + 1)) := Finset.univ.filter (fun i => n i ∈ W)
  let J : Finset (Fin (d + 1)) := Finset.univ.filter (fun i => n i ∉ W)
  have hI_mem : (∑ i ∈ I, A i • n i) ∈ W :=
    W.sum_mem fun i hi => W.smul_mem _ (Finset.mem_filter.mp hi).2
  have hJ_mem : (∑ j ∈ J, A j • n j) ∈ Wᗮ := by
    refine Wᗮ.sum_mem fun j hj => Wᗮ.smul_mem _ ?_
    rcases hmem_or_perp j with hW | hWp
    · exact absurd hW (Finset.mem_filter.mp hj).2
    · exact hWp
  have hsplit : (∑ i ∈ I, A i • n i) + (∑ j ∈ J, A j • n j) = 0 := by
    rw [Finset.sum_filter_add_sum_filter_not, hsum]
  have hsumI_zero : ∑ i ∈ I, A i • n i = 0 := by
    have heq : ∑ i ∈ I, A i • n i = -(∑ j ∈ J, A j • n j) := eq_neg_of_add_eq_zero_left hsplit
    have hperp : (∑ i ∈ I, A i • n i) ∈ Wᗮ := by rw [heq]; exact Wᗮ.neg_mem hJ_mem
    have h0 : ⟪∑ i ∈ I, A i • n i, ∑ i ∈ I, A i • n i⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal W _).mp hperp _ hI_mem
    exact inner_self_eq_zero.mp h0
  by_cases hJ_empty : J = ∅
  · right
    rw [eq_top_iff, ← hspan_top, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    by_contra hi
    have : i ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    rw [hJ_empty] at this
    exact Finset.notMem_empty i this
  · by_cases hI_empty : I = ∅
    · left
      have hWp_top : Wᗮ = ⊤ := by
        rw [eq_top_iff, ← hspan_top, Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        rcases hmem_or_perp i with hW | hWp
        · exfalso
          have : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hW⟩
          rw [hI_empty] at this
          exact Finset.notMem_empty i this
        · exact hWp
      have hinf := Submodule.inf_orthogonal_eq_bot W
      rw [hWp_top, inf_top_eq] at hinf
      exact hinf
    · -- Both `I` and `J` are nonempty: linear independence of `{n i | i ≠ j₀}` contradicts `A i₀ > 0`.
      exfalso
      obtain ⟨j₀, hj₀⟩ := Finset.ne_empty_iff_nonempty.mp hJ_empty
      obtain ⟨i₀, hi₀⟩ := Finset.ne_empty_iff_nonempty.mp hI_empty
      let c : { i : Fin (d + 1) // i ≠ j₀ } → ℝ := fun k => if k.1 ∈ I then A k.1 else 0
      have hc_sum : ∑ k : { i : Fin (d + 1) // i ≠ j₀ }, c k • n k.1 = 0 := by
        have hI_not_j0 : j₀ ∉ I := by
          intro hmem
          exact (Finset.mem_filter.mp hj₀).2 (Finset.mem_filter.mp hmem).2
        have hcalc : ∑ k : { i : Fin (d + 1) // i ≠ j₀ }, c k • n k.1 =
            ∑ i ∈ I, A i • n i := by
          let emb : { i : Fin (d + 1) // i ≠ j₀ } ↪ Fin (d + 1) := ⟨Subtype.val, Subtype.val_injective⟩
          have h1 : ∑ k : { i : Fin (d + 1) // i ≠ j₀ }, c k • n k.1 =
              ∑ i ∈ Finset.univ.erase j₀, (if i ∈ I then A i else 0) • n i := by
            refine Finset.sum_nbij Subtype.val ?_ ?_ ?_ ?_
            · intro k _; exact Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩
            · intro a _ b _ hab; exact Subtype.ext hab
            · intro i hi
              exact ⟨⟨i, (Finset.mem_erase.mp hi).1⟩, Finset.mem_univ _, rfl⟩
            · intro k _; rfl
          rw [h1]
          have hsub : I ⊆ Finset.univ.erase j₀ := fun i hi =>
            Finset.mem_erase.mpr ⟨fun heq => hI_not_j0 (heq ▸ hi), Finset.mem_univ i⟩
          rw [← Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun i hi => by simp [hi]
          · intro i _ hi; simp [hi]
        rw [hcalc, hsumI_zero]
      have hzero_all := Fintype.linearIndependent_iff.mp (hindep j₀) c hc_sum
      have hi₀_ne : i₀ ≠ j₀ := by
        intro heq
        exact (Finset.mem_filter.mp hj₀).2 (heq ▸ (Finset.mem_filter.mp hi₀).2)
      have hAi0 : A i₀ = 0 := by
        have h0 := hzero_all ⟨i₀, hi₀_ne⟩
        simpa [c, hi₀] using h0
      linarith [hA_pos i₀]

end DoubleGluingAndSimplex

/-! ## 5. Complete Deduction of Theorem 1.3(a)–(b) from Theorem 1.2 + Double Factor + Theorem 5.3 -/

section Theorem13Deduction

/-- **Theorem 1.3(a) deduced from Theorem 1.2 + Metric Double (Proposition 2.6):**
    Given a bounded polytope `Q ⊂ ℝ^d` (`d ≥ 2`) with billiard flow `Φ_Q` and metric double flow
    `Φ_M` linked by the measure-preserving factor `Π : X_M → X_Q` and deck involution acting on
    velocity directions via a facet reflection `r₀ ∈ Γ(Q)` (`orthDet r₀ = -1`), if `Φ_M` satisfies
    Theorem 1.2(a)–(b) with closed holonomy group `G = clos(Γ^+(Q))`, then:
    1. `E_λ(Φ_Q) = ⊥` for every `λ ≠ 0`;
    2. `E_0(Φ_Q) ≃ₗᵢ[ℂ] L^2(S^{d-1}, σ)^{Γ(Q)}`. -/
theorem theorem_1_3_a_from_double
    {d : ℕ} {hd : 2 ≤ d} (Q : BoundedPolytope d hd)
    {X_M X_Q : Type*} [MeasurableSpace X_M] [MeasurableSpace X_Q]
    {μ_M : Measure X_M} {μ_Q : Measure X_Q}
    [IsProbabilityMeasure μ_M] [IsProbabilityMeasure μ_Q]
    (Φ_M : MeasurePreservingFlow X_M μ_M) (Φ_Q : MeasurePreservingFlow X_Q μ_Q)
    (π : X_M → X_Q) (hπ : MeasurePreserving π μ_M μ_Q)
    (hcomm : ∀ t : ℝ, π ∘ Φ_M.flow t =ᵐ[μ_M] Φ_Q.flow t ∘ π)
    (r₀ : OrthGroup (EuclideanVec d)) (hr₀_mem : r₀ ∈ facetReflectionGroup Q)
    (hr₀_det : orthDet r₀ = -1)
    -- Theorem 1.2(a) on the metric double `M = D(Q)`:
    (hThm12a : ∀ lam : ℝ, lam ≠ 0 → Φ_M.eigenspace lam = ⊥)
    -- Theorem 1.2(b) on the metric double `M = D(Q)` with holonomy closure `G = clos(Γ^+(Q))`:
    (e_M : Φ_M.eigenspace 0 ≃ₗᵢ[ℂ]
      sphereInvariantSubspace d (orientPreservingSubgroup (facetReflectionGroup Q)).topologicalClosure)
    -- Proposition 2.6 deck-involution characterization of `π^*(E_0(Φ_Q)) ⊂ E_0(Φ_M)`:
    (h_deck : ∀ f : Φ_M.eigenspace 0,
      (∃ g : Φ_Q.eigenspace 0,
        MeasurePreservingFlow.eigenspace_pullback Φ_M Φ_Q π hπ hcomm 0 g = f) ↔
      ∀ᵐ v ∂(sphereProbMeasure d), (e_M f).1 (orthSphereMap r₀ v) = (e_M f).1 v) :
    (∀ lam : ℝ, lam ≠ 0 → Φ_Q.eigenspace lam = ⊥) ∧
    Nonempty (Φ_Q.eigenspace 0 ≃ₗᵢ[ℂ] sphereInvariantSubspace d (facetReflectionGroup Q)) := by
  let Γ := facetReflectionGroup Q
  let Γp := orientPreservingSubgroup Γ
  let G := Γp.topologicalClosure
  have hd1 : 1 ≤ d := by omega
  refine ⟨fun lam hlam =>
      MeasurePreservingFlow.eigenspace_eq_bot_of_factor Φ_M Φ_Q π hπ hcomm lam (hThm12a lam hlam),
    ?_⟩
  -- Build the linear isometry `Φ : E_0(Φ_Q) →ₗᵢ[ℂ] L^2(S^{d-1}, σ)^Γ`.
  let pb := MeasurePreservingFlow.eigenspace_pullback Φ_M Φ_Q π hπ hcomm 0
  let Φ : Φ_Q.eigenspace 0 →ₗᵢ[ℂ] sphereInvariantSubspace d Γ :=
    { toFun := fun g =>
        ⟨(e_M (pb g)).1, by
          have hG_inv : IsSphereInvariant G (e_M (pb g)).1 := (e_M (pb g)).2
          have hΓp_inv : IsSphereInvariant Γp (e_M (pb g)).1 :=
            fun h hh => hG_inv h (Subgroup.le_topologicalClosure Γp hh)
          have hr₀_inv : ∀ᵐ v ∂(sphereProbMeasure d),
              (e_M (pb g)).1 (orthSphereMap r₀ v) = (e_M (pb g)).1 v :=
            (h_deck (pb g)).mp ⟨g, rfl⟩
          exact isSphereInvariant_of_orientPreserving_and_refl Γ hr₀_mem hr₀_det hΓp_inv hr₀_inv⟩
      map_add' := fun g₁ g₂ => Subtype.ext (by simp)
      map_smul' := fun a g => Subtype.ext (by simp)
      norm_map' := fun g => by
        change ‖(e_M (pb g)).1‖ = ‖g‖
        have h1 : ‖e_M (pb g)‖ = ‖pb g‖ := e_M.norm_map (pb g)
        have h2 : ‖pb g‖ = ‖g‖ := pb.norm_map g
        exact h1.trans h2 }
  have hsurj : Function.Surjective Φ := by
    rintro ⟨c, hcΓ⟩
    have hcΓp : IsSphereInvariant Γp c := fun h hh => hcΓ h hh.1
    have hcG : IsSphereInvariant G c := isSphereInvariant_topologicalClosure hd1 Γp hcΓp
    let f : Φ_M.eigenspace 0 := e_M.symm ⟨c, hcG⟩
    have hef : e_M f = ⟨c, hcG⟩ := e_M.apply_symm_apply ⟨c, hcG⟩
    have hr₀_inv : ∀ᵐ v ∂(sphereProbMeasure d), (e_M f).1 (orthSphereMap r₀ v) = (e_M f).1 v := by
      rw [hef]
      exact hcΓ r₀ hr₀_mem
    obtain ⟨g, hg⟩ := (h_deck f).mpr hr₀_inv
    refine ⟨g, Subtype.ext ?_⟩
    change (e_M (pb g)).1 = c
    rw [hg, hef]
  exact ⟨LinearIsometryEquiv.ofSurjective Φ hsurj⟩

/-- Helper: if `h : S^{d-1} → ℂ` is continuous, `Γ`-invariant, and not a.e. constant, then
    `sphereInvariantSubspace d Γ` contains two `ℂ`-linearly independent elements (namely `1` and
    `h`). -/
lemma exists_two_linIndep_in_sphereInvariantSubspace {d : ℕ} (hd : 1 ≤ d)
    (Γ : Subgroup (OrthGroup (EuclideanVec d)))
    {h : Metric.sphere (0 : EuclideanVec d) 1 → ℂ} (hcont : Continuous h)
    (hinv : ∀ g ∈ Γ, ∀ v, h (orthSphereMap g v) = h v)
    (hnc : ¬ ∃ c : ℂ, ∀ᵐ v ∂(sphereProbMeasure d), h v = c) :
    ∃ u₁ u₂ : sphereInvariantSubspace d Γ,
      u₁ ≠ 0 ∧ ∀ c : ℂ, u₂ ≠ c • u₁ := by
  have : IsProbabilityMeasure (sphereProbMeasure d) := isProbabilityMeasure_sphereProbMeasure hd
  let f1 : C(Metric.sphere (0 : EuclideanVec d) 1, ℂ) := ContinuousMap.const _ (1 : ℂ)
  let fh : C(Metric.sphere (0 : EuclideanVec d) 1, ℂ) := ⟨h, hcont⟩
  let L1 : Lp ℂ 2 (sphereProbMeasure d) := ContinuousMap.toLp 2 (sphereProbMeasure d) ℂ f1
  let Lh : Lp ℂ 2 (sphereProbMeasure d) := ContinuousMap.toLp 2 (sphereProbMeasure d) ℂ fh
  have hL1_ae : (L1 : Metric.sphere (0 : EuclideanVec d) 1 → ℂ) =ᵐ[sphereProbMeasure d] fun _ => (1 : ℂ) :=
    ContinuousMap.coeFn_toLp (p := 2) (μ := sphereProbMeasure d) (𝕜 := ℂ) f1
  have hLh_ae : (Lh : Metric.sphere (0 : EuclideanVec d) 1 → ℂ) =ᵐ[sphereProbMeasure d] h :=
    ContinuousMap.coeFn_toLp (p := 2) (μ := sphereProbMeasure d) (𝕜 := ℂ) fh
  have hL1_inv : IsSphereInvariant Γ L1 := by
    intro g _
    have h1 := (measurePreserving_orthSphereMap g).quasiMeasurePreserving.ae hL1_ae
    filter_upwards [h1, hL1_ae] with v hv1 hv2
    rw [hv1, hv2]
  have hLh_inv : IsSphereInvariant Γ Lh := by
    intro g hg
    have h1 := (measurePreserving_orthSphereMap g).quasiMeasurePreserving.ae hLh_ae
    filter_upwards [h1, hLh_ae] with v hv1 hv2
    rw [hv1, hv2, hinv g hg v]
  refine ⟨⟨L1, hL1_inv⟩, ⟨Lh, hLh_inv⟩, ?_, ?_⟩
  · intro h0
    have hL1_zero : L1 = 0 := congrArg Subtype.val h0
    have h0_ae : (L1 : Metric.sphere (0 : EuclideanVec d) 1 → ℂ) =ᵐ[sphereProbMeasure d] 0 := by
      rw [hL1_zero]
      exact Lp.coeFn_zero ℂ 2 (sphereProbMeasure d)
    have h10 : ∀ᵐ v ∂(sphereProbMeasure d), (1 : ℂ) = 0 := by
      filter_upwards [hL1_ae, h0_ae] with v hv1 hv2
      rw [← hv1, hv2]; rfl
    have hfalse : ∀ᵐ v ∂(sphereProbMeasure d), False := by
      filter_upwards [h10] with v hv
      exact one_ne_zero hv
    have huniv : sphereProbMeasure d Set.univ = 0 := by
      rw [ae_iff] at hfalse
      simp at hfalse
    rw [measure_univ] at huniv
    exact one_ne_zero huniv
  · intro c heq
    have hLp_eq : Lh = c • L1 := congrArg Subtype.val heq
    have hsm := Lp.coeFn_smul c L1
    have hc_ae : ∀ᵐ v ∂(sphereProbMeasure d), h v = c := by
      have hEqAe : (Lh : Metric.sphere (0 : EuclideanVec d) 1 → ℂ) =ᵐ[sphereProbMeasure d]
          (c • L1 : Lp ℂ 2 (sphereProbMeasure d)) := by rw [hLp_eq]
      filter_upwards [hLh_ae, hEqAe, hsm, hL1_ae] with v h1 h2 h3 h4
      rw [← h1, h2, h3]
      simp [h4]
    exact hnc ⟨c, hc_ae⟩

/-- **Theorem 1.3(b) deduced from Theorem 1.2 + Metric Double (Proposition 2.6) + Theorem 5.3:**
    For any bounded polytope `Q ⊂ ℝ^d` (`d ≥ 2`), the four conditions are equivalent:
    `(i)` `Φ_Q.IsWeaklyMixing`
    `(ii)` `Φ_Q.IsErgodic`
    `(iii)` `Dense (facetReflectionGroup Q : Set (OrthGroup (EuclideanVec d)))`
    `(iv)` `Set.Infinite (facetReflectionGroup Q : Set (OrthGroup (EuclideanVec d))) ∧ ActsIrreducibly (facetReflectionGroup Q)`. -/
theorem theorem_1_3_b_from_double
    {d : ℕ} {hd : 2 ≤ d} (Q : BoundedPolytope d hd)
    {X_M X_Q : Type*} [MeasurableSpace X_M] [MeasurableSpace X_Q]
    {μ_M : Measure X_M} {μ_Q : Measure X_Q}
    [IsProbabilityMeasure μ_M] [IsProbabilityMeasure μ_Q]
    (Φ_M : MeasurePreservingFlow X_M μ_M) (Φ_Q : MeasurePreservingFlow X_Q μ_Q)
    (π : X_M → X_Q) (hπ : MeasurePreserving π μ_M μ_Q)
    (hcomm : ∀ t : ℝ, π ∘ Φ_M.flow t =ᵐ[μ_M] Φ_Q.flow t ∘ π)
    (r₀ : OrthGroup (EuclideanVec d)) (hr₀_mem : r₀ ∈ facetReflectionGroup Q)
    (hr₀_det : orthDet r₀ = -1)
    -- Theorem 1.2(b) on `M = D(Q)`:
    (e_M : Φ_M.eigenspace 0 ≃ₗᵢ[ℂ]
      sphereInvariantSubspace d (orientPreservingSubgroup (facetReflectionGroup Q)).topologicalClosure)
    -- Proposition 2.6 deck-involution characterization of `π^*(E_0(Φ_Q))`:
    (h_deck : ∀ f : Φ_M.eigenspace 0,
      (∃ g : Φ_Q.eigenspace 0,
        MeasurePreservingFlow.eigenspace_pullback Φ_M Φ_Q π hπ hcomm 0 g = f) ↔
      ∀ᵐ v ∂(sphereProbMeasure d), (e_M f).1 (orthSphereMap r₀ v) = (e_M f).1 v)
    -- Theorem 1.2(c) on `M = D(Q)`: transitivity of `G = clos(Γ^+(Q))` on `S^{d-1}` implies weak mixing of `Φ_M`:
    (hThm12c :
      ActsTransitivelyOnSphere
        (orientPreservingSubgroup (facetReflectionGroup Q)).topologicalClosure →
      Φ_M.IsWeaklyMixing)
    -- Theorem 5.3 (reflection density in `O(d)`): infinite ∧ irreducible reflection group is dense:
    (hThm53 :
      Set.Infinite (facetReflectionGroup Q : Set (OrthGroup (EuclideanVec d))) →
      ActsIrreducibly (facetReflectionGroup Q) →
      Dense (facetReflectionGroup Q : Set (OrthGroup (EuclideanVec d)))) :
    (Φ_Q.IsWeaklyMixing ↔ Φ_Q.IsErgodic) ∧
    (Φ_Q.IsErgodic ↔ Dense (facetReflectionGroup Q : Set (OrthGroup (EuclideanVec d)))) ∧
    (Dense (facetReflectionGroup Q : Set (OrthGroup (EuclideanVec d))) ↔
      Set.Infinite (facetReflectionGroup Q : Set (OrthGroup (EuclideanVec d))) ∧
      ActsIrreducibly (facetReflectionGroup Q)) := by
  let Γ := facetReflectionGroup Q
  -- Obtain `e_Q : E_0(Φ_Q) ≃ₗᵢ[ℂ] L^2(S^{d-1}, σ)^Γ` from the same construction as Theorem 1.3(a).
  have h13a_0 : Nonempty (Φ_Q.eigenspace 0 ≃ₗᵢ[ℂ] sphereInvariantSubspace d Γ) := by
    let Γp := orientPreservingSubgroup Γ
    let G := Γp.topologicalClosure
    have hd1 : 1 ≤ d := by omega
    let pb := MeasurePreservingFlow.eigenspace_pullback Φ_M Φ_Q π hπ hcomm 0
    let Φ : Φ_Q.eigenspace 0 →ₗᵢ[ℂ] sphereInvariantSubspace d Γ :=
      { toFun := fun g =>
          ⟨(e_M (pb g)).1, by
            have hG_inv : IsSphereInvariant G (e_M (pb g)).1 := (e_M (pb g)).2
            have hΓp_inv : IsSphereInvariant Γp (e_M (pb g)).1 :=
              fun h hh => hG_inv h (Subgroup.le_topologicalClosure Γp hh)
            have hr₀_inv : ∀ᵐ v ∂(sphereProbMeasure d),
                (e_M (pb g)).1 (orthSphereMap r₀ v) = (e_M (pb g)).1 v :=
              (h_deck (pb g)).mp ⟨g, rfl⟩
            exact isSphereInvariant_of_orientPreserving_and_refl Γ hr₀_mem hr₀_det hΓp_inv hr₀_inv⟩
        map_add' := fun g₁ g₂ => Subtype.ext (by simp)
        map_smul' := fun a g => Subtype.ext (by simp)
        norm_map' := fun g => (e_M.norm_map (pb g)).trans (pb.norm_map g) }
    have hsurj : Function.Surjective Φ := by
      rintro ⟨c, hcΓ⟩
      have hcΓp : IsSphereInvariant Γp c := fun h hh => hcΓ h hh.1
      have hcG : IsSphereInvariant G c := isSphereInvariant_topologicalClosure hd1 Γp hcΓp
      let f : Φ_M.eigenspace 0 := e_M.symm ⟨c, hcG⟩
      have hef : e_M f = ⟨c, hcG⟩ := e_M.apply_symm_apply ⟨c, hcG⟩
      have hr₀_inv : ∀ᵐ v ∂(sphereProbMeasure d), (e_M f).1 (orthSphereMap r₀ v) = (e_M f).1 v := by
        rw [hef]
        exact hcΓ r₀ hr₀_mem
      obtain ⟨g, hg⟩ := (h_deck f).mpr hr₀_inv
      refine ⟨g, Subtype.ext ?_⟩
      change (e_M (pb g)).1 = c
      rw [hg, hef]
    exact ⟨LinearIsometryEquiv.ofSurjective Φ hsurj⟩
  rcases h13a_0 with ⟨e_Q⟩
  -- (i) ⇒ (ii)
  have h12 : Φ_Q.IsWeaklyMixing → Φ_Q.IsErgodic :=
    MeasurePreservingFlow.isErgodic_of_isWeaklyMixing Φ_Q
  -- (ii) ⇒ (iv)
  have h24 : Φ_Q.IsErgodic →
      Set.Infinite (Γ : Set (OrthGroup (EuclideanVec d))) ∧ ActsIrreducibly Γ := by
    intro hErg
    have h_no_nonconst : ∀ (h : Metric.sphere (0 : EuclideanVec d) 1 → ℂ),
        Continuous h →
        (∀ g ∈ Γ, ∀ v, h (orthSphereMap g v) = h v) →
        (¬ ∃ c : ℂ, ∀ᵐ v ∂(sphereProbMeasure d), h v = c) → False := by
      intro h hcont hinv hnc
      obtain ⟨u₁, u₂, hu₁_ne, hu₂_nsc⟩ :=
        exists_two_linIndep_in_sphereInvariantSubspace (by omega) Γ hcont hinv hnc
      let f₁ : Φ_Q.eigenspace 0 := e_Q.symm u₁
      let f₂ : Φ_Q.eigenspace 0 := e_Q.symm u₂
      obtain ⟨c₁, hc₁⟩ := MeasurePreservingFlow.ae_const_of_mem_eigenspace_zero_of_isErgodic Φ_Q hErg f₁.2
      obtain ⟨c₂, hc₂⟩ := MeasurePreservingFlow.ae_const_of_mem_eigenspace_zero_of_isErgodic Φ_Q hErg f₂.2
      have hc₁_ne : c₁ ≠ 0 := by
        intro hc10
        have hf1_zero : f₁.1 = 0 := by
          apply Lp.ext
          filter_upwards [hc₁, Lp.coeFn_zero ℂ 2 μ_Q] with x hx1 hx2
          rw [hx1, hc10, hx2]; rfl
        have hf1z : f₁ = 0 := Subtype.ext hf1_zero
        have hu1z : u₁ = 0 := by
          rw [← e_Q.apply_symm_apply u₁]
          change e_Q f₁ = 0
          rw [hf1z, map_zero]
        exact hu₁_ne hu1z
      have hf2_eq : f₂ = (c₂ * c₁⁻¹) • f₁ := by
        apply Subtype.ext
        apply Lp.ext
        have hsm := Lp.coeFn_smul (c₂ * c₁⁻¹) f₁.1
        filter_upwards [hc₂, hsm, hc₁] with x hx2 hxs hx1
        rw [hx2]
        change c₂ = ((c₂ * c₁⁻¹) • f₁.1 : Lp ℂ 2 μ_Q) x
        rw [hxs]
        simp only [Pi.smul_apply, smul_eq_mul, hx1]
        field_simp [hc₁_ne]
      have hu2_eq : u₂ = (c₂ * c₁⁻¹) • u₁ := by
        calc u₂ = e_Q f₂ := (e_Q.apply_symm_apply u₂).symm
          _ = e_Q ((c₂ * c₁⁻¹) • f₁) := by rw [hf2_eq]
          _ = (c₂ * c₁⁻¹) • e_Q f₁ := map_smul _ _ _
          _ = (c₂ * c₁⁻¹) • u₁ := by rw [e_Q.apply_symm_apply u₁]
      exact hu₂_nsc (c₂ * c₁⁻¹) hu2_eq
    refine ⟨?_, ?_⟩
    · by_contra hnotinf
      rw [Set.not_infinite] at hnotinf
      obtain ⟨h, hcont, hinv, hnc⟩ := exists_nonconst_sphere_invariant_of_finite hd Γ hnotinf
      exact h_no_nonconst h hcont hinv hnc
    · by_contra hred
      obtain ⟨h, hcont, hinv, hnc⟩ := exists_nonconst_sphere_invariant_of_reducible hd Γ hred
      exact h_no_nonconst h hcont hinv hnc
  -- (iv) ⇒ (iii)
  have h43 : Set.Infinite (Γ : Set (OrthGroup (EuclideanVec d))) ∧ ActsIrreducibly Γ →
      Dense (Γ : Set (OrthGroup (EuclideanVec d))) :=
    fun ⟨hinf, hirr⟩ => hThm53 hinf hirr
  -- (iii) ⇒ (i)
  have h31 : Dense (Γ : Set (OrthGroup (EuclideanVec d))) → Φ_Q.IsWeaklyMixing := by
    intro hdense
    have hG_eq : (orientPreservingSubgroup Γ).topologicalClosure =
        SpecialOrthGroup (EuclideanVec d) :=
      dense_orientPreserving_of_dense Γ hdense ⟨r₀, hr₀_mem, hr₀_det⟩
    have htrans : ActsTransitivelyOnSphere (orientPreservingSubgroup Γ).topologicalClosure := by
      rw [hG_eq]
      exact actsTransitivelyOnSphere_specialOrthGroup hd
    have hWM_M : Φ_M.IsWeaklyMixing := hThm12c htrans
    exact MeasurePreservingFlow.isWeaklyMixing_of_factor Φ_M Φ_Q π hπ hcomm hWM_M
  exact ⟨⟨h12, fun h => h31 (h43 (h24 h))⟩,
         ⟨fun h => h43 (h24 h), fun h => h12 (h31 h)⟩,
         ⟨fun h => h24 (h12 (h31 h)), h43⟩⟩

end Theorem13Deduction

end PolyhedralBilliards

end
