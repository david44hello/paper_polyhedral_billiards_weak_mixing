-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.HardPointBridge
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Data.Fintype.Perm

/-!
# Group types and orders of the exceptional hard-point gases (Theorems 1.4 and 1.6)

For every exceptional mass tuple the facet reflection group is identified, with its order:

* equal masses on `[0, 1]`: the hyperoctahedral group (type `B_N`), order `2 ^ N * N!`;
* the two tuples `(6, 2, 1, 3)`, `(3, 1, 2, 6)`: the reflection group of `F4UnitRoots`, order `1152`;
* the ten `H_4` tuples: the reflection group of `H4UnitRoots`, order `14400`;
* equal masses on the ring: the symmetric group `S_N` (type `A_{N-1}`), order `N!`;
* `(1, φ³, φ³, φ³)` on the ring: the reflection group of `H3UnitRoots`, order `120`;
* `(1, φ³, φ³, φ³, φ³)` on the ring: the reflection group of `H4UnitRoots`, order `14400`.

No classification theorem is used. The orders of the three exceptional groups come from
orbit-stabilizer chains along a simple system; the finite orbit computations are exact
certificates in `ℤ[√5]` or `ℤ`, checked by the kernel.
-/

@[expose] public section

namespace PolyhedralBilliards

open scoped BigOperators InnerProductSpace
open HardPointClassification

/-! ## 1. Reflections contained in a subgroup of `O(E)` -/

section ContainsReflection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `W` contains the reflection in the hyperplane orthogonal to the nonzero vector `a`. -/
def ContainsReflection (W : Subgroup (OrthGroup E)) (a : E) : Prop :=
  a ≠ 0 ∧ ∃ g ∈ W, ∀ x : E, orthApply g x = x - (2 * ⟪a, x⟫_ℝ / ⟪a, a⟫_ℝ) • a

lemma orthApply_sub (g : OrthGroup E) (x y : E) :
    orthApply g (x - y) = orthApply g x - orthApply g y :=
  g.1.val.map_sub x y

/-- The reflection in the unit normal `u = c • a` is given by the formula for `a`. -/
lemma reflOrth_apply_of_smul {u a : E} (hu : ‖u‖ = 1) {c : ℝ} (hua : u = c • a) (x : E) :
    orthApply (reflOrth u hu) x = x - (2 * ⟪a, x⟫_ℝ / ⟪a, a⟫_ℝ) • a := by
  have h1 : c * (c * ⟪a, a⟫_ℝ) = 1 := by
    have h := real_inner_self_eq_norm_sq u
    rw [hu, hua, inner_smul_left, inner_smul_right, RCLike.conj_to_real] at h
    linarith
  have haa : ⟪a, a⟫_ℝ ≠ 0 := by
    intro h0; rw [h0] at h1; simp at h1
  have hcoef : 2 * (c * ⟪a, x⟫_ℝ) * c = 2 * ⟪a, x⟫_ℝ / ⟪a, a⟫_ℝ := by
    rw [eq_div_iff haa]; linear_combination (2 * ⟪a, x⟫_ℝ) * h1
  rw [reflOrth_apply, hua, inner_smul_left, RCLike.conj_to_real, smul_smul, hcoef]

lemma containsReflection_of_mem {W : Subgroup (OrthGroup E)} {u a : E} (hu : ‖u‖ = 1) {c : ℝ}
    (hua : u = c • a) (h : reflOrth u hu ∈ W) : ContainsReflection W a := by
  refine ⟨?_, _, h, reflOrth_apply_of_smul hu hua⟩
  rintro rfl
  rw [hua, smul_zero, norm_zero] at hu
  exact zero_ne_one hu

lemma reflOrth_mem_of_containsReflection {W : Subgroup (OrthGroup E)} {u a : E} (hu : ‖u‖ = 1)
    {c : ℝ} (hua : u = c • a) (h : ContainsReflection W a) : reflOrth u hu ∈ W := by
  obtain ⟨_, g, hg, hgx⟩ := h
  have : reflOrth u hu = g :=
    orthGroup_ext fun x => by rw [reflOrth_apply_of_smul hu hua, hgx]
  rw [this]; exact hg

/-- Reflecting one contained root in another gives a contained root (conjugation). -/
lemma ContainsReflection.reflect {W : Subgroup (OrthGroup E)} {a b c : E}
    (ha : ContainsReflection W a) (hb : ContainsReflection W b)
    (hc : c = b - (2 * ⟪a, b⟫_ℝ / ⟪a, a⟫_ℝ) • a) : ContainsReflection W c := by
  obtain ⟨_, g, hg, hgx⟩ := ha
  obtain ⟨hb0, k, hk, hkx⟩ := hb
  have hcg : c = orthApply g b := by rw [hgx, hc]
  refine ⟨?_, g * k * g⁻¹, W.mul_mem (W.mul_mem hg hk) (W.inv_mem hg), fun x => ?_⟩
  · intro h0
    apply hb0
    have h := orthApply_norm g b
    rw [← hcg, h0, norm_zero] at h
    exact norm_eq_zero.mp h.symm
  · rw [orthApply_mul, orthApply_mul, hkx, orthApply_sub, orthApply_smul, orthApply_apply_inv,
      ← inner_orthApply g b (orthApply g⁻¹ x), orthApply_apply_inv, ← inner_orthApply g b b, ← hcg]

end ContainsReflection

/-! ## 2. Pointwise fixators and the orbit-stabilizer step -/

section Fixator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Elements of `W` that fix every vector of the list `L`. -/
def fixator (W : Subgroup (OrthGroup E)) (L : List E) : Subgroup (OrthGroup E) where
  carrier := { g | g ∈ W ∧ ∀ a ∈ L, orthApply g a = a }
  one_mem' := ⟨W.one_mem, fun _ _ => rfl⟩
  mul_mem' := fun {g h} hg hh => ⟨W.mul_mem hg.1 hh.1, fun a ha => by
    rw [orthApply_mul, hh.2 a ha, hg.2 a ha]⟩
  inv_mem' := fun {g} hg => ⟨W.inv_mem hg.1, fun a ha => by
    have h := orthApply_inv_apply g a
    rwa [hg.2 a ha] at h⟩

lemma mem_fixator {W : Subgroup (OrthGroup E)} {L : List E} {g : OrthGroup E} :
    g ∈ fixator W L ↔ g ∈ W ∧ ∀ a ∈ L, orthApply g a = a := Iff.rfl

lemma fixator_nil (W : Subgroup (OrthGroup E)) : fixator W [] = W := by
  ext g; simp [mem_fixator]

lemma card_stabilizer_mul_ncard_orbit {G X : Type*} [Group G] [MulAction G X] (x : X) :
    Nat.card (MulAction.stabilizer G x) * (MulAction.orbit G x).ncard = Nat.card G := by
  rw [← MulAction.index_stabilizer]
  exact Subgroup.card_mul_index _

/-- Orbit-stabilizer for one more fixed vector. -/
lemma card_fixator_cons (W : Subgroup (OrthGroup E)) (L : List E) (a : E) (n : ℕ)
    (horb : { y : E | ∃ g ∈ fixator W L, orthApply g a = y }.ncard = n) :
    Nat.card (fixator W L) = n * Nat.card (fixator W (a :: L)) := by
  let act : MulAction (fixator W L) E :=
    { smul := fun g x => orthApply g.1 x
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  have h1 : Nat.card (MulAction.stabilizer (fixator W L) a) *
      (MulAction.orbit (fixator W L) a).ncard = Nat.card (fixator W L) := by
    exact card_stabilizer_mul_ncard_orbit a
  have h2 : MulAction.orbit (fixator W L) a = { y : E | ∃ g ∈ fixator W L, orthApply g a = y } := by
    ext y
    constructor
    · rintro ⟨g, rfl⟩; exact ⟨g.1, g.2, rfl⟩
    · rintro ⟨g, hg, rfl⟩; exact ⟨⟨g, hg⟩, rfl⟩
  have h3 : Nat.card (MulAction.stabilizer (fixator W L) a) = Nat.card (fixator W (a :: L)) := by
    refine Nat.card_congr
      { toFun := fun g => ⟨g.1.1, g.1.2.1, ?_⟩
        invFun := fun g => ⟨⟨g.1, g.2.1, fun b hb => g.2.2 b (List.mem_cons_of_mem _ hb)⟩,
          g.2.2 a List.mem_cons_self⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact g.2
    · exact g.1.2.2 b hb
  rw [h2, horb, h3] at h1
  rw [← h1, mul_comm]

lemma card_fixator_of_span (W : Subgroup (OrthGroup E)) (L : List E)
    (hspan : Submodule.span ℝ { x | x ∈ L } = ⊤) : Nat.card (fixator W L) = 1 := by
  have hbot : fixator W L = ⊥ := by
    rw [eq_bot_iff]
    intro g hg
    rw [Subgroup.mem_bot]
    exact orthApply_eq_of_eq_on_span hspan fun x hx => hg.2 x hx
  rw [hbot, Subgroup.card_bot]

end Fixator

/-! ## 3. Kernel-checkable orbit certificates -/

set_option linter.unusedSectionVars false

section Certificates

variable {V D : Type} [DecidableEq V] [DecidableEq D]

/-- Check a growing list of vectors. A step `(i, j, w)` claims that the reflection of the `j`-th
    vector of the current list (most recent first) in the `i`-th vector of `C` is `w`. -/
def checkGrow (refl : V → V → Option V) (C : List V) : List V → List (ℕ × ℕ × V) → Bool
  | _, [] => true
  | L, (i, j, w) :: cert =>
    (match C[i]?, L[j]? with
      | some u, some v => decide (refl u v = some w)
      | _, _ => false) && checkGrow refl C (w :: L) cert

/-- Vectors reached by a certificate that starts from the list `L`. -/
def reached (L : List V) (cert : List (ℕ × ℕ × V)) (v : V) : Bool :=
  decide (v ∈ L) || cert.any (fun p => decide (p.2.2 = v))

lemma checkGrow_inv {refl : V → V → Option V} {C : List V} (Q : V → Prop)
    (hstep : ∀ u ∈ C, ∀ v, Q v → ∀ w, refl u v = some w → Q w) :
    ∀ (cert : List (ℕ × ℕ × V)) (L : List V), checkGrow refl C L cert = true →
      (∀ v ∈ L, Q v) → ∀ v, reached L cert v = true → Q v := by
  intro cert
  induction cert with
  | nil =>
    intro L _ hL v hv
    simp only [reached, List.any_nil, Bool.or_false, decide_eq_true_eq] at hv
    exact hL v hv
  | cons p cert ih =>
    obtain ⟨i, j, w⟩ := p
    intro L hc hL v hv
    rw [checkGrow, Bool.and_eq_true] at hc
    obtain ⟨hhead, htail⟩ := hc
    have hw : Q w := by
      split at hhead
      · rename_i u v' hu hv'
        exact hstep u (List.mem_of_getElem? hu) v' (hL v' (List.mem_of_getElem? hv')) w
          (of_decide_eq_true hhead)
      · exact absurd hhead (by simp)
    refine ih (w :: L) htail ?_ v ?_
    · intro v' hv'
      rcases List.mem_cons.mp hv' with rfl | h
      · exact hw
      · exact hL v' h
    · simp only [reached, List.any_cons, Bool.or_eq_true, decide_eq_true_eq, List.mem_cons] at hv ⊢
      rcases hv with h | h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl h.symm)
      · exact Or.inr h

/-- The reflections in `gens` generate the reflections in all of `target`. -/
def checkGen (refl : V → V → Option V) (roots gens target : List V)
    (cert : List (ℕ × ℕ × V)) : Bool :=
  gens.all (fun v => decide (v ∈ roots)) && checkGrow refl gens gens cert &&
    target.all (reached gens cert)

/-- Candidates for the orbit of `a` under the elements that fix `L`. -/
def orbitCandidates (dot : V → V → D) (roots L : List V) (a : V) : List V :=
  roots.filter fun v => decide (dot v v = dot a a) && L.all (fun b => decide (dot v b = dot a b))

/-- One stage of the chain: the reflections in `C` fix `L`, and they move `a` to every candidate;
    there are `n` candidates. -/
def checkStage (dot : V → V → D) (zero : D) (refl : V → V → Option V) (roots L C : List V) (a : V)
    (cert : List (ℕ × ℕ × V)) (n : ℕ) : Bool :=
  C.all (fun c => decide (c ∈ roots) && L.all (fun b => decide (dot c b = zero))) &&
    checkGrow refl C [a] cert &&
    (orbitCandidates dot roots L a).all (reached [a] cert) &&
    decide ((orbitCandidates dot roots L a).length = n)

end Certificates

/-! ## 4. Finite root models -/

/-- A finite reflection-closed set of nonzero vectors with exact coordinates. -/
structure RootModel (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (V D : Type) where
  emb : V → E
  dot : V → V → D
  zero : D
  refl : V → V → Option V
  roots : List V
  nodup : roots.Nodup
  emb_ne : ∀ v ∈ roots, emb v ≠ 0
  emb_inj : ∀ u v, emb u = emb v → u = v
  dot_eq : ∀ u v u' v', ⟪emb u, emb v⟫_ℝ = ⟪emb u', emb v'⟫_ℝ → dot u v = dot u' v'
  dot_zero : ∀ u v, dot u v = zero → ⟪emb u, emb v⟫_ℝ = 0
  refl_sound : ∀ u ∈ roots, ∀ v w, refl u v = some w →
    emb w = emb v - (2 * ⟪emb u, emb v⟫_ℝ / ⟪emb u, emb u⟫_ℝ) • emb u
  closed : ∀ u ∈ roots, ∀ v ∈ roots, ∃ w ∈ roots,
    emb w = emb v - (2 * ⟪emb u, emb v⟫_ℝ / ⟪emb u, emb u⟫_ℝ) • emb u

namespace RootModel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {V D : Type}
  [DecidableEq V] [DecidableEq D] (R : RootModel E V D)

/-- Unit normals of the model. -/
def unitRoots : Set E := { w | ∃ v ∈ R.roots, w = ‖R.emb v‖⁻¹ • R.emb v }

lemma norm_unit {v : V} (hv : v ∈ R.roots) : ‖‖R.emb v‖⁻¹ • R.emb v‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (R.emb_ne v hv))]

lemma unitRoots_norm : ∀ u ∈ R.unitRoots, ‖u‖ = 1 := by
  rintro _ ⟨v, hv, rfl⟩; exact R.norm_unit hv

/-- The reflection group of the model: generated by the reflections in all its roots. -/
noncomputable def group : Subgroup (OrthGroup E) := reflectionSubgroup R.unitRoots R.unitRoots_norm

lemma group_contains {v : V} (hv : v ∈ R.roots) : ContainsReflection R.group (R.emb v) :=
  containsReflection_of_mem (R.norm_unit hv) rfl
    (reflOrth_mem_reflectionSubgroup (hS := R.unitRoots_norm) ⟨v, hv, rfl⟩)

lemma group_preserves {g : OrthGroup E} (hg : g ∈ R.group) :
    ∀ v ∈ R.roots, ∃ w ∈ R.roots, orthApply g (R.emb v) = R.emb w := by
  suffices h : (∀ v ∈ R.roots, ∃ w ∈ R.roots, orthApply g (R.emb v) = R.emb w) ∧
      (∀ v ∈ R.roots, ∃ w ∈ R.roots, orthApply g⁻¹ (R.emb v) = R.emb w) from h.1
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    have h : ∀ v ∈ R.roots, ∃ w ∈ R.roots,
        orthApply (reflOrth _ (R.unitRoots_norm _ ⟨u, hu, rfl⟩)) (R.emb v) = R.emb w := by
      intro v hv
      obtain ⟨w, hw, hwe⟩ := R.closed u hu v hv
      exact ⟨w, hw, by rw [reflOrth_apply_of_smul _ rfl, hwe]⟩
    exact ⟨h, by rw [reflOrth_inv]; exact h⟩
  · exact ⟨fun v hv => ⟨v, hv, rfl⟩, fun v hv => ⟨v, hv, rfl⟩⟩
  · intro a b _ _ ha hb
    refine ⟨fun v hv => ?_, fun v hv => ?_⟩
    · obtain ⟨w, hw, h1⟩ := hb.1 v hv
      obtain ⟨w', hw', h2⟩ := ha.1 w hw
      exact ⟨w', hw', by rw [orthApply_mul, h1, h2]⟩
    · obtain ⟨w, hw, h1⟩ := ha.2 v hv
      obtain ⟨w', hw', h2⟩ := hb.2 w hw
      exact ⟨w', hw', by rw [mul_inv_rev, orthApply_mul, h1, h2]⟩
  · intro a _ ha
    exact ⟨ha.2, by rw [inv_inv]; exact ha.1⟩

/-- Soundness of a generation certificate. -/
lemma contains_of_checkGen {W : Subgroup (OrthGroup E)} {gens target : List V}
    {cert : List (ℕ × ℕ × V)} (hcheck : checkGen R.refl R.roots gens target cert = true)
    (hgens : ∀ v ∈ gens, ContainsReflection W (R.emb v)) :
    ∀ v ∈ target, ContainsReflection W (R.emb v) := by
  simp only [checkGen, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcheck
  obtain ⟨⟨hroots, hgrow⟩, htarget⟩ := hcheck
  intro v hv
  refine checkGrow_inv (fun v => ContainsReflection W (R.emb v)) ?_ cert gens hgrow hgens v
    (htarget v hv)
  intro u hu v hQ w hw
  exact (hgens u hu).reflect hQ (R.refl_sound u (hroots u hu) v w hw)

/-- The same certificate shows that `gens` span all of `target`. -/
lemma span_of_checkGen {gens target : List V}
    {cert : List (ℕ × ℕ × V)} (hcheck : checkGen R.refl R.roots gens target cert = true) :
    ∀ v ∈ target, R.emb v ∈ Submodule.span ℝ { x | x ∈ gens.map R.emb } := by
  simp only [checkGen, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcheck
  obtain ⟨⟨hroots, hgrow⟩, htarget⟩ := hcheck
  have hgens : ∀ v ∈ gens, R.emb v ∈ Submodule.span ℝ { x | x ∈ gens.map R.emb } :=
    fun v hv => Submodule.subset_span (List.mem_map_of_mem hv)
  intro v hv
  refine checkGrow_inv (fun v => R.emb v ∈ Submodule.span ℝ { x | x ∈ gens.map R.emb }) ?_
    cert gens hgrow hgens v (htarget v hv)
  intro u hu v hQ w hw
  rw [R.refl_sound u (hroots u hu) v w hw]
  exact Submodule.sub_mem _ hQ (Submodule.smul_mem _ _ (hgens u hu))

/-- Soundness of one stage of the orbit-stabilizer chain. -/
lemma card_stage {L C : List V} {a : V} {cert : List (ℕ × ℕ × V)} {n : ℕ} (ha : a ∈ R.roots)
    (hcheck : checkStage R.dot R.zero R.refl R.roots L C a cert n = true) :
    Nat.card (fixator R.group (L.map R.emb)) =
      n * Nat.card (fixator R.group ((a :: L).map R.emb)) := by
  simp only [checkStage, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcheck
  obtain ⟨⟨⟨hC, hgrow⟩, hcover⟩, hlen⟩ := hcheck
  rw [List.map_cons]
  refine card_fixator_cons _ _ _ _ ?_
  have hset : { y : E | ∃ g ∈ fixator R.group (L.map R.emb), orthApply g (R.emb a) = y } =
      R.emb '' ((orbitCandidates R.dot R.roots L a).toFinset : Set V) := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_image, List.coe_toFinset]
    constructor
    · rintro ⟨g, hg, rfl⟩
      obtain ⟨w, hw, hgw⟩ := R.group_preserves hg.1 a ha
      refine ⟨w, ?_, hgw.symm⟩
      rw [orbitCandidates, List.mem_filter]
      refine ⟨hw, ?_⟩
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
      refine ⟨R.dot_eq _ _ _ _ ?_, fun b hb => R.dot_eq _ _ _ _ ?_⟩
      · rw [← hgw, inner_orthApply]
      · have hfix := hg.2 (R.emb b) (List.mem_map_of_mem hb)
        rw [← hgw]
        conv_lhs => rw [← hfix]
        rw [inner_orthApply]
    · rintro ⟨v, hv, rfl⟩
      refine checkGrow_inv
        (fun v => ∃ g ∈ fixator R.group (L.map R.emb), orthApply g (R.emb a) = R.emb v)
        ?_ cert [a] hgrow ?_ v (hcover v hv)
      · rintro u hu v ⟨g, hg, hgv⟩ w hw
        obtain ⟨hur, huL⟩ := hC u hu
        obtain ⟨_, k, hk, hkx⟩ := R.group_contains hur
        refine ⟨k * g, (fixator _ _).mul_mem ⟨hk, ?_⟩ hg, ?_⟩
        · intro b hb
          obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hb
          rw [hkx, R.dot_zero u b' (huL b' hb'), mul_zero, zero_div, zero_smul, sub_zero]
        · rw [orthApply_mul, hgv, hkx, R.refl_sound u hur v w hw]
      · intro v hv
        rw [List.mem_singleton] at hv
        subst hv
        exact ⟨1, Subgroup.one_mem _, rfl⟩
  have hnodup : (orbitCandidates R.dot R.roots L a).Nodup := R.nodup.filter _
  rw [hset, Set.ncard_image_of_injective _ (fun u v h => R.emb_inj u v h), Set.ncard_coe_finset,
    List.toFinset_card_of_nodup hnodup, hlen]

/-- A family of roots whose reflections generate all reflections of the model. -/
lemma reflectionSubgroup_range_eq {ι : Type*} (r : ι → V) (hr : ∀ i, r i ∈ R.roots) (u : ι → E)
    (hu : ∀ w ∈ Set.range u, ‖w‖ = 1) (hur : ∀ i, u i = ‖R.emb (r i)‖⁻¹ • R.emb (r i))
    (hgen : ∀ W : Subgroup (OrthGroup E), (∀ i, ContainsReflection W (R.emb (r i))) →
      ∀ v ∈ R.roots, ContainsReflection W (R.emb v)) :
    reflectionSubgroup (Set.range u) hu = R.group := by
  apply le_antisymm
  · refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact reflOrth_mem_of_containsReflection _ (hur i) (R.group_contains (hr i))
  · refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    refine reflOrth_mem_of_containsReflection _ rfl (hgen _ (fun i => ?_) v hv)
    exact containsReflection_of_mem (hu _ ⟨i, rfl⟩) (hur i)
      (reflOrth_mem_reflectionSubgroup (hS := hu) ⟨i, rfl⟩)

end RootModel

/-! ## 5. Root certificates (written by `scripts/gen_certs.py`, checked by the kernel) -/

section Data

/-- A simple system of the `H4` roots. -/
def h4Simple : List Vec4 :=
    [(z4, z0, z0, z0), (-zPhi2, z0, z2, zInvPhi2), (z0, z0, -z4, z0),
    (z0, zInvPhi2, z2, -zPhi2)]

/-- Certificate: the simple reflections reach every root. -/
def h4GenCert : List (ℕ × ℕ × Vec4) :=
    [(0, 0, (-z4, z0, z0, z0)), (1, 1, (-zInvPhi2, z0, zPhi2, z2)), (0, 3, (zPhi2, z0, z2, zInvPhi2)),
    (1, 4, (zPhi2, z0, -z2, -zInvPhi2)), (2, 5, (-zPhi2, z0, -z2, zInvPhi2)), (2, 7, (z0, z0, z4, z0)),
    (3, 8, (z0, zInvPhi2, -z2, -zPhi2)), (3, 10, (z0, -zInvPhi2, -z2, zPhi2)), (1, 7, (zInvPhi2, z0, -zPhi2, -z2)),
    (0, 7, (zInvPhi2, z0, zPhi2, z2)), (2, 8, (-zInvPhi2, z0, -zPhi2, z2)), (2, 8, (zPhi2, z0, -z2, zInvPhi2)),
    (0, 8, (-zPhi2, z0, -z2, -zInvPhi2)), (2, 9, (zPhi2, z0, z2, -zInvPhi2)), (3, 9, (-zPhi2, zInvPhi2, z0, -z2)),
    (3, 9, (z0, -zInvPhi2, z2, zPhi2)), (0, 7, (-zInvPhi2, z0, -zPhi2, -z2)), (2, 8, (zInvPhi2, z0, zPhi2, -z2)),
    (2, 8, (zInvPhi2, z0, -zPhi2, z2)), (3, 8, (-zInvPhi2, z2, z0, -zPhi2)), (1, 8, (-z2, z0, zInvPhi2, zPhi2)),
    (3, 9, (zPhi2, zInvPhi2, z0, -z2)), (2, 9, (-zPhi2, z0, z2, -zInvPhi2)), (3, 9, (zPhi2, -zInvPhi2, z0, z2)),
    (2, 7, (-zInvPhi2, z0, zPhi2, -z2)), (3, 7, (zInvPhi2, -z2, z0, zPhi2)), (1, 7, (-z2, z0, -zInvPhi2, zPhi2)),
    (3, 8, (zInvPhi2, z2, z0, -zPhi2)), (0, 7, (z2, z0, zInvPhi2, zPhi2)), (3, 8, (-z2, zInvPhi2, zPhi2, z0)),
    (1, 7, (z2, z0, -zInvPhi2, -zPhi2)), (3, 8, (-zPhi2, -zInvPhi2, z0, z2)), (1, 7, (z2, z0, zInvPhi2, -zPhi2)),
    (3, 8, (-zInvPhi2, -z2, z0, zPhi2)), (0, 7, (z2, z0, -zInvPhi2, zPhi2)), (3, 8, (-z2, z2, z2, -z2)),
    (3, 7, (z2, zInvPhi2, zPhi2, z0)), (2, 7, (-z2, zInvPhi2, -zPhi2, z0)), (0, 7, (-z2, z0, -zInvPhi2, -zPhi2)),
    (3, 8, (z2, -zInvPhi2, -zPhi2, z0)), (0, 7, (-z2, z0, zInvPhi2, -zPhi2)), (3, 8, (z2, -z2, -z2, z2)),
    (1, 7, (z0, z0, z0, z4)), (3, 8, (z2, z2, z2, -z2)), (2, 8, (-z2, z2, -z2, -z2)),
    (2, 8, (z2, zInvPhi2, -zPhi2, z0)), (3, 7, (-z2, -zInvPhi2, -zPhi2, z0)), (2, 7, (z2, -zInvPhi2, zPhi2, z0)),
    (1, 7, (z0, z0, z0, -z4)), (3, 8, (-z2, -z2, -z2, z2)), (2, 8, (z2, -z2, z2, z2)),
    (3, 8, (z0, z2, zPhi2, -zInvPhi2)), (2, 8, (z2, z2, -z2, -z2)), (1, 7, (-zPhi2, zInvPhi2, z0, z2)),
    (2, 7, (-z2, -zInvPhi2, zPhi2, z0)), (3, 6, (z0, -z2, -zPhi2, zInvPhi2)), (2, 6, (-z2, -z2, z2, z2)),
    (2, 5, (z0, z2, -zPhi2, -zInvPhi2)), (1, 5, (-zPhi2, z2, zInvPhi2, z0)), (0, 5, (zPhi2, zInvPhi2, z0, z2)),
    (1, 5, (zPhi2, -zInvPhi2, z0, -z2)), (2, 5, (z0, -z2, zPhi2, zInvPhi2)), (1, 5, (zPhi2, -z2, -zInvPhi2, z0)),
    (1, 5, (-zPhi2, z2, -zInvPhi2, z0)), (0, 5, (zPhi2, z2, zInvPhi2, z0)), (1, 5, (z0, zInvPhi2, z2, zPhi2)),
    (0, 5, (-zPhi2, -zInvPhi2, z0, -z2)), (1, 5, (zPhi2, -z2, zInvPhi2, z0)), (0, 5, (-zPhi2, -z2, -zInvPhi2, z0)),
    (0, 5, (zPhi2, z2, -zInvPhi2, z0)), (1, 5, (z0, z2, zPhi2, zInvPhi2)), (2, 5, (z0, zInvPhi2, -z2, zPhi2)),
    (1, 5, (z0, -zInvPhi2, -z2, -zPhi2)), (0, 5, (-zPhi2, -z2, zInvPhi2, z0)), (1, 5, (z0, -z2, -zPhi2, -zInvPhi2)),
    (1, 5, (-z2, z2, z2, z2)), (2, 5, (z0, z2, -zPhi2, zInvPhi2)), (3, 5, (z0, zPhi2, zInvPhi2, -z2)),
    (2, 5, (z0, -zInvPhi2, z2, -zPhi2)), (1, 5, (z2, -z2, -z2, -z2)), (2, 5, (z0, -z2, zPhi2, -zInvPhi2)),
    (0, 5, (z2, z2, z2, z2)), (2, 6, (-z2, z2, -z2, z2)), (3, 6, (z0, zPhi2, -zInvPhi2, -z2)),
    (3, 5, (z0, -zPhi2, -zInvPhi2, z2)), (0, 5, (-z2, -z2, -z2, -z2)), (2, 6, (z2, -z2, z2, -z2)),
    (3, 6, (z0, -zPhi2, zInvPhi2, z2)), (2, 6, (z2, z2, -z2, z2)), (3, 6, (-z2, zPhi2, z0, -zInvPhi2)),
    (2, 4, (-z2, -z2, z2, -z2)), (3, 4, (z2, -zPhi2, z0, zInvPhi2)), (1, 3, (-zInvPhi2, z2, z0, zPhi2)),
    (3, 4, (z2, zPhi2, z0, -zInvPhi2)), (1, 3, (zInvPhi2, -z2, z0, -zPhi2)), (3, 4, (-z2, -zPhi2, z0, zInvPhi2)),
    (0, 3, (zInvPhi2, z2, z0, zPhi2)), (3, 4, (-zInvPhi2, zPhi2, z2, z0)), (0, 3, (-zInvPhi2, -z2, z0, -zPhi2)),
    (3, 4, (zInvPhi2, -zPhi2, -z2, z0)), (3, 3, (zInvPhi2, zPhi2, z2, z0)), (2, 3, (-zInvPhi2, zPhi2, -z2, z0)),
    (3, 3, (-zInvPhi2, -zPhi2, -z2, z0)), (2, 3, (zInvPhi2, -zPhi2, z2, z0)), (2, 3, (zInvPhi2, zPhi2, -z2, z0)),
    (2, 2, (-zInvPhi2, -zPhi2, z2, z0)), (1, 1, (-z2, zPhi2, z0, zInvPhi2)), (1, 1, (z2, -zPhi2, z0, -zInvPhi2)),
    (0, 1, (z2, zPhi2, z0, zInvPhi2)), (0, 1, (-z2, -zPhi2, z0, -zInvPhi2)), (1, 1, (z0, zPhi2, zInvPhi2, z2)),
    (1, 1, (z0, -zPhi2, -zInvPhi2, -z2)), (2, 1, (z0, zPhi2, -zInvPhi2, z2)), (2, 1, (z0, -zPhi2, zInvPhi2, -z2)),
    (3, 1, (z0, z4, z0, z0)), (3, 1, (z0, -z4, z0, z0))]

/-- Stage 0 for the base point `(z4, z0, z0, z0)`: reflections used to reach its orbit (size 120). -/
def h4Refl0 : List Vec4 :=
    [(z4, z0, z0, z0), (zPhi2, z0, z2, zInvPhi2), (z0, z0, z4, z0),
    (z2, z2, z2, z2)]

/-- Orbit certificate of stage 0. -/
def h4Orb0 : List (ℕ × ℕ × Vec4) :=
    [(0, 0, (-z4, z0, z0, z0)), (1, 1, (-zInvPhi2, z0, -zPhi2, -z2)), (3, 2, (z2, -z2, -z2, -z2)),
    (1, 2, (zInvPhi2, z0, zPhi2, z2)), (3, 3, (-z2, z2, z2, z2)), (0, 3, (zInvPhi2, z0, -zPhi2, -z2)),
    (2, 4, (-zInvPhi2, z0, zPhi2, -z2)), (3, 5, (z2, zPhi2, z0, zInvPhi2)), (0, 5, (-z2, -z2, -z2, -z2)),
    (2, 6, (z2, -z2, z2, -z2)), (0, 6, (-zInvPhi2, z0, zPhi2, z2)), (2, 7, (zInvPhi2, z0, -zPhi2, z2)),
    (3, 8, (-z2, -zPhi2, z0, -zInvPhi2)), (0, 8, (z2, z2, z2, z2)), (2, 9, (-z2, z2, -z2, z2)),
    (1, 9, (zPhi2, z0, -z2, -zInvPhi2)), (2, 10, (zInvPhi2, z0, zPhi2, -z2)), (3, 11, (zPhi2, z2, -zInvPhi2, z0)),
    (0, 10, (-z2, zPhi2, z0, zInvPhi2)), (1, 11, (-zInvPhi2, zPhi2, -z2, z0)), (1, 11, (zPhi2, -z2, zInvPhi2, z0)),
    (2, 12, (-z2, -z2, z2, -z2)), (1, 12, (-zInvPhi2, -z2, z0, -zPhi2)), (1, 12, (-zPhi2, z0, z2, zInvPhi2)),
    (2, 13, (-zInvPhi2, z0, -zPhi2, z2)), (3, 14, (-zPhi2, -z2, zInvPhi2, z0)), (0, 13, (z2, -zPhi2, z0, -zInvPhi2)),
    (1, 14, (zInvPhi2, -zPhi2, z2, z0)), (1, 14, (-zPhi2, z2, -zInvPhi2, z0)), (2, 15, (z2, z2, -z2, z2)),
    (1, 15, (zInvPhi2, z2, z0, zPhi2)), (0, 15, (-zPhi2, z0, -z2, -zInvPhi2)), (2, 16, (zPhi2, z0, z2, -zInvPhi2)),
    (1, 16, (-z2, z0, zInvPhi2, -zPhi2)), (3, 17, (z0, -zInvPhi2, z2, -zPhi2)), (1, 17, (z0, z2, -zPhi2, -zInvPhi2)),
    (2, 18, (zPhi2, z2, zInvPhi2, z0)), (1, 18, (z0, zPhi2, zInvPhi2, z2)), (0, 18, (zInvPhi2, zPhi2, -z2, z0)),
    (2, 19, (-zInvPhi2, zPhi2, z2, z0)), (2, 19, (zPhi2, -z2, -zInvPhi2, z0)), (1, 19, (z0, -z2, zPhi2, -zInvPhi2)),
    (3, 20, (z0, z0, z4, z0)), (0, 20, (zInvPhi2, -z2, z0, -zPhi2)), (3, 21, (z2, zInvPhi2, zPhi2, z0)),
    (0, 21, (zPhi2, z0, z2, zInvPhi2)), (2, 22, (-zPhi2, z0, -z2, zInvPhi2)), (1, 22, (z2, z0, -zInvPhi2, zPhi2)),
    (3, 23, (z0, zInvPhi2, -z2, zPhi2)), (1, 23, (z0, -z2, zPhi2, zInvPhi2)), (2, 24, (-zPhi2, -z2, -zInvPhi2, z0)),
    (1, 24, (z0, -zPhi2, -zInvPhi2, -z2)), (0, 24, (-zInvPhi2, -zPhi2, z2, z0)), (2, 25, (zInvPhi2, -zPhi2, -z2, z0)),
    (2, 25, (-zPhi2, z2, zInvPhi2, z0)), (1, 25, (z0, z2, -zPhi2, zInvPhi2)), (3, 26, (z0, z0, -z4, z0)),
    (0, 26, (-zInvPhi2, z2, z0, zPhi2)), (3, 27, (-z2, -zInvPhi2, -zPhi2, z0)), (2, 27, (-zPhi2, z0, z2, -zInvPhi2)),
    (1, 27, (-z2, z0, -zInvPhi2, -zPhi2)), (0, 27, (z2, z0, zInvPhi2, -zPhi2)), (3, 28, (z0, z2, zPhi2, -zInvPhi2)),
    (2, 28, (z0, -zInvPhi2, -z2, -zPhi2)), (1, 27, (-z2, z2, -z2, -z2)), (2, 27, (z0, zPhi2, -zInvPhi2, z2)),
    (2, 27, (zInvPhi2, zPhi2, z2, z0)), (3, 27, (-zPhi2, zInvPhi2, z0, -z2)), (1, 27, (z0, -z2, -zPhi2, -zInvPhi2)),
    (0, 24, (-z2, zInvPhi2, zPhi2, z0)), (2, 25, (z2, zInvPhi2, -zPhi2, z0)), (2, 25, (zPhi2, z0, -z2, zInvPhi2)),
    (1, 25, (z2, z0, zInvPhi2, zPhi2)), (0, 25, (-z2, z0, -zInvPhi2, zPhi2)), (3, 26, (z0, -z2, -zPhi2, zInvPhi2)),
    (2, 26, (z0, zInvPhi2, z2, zPhi2)), (1, 25, (z2, -z2, z2, z2)), (2, 25, (z0, -zPhi2, zInvPhi2, -z2)),
    (2, 25, (-zInvPhi2, -zPhi2, -z2, z0)), (3, 25, (zPhi2, -zInvPhi2, z0, z2)), (1, 25, (z0, z2, zPhi2, zInvPhi2)),
    (0, 22, (z2, -zInvPhi2, -zPhi2, z0)), (2, 23, (-z2, -zInvPhi2, zPhi2, z0)), (0, 22, (z2, z0, -zInvPhi2, -zPhi2)),
    (1, 22, (z0, z0, z0, -z4)), (1, 22, (-z2, z2, z2, -z2)), (1, 22, (zPhi2, -zInvPhi2, z0, -z2)),
    (0, 22, (z2, z2, -z2, -z2)), (3, 23, (z0, z4, z0, z0)), (3, 23, (-z2, zInvPhi2, -zPhi2, z0)),
    (1, 23, (-z2, zPhi2, z0, -zInvPhi2)), (0, 23, (zPhi2, zInvPhi2, z0, -z2)), (3, 23, (zPhi2, zInvPhi2, z0, z2)),
    (0, 20, (-z2, z0, zInvPhi2, zPhi2)), (1, 20, (z0, z0, z0, z4)), (1, 20, (z2, -z2, -z2, z2)),
    (1, 20, (-zPhi2, zInvPhi2, z0, z2)), (0, 20, (-z2, -z2, z2, z2)), (3, 21, (z0, -z4, z0, z0)),
    (3, 21, (z2, -zInvPhi2, zPhi2, z0)), (1, 21, (z2, -zPhi2, z0, zInvPhi2)), (0, 21, (-zPhi2, -zInvPhi2, z0, z2)),
    (3, 21, (-zPhi2, -zInvPhi2, z0, -z2)), (3, 18, (z2, z2, z2, -z2)), (0, 13, (z2, zPhi2, z0, -zInvPhi2)),
    (1, 13, (z0, zInvPhi2, -z2, -zPhi2)), (3, 11, (-z2, -z2, -z2, z2)), (0, 6, (-z2, -zPhi2, z0, zInvPhi2)),
    (1, 6, (z0, -zInvPhi2, z2, zPhi2)), (1, 5, (-zInvPhi2, z2, z0, -zPhi2)), (1, 5, (z0, zPhi2, -zInvPhi2, -z2)),
    (2, 5, (z0, zInvPhi2, z2, -zPhi2)), (1, 5, (zInvPhi2, -z2, z0, zPhi2)), (1, 5, (z0, -zPhi2, zInvPhi2, z2)),
    (2, 5, (z0, -zInvPhi2, -z2, zPhi2)), (0, 5, (zInvPhi2, z2, z0, -zPhi2)), (3, 6, (z0, zPhi2, zInvPhi2, -z2)),
    (0, 4, (-zInvPhi2, -z2, z0, zPhi2)), (3, 5, (z0, -zPhi2, -zInvPhi2, z2))]

/-- Stage 1 for the base point `(-zPhi2, z0, z2, zInvPhi2)`: reflections used to reach its orbit (size 12). -/
def h4Refl1 : List Vec4 :=
    [(z0, z0, z4, z0), (z0, z2, zPhi2, zInvPhi2), (z0, z4, z0, z0)]

/-- Orbit certificate of stage 1. -/
def h4Orb1 : List (ℕ × ℕ × Vec4) :=
    [(0, 0, (-zPhi2, z0, -z2, zInvPhi2)), (1, 1, (-zPhi2, -z2, -zInvPhi2, z0)), (1, 1, (-zPhi2, zInvPhi2, z0, z2)),
    (0, 1, (-zPhi2, -z2, zInvPhi2, z0)), (2, 2, (-zPhi2, z2, -zInvPhi2, z0)), (2, 2, (-zPhi2, -zInvPhi2, z0, z2)),
    (2, 2, (-zPhi2, z2, zInvPhi2, z0)), (1, 0, (-zPhi2, z0, -z2, -zInvPhi2)), (0, 0, (-zPhi2, z0, z2, -zInvPhi2)),
    (1, 0, (-zPhi2, -zInvPhi2, z0, -z2)), (2, 0, (-zPhi2, zInvPhi2, z0, -z2))]

/-- Stage 2 for the base point `(z0, z0, -z4, z0)`: reflections used to reach its orbit (size 5). -/
def h4Refl2 : List Vec4 :=
    [(z0, zPhi2, -zInvPhi2, z2), (z0, z4, z0, z0)]

/-- Orbit certificate of stage 2. -/
def h4Orb2 : List (ℕ × ℕ × Vec4) :=
    [(0, 0, (z0, -z2, -zPhi2, -zInvPhi2)), (1, 0, (z0, z2, -zPhi2, -zInvPhi2)), (0, 0, (z0, -zInvPhi2, -z2, -zPhi2)),
    (1, 0, (z0, zInvPhi2, -z2, -zPhi2))]

/-- Stage 3 for the base point `(z0, zInvPhi2, z2, -zPhi2)`: reflections used to reach its orbit (size 2). -/
def h4Refl3 : List Vec4 :=
    [(z0, z4, z0, z0)]

/-- Orbit certificate of stage 3. -/
def h4Orb3 : List (ℕ × ℕ × Vec4) :=
    [(0, 0, (z0, -zInvPhi2, z2, -zPhi2))]

/-- A simple system of the `H3` roots. -/
def h3Simple : List Vec3 :=
    [(z4, z0, z0), (-zPhi2, zInvPhi2, z2), (z0, z0, -z4)]

/-- Certificate: the simple reflections reach every root. -/
def h3GenCert : List (ℕ × ℕ × Vec3) :=
    [(0, 0, (-z4, z0, z0)), (1, 1, (-zInvPhi2, z2, zPhi2)), (0, 3, (zPhi2, zInvPhi2, z2)),
    (1, 4, (zPhi2, -zInvPhi2, -z2)), (2, 5, (-zPhi2, zInvPhi2, -z2)), (2, 7, (z0, z0, z4)),
    (1, 5, (zInvPhi2, -z2, -zPhi2)), (0, 5, (zInvPhi2, z2, zPhi2)), (2, 6, (-zInvPhi2, z2, -zPhi2)),
    (2, 6, (zPhi2, zInvPhi2, -z2)), (0, 6, (-zPhi2, -zInvPhi2, -z2)), (2, 7, (zPhi2, -zInvPhi2, z2)),
    (0, 5, (-zInvPhi2, -z2, -zPhi2)), (2, 6, (zInvPhi2, -z2, zPhi2)), (2, 6, (zInvPhi2, z2, -zPhi2)),
    (1, 5, (-z2, zPhi2, zInvPhi2)), (2, 5, (-zPhi2, -zInvPhi2, z2)), (2, 4, (-zInvPhi2, -z2, zPhi2)),
    (1, 3, (-z2, zPhi2, -zInvPhi2)), (0, 3, (z2, zPhi2, zInvPhi2)), (1, 3, (z2, -zPhi2, -zInvPhi2)),
    (1, 3, (z2, -zPhi2, zInvPhi2)), (0, 3, (z2, zPhi2, -zInvPhi2)), (0, 2, (-z2, -zPhi2, -zInvPhi2)),
    (0, 2, (-z2, -zPhi2, zInvPhi2)), (1, 2, (z0, z4, z0)), (1, 1, (z0, -z4, z0))]

/-- Stage 0 for the base point `(z4, z0, z0)`: reflections used to reach its orbit (size 30). -/
def h3Refl0 : List Vec3 :=
    [(z4, z0, z0), (zPhi2, zInvPhi2, z2), (z0, z4, z0)]

/-- Orbit certificate of stage 0. -/
def h3Orb0 : List (ℕ × ℕ × Vec3) :=
    [(0, 0, (-z4, z0, z0)), (1, 1, (-zInvPhi2, -z2, -zPhi2)), (1, 1, (zInvPhi2, z2, zPhi2)),
    (0, 1, (zInvPhi2, -z2, -zPhi2)), (2, 2, (-zInvPhi2, z2, -zPhi2)), (0, 2, (-zInvPhi2, z2, zPhi2)),
    (2, 3, (zInvPhi2, -z2, zPhi2)), (1, 3, (zPhi2, -zInvPhi2, -z2)), (2, 4, (zInvPhi2, z2, -zPhi2)),
    (1, 4, (z2, zPhi2, -zInvPhi2)), (1, 4, (-zPhi2, zInvPhi2, z2)), (2, 5, (-zInvPhi2, -z2, zPhi2)),
    (1, 5, (-z2, -zPhi2, zInvPhi2)), (0, 5, (-zPhi2, -zInvPhi2, -z2)), (2, 6, (zPhi2, zInvPhi2, -z2)),
    (0, 5, (-z2, zPhi2, -zInvPhi2)), (2, 6, (z2, -zPhi2, -zInvPhi2)), (0, 6, (zPhi2, zInvPhi2, z2)),
    (2, 7, (-zPhi2, -zInvPhi2, z2)), (0, 6, (z2, -zPhi2, zInvPhi2)), (2, 7, (-z2, zPhi2, zInvPhi2)),
    (2, 7, (-zPhi2, zInvPhi2, -z2)), (1, 7, (z0, z0, -z4)), (1, 7, (z0, z4, z0)),
    (2, 8, (-z2, -zPhi2, -zInvPhi2)), (2, 7, (zPhi2, -zInvPhi2, z2)), (1, 7, (z0, z0, z4)),
    (1, 7, (z0, -z4, z0)), (2, 8, (z2, zPhi2, zInvPhi2))]

/-- Stage 1 for the base point `(-zPhi2, zInvPhi2, z2)`: reflections used to reach its orbit (size 4). -/
def h3Refl1 : List Vec3 :=
    [(z0, z4, z0), (z0, z0, z4)]

/-- Orbit certificate of stage 1. -/
def h3Orb1 : List (ℕ × ℕ × Vec3) :=
    [(0, 0, (-zPhi2, -zInvPhi2, z2)), (1, 1, (-zPhi2, zInvPhi2, -z2)), (1, 1, (-zPhi2, -zInvPhi2, -z2))]

/-- Stage 2 for the base point `(z0, z0, -z4)`: reflections used to reach its orbit (size 1). -/
def h3Refl2 : List Vec3 :=
    []

/-- Orbit certificate of stage 2. -/
def h3Orb2 : List (ℕ × ℕ × Vec3) :=
    []

/-- A simple system of the `F4` roots. -/
def f4Simple : List IVec4 :=
    [(2, 2, 0, 0), (-2, 0, 2, 0), (0, 0, -2, 0),
    (1, -1, 1, 1)]

/-- Certificate: the simple reflections reach every root. -/
def f4GenCert : List (ℕ × ℕ × IVec4) :=
    [(0, 0, (-2, -2, 0, 0)), (1, 1, (0, 2, 2, 0)), (1, 3, (2, 0, -2, 0)),
    (2, 4, (-2, 0, -2, 0)), (1, 6, (-2, 0, 0, 0)), (2, 7, (0, 0, 2, 0)),
    (3, 8, (1, -1, -1, 1)), (3, 10, (-1, 1, -1, -1)), (1, 7, (0, -2, -2, 0)),
    (2, 7, (0, 2, -2, 0)), (2, 7, (2, 0, 2, 0)), (3, 7, (0, -2, 0, 2)),
    (0, 7, (0, 2, 0, 0)), (3, 8, (-1, -1, 1, 1)), (1, 8, (2, 0, 0, 0)),
    (3, 9, (-1, 1, 1, -1)), (2, 7, (0, -2, 2, 0)), (1, 7, (-2, 2, 0, 0)),
    (3, 8, (2, 0, 0, 2)), (3, 8, (0, 2, 0, -2)), (3, 7, (1, 1, 1, 1)),
    (2, 7, (-1, -1, -1, 1)), (0, 7, (0, -2, 0, 0)), (3, 8, (1, 1, -1, -1)),
    (1, 7, (2, -2, 0, 0)), (3, 8, (-2, 0, 0, -2)), (3, 8, (0, 0, 2, 2)),
    (2, 6, (1, 1, -1, 1)), (3, 5, (-1, -1, -1, -1)), (2, 5, (1, 1, 1, -1)),
    (3, 5, (0, 0, -2, -2)), (2, 4, (0, 0, -2, 2)), (1, 4, (-1, 1, 1, 1)),
    (2, 4, (-1, -1, 1, -1)), (2, 3, (0, 0, 2, -2)), (1, 3, (-2, 0, 0, 2)),
    (2, 3, (-1, 1, -1, 1)), (1, 3, (1, -1, -1, -1)), (1, 3, (2, 0, 0, -2)),
    (0, 3, (0, 2, 0, 2)), (3, 3, (0, 0, 0, 2)), (2, 3, (1, -1, 1, -1)),
    (0, 3, (0, -2, 0, -2)), (3, 1, (0, 0, 0, -2))]

/-- Stage 0 for the base point `(2, 2, 0, 0)`: reflections used to reach its orbit (size 24). -/
def f4Refl0 : List IVec4 :=
    [(2, 0, 0, 0), (0, 2, 0, 0), (2, 0, 2, 0),
    (1, 1, 1, 1), (2, 2, 0, 0)]

/-- Orbit certificate of stage 0. -/
def f4Orb0 : List (ℕ × ℕ × IVec4) :=
    [(0, 0, (-2, 2, 0, 0)), (1, 1, (2, -2, 0, 0)), (2, 2, (0, 2, -2, 0)),
    (3, 3, (0, 0, -2, -2)), (4, 4, (-2, -2, 0, 0)), (2, 4, (0, 2, 2, 0)),
    (2, 4, (0, -2, -2, 0)), (4, 4, (-2, 0, -2, 0)), (2, 4, (2, 0, 0, -2)),
    (2, 4, (0, -2, 2, 0)), (3, 5, (0, 0, 2, 2)), (3, 5, (-2, 0, 0, -2)),
    (4, 6, (-2, 0, 2, 0)), (3, 6, (2, 0, 0, 2)), (4, 7, (2, 0, -2, 0)),
    (2, 7, (2, 0, 2, 0)), (3, 8, (0, 2, 0, 2)), (4, 8, (0, -2, 0, -2)),
    (2, 7, (-2, 0, 0, 2)), (2, 7, (0, 0, 2, -2)), (4, 8, (0, 2, 0, -2)),
    (2, 7, (0, 0, -2, 2)), (4, 8, (0, -2, 0, 2))]

/-- Stage 1 for the base point `(-2, 0, 2, 0)`: reflections used to reach its orbit (size 8). -/
def f4Refl1 : List IVec4 :=
    [(0, 0, 2, 0), (0, 0, 2, 2), (1, -1, 1, 1)]

/-- Orbit certificate of stage 1. -/
def f4Orb1 : List (ℕ × ℕ × IVec4) :=
    [(0, 0, (-2, 0, -2, 0)), (1, 1, (-2, 0, 0, -2)), (1, 1, (-2, 0, 0, 2)),
    (2, 2, (0, -2, 0, 2)), (2, 2, (0, -2, 2, 0)), (1, 1, (0, -2, -2, 0)),
    (1, 1, (0, -2, 0, -2))]

/-- Stage 2 for the base point `(0, 0, -2, 0)`: reflections used to reach its orbit (size 3). -/
def f4Refl2 : List IVec4 :=
    [(1, -1, 1, 1), (0, 0, 0, 2)]

/-- Orbit certificate of stage 2. -/
def f4Orb2 : List (ℕ × ℕ × IVec4) :=
    [(0, 0, (1, -1, -1, 1)), (1, 0, (1, -1, -1, -1))]

/-- Stage 3 for the base point `(1, -1, 1, 1)`: reflections used to reach its orbit (size 2). -/
def f4Refl3 : List IVec4 :=
    [(0, 0, 0, 2)]

/-- Orbit certificate of stage 3. -/
def f4Orb3 : List (ℕ × ℕ × IVec4) :=
    [(0, 0, (1, -1, 1, -1))]

end Data

/-! ## 6. The root models `H_4`, `H_3`, `F_4` -/

section Models

lemma H4UnitRoots_norm : ∀ u ∈ H4UnitRoots, ‖u‖ = 1 := by
  rintro _ ⟨v, hv, rfl⟩
  have hall := h4_tau_sigma_invariance
  rw [List.all_eq_true] at hall
  have h := hall v hv
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hsq : ‖h4VecToReal v‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_h4VecToReal, h.1.2, z5ToReal_ofInt]; norm_num
  nlinarith [norm_nonneg (h4VecToReal v)]

lemma H3UnitRoots_norm : ∀ u ∈ H3UnitRoots, ‖u‖ = 1 := by
  rintro _ ⟨v, hv, rfl⟩
  have hall := lemma6_1_H3_complete
  rw [List.all_eq_true] at hall
  have h := hall v hv
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hsq : ‖h3VecToReal v‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_h3VecToReal, h.1.2, z5ToReal_ofInt]; norm_num
  nlinarith [norm_nonneg (h3VecToReal v)]

lemma F4UnitRoots_norm : ∀ u ∈ F4UnitRoots, ‖u‖ = 1 := by
  rintro _ ⟨v, hv, rfl⟩; exact f4UnitVec_norm hv

/-- Exact reflection of `v` in `u` for `H_4` roots scaled by `4`. -/
def reflectH4 (u v : Vec4) : Option Vec4 :=
  let d := dot4 u v
  match Z5.divExactInt (d * u.1) 8, Z5.divExactInt (d * u.2.1) 8,
      Z5.divExactInt (d * u.2.2.1) 8, Z5.divExactInt (d * u.2.2.2) 8 with
  | some q1, some q2, some q3, some q4 =>
    some (v.1 - q1, v.2.1 - q2, v.2.2.1 - q3, v.2.2.2 - q4)
  | _, _, _, _ => none

lemma z5ToReal_divExactInt {z q : Z5} (hq : Z5.divExactInt z 8 = some q) :
    z5ToReal q = z5ToReal z / 8 := by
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

lemma reflectH4_sound {u v w : Vec4} (h : reflectH4 u v = some w) :
    h4VecToReal w = h4VecToReal v - (2 * ⟪h4VecToReal u, h4VecToReal v⟫_ℝ) • h4VecToReal u := by
  simp only [reflectH4] at h
  split at h
  · rename_i q1 q2 q3 q4 h1 h2 h3 h4
    injection h with hw
    have hq1 := z5ToReal_divExactInt h1
    have hq2 := z5ToReal_divExactInt h2
    have hq3 := z5ToReal_divExactInt h3
    have hq4 := z5ToReal_divExactInt h4
    rw [inner_h4VecToReal, ← hw]
    ext j
    fin_cases j
    · change z5ToReal (v.1 - q1) / 4 =
        z5ToReal v.1 / 4 - 2 * (z5ToReal (dot4 u v) / 16) * (z5ToReal u.1 / 4)
      rw [z5ToReal_sub, hq1, z5ToReal_mul]; ring
    · change z5ToReal (v.2.1 - q2) / 4 =
        z5ToReal v.2.1 / 4 - 2 * (z5ToReal (dot4 u v) / 16) * (z5ToReal u.2.1 / 4)
      rw [z5ToReal_sub, hq2, z5ToReal_mul]; ring
    · change z5ToReal (v.2.2.1 - q3) / 4 =
        z5ToReal v.2.2.1 / 4 - 2 * (z5ToReal (dot4 u v) / 16) * (z5ToReal u.2.2.1 / 4)
      rw [z5ToReal_sub, hq3, z5ToReal_mul]; ring
    · change z5ToReal (v.2.2.2 - q4) / 4 =
        z5ToReal v.2.2.2 / 4 - 2 * (z5ToReal (dot4 u v) / 16) * (z5ToReal u.2.2.2 / 4)
      rw [z5ToReal_sub, hq4, z5ToReal_mul]; ring
  · exact absurd h (by simp)

lemma reflectH3_sound {u v w : Vec3} (h : reflectH3 u v = some w) :
    h3VecToReal w = h3VecToReal v - (2 * ⟪h3VecToReal u, h3VecToReal v⟫_ℝ) • h3VecToReal u := by
  simp only [reflectH3] at h
  split at h
  · rename_i q1 q2 q3 h1 h2 h3
    injection h with hw
    have hq1 := z5ToReal_divExactInt h1
    have hq2 := z5ToReal_divExactInt h2
    have hq3 := z5ToReal_divExactInt h3
    rw [inner_h3VecToReal, ← hw]
    ext j
    fin_cases j
    · change z5ToReal (v.1 - q1) / 4 =
        z5ToReal v.1 / 4 - 2 * (z5ToReal (dot3 u v) / 16) * (z5ToReal u.1 / 4)
      rw [z5ToReal_sub, hq1, z5ToReal_mul]; ring
    · change z5ToReal (v.2.1 - q2) / 4 =
        z5ToReal v.2.1 / 4 - 2 * (z5ToReal (dot3 u v) / 16) * (z5ToReal u.2.1 / 4)
      rw [z5ToReal_sub, hq2, z5ToReal_mul]; ring
    · change z5ToReal (v.2.2 - q3) / 4 =
        z5ToReal v.2.2 / 4 - 2 * (z5ToReal (dot3 u v) / 16) * (z5ToReal u.2.2 / 4)
      rw [z5ToReal_sub, hq3, z5ToReal_mul]; ring
  · exact absurd h (by simp)

lemma h4VecToReal_injective {u v : Vec4} (h : h4VecToReal u = h4VecToReal v) : u = v := by
  have hc : ∀ j : Fin 4, h4VecToReal u j = h4VecToReal v j := fun j => by rw [h]
  have key : ∀ x y : Z5, z5ToReal x / 4 = z5ToReal y / 4 → x = y := fun x y hxy =>
    z5ToReal_injective (by linarith)
  exact Prod.ext (key _ _ (hc 0)) (Prod.ext (key _ _ (hc 1)) (Prod.ext (key _ _ (hc 2))
    (key _ _ (hc 3))))

lemma h3VecToReal_injective {u v : Vec3} (h : h3VecToReal u = h3VecToReal v) : u = v := by
  have hc : ∀ j : Fin 3, h3VecToReal u j = h3VecToReal v j := fun j => by rw [h]
  have key : ∀ x y : Z5, z5ToReal x / 4 = z5ToReal y / 4 → x = y := fun x y hxy =>
    z5ToReal_injective (by linarith)
  exact Prod.ext (key _ _ (hc 0)) (Prod.ext (key _ _ (hc 1)) (key _ _ (hc 2)))

lemma unit_reflection_formula {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a : E} (ha : ‖a‖ = 1) (x : E) :
    x - (2 * ⟪a, x⟫_ℝ / ⟪a, a⟫_ℝ) • a = x - (2 * ⟪a, x⟫_ℝ) • a := by
  rw [real_inner_self_eq_norm_sq, ha, one_pow, div_one]

/-- The `120` roots of `H_4`. -/
noncomputable def h4Model : RootModel (EuclideanVec 4) Vec4 Z5 where
  emb := h4VecToReal
  dot := dot4
  zero := z0
  refl := reflectH4
  roots := h4RootsList
  nodup := h4_roots_card_nodup.2
  emb_ne := fun v hv h0 => by
    have h := H4UnitRoots_norm _ ⟨v, hv, rfl⟩
    rw [h0, norm_zero] at h; exact zero_ne_one h
  emb_inj := fun _ _ h => h4VecToReal_injective h
  dot_eq := fun u v u' v' h => by
    rw [inner_h4VecToReal, inner_h4VecToReal] at h
    exact z5ToReal_injective (by linarith)
  dot_zero := fun u v h => by rw [inner_h4VecToReal, h]; simp [z0, z5ToReal]
  refl_sound := fun u hu v w h => by
    rw [unit_reflection_formula (H4UnitRoots_norm _ ⟨u, hu, rfl⟩)]; exact reflectH4_sound h
  closed := fun u hu v hv => by
    have hn := H4UnitRoots_norm _ ⟨u, hu, rfl⟩
    obtain ⟨w, hw, h⟩ := H4UnitRoots_refl_closed _ ⟨u, hu, rfl⟩ hn _ ⟨v, hv, rfl⟩
    exact ⟨w, hw, by rw [unit_reflection_formula hn, ← h, reflOrth_apply]⟩

/-- The `30` roots of `H_3`. -/
noncomputable def h3Model : RootModel (EuclideanVec 3) Vec3 Z5 where
  emb := h3VecToReal
  dot := dot3
  zero := z0
  refl := reflectH3
  roots := h3RootsList
  nodup := h3_roots_card_nodup.2
  emb_ne := fun v hv h0 => by
    have h := H3UnitRoots_norm _ ⟨v, hv, rfl⟩
    rw [h0, norm_zero] at h; exact zero_ne_one h
  emb_inj := fun _ _ h => h3VecToReal_injective h
  dot_eq := fun u v u' v' h => by
    rw [inner_h3VecToReal, inner_h3VecToReal] at h
    exact z5ToReal_injective (by linarith)
  dot_zero := fun u v h => by rw [inner_h3VecToReal, h]; simp [z0, z5ToReal]
  refl_sound := fun u hu v w h => by
    rw [unit_reflection_formula (H3UnitRoots_norm _ ⟨u, hu, rfl⟩)]; exact reflectH3_sound h
  closed := fun u hu v hv => by
    have hn := H3UnitRoots_norm _ ⟨u, hu, rfl⟩
    obtain ⟨w, hw, h⟩ := H3UnitRoots_refl_closed _ ⟨u, hu, rfl⟩ hn _ ⟨v, hv, rfl⟩
    exact ⟨w, hw, by rw [unit_reflection_formula hn, ← h, reflOrth_apply]⟩

/-- Integer vector of an `F_4` root, not normalized (squared lengths `4` and `8`). -/
noncomputable def f4RawVec (v : IVec4) : EuclideanVec 4 :=
  WithLp.toLp 2 ![(v.1 : ℝ), (v.2.1 : ℝ), (v.2.2.1 : ℝ), (v.2.2.2 : ℝ)]

lemma inner_f4RawVec (u v : IVec4) : ⟪f4RawVec u, f4RawVec v⟫_ℝ = (idot4 u v : ℝ) := by
  simp only [f4RawVec, inner_withLp4, idot4, Int.cast_add, Int.cast_mul]

lemma f4RawVec_ne_zero {v : IVec4} (hv : v ∈ f4RootsList) : f4RawVec v ≠ 0 := by
  intro h0
  have h := inner_f4RawVec v v
  rw [h0, inner_zero_left] at h
  have hpos := f4RootsList_idot_pos hv
  have : idot4 v v = 0 := by exact_mod_cast h.symm
  omega

lemma f4UnitVec_eq (v : IVec4) : f4UnitVec v = ‖f4RawVec v‖⁻¹ • f4RawVec v := by
  rw [norm_eq_sqrt_real_inner, inner_f4RawVec]; rfl

lemma reflectF4_sound {u v w : IVec4} (hu : u ∈ f4RootsList) (h : reflectF4 u v = some w) :
    f4RawVec w = f4RawVec v -
      (2 * ⟪f4RawVec u, f4RawVec v⟫_ℝ / ⟪f4RawVec u, f4RawVec u⟫_ℝ) • f4RawVec u := by
  have hnu : (idot4 u u : ℝ) ≠ 0 := by exact_mod_cast (f4RootsList_idot_pos hu).ne'
  simp only [reflectF4] at h
  split_ifs at h with hdiv
  injection h with hw
  simp only [Bool.and_eq_true, beq_iff_eq] at hdiv
  obtain ⟨⟨⟨hd1, hd2⟩, hd3⟩, hd4⟩ := hdiv
  have hq : ∀ x : ℤ, 2 * idot4 u v * x % idot4 u u = 0 →
      ((2 * idot4 u v * x / idot4 u u : ℤ) : ℝ) =
        2 * (idot4 u v : ℝ) / (idot4 u u : ℝ) * (x : ℝ) := by
    intro x hx
    have h1 := Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero hx)
    have h2 : ((2 * idot4 u v * x / idot4 u u : ℤ) : ℝ) * (idot4 u u : ℝ) =
        2 * (idot4 u v : ℝ) * (x : ℝ) := by exact_mod_cast h1
    rw [eq_div_of_mul_eq hnu h2]; ring
  rw [inner_f4RawVec, inner_f4RawVec, ← hw]
  ext j
  fin_cases j
  · change ((v.1 - 2 * idot4 u v * u.1 / idot4 u u : ℤ) : ℝ) =
      (v.1 : ℝ) - 2 * (idot4 u v : ℝ) / (idot4 u u : ℝ) * (u.1 : ℝ)
    rw [Int.cast_sub, hq _ hd1]
  · change ((v.2.1 - 2 * idot4 u v * u.2.1 / idot4 u u : ℤ) : ℝ) =
      (v.2.1 : ℝ) - 2 * (idot4 u v : ℝ) / (idot4 u u : ℝ) * (u.2.1 : ℝ)
    rw [Int.cast_sub, hq _ hd2]
  · change ((v.2.2.1 - 2 * idot4 u v * u.2.2.1 / idot4 u u : ℤ) : ℝ) =
      (v.2.2.1 : ℝ) - 2 * (idot4 u v : ℝ) / (idot4 u u : ℝ) * (u.2.2.1 : ℝ)
    rw [Int.cast_sub, hq _ hd3]
  · change ((v.2.2.2 - 2 * idot4 u v * u.2.2.2 / idot4 u u : ℤ) : ℝ) =
      (v.2.2.2 : ℝ) - 2 * (idot4 u v : ℝ) / (idot4 u u : ℝ) * (u.2.2.2 : ℝ)
    rw [Int.cast_sub, hq _ hd4]

/-- The `48` roots of `F_4`. -/
noncomputable def f4Model : RootModel (EuclideanVec 4) IVec4 ℤ where
  emb := f4RawVec
  dot := idot4
  zero := 0
  refl := reflectF4
  roots := f4RootsList
  nodup := f4_roots_card_nodup.2
  emb_ne := fun _ hv => f4RawVec_ne_zero hv
  emb_inj := fun u v h => by
    have hc : ∀ j : Fin 4, f4RawVec u j = f4RawVec v j := fun j => by rw [h]
    have key : ∀ x y : ℤ, (x : ℝ) = (y : ℝ) → x = y := fun x y hxy => by exact_mod_cast hxy
    exact Prod.ext (key _ _ (hc 0)) (Prod.ext (key _ _ (hc 1)) (Prod.ext (key _ _ (hc 2))
      (key _ _ (hc 3))))
  dot_eq := fun u v u' v' h => by
    rw [inner_f4RawVec, inner_f4RawVec] at h; exact_mod_cast h
  dot_zero := fun u v h => by rw [inner_f4RawVec, h, Int.cast_zero]
  refl_sound := fun u hu v w h => reflectF4_sound hu h
  closed := fun u hu v hv => by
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
      exact ⟨w, isF4Root2_imp_mem w hrefl, reflectF4_sound hu hopt⟩

lemma h4Model_unitRoots : h4Model.unitRoots = H4UnitRoots := by
  have h : ∀ v ∈ h4RootsList, ‖h4VecToReal v‖⁻¹ • h4VecToReal v = h4VecToReal v := fun v hv => by
    rw [H4UnitRoots_norm _ ⟨v, hv, rfl⟩, inv_one, one_smul]
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, h v hv⟩
  · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, (h v hv).symm⟩

lemma h3Model_unitRoots : h3Model.unitRoots = H3UnitRoots := by
  have h : ∀ v ∈ h3RootsList, ‖h3VecToReal v‖⁻¹ • h3VecToReal v = h3VecToReal v := fun v hv => by
    rw [H3UnitRoots_norm _ ⟨v, hv, rfl⟩, inv_one, one_smul]
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, h v hv⟩
  · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, (h v hv).symm⟩

lemma f4Model_unitRoots : f4Model.unitRoots = F4UnitRoots := by
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, (f4UnitVec_eq v).symm⟩
  · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, f4UnitVec_eq v⟩

/-- The reflection group of type `H_4`: generated by the reflections in the `120` roots. -/
noncomputable def H4ReflectionGroup : Subgroup (OrthGroup (EuclideanVec 4)) :=
  reflectionSubgroup H4UnitRoots H4UnitRoots_norm

/-- The reflection group of type `H_3`: generated by the reflections in the `30` roots. -/
noncomputable def H3ReflectionGroup : Subgroup (OrthGroup (EuclideanVec 3)) :=
  reflectionSubgroup H3UnitRoots H3UnitRoots_norm

/-- The reflection group of type `F_4`: generated by the reflections in the `48` roots. -/
noncomputable def F4ReflectionGroup : Subgroup (OrthGroup (EuclideanVec 4)) :=
  reflectionSubgroup F4UnitRoots F4UnitRoots_norm

lemma reflectionSubgroup_congr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S T : Set E} (h : S = T) (hS : ∀ u ∈ S, ‖u‖ = 1) (hT : ∀ u ∈ T, ‖u‖ = 1) :
    reflectionSubgroup S hS = reflectionSubgroup T hT := by
  subst h; rfl

lemma h4Model_group : h4Model.group = H4ReflectionGroup :=
  reflectionSubgroup_congr h4Model_unitRoots _ _

lemma h3Model_group : h3Model.group = H3ReflectionGroup :=
  reflectionSubgroup_congr h3Model_unitRoots _ _

lemma f4Model_group : f4Model.group = F4ReflectionGroup :=
  reflectionSubgroup_congr f4Model_unitRoots _ _

/-! ### Kernel-checked certificates -/

theorem h4_checkGen :
    checkGen reflectH4 h4RootsList h4Simple h4RootsList h4GenCert = true := by
  decide +kernel

theorem h3_checkGen :
    checkGen reflectH3 h3RootsList h3Simple h3RootsList h3GenCert = true := by
  decide +kernel

theorem f4_checkGen :
    checkGen reflectF4 f4RootsList f4Simple f4RootsList f4GenCert = true := by
  decide +kernel

end Models

/-! ## 7. Orders of the reflection groups `H_4`, `H_3`, `F_4` -/

section Orders

lemma h4Simple_span :
    Submodule.span ℝ { x | x ∈ h4Simple.map h4Model.emb } = ⊤ := by
  rw [eq_top_iff, ← H4UnitRoots_span, Submodule.span_le]
  rintro _ ⟨v, hv, rfl⟩
  exact h4Model.span_of_checkGen h4_checkGen v hv

lemma h3Simple_span :
    Submodule.span ℝ { x | x ∈ h3Simple.map h3Model.emb } = ⊤ := by
  rw [eq_top_iff, ← H3UnitRoots_span, Submodule.span_le]
  rintro _ ⟨v, hv, rfl⟩
  exact h3Model.span_of_checkGen h3_checkGen v hv

lemma f4Simple_span :
    Submodule.span ℝ { x | x ∈ f4Simple.map f4Model.emb } = ⊤ := by
  rw [eq_top_iff, ← F4UnitRoots_span, Submodule.span_le]
  rintro _ ⟨v, hv, rfl⟩
  rw [f4UnitVec_eq]
  exact Submodule.smul_mem _ _ (f4Model.span_of_checkGen f4_checkGen v hv)

/-- The reflection group of type `H_4` has order `14400 = 120 * 12 * 5 * 2`. -/
theorem card_H4ReflectionGroup : Nat.card H4ReflectionGroup = 14400 := by
  have s0 := h4Model.card_stage (L := []) (C := h4Refl0) (a := (z4, z0, z0, z0)) (cert := h4Orb0)
    (n := 120) (show (_ : Vec4) ∈ h4RootsList by decide +kernel)
    (show checkStage dot4 z0 reflectH4 h4RootsList _ _ _ _ _ = true by decide +kernel)
  have s1 := h4Model.card_stage (L := [(z4, z0, z0, z0)]) (C := h4Refl1)
    (a := (-zPhi2, z0, z2, zInvPhi2)) (cert := h4Orb1) (n := 12)
    (show (_ : Vec4) ∈ h4RootsList by decide +kernel)
    (show checkStage dot4 z0 reflectH4 h4RootsList _ _ _ _ _ = true by decide +kernel)
  have s2 := h4Model.card_stage (L := [(-zPhi2, z0, z2, zInvPhi2), (z4, z0, z0, z0)])
    (C := h4Refl2) (a := (z0, z0, -z4, z0)) (cert := h4Orb2) (n := 5)
    (show (_ : Vec4) ∈ h4RootsList by decide +kernel)
    (show checkStage dot4 z0 reflectH4 h4RootsList _ _ _ _ _ = true by decide +kernel)
  have s3 := h4Model.card_stage
    (L := [(z0, z0, -z4, z0), (-zPhi2, z0, z2, zInvPhi2), (z4, z0, z0, z0)])
    (C := h4Refl3) (a := (z0, zInvPhi2, z2, -zPhi2)) (cert := h4Orb3) (n := 2)
    (show (_ : Vec4) ∈ h4RootsList by decide +kernel)
    (show checkStage dot4 z0 reflectH4 h4RootsList _ _ _ _ _ = true by decide +kernel)
  have hone := card_fixator_of_span h4Model.group
    (([(z0, zInvPhi2, z2, -zPhi2), (z0, z0, -z4, z0), (-zPhi2, z0, z2, zInvPhi2),
      (z4, z0, z0, z0)] : List Vec4).map h4Model.emb) (by
        rw [← h4Simple_span]
        congr 1
        ext x
        simp only [h4Simple, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
          or_false, Set.mem_ofPred_eq]
        tauto)
  rw [List.map_nil, fixator_nil] at s0
  rw [← h4Model_group, s0, s1, s2, s3, hone]

/-- The reflection group of type `H_3` has order `120 = 30 * 4 * 1`. -/
theorem card_H3ReflectionGroup : Nat.card H3ReflectionGroup = 120 := by
  have s0 := h3Model.card_stage (L := []) (C := h3Refl0) (a := (z4, z0, z0)) (cert := h3Orb0)
    (n := 30) (show (_ : Vec3) ∈ h3RootsList by decide +kernel)
    (show checkStage dot3 z0 reflectH3 h3RootsList _ _ _ _ _ = true by decide +kernel)
  have s1 := h3Model.card_stage (L := [(z4, z0, z0)]) (C := h3Refl1)
    (a := (-zPhi2, zInvPhi2, z2)) (cert := h3Orb1) (n := 4)
    (show (_ : Vec3) ∈ h3RootsList by decide +kernel)
    (show checkStage dot3 z0 reflectH3 h3RootsList _ _ _ _ _ = true by decide +kernel)
  have s2 := h3Model.card_stage (L := [(-zPhi2, zInvPhi2, z2), (z4, z0, z0)])
    (C := h3Refl2) (a := (z0, z0, -z4)) (cert := h3Orb2) (n := 1)
    (show (_ : Vec3) ∈ h3RootsList by decide +kernel)
    (show checkStage dot3 z0 reflectH3 h3RootsList _ _ _ _ _ = true by decide +kernel)
  have hone := card_fixator_of_span h3Model.group
    (([(z0, z0, -z4), (-zPhi2, zInvPhi2, z2), (z4, z0, z0)] : List Vec3).map h3Model.emb) (by
        rw [← h3Simple_span]
        congr 1
        ext x
        simp only [h3Simple, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
          or_false, Set.mem_ofPred_eq]
        tauto)
  rw [List.map_nil, fixator_nil] at s0
  rw [← h3Model_group, s0, s1, s2, hone]

/-- The reflection group of type `F_4` has order `1152 = 24 * 8 * 3 * 2`. -/
theorem card_F4ReflectionGroup : Nat.card F4ReflectionGroup = 1152 := by
  have s0 := f4Model.card_stage (L := []) (C := f4Refl0) (a := (2, 2, 0, 0)) (cert := f4Orb0)
    (n := 24) (show (_ : IVec4) ∈ f4RootsList by decide +kernel)
    (show checkStage idot4 0 reflectF4 f4RootsList _ _ _ _ _ = true by decide +kernel)
  have s1 := f4Model.card_stage (L := [(2, 2, 0, 0)]) (C := f4Refl1)
    (a := (-2, 0, 2, 0)) (cert := f4Orb1) (n := 8)
    (show (_ : IVec4) ∈ f4RootsList by decide +kernel)
    (show checkStage idot4 0 reflectF4 f4RootsList _ _ _ _ _ = true by decide +kernel)
  have s2 := f4Model.card_stage (L := [(-2, 0, 2, 0), (2, 2, 0, 0)])
    (C := f4Refl2) (a := (0, 0, -2, 0)) (cert := f4Orb2) (n := 3)
    (show (_ : IVec4) ∈ f4RootsList by decide +kernel)
    (show checkStage idot4 0 reflectF4 f4RootsList _ _ _ _ _ = true by decide +kernel)
  have s3 := f4Model.card_stage (L := [(0, 0, -2, 0), (-2, 0, 2, 0), (2, 2, 0, 0)])
    (C := f4Refl3) (a := (1, -1, 1, 1)) (cert := f4Orb3) (n := 2)
    (show (_ : IVec4) ∈ f4RootsList by decide +kernel)
    (show checkStage idot4 0 reflectF4 f4RootsList _ _ _ _ _ = true by decide +kernel)
  have hone := card_fixator_of_span f4Model.group
    (([(1, -1, 1, 1), (0, 0, -2, 0), (-2, 0, 2, 0), (2, 2, 0, 0)] : List IVec4).map
      f4Model.emb) (by
        rw [← f4Simple_span]
        congr 1
        ext x
        simp only [f4Simple, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
          or_false, Set.mem_ofPred_eq]
        tauto)
  rw [List.map_nil, fixator_nil] at s0
  rw [← f4Model_group, s0, s1, s2, s3, hone]

end Orders

/-! ## 8. Orthogonal conjugacy of reflection groups -/

section Conjugacy

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

/-- Two subgroups of orthogonal groups are conjugate by a linear isometry of the spaces. -/
def OrthogonallyConjugate (Γ : Subgroup (OrthGroup E₁)) (Δ : Subgroup (OrthGroup E₂)) : Prop :=
  ∃ T : E₁ ≃ₗᵢ[ℝ] E₂, Γ.map (orthGroupCongr T).toMonoidHom = Δ

lemma OrthogonallyConjugate.nonempty_mulEquiv {Γ : Subgroup (OrthGroup E₁)}
    {Δ : Subgroup (OrthGroup E₂)} (h : OrthogonallyConjugate Γ Δ) : Nonempty (Γ ≃* Δ) := by
  obtain ⟨T, rfl⟩ := h
  exact ⟨Γ.equivMapOfInjective _ (orthGroupCongr T).injective⟩

lemma OrthogonallyConjugate.card_eq {Γ : Subgroup (OrthGroup E₁)}
    {Δ : Subgroup (OrthGroup E₂)} (h : OrthogonallyConjugate Γ Δ) : Nat.card Γ = Nat.card Δ := by
  obtain ⟨e⟩ := h.nonempty_mulEquiv
  exact Nat.card_congr e.toEquiv

/-- Criterion: an isometry carries the normals `u i` to unit roots whose reflections generate. -/
lemma RootModel.conjugate_of_isometry {V D : Type} [DecidableEq V] [DecidableEq D]
    (R : RootModel E₂ V D) (T : E₁ ≃ₗᵢ[ℝ] E₂) {ι : Type*} (u : ι → E₁)
    (hu : ∀ w ∈ Set.range u, ‖w‖ = 1) (r : ι → V) (hr : ∀ i, r i ∈ R.roots)
    (hT : ∀ i, T (u i) = ‖R.emb (r i)‖⁻¹ • R.emb (r i))
    (hgen : ∀ W : Subgroup (OrthGroup E₂), (∀ i, ContainsReflection W (R.emb (r i))) →
      ∀ v ∈ R.roots, ContainsReflection W (R.emb v)) :
    OrthogonallyConjugate (reflectionSubgroup (Set.range u) hu) R.group := by
  refine ⟨T, ?_⟩
  have hn : ∀ w ∈ Set.range (fun i => T (u i)), ‖w‖ = 1 := by
    rintro _ ⟨i, rfl⟩; rw [T.norm_map, hu _ ⟨i, rfl⟩]
  rw [orthGroupCongr_reflectionSubgroup,
    reflectionSubgroup_congr (Set.range_comp T u).symm _ hn]
  exact R.reflectionSubgroup_range_eq r hr _ hn hT hgen

lemma h4_generation {gens : List Vec4} {cert : List (ℕ × ℕ × Vec4)}
    (hcheck : checkGen reflectH4 h4RootsList gens h4Simple cert = true)
    (W : Subgroup (OrthGroup (EuclideanVec 4)))
    (hgens : ∀ v ∈ gens, ContainsReflection W (h4VecToReal v)) :
    ∀ v ∈ h4RootsList, ContainsReflection W (h4VecToReal v) :=
  h4Model.contains_of_checkGen h4_checkGen (h4Model.contains_of_checkGen hcheck hgens)

lemma h3_generation {gens : List Vec3} {cert : List (ℕ × ℕ × Vec3)}
    (hcheck : checkGen reflectH3 h3RootsList gens h3Simple cert = true)
    (W : Subgroup (OrthGroup (EuclideanVec 3)))
    (hgens : ∀ v ∈ gens, ContainsReflection W (h3VecToReal v)) :
    ∀ v ∈ h3RootsList, ContainsReflection W (h3VecToReal v) :=
  h3Model.contains_of_checkGen h3_checkGen (h3Model.contains_of_checkGen hcheck hgens)

lemma f4_generation {gens : List IVec4} {cert : List (ℕ × ℕ × IVec4)}
    (hcheck : checkGen reflectF4 f4RootsList gens f4Simple cert = true)
    (W : Subgroup (OrthGroup (EuclideanVec 4)))
    (hgens : ∀ v ∈ gens, ContainsReflection W (f4RawVec v)) :
    ∀ v ∈ f4RootsList, ContainsReflection W (f4RawVec v) :=
  f4Model.contains_of_checkGen f4_checkGen (f4Model.contains_of_checkGen hcheck hgens)

lemma h4Model_unit {v : Vec4} (hv : v ∈ h4RootsList) :
    h4VecToReal v = ‖h4VecToReal v‖⁻¹ • h4VecToReal v := by
  rw [H4UnitRoots_norm _ ⟨v, hv, rfl⟩, inv_one, one_smul]

lemma h3Model_unit {v : Vec3} (hv : v ∈ h3RootsList) :
    h3VecToReal v = ‖h3VecToReal v‖⁻¹ • h3VecToReal v := by
  rw [H3UnitRoots_norm _ ⟨v, hv, rfl⟩, inv_one, one_smul]

end Conjugacy

/-! ## 9. The exceptional interval gases with `N = 4` -/

section IntervalExceptional

private lemma eoEqOfSqEqOfNeg {a b : ℝ} (ha : a < 0) (hb : b < 0) (hsq : a ^ 2 = b ^ 2) :
    a = b := by
  nlinarith

private lemma eoInnerSq_zero {N : ℕ} (hN : 2 ≤ N) (M : MassTuple N) :
    ⟪intervalNormals (by omega) M ⟨0, by omega⟩, intervalNormals (by omega) M ⟨1, by omega⟩⟫_ℝ ^ 2 =
      M.m ⟨1, by omega⟩ / (M.m ⟨0, by omega⟩ + M.m ⟨1, by omega⟩) := by
  rw [intervalNormals_inner_adj_zero hN M, neg_sq,
    Real.sq_sqrt (div_nonneg (le_of_lt (M.pos _)) (le_of_lt (add_pos (M.pos _) (M.pos _))))]

private lemma eoInnerSq_mid {N : ℕ} (hN : 3 ≤ N) (M : MassTuple N)
    (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < N) :
    ⟪intervalNormals (by omega) M ⟨i, by omega⟩, intervalNormals (by omega) M ⟨i + 1, by omega⟩⟫_ℝ ^ 2 =
      (M.m ⟨i - 1, by omega⟩ / (M.m ⟨i - 1, by omega⟩ + M.m ⟨i, by omega⟩)) *
      (M.m ⟨i + 1, by omega⟩ / (M.m ⟨i, by omega⟩ + M.m ⟨i + 1, by omega⟩)) := by
  rw [intervalNormals_inner_adj_mid hN M i hi1 hi2, neg_sq,
    Real.sq_sqrt (mul_nonneg
      (div_nonneg (le_of_lt (M.pos _)) (le_of_lt (add_pos (M.pos _) (M.pos _))))
      (div_nonneg (le_of_lt (M.pos _)) (le_of_lt (add_pos (M.pos _) (M.pos _)))))]

private lemma eoInnerSq_last {N : ℕ} (hN : 2 ≤ N) (M : MassTuple N) :
    ⟪intervalNormals (by omega) M ⟨N - 1, by omega⟩, intervalNormals (by omega) M ⟨N, by omega⟩⟫_ℝ ^ 2 =
      M.m ⟨N - 2, by omega⟩ / (M.m ⟨N - 2, by omega⟩ + M.m ⟨N - 1, by omega⟩) := by
  rw [intervalNormals_inner_adj_last hN M, neg_sq,
    Real.sq_sqrt (div_nonneg (le_of_lt (M.pos _)) (le_of_lt (add_pos (M.pos _) (M.pos _))))]

/-- A path of five unit vectors with the Gram matrix of the facet normals is the image of the facet
    normals under a linear isometry. -/
lemma interval_path_isometry
    (M : MassTuple 4)
    (r : Fin 5 → EuclideanVec 4)
    (hr_norm : ∀ i : Fin 5, ‖r i‖ = 1)
    (hr_nonadj : ∀ i j : Fin 5, i.val + 2 ≤ j.val → ⟪r i, r j⟫_ℝ = 0)
    (hr_adj_neg : ∀ i : Fin 4, ⟪r i.castSucc, r i.succ⟫_ℝ < 0)
    (hr_adj_sq : ∀ i : Fin 4,
      ⟪intervalNormals (by omega) M i.castSucc, intervalNormals (by omega) M i.succ⟫_ℝ ^ 2 =
        ⟪r i.castSucc, r i.succ⟫_ℝ ^ 2) :
    ∃ T : EuclideanVec 4 ≃ₗᵢ[ℝ] EuclideanVec 4,
      ∀ i : Fin 5, T (intervalNormals (by omega) M i) = r i := by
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
          exact eoEqOfSqEqOfNeg (intervalNormals_inner_adj_neg (by omega) M k)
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
  refine ⟨T, fun i => ?_⟩
  fin_cases i
  · exact hT 0
  · exact hT 1
  · exact hT 2
  · exact hT 3
  · exact hT4

/-- **Theorem 1.4(b), type `F_4`.** For the masses `(6, 2, 1, 3)` and `(3, 1, 2, 6)` the reflection
    group of the gas is orthogonally conjugate to the full reflection group of `F_4`. -/
theorem interval_f4_conjugate (M : MassTuple 4)
    {t : Fin 4 → ℝ} (ht : t ∈ f4IntervalTuples) (hprop : MassProportional t M.m) :
    OrthogonallyConjugate (intervalReflectionGroup (by omega) M) F4ReflectionGroup := by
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
    have hiso : ∃ T : EuclideanVec 4 ≃ₗᵢ[ℝ] EuclideanVec 4,
        ∀ i : Fin 5, T (intervalNormals (by omega) M i) = f4UnitVec (raw i) := by
      refine interval_path_isometry M (fun i => f4UnitVec (raw i))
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
            eoInnerSq_zero (by omega) M, hrat2]
          simp only [raw, inner_f4UnitVec, idot4]; norm_num
        · dsimp only
          rw [show (⟨1, by omega⟩ : Fin 4).castSucc = ⟨1, by omega⟩ from rfl,
            show (⟨1, by omega⟩ : Fin 4).succ = ⟨2, by omega⟩ from rfl,
            eoInnerSq_mid (by omega) M 1 (by omega) (by omega), hrat1, hrat2]
          simp only [raw, inner_f4UnitVec, idot4]; norm_num
        · dsimp only
          rw [show (⟨2, by omega⟩ : Fin 4).castSucc = ⟨2, by omega⟩ from rfl,
            show (⟨2, by omega⟩ : Fin 4).succ = ⟨3, by omega⟩ from rfl,
            eoInnerSq_mid (by omega) M 2 (by omega) (by omega), hrat1, hrat2]
          simp only [raw, inner_f4UnitVec, idot4]
          rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
          norm_num
        · dsimp only
          rw [show (⟨3, by omega⟩ : Fin 4).castSucc = ⟨3, by omega⟩ from rfl,
            show (⟨3, by omega⟩ : Fin 4).succ = ⟨4, by omega⟩ from rfl,
            eoInnerSq_last (by omega) M, hrat1]
          simp only [raw, inner_f4UnitVec, idot4]
          rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
          norm_num
    obtain ⟨T, hT⟩ := hiso
    rw [← f4Model_group]
    refine f4Model.conjugate_of_isometry T _ _ raw hraw_mem
      (fun i => (hT i).trans (f4UnitVec_eq _)) (fun W hW => ?_)
    refine f4_generation (gens := [(2, 0, 0, 0), (-1, 1, 1, 1), (0, -2, 0, 0),
      (0, 2, -2, 0), (0, 0, 2, -2)])
      (cert := [(1, 0, (1, 1, 1, 1)), (3, 3, (0, 0, -2, 0)), (2, 5, (0, -2, -2, 0)),
        (2, 2, (1, -1, 1, 1)), (1, 1, (-2, 0, 0, 2)), (0, 0, (2, 0, 0, 2)),
        (4, 1, (-2, 0, 2, 0)), (4, 1, (2, 0, 2, 0)), (3, 0, (2, 2, 0, 0))]) (by decide +kernel) W ?_
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    exacts [hW 0, hW 1, hW 2, hW 3, hW 4]
  · let raw : Fin 5 → IVec4 :=
      ![(0, 0, 2, -2), (0, 2, -2, 0), (0, -2, 0, 0), (-1, 1, 1, 1), (2, 0, 0, 0)]
    have hraw_mem : ∀ i : Fin 5, raw i ∈ f4RootsList := by intro i; fin_cases i <;> decide
    have hiso : ∃ T : EuclideanVec 4 ≃ₗᵢ[ℝ] EuclideanVec 4,
        ∀ i : Fin 5, T (intervalNormals (by omega) M i) = f4UnitVec (raw i) := by
      refine interval_path_isometry M (fun i => f4UnitVec (raw i))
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
            eoInnerSq_zero (by omega) M, hrat2]
          simp only [raw, inner_f4UnitVec, idot4]
          rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
          norm_num
        · dsimp only
          rw [show (⟨1, by omega⟩ : Fin 4).castSucc = ⟨1, by omega⟩ from rfl,
            show (⟨1, by omega⟩ : Fin 4).succ = ⟨2, by omega⟩ from rfl,
            eoInnerSq_mid (by omega) M 1 (by omega) (by omega), hrat1, hrat2]
          simp only [raw, inner_f4UnitVec, idot4]
          rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
          norm_num
        · dsimp only
          rw [show (⟨2, by omega⟩ : Fin 4).castSucc = ⟨2, by omega⟩ from rfl,
            show (⟨2, by omega⟩ : Fin 4).succ = ⟨3, by omega⟩ from rfl,
            eoInnerSq_mid (by omega) M 2 (by omega) (by omega), hrat1, hrat2]
          simp only [raw, inner_f4UnitVec, idot4]; norm_num
        · dsimp only
          rw [show (⟨3, by omega⟩ : Fin 4).castSucc = ⟨3, by omega⟩ from rfl,
            show (⟨3, by omega⟩ : Fin 4).succ = ⟨4, by omega⟩ from rfl,
            eoInnerSq_last (by omega) M, hrat1]
          simp only [raw, inner_f4UnitVec, idot4]; norm_num
    obtain ⟨T, hT⟩ := hiso
    rw [← f4Model_group]
    refine f4Model.conjugate_of_isometry T _ _ raw hraw_mem
      (fun i => (hT i).trans (f4UnitVec_eq _)) (fun W hW => ?_)
    refine f4_generation (gens := [(0, 0, 2, -2), (0, 2, -2, 0), (0, -2, 0, 0),
      (-1, 1, 1, 1), (2, 0, 0, 0)])
      (cert := [(1, 0, (0, 2, 0, -2)), (1, 3, (0, 0, -2, 0)), (3, 4, (-1, -1, 1, 1)),
        (2, 2, (0, -2, 0, -2)), (4, 1, (1, -1, 1, 1)), (1, 1, (0, 0, -2, -2)),
        (3, 2, (-2, 0, 2, 0)), (3, 1, (-2, 2, 0, 0)), (4, 0, (2, 2, 0, 0))]) (by decide +kernel) W ?_
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    exacts [hW 0, hW 1, hW 2, hW 3, hW 4]

private lemma eoCheckH4Path_iff (r0 r1 r2 r3 r4 : Vec4) (c0 c1 c2 c3 : HVal) :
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

/-- A checked root path with a generation certificate gives conjugacy with the full `H_4` group. -/
lemma interval_h4_conjugate_of_path (M : MassTuple 4)
    (r0 r1 r2 r3 r4 : Vec4) (c0 c1 c2 c3 : HVal)
    (cert : List (ℕ × ℕ × Vec4))
    (hcheck : checkH4Path [r0, r1, r2, r3, r4] [c0, c1, c2, c3] = true)
    (hgen : checkGen reflectH4 h4RootsList [r0, r1, r2, r3, r4] h4Simple cert = true)
    (hc0 : ⟪intervalNormals (by omega) M ⟨0, by omega⟩, intervalNormals (by omega) M ⟨1, by omega⟩⟫_ℝ ^ 2 = q5ToReal c0.c2)
    (hc1 : ⟪intervalNormals (by omega) M ⟨1, by omega⟩, intervalNormals (by omega) M ⟨2, by omega⟩⟫_ℝ ^ 2 = q5ToReal c1.c2)
    (hc2 : ⟪intervalNormals (by omega) M ⟨2, by omega⟩, intervalNormals (by omega) M ⟨3, by omega⟩⟫_ℝ ^ 2 = q5ToReal c2.c2)
    (hc3 : ⟪intervalNormals (by omega) M ⟨3, by omega⟩, intervalNormals (by omega) M ⟨4, by omega⟩⟫_ℝ ^ 2 = q5ToReal c3.c2) :
    OrthogonallyConjugate (intervalReflectionGroup (by omega) M) H4ReflectionGroup := by
  obtain ⟨hr0, hr1, hr2, hr3, hr4, hd01, hd12, hd23, hd34, hd02, hd03, hd04, hd13, hd14, hd24⟩ :=
    (eoCheckH4Path_iff r0 r1 r2 r3 r4 c0 c1 c2 c3).mp hcheck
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
  have hiso : ∃ T : EuclideanVec 4 ≃ₗᵢ[ℝ] EuclideanVec 4,
      ∀ i : Fin 5, T (intervalNormals (by omega) M i) = h4VecToReal (r i) := by
    refine interval_path_isometry M (fun i => h4VecToReal (r i)) ?_ ?_ ?_ ?_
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
  obtain ⟨T, hT⟩ := hiso
  rw [← h4Model_group]
  refine h4Model.conjugate_of_isometry T _ _ r hr_mem
    (fun i => (hT i).trans (h4Model_unit (hr_mem i))) (fun W hW => ?_)
  refine h4_generation hgen W ?_
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl
  exacts [hW 0, hW 1, hW 2, hW 3, hW 4]

/-- **Theorem 1.4(b), type `H_4`.** For each of the ten tuples in `h4IntervalTuples` the reflection
    group of the gas is orthogonally conjugate to the full reflection group of `H_4`. -/
theorem interval_h4_conjugate (M : MassTuple 4)
    {t : Fin 4 → ℝ} (ht : t ∈ h4IntervalTuples) (hprop : MassProportional t M.m) :
    OrthogonallyConjugate (intervalReflectionGroup (by omega) M) H4ReflectionGroup := by
  rcases hprop with ⟨c, hc, hMc⟩
  have hrat1 : ∀ i j : Fin 4, M.m i / (M.m i + M.m j) = t i / (t i + t j) := fun i j => by
    rw [hMc i, hMc j, ← mul_add, mul_div_mul_left _ _ (ne_of_gt hc)]
  have hrat2 : ∀ i j : Fin 4, M.m j / (M.m i + M.m j) = t j / (t i + t j) := fun i j => by
    rw [hMc i, hMc j, ← mul_add, mul_div_mul_left _ _ (ne_of_gt hc)]
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_3 : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by rw [pow_succ, hs5]
  have hs5_gt : (2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs5_lt : Real.sqrt 5 < 47 / 21 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hcheck_tuple : ∀ (c0 c1 c2 c3 : HVal) (r0 r1 r2 r3 r4 : Vec4)
      (cert : List (ℕ × ℕ × Vec4)),
      checkH4Path [r0, r1, r2, r3, r4] [c0, c1, c2, c3] = true →
      checkGen reflectH4 h4RootsList [r0, r1, r2, r3, r4] h4Simple cert = true →
      0 < t 0 + t 1 → 0 < t 1 + t 2 → 0 < t 2 + t 3 →
      t 1 = q5ToReal c0.c2 * (t 0 + t 1) →
      t 0 * t 2 = q5ToReal c1.c2 * ((t 0 + t 1) * (t 1 + t 2)) →
      t 1 * t 3 = q5ToReal c2.c2 * ((t 1 + t 2) * (t 2 + t 3)) →
      t 2 = q5ToReal c3.c2 * (t 2 + t 3) →
      OrthogonallyConjugate (intervalReflectionGroup (by omega) M) H4ReflectionGroup := by
    intro c0 c1 c2 c3 r0 r1 r2 r3 r4 cert hr hg hp01 hp12 hp23 h0 h1 h2 h3
    refine interval_h4_conjugate_of_path M r0 r1 r2 r3 r4 c0 c1 c2 c3 cert hr hg ?_ ?_ ?_ ?_
    · rw [eoInnerSq_zero (by omega) M, hrat2]
      change t 1 / (t 0 + t 1) = q5ToReal c0.c2
      rw [div_eq_iff (ne_of_gt hp01)]; exact h0
    · rw [eoInnerSq_mid (by omega) M 1 (by omega) (by omega), hrat1, hrat2]
      change (t 0 / (t 0 + t 1)) * (t 2 / (t 1 + t 2)) = q5ToReal c1.c2
      rw [div_mul_div_comm, div_eq_iff (ne_of_gt (mul_pos hp01 hp12))]; exact h1
    · rw [eoInnerSq_mid (by omega) M 2 (by omega) (by omega), hrat1, hrat2]
      change (t 1 / (t 1 + t 2)) * (t 3 / (t 2 + t 3)) = q5ToReal c2.c2
      rw [div_mul_div_comm, div_eq_iff (ne_of_gt (mul_pos hp12 hp23))]; exact h2
    · rw [eoInnerSq_last (by omega) M, hrat1]
      change t 2 / (t 2 + t 3) = q5ToReal c3.c2
      rw [div_eq_iff (ne_of_gt hp23)]; exact h3
  simp only [h4IntervalTuples, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine hcheck_tuple .zero .minus .plus .zero 
      (z4, z0, z0, z0)
      (-z2, z2, z2, z2)
      (z0, z2, -zPhi2, -zInvPhi2)
      (z0, -zPhi2, zInvPhi2, z2)
      (z0, zInvPhi2, z2, -zPhi2)
      [(1, 0, (z2, z2, z2, z2)), (2, 4, (z0, z0, -z4, z0)), (2, 1, (z2, zPhi2, z0, zInvPhi2)),
        (1, 0, (zPhi2, z2, -zInvPhi2, z0)), (0, 0, (-zPhi2, z2, -zInvPhi2, z0)), (2, 0, (-zPhi2, z0, z2, zInvPhi2))]
      (by decide +kernel) (by decide +kernel)
      (by simp [Fin.isValue]; linarith only [hs5_gt, hs5_lt])
      (by simp [Fin.isValue]; linarith only [hs5_gt, hs5_lt])
      (by simp [Fin.isValue]; linarith only [hs5_gt, hs5_lt])
      (by simp [hval_c2_toReal, Fin.isValue]; ring)
      (by simp [hval_c2_toReal, Fin.isValue]; ring_nf; rw [hs5]; ring)
      (by simp [hval_c2_toReal, Fin.isValue]; ring_nf; rw [hs5_3, hs5]; ring)
      (by simp [hval_c2_toReal, Fin.isValue]; ring)
  · refine hcheck_tuple .zero .plus .minus .zero 
      (z4, z0, z0, z0)
      (-z2, z2, z2, z2)
      (z0, -z2, -zPhi2, -zInvPhi2)
      (z0, zInvPhi2, z2, -zPhi2)
      (z0, -zPhi2, zInvPhi2, z2)
      [(1, 2, (-zPhi2, zInvPhi2, z0, z2)), (2, 4, (z0, z0, z0, -z4)), (3, 1, (-zPhi2, z2, zInvPhi2, z0)),
        (3, 1, (z0, -z2, -zPhi2, zInvPhi2)), (4, 1, (-zPhi2, z0, z2, zInvPhi2)), (4, 1, (z0, z0, -z4, z0))]
      (by decide +kernel) (by decide +kernel)
      (by simp [Fin.isValue]; linarith only [hs5_gt, hs5_lt])
      (by simp [Fin.isValue]; linarith only [hs5_gt, hs5_lt])
      (by simp [Fin.isValue]; linarith only [hs5_gt, hs5_lt])
      (by simp [hval_c2_toReal, Fin.isValue]; ring)
      (by simp [hval_c2_toReal, Fin.isValue]; ring_nf; rw [hs5]; ring)
      (by simp [hval_c2_toReal, Fin.isValue]; ring_nf; rw [hs5_3, hs5]; ring)
      (by simp [hval_c2_toReal, Fin.isValue]; ring)
  · refine hcheck_tuple .minus .zero .zero .plus 
      (z4, z0, z0, z0)
      (-zInvPhi2, z0, zPhi2, z2)
      (z0, z0, z0, -z4)
      (z0, zPhi2, -zInvPhi2, z2)
      (z0, -z4, z0, z0)
      [(1, 0, (zPhi2, z0, z2, zInvPhi2)), (0, 2, (zInvPhi2, z0, zPhi2, z2)), (3, 5, (z0, -zPhi2, zInvPhi2, -z2)),
        (0, 2, (-zPhi2, z0, z2, zInvPhi2)), (1, 2, (zPhi2, z0, -z2, -zInvPhi2)), (4, 2, (z0, zPhi2, zInvPhi2, -z2)),
        (2, 1, (zPhi2, z0, -z2, zInvPhi2)), (3, 1, (z0, zInvPhi2, z2, -zPhi2)), (1, 1, (z2, z0, zInvPhi2, zPhi2)),
        (0, 0, (-z2, z0, zInvPhi2, zPhi2)), (1, 0, (z0, z0, -z4, z0))]
      (by decide +kernel) (by decide +kernel)
      (by simp [Fin.isValue]; linarith only [hs5_gt, hs5_lt])
      (by simp [Fin.isValue]; linarith only [hs5_gt, hs5_lt])
      (by simp [Fin.isValue]; linarith only [hs5_gt, hs5_lt]) ?_ ?_ ?_ ?_ <;>
      (simp [hval_c2_toReal, Fin.isValue]; ring_nf; (repeat rw [hs5]); ring_nf)
  · refine hcheck_tuple .plus .zero .zero .minus 
      (z4, z0, z0, z0)
      (-zPhi2, z0, z2, zInvPhi2)
      (z0, z0, -z4, z0)
      (z0, zInvPhi2, z2, -zPhi2)
      (z0, -z4, z0, z0)
      []
      (by decide +kernel) (by decide +kernel)
      (by simp [Fin.isValue]; linarith only [hs5_gt, hs5_lt])
      (by simp [Fin.isValue]; linarith only [hs5_gt, hs5_lt])
      (by simp [Fin.isValue]; linarith only [hs5_gt, hs5_lt]) ?_ ?_ ?_ ?_ <;>
      (simp [hval_c2_toReal, Fin.isValue]; ring_nf; (repeat rw [hs5]); ring_nf)
  · refine hcheck_tuple .minus .zero .plus .minus 
      (z4, z0, z0, z0)
      (-zInvPhi2, z0, zPhi2, z2)
      (z0, z0, z0, -z4)
      (z0, zInvPhi2, -z2, zPhi2)
      (z0, -z4, z0, z0)
      [(1, 0, (zPhi2, z0, z2, zInvPhi2)), (2, 4, (z0, zInvPhi2, -z2, -zPhi2)), (3, 5, (z0, -zInvPhi2, z2, -zPhi2)),
        (0, 2, (-zPhi2, z0, z2, zInvPhi2)), (4, 2, (z0, -zInvPhi2, -z2, -zPhi2)), (4, 2, (z0, zInvPhi2, z2, -zPhi2)),
        (3, 1, (z0, z0, -z4, z0))]
      (by decide +kernel) (by decide +kernel)
      (by simp [Fin.isValue]; linarith only [hs5_gt, hs5_lt])
      (by simp [Fin.isValue]; linarith only [hs5_gt, hs5_lt])
      (by simp [Fin.isValue]; linarith only [hs5_gt, hs5_lt]) ?_ ?_ ?_ ?_ <;>
      (simp [hval_c2_toReal, Fin.isValue]; ring_nf; (repeat rw [hs5_3]); (repeat rw [hs5]); ring_nf)
  · refine hcheck_tuple .plus .zero .minus .plus 
      (z4, z0, z0, z0)
      (-zPhi2, z0, z2, zInvPhi2)
      (z0, z0, -z4, z0)
      (z0, zPhi2, zInvPhi2, -z2)
      (z0, -z4, z0, z0)
      [(3, 4, (z0, zInvPhi2, z2, -zPhi2))]
      (by decide +kernel) (by decide +kernel)
      (by simp [Fin.isValue]; linarith only [hs5_gt, hs5_lt])
      (by simp [Fin.isValue]; linarith only [hs5_gt, hs5_lt])
      (by simp [Fin.isValue]; linarith only [hs5_gt, hs5_lt]) ?_ ?_ ?_ ?_ <;>
      (simp [hval_c2_toReal, Fin.isValue]; ring_nf; (repeat rw [hs5_3]); (repeat rw [hs5]); ring_nf)
  · refine hcheck_tuple .minus .plus .zero .minus 
      (z4, z0, z0, z0)
      (-zInvPhi2, z0, zPhi2, z2)
      (z0, z0, -z4, z0)
      (z0, zInvPhi2, z2, -zPhi2)
      (z0, -z4, z0, z0)
      [(1, 0, (zPhi2, z0, z2, zInvPhi2)), (0, 0, (-zPhi2, z0, z2, zInvPhi2))]
      (by decide +kernel) (by decide +kernel)
      (by simp [Fin.isValue]; linarith only [hs5_gt, hs5_lt])
      (by simp [Fin.isValue]; linarith only [hs5_gt, hs5_lt])
      (by simp [Fin.isValue]; linarith only [hs5_gt, hs5_lt]) ?_ ?_ ?_ ?_ <;>
      (simp [hval_c2_toReal, Fin.isValue]; ring_nf; (repeat rw [hs5_3]); (repeat rw [hs5]); ring_nf)
  · refine hcheck_tuple .plus .minus .zero .plus 
      (z4, z0, z0, z0)
      (-zPhi2, z0, z2, zInvPhi2)
      (z0, z0, z0, -z4)
      (z0, zPhi2, -zInvPhi2, z2)
      (z0, -z4, z0, z0)
      [(1, 1, (zPhi2, z0, -z2, -zInvPhi2)), (3, 4, (z0, -zPhi2, zInvPhi2, -z2)), (0, 1, (-zPhi2, z0, -z2, -zInvPhi2)),
        (4, 1, (z0, zPhi2, zInvPhi2, -z2)), (2, 1, (-zPhi2, z0, -z2, zInvPhi2)), (3, 1, (z0, zInvPhi2, z2, -zPhi2)),
        (1, 1, (z0, z0, -z4, z0))]
      (by decide +kernel) (by decide +kernel)
      (by simp [Fin.isValue]; linarith only [hs5_gt, hs5_lt])
      (by simp [Fin.isValue]; linarith only [hs5_gt, hs5_lt])
      (by simp [Fin.isValue]; linarith only [hs5_gt, hs5_lt]) ?_ ?_ ?_ ?_ <;>
      (simp [hval_c2_toReal, Fin.isValue]; ring_nf; (repeat rw [hs5_3]); (repeat rw [hs5]); ring_nf)
  · refine hcheck_tuple .minus .plus .minus .plus 
      (z4, z0, z0, z0)
      (-zInvPhi2, z0, zPhi2, z2)
      (z0, z0, -z4, z0)
      (z0, zPhi2, zInvPhi2, -z2)
      (z0, -z4, z0, z0)
      [(1, 0, (zPhi2, z0, z2, zInvPhi2)), (3, 5, (z0, zInvPhi2, z2, -zPhi2)), (0, 1, (-zPhi2, z0, z2, zInvPhi2))]
      (by decide +kernel) (by decide +kernel)
      (by simp [Fin.isValue]; linarith only [hs5_gt, hs5_lt])
      (by simp [Fin.isValue]; linarith only [hs5_gt, hs5_lt])
      (by simp [Fin.isValue]; linarith only [hs5_gt, hs5_lt]) ?_ ?_ ?_ ?_ <;>
      (simp [hval_c2_toReal, Fin.isValue]; ring_nf; (repeat rw [hs5_3]); (repeat rw [hs5]); ring_nf)
  · refine hcheck_tuple .plus .minus .plus .minus 
      (z4, z0, z0, z0)
      (-zPhi2, z0, z2, zInvPhi2)
      (z0, z0, z0, -z4)
      (z0, zInvPhi2, -z2, zPhi2)
      (z0, -z4, z0, z0)
      [(2, 3, (z0, zInvPhi2, -z2, -zPhi2)), (3, 4, (z0, -zInvPhi2, z2, -zPhi2)), (4, 1, (z0, -zInvPhi2, -z2, -zPhi2)),
        (4, 1, (z0, zInvPhi2, z2, -zPhi2)), (3, 1, (z0, z0, -z4, z0))]
      (by decide +kernel) (by decide +kernel)
      (by simp [Fin.isValue]; linarith only [hs5_gt, hs5_lt])
      (by simp [Fin.isValue]; linarith only [hs5_gt, hs5_lt])
      (by simp [Fin.isValue]; linarith only [hs5_gt, hs5_lt]) ?_ ?_ ?_ ?_ <;>
      (simp [hval_c2_toReal, Fin.isValue]; ring_nf; (repeat rw [hs5_3]); (repeat rw [hs5]); ring_nf)

end IntervalExceptional

/-! ## 10. The exceptional ring gases with `N = 4` and `N = 5` -/

section RingExceptional

private lemma eoGoldenPhi_pos : 0 < goldenPhi := by
  unfold goldenPhi
  have : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- A cycle of unit vectors with the Gram matrix of the ring normals is the image of the ring normals
    under a linear isometry from the relative hyperplane. -/
lemma ring_cycle_isometry {N : ℕ} (hN : 4 ≤ N) (M : MassTuple N)
    (r : Fin N → EuclideanVec (N - 1))
    (hgram : ∀ j k : Fin N,
      ⟪ringNormalSub (by omega) M j, ringNormalSub (by omega) M k⟫_ℝ = ⟪r j, r k⟫_ℝ) :
    ∃ T : RelativeHyperplane M ≃ₗᵢ[ℝ] EuclideanVec (N - 1),
      ∀ k : Fin N, T (ringNormalSub (by omega) M k) = r k := by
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
  refine ⟨T, fun k => ?_⟩
  by_cases hlt : k.val < N - 1
  · have hk : k = ⟨(⟨k.val, hlt⟩ : Fin (N - 1)).val, by omega⟩ := by ext; rfl
    rw [hk, hT ⟨k.val, hlt⟩]
  · have hkval : k.val = N - 1 := by have := k.isLt; omega
    have hk : k = ⟨N - 1, by omega⟩ := Fin.ext hkval
    rw [hk, hTlast]

/-- **Theorem 1.6(b), type `H_3`.** For the cyclic orbit of `(1, φ³, φ³, φ³)` the ring reflection
    group is orthogonally conjugate to the full reflection group of `H_3`. -/
theorem ring_h3_conjugate (M : MassTuple 4)
    (hcyc : MassCyclicProportional ![1, goldenPhi ^ 3, goldenPhi ^ 3, goldenPhi ^ 3] M.m) :
    OrthogonallyConjugate (ringReflectionGroup (by omega) M) H3ReflectionGroup := by
  rcases hcyc with ⟨shift, c, hc, hMc⟩
  let m0 : Fin 4 → ℝ := ![1, goldenPhi ^ 3, goldenPhi ^ 3, goldenPhi ^ 3]
  have hm0_pos : ∀ k : Fin 4, 0 < m0 k := by
    intro k; fin_cases k <;> simp [m0, Fin.isValue, eoGoldenPhi_pos]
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
    refine eoEqOfSqEqOfNeg (neg_neg_of_pos (Real.sqrt_pos.mpr hprod_pos)) ?_ ?_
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
  have hiso : ∃ T : RelativeHyperplane M ≃ₗᵢ[ℝ] EuclideanVec 3,
      ∀ k : Fin 4, T (ringNormalSub (by omega) M k) = h3VecToReal (rBase (k + shift)) := by
    refine ring_cycle_isometry (by omega) M (fun k => h3VecToReal (rBase (k + shift))) ?_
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
  obtain ⟨T, hT⟩ := hiso
  rw [← h3Model_group]
  refine h3Model.conjugate_of_isometry T _ _ (fun k => rBase (k + shift))
    (fun k => hrBase_mem _) (fun k => (hT k).trans (h3Model_unit (hrBase_mem _)))
    (fun W hW => ?_)
  have hW' : ∀ a : Fin 4, ContainsReflection W (h3VecToReal (rBase a)) := fun a => by
    have h := hW (a - shift)
    rw [sub_add_cancel] at h
    exact h
  refine h3_generation (gens := [(-zPhi2, -zInvPhi2, -z2), (z0, z4, z0), (-zInvPhi2, -z2, zPhi2),
    (z4, z0, z0)])
    (cert := [(0, 0, (zPhi2, zInvPhi2, z2)), (1, 1, (-zPhi2, zInvPhi2, -z2)), (3, 1, (-zPhi2, zInvPhi2, z2)),
      (3, 1, (zPhi2, zInvPhi2, -z2)), (0, 0, (z0, z0, -z4))]) (by decide +kernel) W ?_
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  exacts [hW' 0, hW' 1, hW' 2, hW' 3]

/-- **Theorem 1.6(c), type `H_4`.** For the cyclic orbit of `(1, φ³, φ³, φ³, φ³)` the ring reflection
    group is orthogonally conjugate to the full reflection group of `H_4`. -/
theorem ring_h4_conjugate (M : MassTuple 5)
    (hcyc : MassCyclicProportional
      ![1, goldenPhi ^ 3, goldenPhi ^ 3, goldenPhi ^ 3, goldenPhi ^ 3] M.m) :
    OrthogonallyConjugate (ringReflectionGroup (by omega) M) H4ReflectionGroup := by
  rcases hcyc with ⟨shift, c, hc, hMc⟩
  let m0 : Fin 5 → ℝ := ![1, goldenPhi ^ 3, goldenPhi ^ 3, goldenPhi ^ 3, goldenPhi ^ 3]
  have hm0_pos : ∀ k : Fin 5, 0 < m0 k := by
    intro k; fin_cases k <;> simp [m0, Fin.isValue, eoGoldenPhi_pos]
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
    refine eoEqOfSqEqOfNeg (neg_neg_of_pos (Real.sqrt_pos.mpr hprod_pos)) ?_ ?_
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
  have hiso : ∃ T : RelativeHyperplane M ≃ₗᵢ[ℝ] EuclideanVec 4,
      ∀ k : Fin 5, T (ringNormalSub (by omega) M k) = h4VecToReal (rBase (k + shift)) := by
    refine ring_cycle_isometry (by omega) M (fun k => h4VecToReal (rBase (k + shift))) ?_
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
  obtain ⟨T, hT⟩ := hiso
  rw [← h4Model_group]
  refine h4Model.conjugate_of_isometry T _ _ (fun k => rBase (k + shift))
    (fun k => hrBase_mem _) (fun k => (hT k).trans (h4Model_unit (hrBase_mem _)))
    (fun W hW => ?_)
  have hW' : ∀ a : Fin 5, ContainsReflection W (h4VecToReal (rBase a)) := fun a => by
    have h := hW (a - shift)
    rw [sub_add_cancel] at h
    exact h
  refine h4_generation (gens := [(-zPhi2, -z2, -zInvPhi2, z0), (z0, z0, z4, z0), (z0, zInvPhi2, -z2, -zPhi2),
    (-zInvPhi2, z2, z0, zPhi2), (z4, z0, z0, z0)])
    (cert := [(1, 0, (-zPhi2, -z2, zInvPhi2, z0)), (1, 2, (z0, z0, -z4, z0)), (2, 3, (z0, zInvPhi2, z2, -zPhi2)),
      (0, 2, (z2, zInvPhi2, zPhi2, z0)), (4, 0, (-z2, zInvPhi2, zPhi2, z0)), (3, 0, (-zInvPhi2, z0, zPhi2, -z2)),
      (4, 0, (zInvPhi2, z0, zPhi2, -z2)), (0, 0, (-z2, -z2, z2, -z2)), (3, 0, (-zPhi2, z0, z2, zInvPhi2))]) (by decide +kernel) W ?_
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl
  exacts [hW' 0, hW' 1, hW' 2, hW' 3, hW' 4]

end RingExceptional

/-! ## 11. Equal masses: signed permutations on the interval, permutations on the ring -/

section EqualMass

/-- A group acting by linear isometries gives a homomorphism to `O(E)`. -/
noncomputable def orthHomOfIsometries {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Group G] (f : G → (E →ₗᵢ[ℝ] E)) (hone : ∀ x, f 1 x = x)
    (hmul : ∀ g h x, f (g * h) x = f g (f h x)) : G →* OrthGroup E where
  toFun g := ⟨⟨(f g).toContinuousLinearMap, (f g⁻¹).toContinuousLinearMap,
      by
        ext x
        change f g (f g⁻¹ x) = x
        rw [← hmul, mul_inv_cancel, hone],
      by
        ext x
        change f g⁻¹ (f g x) = x
        rw [← hmul, inv_mul_cancel, hone]⟩,
    fun x => (f g).norm_map x⟩
  map_one' := orthGroup_ext hone
  map_mul' g h := orthGroup_ext (hmul g h)

/-- The hyperoctahedral group (Weyl group of type `B_N`): signed permutations of `N` letters. -/
abbrev HyperoctahedralGroup (N : ℕ) : Type :=
  (Fin N → ℤˣ) ⋊[(mulAutArrow : Equiv.Perm (Fin N) →* MulAut (Fin N → ℤˣ))] Equiv.Perm (Fin N)

/-- The hyperoctahedral group of rank `N` has order `2 ^ N * N!`. -/
theorem card_hyperoctahedralGroup (N : ℕ) :
    Nat.card (HyperoctahedralGroup N) = 2 ^ N * N.factorial := by
  rw [SemidirectProduct.card, Nat.card_perm, Nat.card_fin, Nat.card_eq_fintype_card]
  simp

lemma intUnit_cast_sq (e : ℤˣ) : (((e : ℤ) : ℝ)) ^ 2 = 1 := by
  rcases Int.units_eq_one_or e with rfl | rfl <;> norm_num

/-- The signed permutation matrix of `g`, as a linear isometry. -/
noncomputable def signedPermIsometry {N : ℕ} (g : HyperoctahedralGroup N) :
    EuclideanVec N →ₗᵢ[ℝ] EuclideanVec N where
  toFun x := WithLp.toLp 2 fun i => ((g.left i : ℤ) : ℝ) * x (g.right⁻¹ i)
  map_add' x y := by ext i; simp [mul_add]
  map_smul' c x := by ext i; simp [mul_left_comm]
  norm_map' x := by
    change ‖WithLp.toLp 2 fun i => ((g.left i : ℤ) : ℝ) * x (g.right⁻¹ i)‖ = ‖x‖
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    rw [← Equiv.sum_comp g.right⁻¹ (fun i => ‖x i‖ ^ 2)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Real.norm_eq_abs, sq_abs, mul_pow, intUnit_cast_sq, one_mul]

lemma signedPermIsometry_apply {N : ℕ} (g : HyperoctahedralGroup N) (x : EuclideanVec N)
    (i : Fin N) : signedPermIsometry g x i = ((g.left i : ℤ) : ℝ) * x (g.right⁻¹ i) := rfl

/-- The standard representation of the hyperoctahedral group by signed permutation matrices. -/
noncomputable def signedPermHom (N : ℕ) : HyperoctahedralGroup N →* OrthGroup (EuclideanVec N) :=
  orthHomOfIsometries signedPermIsometry
    (fun x => by
      ext i
      change (((1 : ℤˣ) : ℤ) : ℝ) * x i = x i
      rw [Units.val_one, Int.cast_one, one_mul])
    (fun g h x => by
      ext i
      rw [signedPermIsometry_apply, signedPermIsometry_apply, signedPermIsometry_apply]
      have h1 : (g * h).left i = g.left i * h.left (g.right⁻¹ i) := rfl
      have h2 : (g * h).right⁻¹ i = h.right⁻¹ (g.right⁻¹ i) := by
        rw [SemidirectProduct.mul_right, mul_inv_rev]; rfl
      rw [h1, h2, Units.val_mul, Int.cast_mul, mul_assoc])

lemma signedPermHom_apply {N : ℕ} (g : HyperoctahedralGroup N) (x : EuclideanVec N) (i : Fin N) :
    orthApply (signedPermHom N g) x i = ((g.left i : ℤ) : ℝ) * x (g.right⁻¹ i) := rfl

lemma signedPermHom_injective (N : ℕ) : Function.Injective (signedPermHom N) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  have key : ∀ i : Fin N, g.right⁻¹ i = i ∧ g.left i = 1 := by
    intro i
    have h := signedPermHom_apply g (stdBasisVec (g.right⁻¹ i)) i
    rw [hg, orthApply_one, stdBasisVec_apply, stdBasisVec_apply, ite_eq_left rfl, mul_one] at h
    by_cases hi : i = g.right⁻¹ i
    · rw [ite_eq_left hi] at h
      have h' : ((g.left i : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by rw [← h, Int.cast_one]
      exact ⟨hi.symm, Units.ext (Int.cast_injective h')⟩
    · rw [ite_eq_right hi] at h
      have hsq := intUnit_cast_sq (g.left i)
      rw [← h] at hsq
      norm_num at hsq
  refine SemidirectProduct.ext (funext fun i => (key i).2) ?_
  have : g.right⁻¹ = 1 := Equiv.ext fun i => (key i).1
  exact inv_eq_one.mp this

/-- Reflection in `e_l - e_k` exchanges the coordinates `k` and `l`. -/
lemma swap_reflection_formula {N : ℕ} {k l : Fin N} (hkl : k ≠ l) (x : EuclideanVec N)
    (i : Fin N) :
    (x - (2 * ⟪stdBasisVec l - stdBasisVec k, x⟫_ℝ /
      ⟪stdBasisVec l - stdBasisVec k, (stdBasisVec l - stdBasisVec k : EuclideanVec N)⟫_ℝ) •
        (stdBasisVec l - stdBasisVec k)) i = x (Equiv.swap k l i) := by
  have h2 : ⟪stdBasisVec l - stdBasisVec k,
      (stdBasisVec l - stdBasisVec k : EuclideanVec N)⟫_ℝ = 2 := by
    simp only [inner_sub_left, inner_sub_right, inner_stdBasisVec_stdBasisVec, hkl, hkl.symm,
      ↓reduceIte]
    norm_num
  rw [h2, inner_sub_left, inner_stdBasisVec_left, inner_stdBasisVec_left]
  change x i - 2 * (x l - x k) / 2 * (stdBasisVec l i - stdBasisVec k i) = _
  rw [stdBasisVec_apply, stdBasisVec_apply]
  by_cases hik : i = k
  · subst hik
    rw [Equiv.swap_apply_left, ite_eq_right hkl, ite_eq_left rfl]; ring
  · by_cases hil : i = l
    · subst hil
      rw [Equiv.swap_apply_right, ite_eq_left rfl, ite_eq_right hik]; ring
    · rw [Equiv.swap_apply_of_ne_of_ne hik hil, ite_eq_right hil, ite_eq_right hik]; ring

lemma reflOrth_eq_signedPermHom_swap {N : ℕ} {k l : Fin N} (hkl : k ≠ l) {u : EuclideanVec N}
    (hu : ‖u‖ = 1) {c : ℝ} (huc : u = c • (stdBasisVec l - stdBasisVec k)) :
    reflOrth u hu = signedPermHom N (SemidirectProduct.inr (Equiv.swap k l)) := by
  refine orthGroup_ext fun x => ?_
  ext i
  rw [reflOrth_apply_of_smul hu huc, swap_reflection_formula hkl, signedPermHom_apply]
  simp

lemma reflOrth_eq_signedPermHom_flip {N : ℕ} {k : Fin N} {u : EuclideanVec N}
    (hu : ‖u‖ = 1) {c : ℝ} (huc : u = c • stdBasisVec k) :
    reflOrth u hu = signedPermHom N (SemidirectProduct.inl (Pi.mulSingle k (-1))) := by
  refine orthGroup_ext fun x => ?_
  ext i
  rw [reflOrth_apply_of_smul hu huc, signedPermHom_apply, inner_stdBasisVec_left,
    inner_stdBasisVec_stdBasisVec, ite_eq_left rfl]
  change x i - 2 * x k / 1 * stdBasisVec k i = _
  have h1 : (1 : Equiv.Perm (Fin N))⁻¹ i = i := rfl
  rw [stdBasisVec_apply, SemidirectProduct.left_inl, SemidirectProduct.right_inl, h1]
  by_cases hik : i = k
  · subst hik
    rw [ite_eq_left rfl, Pi.mulSingle_eq_same, Units.val_neg, Units.val_one]
    push_cast; ring
  · rw [ite_eq_right hik, Pi.mulSingle_eq_of_ne hik, Units.val_one]
    push_cast; ring

lemma equalMass_smul {N : ℕ} (M : MassTuple N) {c : ℝ} (hM : ∀ k, M.m k = c) (k l : Fin N) :
    (Real.sqrt (M.m k + M.m l))⁻¹ •
        ((-Real.sqrt (M.m l)) • stdBasisVec k + (Real.sqrt (M.m k)) • stdBasisVec l) =
      ((Real.sqrt (c + c))⁻¹ * Real.sqrt c) • (stdBasisVec l - stdBasisVec k : EuclideanVec N) := by
  rw [hM k, hM l]; module

/-- For equal masses every facet reflection of the interval gas is a signed permutation. -/
lemma interval_equal_mass_generator {N : ℕ} (hN : 1 ≤ N) (M : MassTuple N) {c : ℝ}
    (hM : ∀ k, M.m k = c) (i : Fin (N + 1)) :
    reflOrth (intervalNormals hN M i) (intervalNormals_norm hN M i) ∈ (signedPermHom N).range := by
  by_cases h0 : i.val = 0
  · refine ⟨_, (reflOrth_eq_signedPermHom_flip (k := ⟨0, by omega⟩) (c := 1) _ ?_).symm⟩
    rw [intervalNormals, dite_eq_left h0, one_smul]
  · by_cases hlast : i.val = N
    · refine ⟨_, (reflOrth_eq_signedPermHom_flip (k := ⟨N - 1, by omega⟩) (c := -1) _ ?_).symm⟩
      rw [intervalNormals, dite_eq_right h0, dite_eq_left hlast, neg_one_smul]
    · have hne : (⟨i.val - 1, by omega⟩ : Fin N) ≠ ⟨i.val, by omega⟩ := by
        intro h; have := congr_arg Fin.val h; dsimp at this; omega
      refine ⟨_, (reflOrth_eq_signedPermHom_swap
        (c := (Real.sqrt (c + c))⁻¹ * Real.sqrt c) hne _ ?_).symm⟩
      rw [intervalNormals, dite_eq_right h0, dite_eq_right hlast]
      exact equalMass_smul M hM _ _

/-- For equal masses the first `N` facet reflections already generate all signed permutations. -/
lemma signedPermHom_range_le {N : ℕ} (hN : 1 ≤ N) (M : MassTuple N) {c : ℝ}
    (hM : ∀ k, M.m k = c) (W : Subgroup (OrthGroup (EuclideanVec N)))
    (hgen : ∀ i : Fin N, reflOrth (intervalNormals hN M i.castSucc)
      (intervalNormals_norm hN M i.castSucc) ∈ W) : (signedPermHom N).range ≤ W := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hperm : ∀ σ : Equiv.Perm (Fin (n + 1)),
      signedPermHom (n + 1) (SemidirectProduct.inr σ) ∈ W := by
    intro σ
    have hσ : σ ∈ Submonoid.closure
        (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
    refine Submonoid.closure_induction ?_ ?_ ?_ hσ
    · rintro _ ⟨i, rfl⟩
      have hne : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ).ne
      have h := hgen i.succ
      rwa [reflOrth_eq_signedPermHom_swap (c := (Real.sqrt (c + c))⁻¹ * Real.sqrt c) hne _ (by
        rw [intervalNormals, dite_eq_right (by simp), dite_eq_right (by dsimp; omega)]
        exact equalMass_smul M hM _ _)] at h
    · rw [map_one, map_one]; exact Subgroup.one_mem _
    · intro a b _ _ ha hb
      rw [map_mul, map_mul]; exact Subgroup.mul_mem _ ha hb
  have hflip : ∀ k : Fin (n + 1),
      signedPermHom (n + 1) (SemidirectProduct.inl (Pi.mulSingle k (-1))) ∈
        W := by
    intro k
    have h0 := hgen 0
    rw [reflOrth_eq_signedPermHom_flip (k := 0) (c := 1) _ (by
      rw [intervalNormals, dite_eq_left (by simp), one_smul]; rfl)] at h0
    have hconj : (Pi.mulSingle k (-1) : Fin (n + 1) → ℤˣ) =
        (mulAutArrow (Equiv.swap 0 k) : MulAut (Fin (n + 1) → ℤˣ)) (Pi.mulSingle 0 (-1)) := by
      funext i
      change _ = (Pi.mulSingle 0 (-1) : Fin (n + 1) → ℤˣ) ((Equiv.swap 0 k)⁻¹ i)
      rw [Equiv.swap_inv]
      by_cases hik : i = k
      · subst hik; rw [Equiv.swap_apply_right, Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
      · rw [Pi.mulSingle_eq_of_ne hik, Pi.mulSingle_eq_of_ne]
        intro h
        rw [← Equiv.eq_symm_apply, Equiv.symm_swap, Equiv.swap_apply_left] at h
        exact hik h
    rw [hconj, SemidirectProduct.inl_aut, map_mul, map_mul]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (hperm _) h0) (hperm _)
  rintro _ ⟨g, rfl⟩
  rw [← SemidirectProduct.inl_left_mul_inr_right g, map_mul]
  refine Subgroup.mul_mem _ ?_ (hperm _)
  change g.left ∈ (W).comap
    ((signedPermHom (n + 1)).comp SemidirectProduct.inl)
  rw [← Finset.univ_prod_mulSingle g.left]
  refine Subgroup.prod_mem _ fun k _ => ?_
  rcases Int.units_eq_one_or (g.left k) with h | h
  · rw [h, Pi.mulSingle_one]; exact Subgroup.one_mem _
  · rw [h]; exact hflip k

/-- **Theorem 1.4(a), type `B_N`.** For equal masses the reflection group of the interval gas is
    exactly the group of all signed permutation matrices. -/
theorem interval_equal_mass_eq_range {N : ℕ} (hN : 1 ≤ N) (M : MassTuple N)
    (heq : MassProportional (fun _ => (1 : ℝ)) M.m) :
    intervalReflectionGroup hN M = (signedPermHom N).range := by
  obtain ⟨c, hc, hMc⟩ := heq
  have hM : ∀ k : Fin N, M.m k = c := fun k => by simpa using hMc k
  apply le_antisymm
  · refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact interval_equal_mass_generator hN M hM i
  · exact signedPermHom_range_le hN M hM _ fun i =>
      Subgroup.subset_closure ⟨_, ⟨i.castSucc, rfl⟩, rfl⟩

/-- For equal masses the first `N` facet normals are a simple system with the Gram matrix of the
    Coxeter diagram `4 - 3 - ... - 3` of `B_N`, and their reflections generate the group. -/
theorem interval_equal_mass_simple_system {N : ℕ} (hN : 3 ≤ N) (M : MassTuple N)
    (heq : MassProportional (fun _ => (1 : ℝ)) M.m) :
    Submodule.span ℝ (Set.range fun i : Fin N => intervalNormals (by omega) M i.castSucc) = ⊤ ∧
    ⟪intervalNormals (by omega) M ⟨0, by omega⟩, intervalNormals (by omega) M ⟨1, by omega⟩⟫_ℝ =
      -Real.cos (Real.pi / 4) ∧
    (∀ (i : ℕ) (_ : 1 ≤ i) (hi : i + 1 < N),
      ⟪intervalNormals (by omega) M ⟨i, by omega⟩,
        intervalNormals (by omega) M ⟨i + 1, by omega⟩⟫_ℝ = -Real.cos (Real.pi / 3)) ∧
    (∀ i j : Fin (N + 1), i.val + 2 ≤ j.val →
      ⟪intervalNormals (by omega) M i, intervalNormals (by omega) M j⟫_ℝ = 0) ∧
    intervalReflectionGroup (by omega) M =
      reflectionSubgroup (Set.range fun i : Fin N => intervalNormals (by omega) M i.castSucc)
        (by rintro _ ⟨i, rfl⟩; exact intervalNormals_norm (by omega) M _) := by
  have hrange := interval_equal_mass_eq_range (by omega) M heq
  obtain ⟨c, hc, hMc⟩ := heq
  have hM : ∀ k : Fin N, M.m k = c := fun k => by simpa using hMc k
  have hhalf : c / (c + c) = 1 / 2 := by field_simp; norm_num
  refine ⟨intervalNormals_first_span (by omega) M, ?_, ?_, ?_, ?_⟩
  · rw [intervalNormals_inner_adj_zero (by omega) M, hM, hM, hhalf, Real.cos_pi_div_four,
      Real.sqrt_div (by norm_num), Real.sqrt_one, Real.sqrt_div_self', one_div]
  · intro i hi1 hi2
    rw [intervalNormals_inner_adj_mid hN M i hi1 hi2, hM, hM, hM, hhalf, Real.cos_pi_div_three,
      Real.sqrt_mul_self (by norm_num)]
  · intro i j hij
    exact intervalNormals_inner_nonadj (by omega) M i j hij
  · apply le_antisymm
    · rw [hrange]
      refine signedPermHom_range_le (by omega) M hM _ fun i => ?_
      exact Subgroup.subset_closure ⟨_, ⟨i, rfl⟩, rfl⟩
    · refine (Subgroup.closure_le _).mpr ?_
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact Subgroup.subset_closure ⟨_, ⟨i.castSucc, rfl⟩, rfl⟩

/-- Equal masses on the interval: the reflection group is isomorphic to the group of type `B_N`. -/
theorem interval_equal_mass_mulEquiv {N : ℕ} (hN : 1 ≤ N) (M : MassTuple N)
    (heq : MassProportional (fun _ => (1 : ℝ)) M.m) :
    Nonempty (intervalReflectionGroup hN M ≃* HyperoctahedralGroup N) :=
  ⟨((MonoidHom.ofInjective (signedPermHom_injective N)).trans
    (MulEquiv.subgroupCongr (interval_equal_mass_eq_range hN M heq).symm)).symm⟩

/-- Equal masses on the interval: the reflection group has order `2 ^ N * N!`. -/
theorem interval_equal_mass_card {N : ℕ} (hN : 1 ≤ N) (M : MassTuple N)
    (heq : MassProportional (fun _ => (1 : ℝ)) M.m) :
    Nat.card (intervalReflectionGroup hN M) = 2 ^ N * N.factorial := by
  obtain ⟨e⟩ := interval_equal_mass_mulEquiv hN M heq
  rw [Nat.card_congr e.toEquiv, card_hyperoctahedralGroup]

/-! ### The ring -/

lemma mem_relativeHyperplane_iff {N : ℕ} (M : MassTuple N) (x : EuclideanVec N) :
    x ∈ RelativeHyperplane M ↔ ∑ k : Fin N, Real.sqrt (M.m k) * x k = 0 := by
  rw [RelativeHyperplane, Submodule.mem_orthogonal_singleton_iff_inner_right, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

/-- For equal masses, permuting the particles is a linear isometry of the relative hyperplane. -/
noncomputable def ringPermIsometry {N : ℕ} (M : MassTuple N) (hM : ∀ j k, M.m j = M.m k)
    (σ : Equiv.Perm (Fin N)) : RelativeHyperplane M →ₗᵢ[ℝ] RelativeHyperplane M where
  toFun x := ⟨WithLp.toLp 2 fun i => x.1 (σ⁻¹ i), by
    rw [mem_relativeHyperplane_iff]
    have hx := (mem_relativeHyperplane_iff M x.1).mp x.2
    rw [← Equiv.sum_comp σ⁻¹] at hx
    rw [← hx]
    exact Finset.sum_congr rfl fun i _ => by rw [hM i (σ⁻¹ i)]⟩
  map_add' x y := by apply Subtype.ext; ext i; rfl
  map_smul' c x := by apply Subtype.ext; ext i; rfl
  norm_map' x := by
    change ‖WithLp.toLp 2 fun i => x.1 (σ⁻¹ i)‖ = ‖x.1‖
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    exact Equiv.sum_comp σ⁻¹ (fun i => ‖x.1 i‖ ^ 2)

/-- The representation of `S_N` on the relative hyperplane for equal masses. -/
noncomputable def ringPermHom {N : ℕ} (M : MassTuple N) (hM : ∀ j k, M.m j = M.m k) :
    Equiv.Perm (Fin N) →* OrthGroup (RelativeHyperplane M) :=
  orthHomOfIsometries (ringPermIsometry M hM)
    (fun _ => rfl)
    (fun g h x => by
      apply Subtype.ext
      ext i
      change x.1 ((g * h)⁻¹ i) = x.1 (h⁻¹ (g⁻¹ i))
      rw [mul_inv_rev]; rfl)

lemma ringPermHom_apply {N : ℕ} (M : MassTuple N) (hM : ∀ j k, M.m j = M.m k)
    (σ : Equiv.Perm (Fin N)) (x : RelativeHyperplane M) (i : Fin N) :
    (orthApply (ringPermHom M hM σ) x).1 i = x.1 (σ⁻¹ i) := rfl

lemma sub_mem_relativeHyperplane {N : ℕ} (M : MassTuple N) (hM : ∀ j k, M.m j = M.m k)
    (k l : Fin N) : (stdBasisVec l - stdBasisVec k : EuclideanVec N) ∈ RelativeHyperplane M := by
  rw [RelativeHyperplane, Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
    inner_stdBasisVec_right, inner_stdBasisVec_right]
  change Real.sqrt (M.m l) - Real.sqrt (M.m k) = 0
  rw [hM l k, sub_self]

lemma ringPermHom_injective {N : ℕ} (hN : 3 ≤ N) (M : MassTuple N) (hM : ∀ j k, M.m j = M.m k) :
    Function.Injective (ringPermHom M hM) := by
  rw [injective_iff_map_eq_one]
  intro σ hσ
  by_contra hne
  obtain ⟨j, hj⟩ : ∃ j, σ j ≠ j := by
    by_contra h
    push Not at h
    exact hne (Equiv.ext h)
  obtain ⟨k, hk⟩ : ∃ k, k ∉ ({j, σ j} : Finset (Fin N)) := by
    by_contra h
    push Not at h
    have h1 : (Finset.univ : Finset (Fin N)) ⊆ {j, σ j} := fun x _ => h x
    have h2 := Finset.card_le_card h1
    have h3 := Finset.card_le_two (a := j) (b := σ j)
    rw [Finset.card_univ, Fintype.card_fin] at h2
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  have h := ringPermHom_apply M hM σ ⟨_, sub_mem_relativeHyperplane M hM k j⟩ (σ j)
  have hs : σ⁻¹ (σ j) = j := σ.symm_apply_apply j
  rw [hσ, orthApply_one, hs] at h
  change stdBasisVec j (σ j) - stdBasisVec k (σ j) = stdBasisVec j j - stdBasisVec k j at h
  rw [stdBasisVec_apply, stdBasisVec_apply, stdBasisVec_apply, stdBasisVec_apply, ite_eq_right hj,
    ite_eq_right (Ne.symm hk.2), ite_eq_left rfl, ite_eq_right (Ne.symm hk.1)] at h
  norm_num at h

/-- For equal masses the collision reflection of the particles `k`, `k + 1` is the transposition
    of these two particles. -/
lemma ring_equal_mass_generator {N : ℕ} (hN : 3 ≤ N) (M : MassTuple N)
    (hM : ∀ j k, M.m j = M.m k) (k : Fin N) (hu : ‖ringNormalSub (by omega) M k‖ = 1) :
    reflOrth (ringNormalSub (by omega) M k) hu =
      ringPermHom M hM (Equiv.swap k (finNext (by omega) k)) := by
  have hne : k ≠ finNext (by omega) k := by
    intro h
    have hv := congr_arg Fin.val h
    rw [finNext_val (by omega)] at hv
    by_cases hlt : k.val + 1 < N
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have : k.val + 1 = N := by omega
      rw [this, Nat.mod_self] at hv; omega
  have hsmul : ringNormalSub (by omega) M k =
      ((Real.sqrt (M.m k + M.m k))⁻¹ * Real.sqrt (M.m k)) •
        (⟨_, sub_mem_relativeHyperplane M hM k (finNext (by omega) k)⟩ : RelativeHyperplane M) := by
    apply Subtype.ext
    change ringNormalAmbient (by omega) M k = _ • (stdBasisVec _ - stdBasisVec k)
    rw [ringNormalAmbient_eq_finNext (by omega) M k]
    exact equalMass_smul M (fun j => hM j k) _ _
  refine orthGroup_ext fun x => Subtype.ext ?_
  ext i
  rw [reflOrth_apply_of_smul hu hsmul, ringPermHom_apply, Equiv.swap_inv]
  exact swap_reflection_formula hne x.1 i

/-- For equal masses the first `N - 1` collision reflections already generate all permutations. -/
lemma ringPermHom_range_le {N : ℕ} (hN : 3 ≤ N) (M : MassTuple N)
    (hM : ∀ j k, M.m j = M.m k) (W : Subgroup (OrthGroup (RelativeHyperplane M)))
    (hgen : ∀ k : Fin (N - 1), ringPermHom M hM (Equiv.swap ⟨k.val, by omega⟩
      (finNext (by omega) ⟨k.val, by omega⟩)) ∈ W) : (ringPermHom M hM).range ≤ W := by
  rintro _ ⟨σ, rfl⟩
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hσ : σ ∈ Submonoid.closure
      (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
  refine Submonoid.closure_induction ?_ ?_ ?_ hσ
  · rintro _ ⟨i, rfl⟩
    have hnext : finNext (by omega) i.castSucc = i.succ := by
      ext
      rw [finNext_val (by omega), Fin.val_castSucc, Fin.val_succ,
        Nat.mod_eq_of_lt (by omega)]
    have h : ringPermHom M hM (Equiv.swap i.castSucc (finNext (by omega) i.castSucc)) ∈ W :=
        hgen i
    rwa [hnext] at h
  · rw [map_one]; exact Subgroup.one_mem _
  · intro a b _ _ ha hb
    rw [map_mul]; exact Subgroup.mul_mem _ ha hb

/-- **Theorem 1.6, type `A_{N-1}`.** For equal masses the ring reflection group is exactly the
    group of all permutations of the particles, acting on the relative hyperplane. -/
theorem ring_equal_mass_eq_range {N : ℕ} (hN : 3 ≤ N) (M : MassTuple N)
    (hM : ∀ j k, M.m j = M.m k) :
    ringReflectionGroup (by omega) M = (ringPermHom M hM).range := by
  have hgen : ∀ k : Fin N, ringPermHom M hM (Equiv.swap k (finNext (by omega) k)) ∈
      ringReflectionGroup (by omega) M := fun k => by
    rw [← ring_equal_mass_generator hN M hM k (ringNormalAmbient_norm (by omega) M k)]
    exact Subgroup.subset_closure ⟨_, ⟨k, rfl⟩, rfl⟩
  apply le_antisymm
  · refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact ⟨_, (ring_equal_mass_generator hN M hM k _).symm⟩
  · rintro _ ⟨σ, rfl⟩
    exact ringPermHom_range_le hN M hM _ (fun k => hgen ⟨k.val, by omega⟩) ⟨σ, rfl⟩

lemma equal_of_massProportional_one {N : ℕ} {M : MassTuple N}
    (heq : MassProportional (fun _ => (1 : ℝ)) M.m) : ∀ j k, M.m j = M.m k := by
  obtain ⟨c, _, hMc⟩ := heq
  intro j k
  rw [hMc j, hMc k]

/-- For equal masses the first `N - 1` ring normals are a simple system with the Gram matrix of the
    Coxeter diagram `3 - 3 - ... - 3` of `A_{N-1}`, and their reflections generate the group. -/
theorem ring_equal_mass_simple_system {N : ℕ} (hN : 4 ≤ N) (M : MassTuple N)
    (heq : MassProportional (fun _ => (1 : ℝ)) M.m) :
    Submodule.span ℝ
      (Set.range fun i : Fin (N - 1) => ringNormalSub (by omega) M ⟨i.val, by omega⟩) = ⊤ ∧
    (∀ (i : ℕ) (hi : i + 2 < N),
      ⟪ringNormalSub (by omega) M ⟨i, by omega⟩,
        ringNormalSub (by omega) M ⟨i + 1, by omega⟩⟫_ℝ = -Real.cos (Real.pi / 3)) ∧
    (∀ (i j : ℕ) (hj : j + 1 < N) (hij : i + 2 ≤ j),
      ⟪ringNormalSub (by omega) M ⟨i, by omega⟩,
        ringNormalSub (by omega) M ⟨j, by omega⟩⟫_ℝ = 0) ∧
    ringReflectionGroup (by omega) M =
      reflectionSubgroup
        (Set.range fun i : Fin (N - 1) => ringNormalSub (by omega) M ⟨i.val, by omega⟩)
        (by rintro _ ⟨i, rfl⟩; exact ringNormalAmbient_norm (by omega) M _) := by
  have hM := equal_of_massProportional_one heq
  have hrange := ring_equal_mass_eq_range (by omega) M hM
  have hhalf : ∀ k l : Fin N, M.m k / (M.m l + M.m k) = 1 / 2 := fun k l => by
    rw [hM l k]
    have := (M.pos k).ne'
    field_simp; norm_num
  have hhalf' : ∀ k l : Fin N, M.m k / (M.m k + M.m l) = 1 / 2 := fun k l => by
    rw [add_comm]; exact hhalf k l
  have hnext : ∀ (i : ℕ) (hi : i + 1 < N),
      finNext (by omega) (⟨i, by omega⟩ : Fin N) = ⟨i + 1, hi⟩ := fun i hi => by
    ext; rw [finNext_val (by omega)]; exact Nat.mod_eq_of_lt hi
  refine ⟨ringNormalSub_first_span (by omega) M, ?_, ?_, ?_⟩
  · intro i hi
    rw [← hnext i (by omega), ringNormalSub_inner_adj (by omega) M, hhalf, hhalf',
      Real.cos_pi_div_three, Real.sqrt_mul_self (by norm_num)]
  · intro i j hj hij
    refine ringNormalSub_inner_nonadj hN M _ _ ?_ ?_ ?_
    · intro h; have := congr_arg Fin.val h; dsimp at this; omega
    · rw [hnext i (by omega)]; intro h; have := congr_arg Fin.val h; dsimp at this; omega
    · rw [hnext j hj]; intro h; have := congr_arg Fin.val h; dsimp at this; omega
  · apply le_antisymm
    · rw [hrange]
      refine ringPermHom_range_le (by omega) M hM _ fun k => ?_
      rw [← ring_equal_mass_generator (by omega) M hM _ (ringNormalAmbient_norm (by omega) M _)]
      exact Subgroup.subset_closure ⟨_, ⟨k, rfl⟩, rfl⟩
    · refine (Subgroup.closure_le _).mpr ?_
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact Subgroup.subset_closure ⟨_, ⟨_, rfl⟩, rfl⟩

/-- Equal masses on the ring: the reflection group is isomorphic to `S_N`. -/
theorem ring_equal_mass_mulEquiv {N : ℕ} (hN : 3 ≤ N) (M : MassTuple N)
    (heq : MassProportional (fun _ => (1 : ℝ)) M.m) :
    Nonempty (ringReflectionGroup (by omega) M ≃* Equiv.Perm (Fin N)) :=
  have hM := equal_of_massProportional_one heq
  ⟨((MonoidHom.ofInjective (ringPermHom_injective hN M hM)).trans
    (MulEquiv.subgroupCongr (ring_equal_mass_eq_range hN M hM).symm)).symm⟩

/-- Equal masses on the ring: the reflection group has order `N!`. -/
theorem ring_equal_mass_card {N : ℕ} (hN : 3 ≤ N) (M : MassTuple N)
    (heq : MassProportional (fun _ => (1 : ℝ)) M.m) :
    Nat.card (ringReflectionGroup (by omega) M) = N.factorial := by
  obtain ⟨e⟩ := ring_equal_mass_mulEquiv hN M heq
  rw [Nat.card_congr e.toEquiv, Nat.card_perm, Nat.card_fin]

end EqualMass

/-! ## 12. Coxeter diagrams of the three exceptional groups -/

section Diagrams

/-- `H_4` is generated by four simple reflections whose unit normals have the Gram matrix of the
    Coxeter diagram `5 - 3 - 3`. -/
theorem H4ReflectionGroup_simple_system :
    ∃ (a : Fin 4 → EuclideanVec 4) (ha : ∀ u ∈ Set.range a, ‖u‖ = 1),
      Submodule.span ℝ (Set.range a) = ⊤ ∧
      ⟪a 0, a 1⟫_ℝ = -Real.cos (Real.pi / 5) ∧ ⟪a 1, a 2⟫_ℝ = -Real.cos (Real.pi / 3) ∧
      ⟪a 2, a 3⟫_ℝ = -Real.cos (Real.pi / 3) ∧
      ⟪a 0, a 2⟫_ℝ = 0 ∧ ⟪a 0, a 3⟫_ℝ = 0 ∧ ⟪a 1, a 3⟫_ℝ = 0 ∧
      H4ReflectionGroup = reflectionSubgroup (Set.range a) ha := by
  let r : Fin 4 → Vec4 :=
    ![(z4, z0, z0, z0), (-zPhi2, z0, z2, zInvPhi2), (z0, z0, -z4, z0), (z0, zInvPhi2, z2, -zPhi2)]
  have hr : ∀ i, r i ∈ h4RootsList := by decide +kernel
  have hrange : Set.range (fun i => h4VecToReal (r i)) =
      { x | x ∈ h4Simple.map h4Model.emb } := by
    ext x
    simp only [Set.mem_range, Fin.exists_fin_succ, h4Simple, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false, Set.mem_ofPred_eq, IsEmpty.exists_iff, r]
    constructor
    · rintro (h | h | h | h)
      exacts [Or.inl h.symm, Or.inr (Or.inl h.symm), Or.inr (Or.inr (Or.inl h.symm)),
        Or.inr (Or.inr (Or.inr h.symm))]
    · rintro (h | h | h | h)
      exacts [Or.inl h.symm, Or.inr (Or.inl h.symm), Or.inr (Or.inr (Or.inl h.symm)),
        Or.inr (Or.inr (Or.inr h.symm))]
  have ha : ∀ u ∈ Set.range (fun i => h4VecToReal (r i)), ‖u‖ = 1 := by
    rintro _ ⟨i, rfl⟩; exact H4UnitRoots_norm _ ⟨r i, hr i, rfl⟩
  refine ⟨fun i => h4VecToReal (r i), ha, by rw [hrange, h4Simple_span], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [inner_h4VecToReal, Real.cos_pi_div_five,
      show dot4 (r 0) (r 1) = ⟨-4, -4⟩ by decide +kernel]
    simp only [z5ToReal]; push_cast; ring
  · rw [inner_h4VecToReal, Real.cos_pi_div_three,
      show dot4 (r 1) (r 2) = ⟨-8, 0⟩ by decide +kernel]
    simp only [z5ToReal]; push_cast; ring
  · rw [inner_h4VecToReal, Real.cos_pi_div_three,
      show dot4 (r 2) (r 3) = ⟨-8, 0⟩ by decide +kernel]
    simp only [z5ToReal]; push_cast; ring
  · exact h4Model.dot_zero _ _ (show dot4 (r 0) (r 2) = z0 by decide +kernel)
  · exact h4Model.dot_zero _ _ (show dot4 (r 0) (r 3) = z0 by decide +kernel)
  · exact h4Model.dot_zero _ _ (show dot4 (r 1) (r 3) = z0 by decide +kernel)
  · rw [← h4Model_group]
    refine (h4Model.reflectionSubgroup_range_eq r hr _ ha (fun i => h4Model_unit (hr i))
      (fun W hW => h4Model.contains_of_checkGen h4_checkGen ?_)).symm
    intro v hv
    simp only [h4Simple, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    exacts [hW 0, hW 1, hW 2, hW 3]

/-- `H_3` is generated by three simple reflections whose unit normals have the Gram matrix of the
    Coxeter diagram `5 - 3`. -/
theorem H3ReflectionGroup_simple_system :
    ∃ (a : Fin 3 → EuclideanVec 3) (ha : ∀ u ∈ Set.range a, ‖u‖ = 1),
      Submodule.span ℝ (Set.range a) = ⊤ ∧
      ⟪a 0, a 1⟫_ℝ = -Real.cos (Real.pi / 5) ∧ ⟪a 1, a 2⟫_ℝ = -Real.cos (Real.pi / 3) ∧
      ⟪a 0, a 2⟫_ℝ = 0 ∧
      H3ReflectionGroup = reflectionSubgroup (Set.range a) ha := by
  let r : Fin 3 → Vec3 := ![(z4, z0, z0), (-zPhi2, zInvPhi2, z2), (z0, z0, -z4)]
  have hr : ∀ i, r i ∈ h3RootsList := by decide +kernel
  have hrange : Set.range (fun i => h3VecToReal (r i)) =
      { x | x ∈ h3Simple.map h3Model.emb } := by
    ext x
    simp only [Set.mem_range, Fin.exists_fin_succ, h3Simple, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false, Set.mem_ofPred_eq, IsEmpty.exists_iff, r]
    constructor
    · rintro (h | h | h)
      exacts [Or.inl h.symm, Or.inr (Or.inl h.symm), Or.inr (Or.inr h.symm)]
    · rintro (h | h | h)
      exacts [Or.inl h.symm, Or.inr (Or.inl h.symm), Or.inr (Or.inr h.symm)]
  have ha : ∀ u ∈ Set.range (fun i => h3VecToReal (r i)), ‖u‖ = 1 := by
    rintro _ ⟨i, rfl⟩; exact H3UnitRoots_norm _ ⟨r i, hr i, rfl⟩
  refine ⟨fun i => h3VecToReal (r i), ha, by rw [hrange, h3Simple_span], ?_, ?_, ?_, ?_⟩
  · rw [inner_h3VecToReal, Real.cos_pi_div_five,
      show dot3 (r 0) (r 1) = ⟨-4, -4⟩ by decide +kernel]
    simp only [z5ToReal]; push_cast; ring
  · rw [inner_h3VecToReal, Real.cos_pi_div_three,
      show dot3 (r 1) (r 2) = ⟨-8, 0⟩ by decide +kernel]
    simp only [z5ToReal]; push_cast; ring
  · exact h3Model.dot_zero _ _ (show dot3 (r 0) (r 2) = z0 by decide +kernel)
  · rw [← h3Model_group]
    refine (h3Model.reflectionSubgroup_range_eq r hr _ ha (fun i => h3Model_unit (hr i))
      (fun W hW => h3Model.contains_of_checkGen h3_checkGen ?_)).symm
    intro v hv
    simp only [h3Simple, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    exacts [hW 0, hW 1, hW 2]

/-- `F_4` is generated by four simple reflections whose unit normals have the Gram matrix of the
    Coxeter diagram `3 - 4 - 3`. -/
theorem F4ReflectionGroup_simple_system :
    ∃ (a : Fin 4 → EuclideanVec 4) (ha : ∀ u ∈ Set.range a, ‖u‖ = 1),
      Submodule.span ℝ (Set.range a) = ⊤ ∧
      ⟪a 0, a 1⟫_ℝ = -Real.cos (Real.pi / 3) ∧ ⟪a 1, a 2⟫_ℝ = -Real.cos (Real.pi / 4) ∧
      ⟪a 2, a 3⟫_ℝ = -Real.cos (Real.pi / 3) ∧
      ⟪a 0, a 2⟫_ℝ = 0 ∧ ⟪a 0, a 3⟫_ℝ = 0 ∧ ⟪a 1, a 3⟫_ℝ = 0 ∧
      F4ReflectionGroup = reflectionSubgroup (Set.range a) ha := by
  let r : Fin 4 → IVec4 := ![(2, 2, 0, 0), (-2, 0, 2, 0), (0, 0, -2, 0), (1, -1, 1, 1)]
  have hr : ∀ i, r i ∈ f4RootsList := by decide +kernel
  have ha : ∀ u ∈ Set.range (fun i => f4UnitVec (r i)), ‖u‖ = 1 := by
    rintro _ ⟨i, rfl⟩; exact f4UnitVec_norm (hr i)
  have hgroup : F4ReflectionGroup = reflectionSubgroup (Set.range fun i => f4UnitVec (r i)) ha := by
    rw [← f4Model_group]
    refine (f4Model.reflectionSubgroup_range_eq r hr _ ha (fun i => f4UnitVec_eq (r i))
      (fun W hW => f4Model.contains_of_checkGen f4_checkGen ?_)).symm
    intro v hv
    simp only [f4Simple, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    exacts [hW 0, hW 1, hW 2, hW 3]
  have hspan : Submodule.span ℝ (Set.range fun i => f4UnitVec (r i)) = ⊤ := by
    rw [eq_top_iff, ← f4Simple_span, Submodule.span_le]
    have key : ∀ i, f4RawVec (r i) ∈
        Submodule.span ℝ (Set.range fun i => f4UnitVec (r i)) := by
      intro i
      have hne : ‖f4RawVec (r i)‖ ≠ 0 := norm_ne_zero_iff.mpr (f4RawVec_ne_zero (hr i))
      have h : f4RawVec (r i) = ‖f4RawVec (r i)‖ • f4UnitVec (r i) := by
        rw [f4UnitVec_eq, smul_smul, mul_inv_cancel₀ hne, one_smul]
      rw [h]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    intro x hx
    simp only [f4Simple, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false, Set.mem_ofPred_eq] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [key 0, key 1, key 2, key 3]
  have h8 : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h82 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h2ne : Real.sqrt 2 ≠ 0 := by positivity
  have n0 : idot4 (r 0) (r 0) = 8 := by decide +kernel
  have n1 : idot4 (r 1) (r 1) = 8 := by decide +kernel
  have n2 : idot4 (r 2) (r 2) = 4 := by decide +kernel
  have n3 : idot4 (r 3) (r 3) = 4 := by decide +kernel
  refine ⟨fun i => f4UnitVec (r i), ha, hspan, ?_, ?_, ?_, ?_, ?_, ?_, hgroup⟩
  · rw [inner_f4UnitVec, n0, n1, Real.cos_pi_div_three,
      show idot4 (r 0) (r 1) = -4 by decide +kernel]
    push_cast; rw [h8]; norm_num
  · rw [inner_f4UnitVec, n1, n2, Real.cos_pi_div_four,
      show idot4 (r 1) (r 2) = -4 by decide +kernel]
    push_cast; rw [h4, h82]; field_simp; nlinarith
  · rw [inner_f4UnitVec, n2, n3, Real.cos_pi_div_three,
      show idot4 (r 2) (r 3) = -2 by decide +kernel]
    push_cast; rw [h4]; norm_num
  · rw [inner_f4UnitVec, show idot4 (r 0) (r 2) = 0 by decide +kernel]; simp
  · rw [inner_f4UnitVec, show idot4 (r 0) (r 3) = 0 by decide +kernel]; simp
  · rw [inner_f4UnitVec, show idot4 (r 1) (r 3) = 0 by decide +kernel]; simp

end Diagrams

/-! ## 13. Group types and orders in Theorems 1.5 and 1.7 -/

section Main

/-- **Group types and orders in Theorem 1.5 (interval).** Equal masses give the hyperoctahedral
    group `B_N` of order `2 ^ N * N!`; for `N = 4` the two `F_4` tuples give the full reflection
    group `F_4` of order `1152`, and the ten `H_4` tuples give the full reflection group `H_4` of
    order `14400`. No classification theorem is assumed. -/
theorem theorem_1_5_group_types_and_orders {N : ℕ} (hN : 3 ≤ N) (M : MassTuple N) :
    (MassProportional (fun _ => (1 : ℝ)) M.m →
      Nonempty (intervalReflectionGroup (by omega) M ≃* HyperoctahedralGroup N) ∧
      Nat.card (intervalReflectionGroup (by omega) M) = 2 ^ N * N.factorial) ∧
    (∀ h4 : N = 4, ∀ t ∈ f4IntervalTuples,
      MassProportional t (fun i : Fin 4 => M.m (i.cast h4.symm)) →
      OrthogonallyConjugate (intervalReflectionGroup (by omega) M) F4ReflectionGroup ∧
      Nat.card (intervalReflectionGroup (by omega) M) = 1152) ∧
    (∀ h4 : N = 4, ∀ t ∈ h4IntervalTuples,
      MassProportional t (fun i : Fin 4 => M.m (i.cast h4.symm)) →
      OrthogonallyConjugate (intervalReflectionGroup (by omega) M) H4ReflectionGroup ∧
      Nat.card (intervalReflectionGroup (by omega) M) = 14400) := by
  refine ⟨fun h => ⟨interval_equal_mass_mulEquiv _ M h, interval_equal_mass_card _ M h⟩, ?_, ?_⟩
  · intro h4 t ht hprop
    subst h4
    have h := interval_f4_conjugate M ht hprop
    exact ⟨h, h.card_eq.trans card_F4ReflectionGroup⟩
  · intro h4 t ht hprop
    subst h4
    have h := interval_h4_conjugate M ht hprop
    exact ⟨h, h.card_eq.trans card_H4ReflectionGroup⟩

/-- **Group types and orders in Theorem 1.7 (ring).** Equal masses give the symmetric group `S_N`
    (type `A_{N-1}`) of order `N!`; the cyclic orbit of `(1, φ³, φ³, φ³)` gives the full reflection
    group `H_3` of order `120`; the cyclic orbit of `(1, φ³, φ³, φ³, φ³)` gives the full reflection
    group `H_4` of order `14400`. No classification theorem is assumed. -/
theorem theorem_1_7_group_types_and_orders {N : ℕ} (hN : 4 ≤ N) (M : MassTuple N) :
    (MassProportional (fun _ => (1 : ℝ)) M.m →
      Nonempty (ringReflectionGroup (by omega) M ≃* Equiv.Perm (Fin N)) ∧
      Nat.card (ringReflectionGroup (by omega) M) = N.factorial) ∧
    (∀ h4 : N = 4,
      MassCyclicProportional ![1, goldenPhi ^ 3, goldenPhi ^ 3, goldenPhi ^ 3]
        (fun i : Fin 4 => M.m (i.cast h4.symm)) →
      OrthogonallyConjugate (ringReflectionGroup (by omega) M) H3ReflectionGroup ∧
      Nat.card (ringReflectionGroup (by omega) M) = 120) ∧
    (∀ h5 : N = 5,
      MassCyclicProportional ![1, goldenPhi ^ 3, goldenPhi ^ 3, goldenPhi ^ 3, goldenPhi ^ 3]
        (fun i : Fin 5 => M.m (i.cast h5.symm)) →
      OrthogonallyConjugate (ringReflectionGroup (by omega) M) H4ReflectionGroup ∧
      Nat.card (ringReflectionGroup (by omega) M) = 14400) := by
  refine ⟨fun h => ⟨ring_equal_mass_mulEquiv (by omega) M h, ring_equal_mass_card (by omega) M h⟩,
    ?_, ?_⟩
  · intro h4 hcyc
    subst h4
    have h := ring_h3_conjugate M hcyc
    exact ⟨h, h.card_eq.trans card_H3ReflectionGroup⟩
  · intro h5 hcyc
    subst h5
    have h := ring_h4_conjugate M hcyc
    exact ⟨h, h.card_eq.trans card_H4ReflectionGroup⟩

/-- Every listed `F_4` and `H_4` tuple consists of positive masses, so the statements about these
    tuples are not vacuous. -/
theorem f4_h4_intervalTuples_pos :
    ∀ t ∈ f4IntervalTuples ++ h4IntervalTuples, ∀ k : Fin 4, 0 < t k := by
  have hlo : (2236 : ℝ) / 1000 < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hhi : Real.sqrt 5 < 22361 / 10000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  intro t ht k
  simp only [f4IntervalTuples, h4IntervalTuples, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    fin_cases k <;> simp <;> linarith only [hlo, hhi]

/-- The orders printed for equal masses at small `N`: `384`, `24` and `120`. -/
theorem equal_mass_orders_small :
    (∀ M : MassTuple 4, MassProportional (fun _ => (1 : ℝ)) M.m →
      Nat.card (intervalReflectionGroup (by omega) M) = 384 ∧
      Nat.card (ringReflectionGroup (by omega) M) = 24) ∧
    (∀ M : MassTuple 5, MassProportional (fun _ => (1 : ℝ)) M.m →
      Nat.card (ringReflectionGroup (by omega) M) = 120) :=
  ⟨fun M h => ⟨(interval_equal_mass_card (by omega) M h).trans (by decide),
    (ring_equal_mass_card (by omega) M h).trans (by decide)⟩,
    fun M h => (ring_equal_mass_card (by omega) M h).trans (by decide)⟩

end Main

end PolyhedralBilliards

end
