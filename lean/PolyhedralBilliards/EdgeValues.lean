-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.SimpleFrame
public import PolyhedralBilliards.ReflectionDensity

/-!
# The four possible inner products in a connected simple system of rank at least three

Reflect successively in two roots. Adjacent coefficients in the resulting recurrence
have the same sign until the first zero. A third root bounds the recurrence parameter.
-/

@[expose] public section
namespace PolyhedralBilliards
open scoped InnerProductSpace

namespace SimpleFrame
variable {d : ℕ} {D : Set (EuclideanVec d)} (F : SimpleFrame D) {u v w : EuclideanVec d}

def normal (r : EuclideanVec d) : Prop :=
  ∃ h : ‖r‖ = 1, reflOrth r h ∈ reflectionSubgroup D F.unit

lemma normal_self (hu : u ∈ D) : F.normal u :=
  ⟨F.unit u hu, reflOrth_mem_reflectionSubgroup hu⟩

lemma normal_image {r : EuclideanVec d} (hr : F.normal r) {g : OrthGroup (EuclideanVec d)}
    (hg : g ∈ reflectionSubgroup D F.unit) : F.normal (orthApply g r) := by
  obtain ⟨hn, hm⟩ := hr
  refine ⟨by rw [orthApply_norm, hn], ?_⟩
  rw [← mul_inv_cancel_right (reflOrth _ _) g, reflOrth_conj_eq g hn]
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hg hm) (Subgroup.inv_mem _ hg)

lemma step (hv : v ∈ D) {t a b : ℝ} (ht : t = -(2 * ⟪u, v⟫_ℝ))
    (h : F.normal (a • u + b • v)) :
    F.normal ((t * a - b) • v + a • u) := by
  have hh := F.normal_image h (reflOrth_mem_reflectionSubgroup hv)
  have hvv : ⟪v, v⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, F.unit v hv, one_pow]
  rw [reflOrth_apply, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    hvv, real_inner_comm u v] at hh
  convert hh using 1
  rw [ht]
  module

lemma same_sign (hu : u ∈ D) (hv : v ∈ D) (hne : u ≠ v) {a b : ℝ}
    (h : F.normal (a • u + b • v)) : 0 ≤ a * b := by
  obtain ⟨hn, hm⟩ := h
  exact F.signs u hu v hv hne a b hn hm

include F in
lemma recurrence (hu : u ∈ D) (hv : v ∈ D) (hne : u ≠ v)
    {t : ℝ} (ht : t = -(2 * ⟪u, v⟫_ℝ)) :
    0 ≤ (t * t - 1) * t ∧
    0 ≤ (t * (t * t - 1) - t) * (t * t - 1) ∧
    0 ≤ (t * (t * (t * t - 1) - t) - (t * t - 1)) * (t * (t * t - 1) - t) ∧
    0 ≤ (t * (t * (t * (t * t - 1) - t) - (t * t - 1)) - (t * (t * t - 1) - t)) *
      (t * (t * (t * t - 1) - t) - (t * t - 1)) := by
  have ht' : t = -(2 * ⟪v, u⟫_ℝ) := by rw [real_inner_comm, ht]
  have h0 : F.normal ((1 : ℝ) • u + (0 : ℝ) • v) := by simpa using F.normal_self hu
  have h1 := F.step hv ht h0
  rw [mul_one, sub_zero] at h1
  have h2 := F.step hu ht' h1
  have h3 := F.step hv ht h2
  have h4 := F.step hu ht' h3
  have h5 := F.step hv ht h4
  exact ⟨F.same_sign hu hv hne h2, F.same_sign hv hu hne.symm h3,
    F.same_sign hu hv hne h4, F.same_sign hv hu hne.symm h5⟩

include F in
lemma lower (hu : u ∈ D) (hv : v ∈ D) (hne : u ≠ v) (h : ⟪u, v⟫_ℝ ≠ 0) :
    ⟪u, v⟫_ℝ ≤ -(1/2) := by
  have hn := lt_of_le_of_ne (F.obtuse u hu v hv hne) h
  have h2 := (F.recurrence hu hv hne rfl).1
  have h3 := nonneg_of_mul_nonneg_left h2 (by linarith)
  nlinarith

include F in
lemma upper_aux (hu : u ∈ D) (hv : v ∈ D) (hw : w ∈ D)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (huw' : ⟪u, w⟫_ℝ ≠ 0) :
    (-(2 * ⟪u, v⟫_ℝ)) ^ 2 < 3 := by
  let t := -(2 * ⟪u, v⟫_ℝ)
  have ht : 0 ≤ t := by unfold t; linarith [F.obtuse _ hu _ hv huv]
  let z := (2 : ℝ) • u + t • v + w
  obtain ⟨x, hx⟩ := F.pos
  have hpos : 0 < ⟪x, z⟫_ℝ := by
    simp only [z, inner_add_right, real_inner_smul_right]
    linarith [hx u hu, hx w hw, mul_nonneg ht (hx v hv).le]
  have hz : z ≠ 0 := by intro he; rw [he, inner_zero_right] at hpos; exact lt_irrefl _ hpos
  have hp := real_inner_self_pos.mpr hz
  simp only [z, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right] at hp
  simp only [real_inner_self_eq_norm_sq, F.unit _ hu, F.unit _ hv, F.unit _ hw, one_pow] at hp
  rw [real_inner_comm u v, real_inner_comm u w, real_inner_comm v w] at hp
  have hneg := mul_nonpos_of_nonneg_of_nonpos ht (F.obtuse v hv w hw hvw)
  unfold t at hp hneg
  nlinarith [F.lower hu hw huw huw']

include F in
lemma upper (hd : 3 ≤ d) (hu : u ∈ D) (hv : v ∈ D) (hne : u ≠ v) :
    (-(2 * ⟪u, v⟫_ℝ)) ^ 2 < 3 := by
  classical
  have hsub : ({u, v} : Set _) ⊆ D := by
    intro a ha
    rcases (Set.mem_insert_iff.mp ha) with rfl | h
    · exact hu
    · exact (Set.mem_singleton_iff.mp h).symm ▸ hv
  have hne' : ({u, v} : Set _) ≠ D := by
    intro h
    have ha := finrank_span_le_card (R := ℝ) ({u, v} : Set _)
    have hs : Submodule.span ℝ ({u, v} : Set _) = ⊤ := h.symm ▸ F.span
    rw [hs, finrank_top, finrank_euclideanSpace_fin] at ha
    simp [hne] at ha
    omega
  obtain ⟨a, ha, w, hw, hnot, hadj⟩ := F.touch _ hsub (Set.insert_nonempty _ _) hne'
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ha hnot
  rcases ha with rfl | rfl
  · exact F.upper_aux hu hv hw hne (Ne.symm hnot.1) (Ne.symm hnot.2) hadj
  · rw [real_inner_comm]
    exact F.upper_aux hv hu hw hne.symm (Ne.symm hnot.2) (Ne.symm hnot.1) hadj

include F in
lemma edge_values (hd : 3 ≤ d) (u : EuclideanVec d) (hu : u ∈ D)
    (v : EuclideanVec d) (hv : v ∈ D) (hne : u ≠ v) :
    ⟪u, v⟫_ℝ = 0 ∨ ⟪u, v⟫_ℝ = -(1 / 2) ∨ ⟪u, v⟫_ℝ = -(Real.sqrt 2 / 2) ∨
      ⟪u, v⟫_ℝ = -((1 + Real.sqrt 5) / 4) := by
  by_cases h : ⟪u, v⟫_ℝ = 0
  · exact Or.inl h
  right
  let t := -(2 * ⟪u, v⟫_ℝ)
  have ht : 1 ≤ t := by unfold t; linarith [F.lower hu hv hne h]
  have ht3 : t ^ 2 < 3 := F.upper hd hu hv hne
  rcases ht.eq_or_lt with he | hl
  · left; unfold t at he; linarith
  right
  obtain ⟨_, h3, h4, h5⟩ := F.recurrence hu hv hne (t := t) rfl
  have ha : 0 < t * t - 1 := by nlinarith
  have hb := nonneg_of_mul_nonneg_left h3 ha
  rcases hb.eq_or_lt with he | hb'
  · have hsq : t^2 = 2 := by
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show t * (t^2 - 2) = 0 by linarith)).resolve_left
      linarith
    have hs : t = Real.sqrt 2 := by rw [← hsq, Real.sqrt_sq (by linarith : 0 ≤ t)]
    left; unfold t at hs; linarith
  have hc := nonneg_of_mul_nonneg_left h4 hb'
  let q := t * (t * (t * t - 1) - t) - (t * t - 1)
  have hneg : t * q - (t * (t * t - 1) - t) < 0 := by
    have he : t * q - (t * (t * t - 1) - t) = t * (t * t - 1) * (t ^ 2 - 3) := by
      unfold q; ring
    rw [he]
    exact mul_neg_of_pos_of_neg (mul_pos (by linarith) ha) (by linarith)
  have hq : q = 0 := le_antisymm (nonpos_of_mul_nonneg_right h5 hneg) hc
  have heq : (t * t - t - 1) * (t * t + t - 1) = 0 := by unfold q at hq; linarith
  have he := (mul_eq_zero.mp heq).resolve_right (by linarith)
  have hs : 2 * t - 1 = Real.sqrt 5 := by
    rw [← (show (2 * t - 1)^2 = 5 by nlinarith), Real.sqrt_sq (by linarith : 0 ≤ 2 * t - 1)]
  right; unfold t at hs; linarith

/-! ## Coloring a simple system without edges of order five -/

def correctlyColored (c : EuclideanVec d → Bool) (u v : EuclideanVec d) : Prop :=
  ⟪u, v⟫_ℝ = 0 ∨
    (⟪u, v⟫_ℝ = -(1/2) ∧ c u = c v) ∨
    (⟪u, v⟫_ℝ = -(Real.sqrt 2 / 2) ∧ c u ≠ c v)

lemma correctlyColored.swap {c : EuclideanVec d → Bool} (h : correctlyColored c u v) :
    correctlyColored c v u := by
  unfold correctlyColored at *
  rwa [real_inner_comm, @eq_comm _ (c v) (c u), @ne_comm _ (c v) (c u)]

include F in
/-- In each nonempty subset one root has at most one neighbor. Indeed, some root
    pairs positively with the sum, but two neighbors would cancel its self-pairing. -/
lemma leaf (s : Finset (EuclideanVec d)) (hs : ∀ u ∈ s, u ∈ D) (hne : s.Nonempty) :
    ∃ u ∈ s, ∀ v ∈ s, v ≠ u → ⟪u, v⟫_ℝ ≠ 0 →
      ∀ w ∈ s, w ≠ u → ⟪u, w⟫_ℝ ≠ 0 → w = v := by
  classical
  obtain ⟨x, hx⟩ := F.pos
  have hz : 0 < ⟪x, ∑ v ∈ s, v⟫_ℝ := by
    rw [inner_sum]
    exact Finset.sum_pos (fun v hv => hx v (hs v hv)) hne
  have hpos : 0 < ⟪∑ v ∈ s, v, ∑ v ∈ s, v⟫_ℝ := by
    apply real_inner_self_pos.mpr
    intro he
    rw [he, inner_zero_right] at hz
    exact lt_irrefl _ hz
  rw [sum_inner] at hpos
  obtain ⟨u, hu, hp⟩ : ∃ u ∈ s, 0 < ⟪u, ∑ v ∈ s, v⟫_ℝ := by
    by_contra! hn
    exact not_lt_of_ge (Finset.sum_nonpos hn) hpos
  refine ⟨u, hu, ?_⟩
  intro v hv hvu huv w hw hwu huw
  by_contra hwv
  rw [inner_sum] at hp
  have hsub : ({u, v, w} : Finset _) ⊆ s := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact hu
    · exact hv
    · exact hw
  have hle : ∑ a ∈ s, ⟪u, a⟫_ℝ ≤ ∑ a ∈ ({u, v, w} : Finset _), ⟪u, a⟫_ℝ :=
    Finset.sum_le_sum_of_subset_of_nonpos hsub (fun a ha hnot =>
      F.obtuse u (hs u hu) a (hs a ha) (by intro he; subst a; simp at hnot))
  simp only [Finset.sum_insert (show u ∉ ({v,w} : Finset _) by simp [Ne.symm hvu, Ne.symm hwu]),
    Finset.sum_insert (show v ∉ ({w} : Finset _) by simp [Ne.symm hwv]),
    Finset.sum_singleton, real_inner_self_eq_norm_sq, F.unit _ (hs _ hu), one_pow] at hle
  linarith [F.lower (hs _ hu) (hs _ hv) hvu.symm huv, F.lower (hs _ hu) (hs _ hw) hwu.symm huw]

include F in
lemma color (hd : 3 ≤ d) (hgold : ¬ ∃ u ∈ D, ∃ v ∈ D, u ≠ v ∧
    ⟪u, v⟫_ℝ = -((1 + Real.sqrt 5) / 4)) :
    ∃ c : EuclideanVec d → Bool, ∀ u ∈ D, ∀ v ∈ D, u ≠ v → correctlyColored c u v := by
  classical
  suffices ∀ s : Finset (EuclideanVec d), (∀ u ∈ s, u ∈ D) →
      ∃ c : EuclideanVec d → Bool, ∀ u ∈ s, ∀ v ∈ s, u ≠ v → correctlyColored c u v by
    simpa using this F.finite.toFinset (by simp)
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro hs
    by_cases hne : s.Nonempty
    · obtain ⟨u,hu,hleaf⟩ := F.leaf s hs hne
      obtain ⟨c,hc⟩ := ih (s.erase u) (Finset.erase_ssubset hu)
        (fun a ha => hs a (Finset.mem_of_mem_erase ha))
      obtain ⟨b,hb⟩ : ∃ b : Bool, ∀ v ∈ s, v ≠ u →
          correctlyColored (Function.update c u b) u v := by
        by_cases hex : ∃ v ∈ s, v ≠ u ∧ ⟪u, v⟫_ℝ ≠ 0
        · obtain ⟨v,hv,hvu,huv⟩ := hex
          obtain ⟨b,hb⟩ : ∃ b : Bool, correctlyColored (Function.update c u b) u v := by
            rcases F.edge_values hd u (hs _ hu) v (hs _ hv) hvu.symm with h|h|h|h
            · exact (huv h).elim
            · exact ⟨c v, Or.inr (Or.inl ⟨h, by simp [hvu]⟩)⟩
            · exact ⟨!(c v), Or.inr (Or.inr ⟨h, by simp [hvu]⟩)⟩
            · exact (hgold ⟨u,hs _ hu,v,hs _ hv,hvu.symm,h⟩).elim
          refine ⟨b, fun w hw hwu => ?_⟩
          by_cases huw : ⟪u,w⟫_ℝ = 0
          · exact Or.inl huw
          · rw [hleaf v hv hvu huv w hw hwu huw]
            exact hb
        · exact ⟨false, fun v hv hvu => Or.inl (by
            by_contra huv
            exact hex ⟨v,hv,hvu,huv⟩)⟩
      refine ⟨Function.update c u b, fun a ha v hv hav => ?_⟩
      by_cases hau : a = u
      · subst a
        exact hb v hv hav.symm
      by_cases hvu : v = u
      · subst v
        exact (hb a ha hav).swap
      simpa only [correctlyColored, Function.update_of_ne hau, Function.update_of_ne hvu] using
        hc a (Finset.mem_erase.mpr ⟨hau,ha⟩) v (Finset.mem_erase.mpr ⟨hvu,hv⟩) hav
    · exact ⟨fun _ => false, fun a ha => (hne ⟨a,ha⟩).elim⟩

end SimpleFrame
end PolyhedralBilliards
end
