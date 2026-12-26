-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.SimpleFrame

/-!
# Simple frames with an edge of angle `π / 5`

A simple frame that has a pair with inner product `-cos (π / 5)` is the simple system of `H_3` or
of `H_4`. Forbidden diagrams are excluded by one principle: a positive combination of vectors of
the frame is not zero, hence its square norm is positive.
-/

@[expose] public section
namespace PolyhedralBilliards
open scoped InnerProductSpace

section Exclusion

variable {d : ℕ} {D : Set (EuclideanVec d)}

/-- A combination of vectors of the frame with nonnegative weights, the first one positive, has
    positive square norm. -/
lemma SimpleFrame.weighted_pos (hD : SimpleFrame D) {a b c e f : EuclideanVec d}
    (ha : a ∈ D) (hb : b ∈ D) (hc : c ∈ D) (he : e ∈ D) (hf : f ∈ D) {α β γ δ ε : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hε : 0 ≤ ε) :
    0 < α ^ 2 + β ^ 2 + γ ^ 2 + δ ^ 2 + ε ^ 2 +
      2 * (α * β * ⟪a, b⟫_ℝ + α * γ * ⟪a, c⟫_ℝ + α * δ * ⟪a, e⟫_ℝ + α * ε * ⟪a, f⟫_ℝ +
        β * γ * ⟪b, c⟫_ℝ + β * δ * ⟪b, e⟫_ℝ + β * ε * ⟪b, f⟫_ℝ +
        γ * δ * ⟪c, e⟫_ℝ + γ * ε * ⟪c, f⟫_ℝ + δ * ε * ⟪e, f⟫_ℝ) := by
  obtain ⟨x, hx⟩ := hD.pos
  have hone : ∀ u ∈ D, ⟪u, u⟫_ℝ = 1 := fun u hu => by
    rw [real_inner_self_eq_norm_sq, hD.unit u hu]; norm_num
  have hpair : 0 < ⟪x, α • a + β • b + γ • c + δ • e + ε • f⟫_ℝ := by
    simp only [inner_add_right, real_inner_smul_right]
    have h1 := mul_pos hα (hx a ha)
    have h2 := mul_nonneg hβ (hx b hb).le
    have h3 := mul_nonneg hγ (hx c hc).le
    have h4 := mul_nonneg hδ (hx e he).le
    have h5 := mul_nonneg hε (hx f hf).le
    linarith
  have hne : α • a + β • b + γ • c + δ • e + ε • f ≠ 0 := by
    intro h0
    rw [h0, inner_zero_right] at hpair
    exact lt_irrefl _ hpair
  have hsq := real_inner_self_pos.mpr hne
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hone a ha, hone b hb, hone c hc, hone e he, hone f hf] at hsq
  rw [real_inner_comm a b, real_inner_comm a c, real_inner_comm a e, real_inner_comm a f,
    real_inner_comm b c, real_inner_comm b e, real_inner_comm b f, real_inner_comm c e,
    real_inner_comm c f, real_inner_comm e f] at hsq
  linarith

/-- The permitted values, with a numerical bound for the two heavier edges. -/
lemma frame_edge_cases
    (hedge : ∀ u ∈ D, ∀ v ∈ D, u ≠ v →
      ⟪u, v⟫_ℝ = 0 ∨ ⟪u, v⟫_ℝ = -(1 / 2) ∨ ⟪u, v⟫_ℝ = -(Real.sqrt 2 / 2) ∨
        ⟪u, v⟫_ℝ = -((1 + Real.sqrt 5) / 4))
    {u v : EuclideanVec d} (hu : u ∈ D) (hv : v ∈ D) (huv : u ≠ v) :
    ⟪u, v⟫_ℝ = 0 ∨ ⟪u, v⟫_ℝ = -(1 / 2) ∨ ⟪u, v⟫_ℝ ≤ -(7 / 10) := by
  have h2 : (14 / 10 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have h5 : (2236 / 1000 : ℝ) ≤ Real.sqrt 5 := Real.le_sqrt_of_sq_le (by norm_num)
  rcases hedge u hu v hv huv with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (by rw [h]; linarith))
  · exact Or.inr (Or.inr (by rw [h]; linarith))

lemma golden_edge_le {u v : EuclideanVec d} (h : ⟪u, v⟫_ℝ = -((1 + Real.sqrt 5) / 4)) :
    ⟪u, v⟫_ℝ ≤ -(809 / 1000) := by
  have h5 : (2236 / 1000 : ℝ) ≤ Real.sqrt 5 := Real.le_sqrt_of_sq_le (by norm_num)
  rw [h]; linarith

/-- A third vertex that touches `b` of a golden edge `a - b` is a leaf with an ordinary edge. -/
lemma SimpleFrame.golden_third (hD : SimpleFrame D)
    (hcase : ∀ u ∈ D, ∀ v ∈ D, u ≠ v →
      ⟪u, v⟫_ℝ = 0 ∨ ⟪u, v⟫_ℝ = -(1 / 2) ∨ ⟪u, v⟫_ℝ ≤ -(7 / 10))
    {a b c : EuclideanVec d} (ha : a ∈ D) (hb : b ∈ D) (hc : c ∈ D)
    (hac : a ≠ c) (hbc : b ≠ c)
    (gab : ⟪a, b⟫_ℝ ≤ -(809 / 1000)) (gbc : ⟪b, c⟫_ℝ ≠ 0) :
    ⟪a, c⟫_ℝ = 0 ∧ ⟪b, c⟫_ℝ = -(1 / 2) := by
  have hbc' : ⟪b, c⟫_ℝ ≤ -(1 / 2) := by
    rcases hcase b hb c hc hbc with h | h | h
    · exact absurd h gbc
    · exact h.le
    · linarith
  have oac := hD.obtuse a ha c hc hac
  constructor
  · by_contra h0
    have hac' : ⟪a, c⟫_ℝ ≤ -(1 / 2) := by
      rcases hcase a ha c hc hac with h | h | h
      · exact absurd h h0
      · exact h.le
      · linarith
    have key := hD.weighted_pos ha hb hc ha ha (α := 1) (β := 1) (γ := 1) (δ := 0) (ε := 0)
      (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl
    linarith
  · rcases hcase b hb c hc hbc with h | h | h
    · exact absurd h gbc
    · exact h
    · exfalso
      have key := hD.weighted_pos ha hb hc ha ha (α := 8 / 10) (β := 1) (γ := 7 / 10)
        (δ := 0) (ε := 0) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl
      linarith

/-- A fourth vertex that touches the path `a - b - c` extends it at `c` with an ordinary edge. -/
lemma SimpleFrame.golden_fourth (hD : SimpleFrame D)
    (hcase : ∀ u ∈ D, ∀ v ∈ D, u ≠ v →
      ⟪u, v⟫_ℝ = 0 ∨ ⟪u, v⟫_ℝ = -(1 / 2) ∨ ⟪u, v⟫_ℝ ≤ -(7 / 10))
    {a b c e : EuclideanVec d} (ha : a ∈ D) (hb : b ∈ D) (hc : c ∈ D) (he : e ∈ D)
    (hac : a ≠ c) (hae : a ≠ e) (hbe : b ≠ e) (hce : c ≠ e)
    (gab : ⟪a, b⟫_ℝ ≤ -(809 / 1000)) (gbc : ⟪b, c⟫_ℝ = -(1 / 2))
    (htouch : ⟪a, e⟫_ℝ ≠ 0 ∨ ⟪b, e⟫_ℝ ≠ 0 ∨ ⟪c, e⟫_ℝ ≠ 0) :
    ⟪a, e⟫_ℝ = 0 ∧ ⟪b, e⟫_ℝ = 0 ∧ ⟪c, e⟫_ℝ = -(1 / 2) := by
  have oac := hD.obtuse a ha c hc hac
  have oae := hD.obtuse a ha e he hae
  have obe := hD.obtuse b hb e he hbe
  have oce := hD.obtuse c hc e he hce
  have h1 : ⟪a, e⟫_ℝ = 0 := by
    rcases hcase a ha e he hae with h | h | h
    · exact h
    all_goals
      exfalso
      have key := hD.weighted_pos ha hb hc he ha (α := 1) (β := 1) (γ := 1 / 2) (δ := 1 / 2)
        (ε := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
      linarith
  have h2 : ⟪b, e⟫_ℝ = 0 := by
    rcases hcase b hb e he hbe with h | h | h
    · exact h
    all_goals
      exfalso
      have key := hD.weighted_pos ha hb hc he ha (α := 8 / 10) (β := 1) (γ := 1 / 2) (δ := 1 / 2)
        (ε := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
      linarith
  refine ⟨h1, h2, ?_⟩
  rcases hcase c hc e he hce with h | h | h
  · rcases htouch with h' | h' | h'
    exacts [absurd h1 h', absurd h2 h', absurd h h']
  · exact h
  · exfalso
    have key := hD.weighted_pos ha hb hc he ha (α := 8 / 10) (β := 1) (γ := 1) (δ := 7 / 10)
      (ε := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
    linarith

/-- No fifth vertex touches the path `a - b - c - e`. -/
lemma SimpleFrame.golden_fifth (hD : SimpleFrame D)
    (hcase : ∀ u ∈ D, ∀ v ∈ D, u ≠ v →
      ⟪u, v⟫_ℝ = 0 ∨ ⟪u, v⟫_ℝ = -(1 / 2) ∨ ⟪u, v⟫_ℝ ≤ -(7 / 10))
    {a b c e f : EuclideanVec d} (ha : a ∈ D) (hb : b ∈ D) (hc : c ∈ D) (he : e ∈ D) (hf : f ∈ D)
    (hac : a ≠ c) (haf : a ≠ f) (hbf : b ≠ f) (hcf : c ≠ f) (hef : e ≠ f)
    (gab : ⟪a, b⟫_ℝ ≤ -(809 / 1000)) (gbc : ⟪b, c⟫_ℝ = -(1 / 2))
    (gae : ⟪a, e⟫_ℝ = 0) (gbe : ⟪b, e⟫_ℝ = 0) (gce : ⟪c, e⟫_ℝ = -(1 / 2))
    (htouch : ⟪a, f⟫_ℝ ≠ 0 ∨ ⟪b, f⟫_ℝ ≠ 0 ∨ ⟪c, f⟫_ℝ ≠ 0 ∨ ⟪e, f⟫_ℝ ≠ 0) : False := by
  have oac := hD.obtuse a ha c hc hac
  have oaf := hD.obtuse a ha f hf haf
  have obf := hD.obtuse b hb f hf hbf
  have ocf := hD.obtuse c hc f hf hcf
  have oef := hD.obtuse e he f hf hef
  by_cases h3 : ⟪a, f⟫_ℝ ≠ 0 ∨ ⟪b, f⟫_ℝ ≠ 0 ∨ ⟪c, f⟫_ℝ ≠ 0
  · obtain ⟨-, -, gcf⟩ := hD.golden_fourth hcase ha hb hc hf hac haf hbf hcf gab gbc h3
    have key := hD.weighted_pos ha hb hc he hf (α := 8 / 10) (β := 1) (γ := 1) (δ := 1 / 2)
      (ε := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
  · have h4 : ⟪e, f⟫_ℝ ≠ 0 := by
      rcases htouch with h | h | h | h
      exacts [absurd (Or.inl h) h3, absurd (Or.inr (Or.inl h)) h3,
        absurd (Or.inr (Or.inr h)) h3, h]
    have gef : ⟪e, f⟫_ℝ ≤ -(1 / 2) := by
      rcases hcase e he f hf hef with h | h | h
      · exact absurd h h4
      · exact h.le
      · linarith
    have key := hD.weighted_pos ha hb hc he hf (α := 8 / 10) (β := 1) (γ := 3 / 4) (δ := 1 / 2)
      (ε := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith

end Exclusion

section Dimension

variable {d : ℕ} {D : Set (EuclideanVec d)}

/-- The dimension is at most the number of vectors in a list of the frame. -/
lemma SimpleFrame.dim_le (hD : SimpleFrame D) {n : ℕ} (v : Fin n → EuclideanVec d)
    (hv : Set.range v = D) : d ≤ n := by
  have h := finrank_range_le_card (R := ℝ) v
  rw [Set.finrank, hv, hD.span, finrank_top, finrank_euclideanSpace_fin, Fintype.card_fin] at h
  exact h

lemma range_vec_two {E : Type*} (a b : E) : Set.range ![a, b] = {a, b} := by
  ext y
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    exacts [Or.inl rfl, Or.inr rfl]
  · rintro (h | h)
    exacts [⟨0, h.symm⟩, ⟨1, Eq.symm h⟩]

lemma range_vec_three {E : Type*} (a b c : E) : Set.range ![a, b, c] = {a, b, c} := by
  ext y
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
  · rintro (h | h | h)
    exacts [⟨0, h.symm⟩, ⟨1, h.symm⟩, ⟨2, Eq.symm h⟩]

lemma range_vec_four {E : Type*} (a b c e : E) : Set.range ![a, b, c, e] = {a, b, c, e} := by
  ext y
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)),
      Or.inr (Or.inr (Or.inr rfl))]
  · rintro (h | h | h | h)
    exacts [⟨0, h.symm⟩, ⟨1, h.symm⟩, ⟨2, h.symm⟩, ⟨3, Eq.symm h⟩]

/-- The Gram matrix of the diagram `5 - 3 - 3` is regular, so the space has dimension at least
    four. -/
lemma four_le_of_golden_path {a b c e : EuclideanVec d}
    (na : ‖a‖ = 1) (nb : ‖b‖ = 1) (nc : ‖c‖ = 1) (ne : ‖e‖ = 1)
    (gab : ⟪a, b⟫_ℝ = -((1 + Real.sqrt 5) / 4)) (gbc : ⟪b, c⟫_ℝ = -(1 / 2))
    (gce : ⟪c, e⟫_ℝ = -(1 / 2)) (gac : ⟪a, c⟫_ℝ = 0) (gae : ⟪a, e⟫_ℝ = 0)
    (gbe : ⟪b, e⟫_ℝ = 0) : 4 ≤ d := by
  have hone : ∀ u : EuclideanVec d, ‖u‖ = 1 → ⟪u, u⟫_ℝ = 1 := fun u hu => by
    rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have gba : ⟪b, a⟫_ℝ = -((1 + Real.sqrt 5) / 4) := by rw [real_inner_comm, gab]
  have gcb : ⟪c, b⟫_ℝ = -(1 / 2) := by rw [real_inner_comm, gbc]
  have gec : ⟪e, c⟫_ℝ = -(1 / 2) := by rw [real_inner_comm, gce]
  have gca : ⟪c, a⟫_ℝ = 0 := by rw [real_inner_comm, gac]
  have gea : ⟪e, a⟫_ℝ = 0 := by rw [real_inner_comm, gae]
  have geb : ⟪e, b⟫_ℝ = 0 := by rw [real_inner_comm, gbe]
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs' : Real.sqrt 5 < 7 / 3 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hli : LinearIndependent ℝ ![a, b, c, e] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : g 0 • a + g 1 • b + g 2 • c + g 3 • e = 0 := by
      rw [Fin.sum_univ_four] at hg
      exact hg
    have eqa := congrArg (fun y => ⟪a, y⟫_ℝ) hsum
    have eqb := congrArg (fun y => ⟪b, y⟫_ℝ) hsum
    have eqc := congrArg (fun y => ⟪c, y⟫_ℝ) hsum
    have eqe := congrArg (fun y => ⟪e, y⟫_ℝ) hsum
    simp only [inner_add_right, real_inner_smul_right, inner_zero_right, hone a na, gab, gac,
      gae] at eqa
    simp only [inner_add_right, real_inner_smul_right, inner_zero_right, hone b nb, gba, gbc,
      gbe] at eqb
    simp only [inner_add_right, real_inner_smul_right, inner_zero_right, hone c nc, gca, gcb,
      gce] at eqc
    simp only [inner_add_right, real_inner_smul_right, inner_zero_right, hone e ne, gea, geb,
      gec] at eqe
    have h2 : g 2 = 2 * g 3 := by linarith
    have h1 : g 1 = 3 * g 3 := by linarith
    have h0 : g 0 = (1 + Real.sqrt 5) / 4 * (3 * g 3) := by rw [← h1]; linarith
    have h3 : g 3 * (7 - 3 * Real.sqrt 5) = 0 := by
      rw [h0, h1, h2] at eqb
      linear_combination 8 * eqb + (3 / 2) * g 3 * hs
    have h3' : g 3 = 0 := by
      rcases mul_eq_zero.mp h3 with h | h
      · exact h
      · exfalso; linarith
    rw [h3', mul_zero] at h2 h1
    rw [h3', mul_zero, mul_zero] at h0
    intro i
    fin_cases i
    exacts [h0, h1, h2, h3']
  have h := hli.fintype_card_le_finrank
  rwa [Fintype.card_fin, finrank_euclideanSpace_fin] at h

end Dimension

section Conjugacy

/-- Equal Gram matrices give conjugate reflection groups. -/
lemma orthogonallyConjugate_of_gram {n : ℕ} {D : Set (EuclideanVec n)} (hD : ∀ u ∈ D, ‖u‖ = 1)
    (hspan : Submodule.span ℝ D = ⊤) (v : Fin n → EuclideanVec n) (hv : Set.range v = D)
    (r : Fin n → EuclideanVec n) (hr : ∀ u ∈ Set.range r, ‖u‖ = 1)
    (hgram : ∀ i j, ⟪v i, v j⟫_ℝ = ⟪r i, r j⟫_ℝ) :
    OrthogonallyConjugate (reflectionSubgroup D hD) (reflectionSubgroup (Set.range r) hr) := by
  obtain ⟨T, hT⟩ := linearIsometryEquivOfGramEq
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n))
    v (by rw [hv, hspan]) r hgram
  refine ⟨T, ?_⟩
  rw [orthGroupCongr_reflectionSubgroup]
  refine reflectionSubgroup_congr ?_ _ _
  rw [← hv, ← Set.range_comp]
  exact congrArg Set.range (funext hT)

lemma inner_swap_eq {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {x y : E} {x' y' : F}
    (h : ⟪x, y⟫_ℝ = ⟪x', y'⟫_ℝ) : ⟪y, x⟫_ℝ = ⟪y', x'⟫_ℝ := by
  rw [real_inner_comm, h, real_inner_comm]

lemma inner_self_eq_of_unit {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {x : E} {x' : F}
    (h : ‖x‖ = 1) (h' : ‖x'‖ = 1) : ⟪x, x⟫_ℝ = ⟪x', x'⟫_ℝ := by
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, h, h']

end Conjugacy

/-- A golden edge of a simple frame of rank at least three extends to a path `5 - 3`. -/
lemma SimpleFrame.exists_golden_path {d : ℕ} (hd : 3 ≤ d) {D : Set (EuclideanVec d)}
    (hD : SimpleFrame D)
    (hcase : ∀ u ∈ D, ∀ v ∈ D, u ≠ v →
      ⟪u, v⟫_ℝ = 0 ∨ ⟪u, v⟫_ℝ = -(1 / 2) ∨ ⟪u, v⟫_ℝ ≤ -(7 / 10))
    (hgold : ∃ u ∈ D, ∃ v ∈ D, u ≠ v ∧ ⟪u, v⟫_ℝ = -((1 + Real.sqrt 5) / 4)) :
    ∃ a ∈ D, ∃ b ∈ D, ∃ c ∈ D, a ≠ c ∧ b ≠ c ∧
      ⟪a, b⟫_ℝ = -((1 + Real.sqrt 5) / 4) ∧ ⟪b, c⟫_ℝ = -(1 / 2) ∧ ⟪a, c⟫_ℝ = 0 := by
  obtain ⟨u, hu, v, hv, -, hg⟩ := hgold
  have hA : ({u, v} : Set (EuclideanVec d)) ≠ D := by
    intro h
    have := hD.dim_le ![u, v] (by rw [range_vec_two, h])
    omega
  obtain ⟨p, hp, c, hc, hcA, hpc⟩ := hD.touch {u, v}
    (Set.insert_subset hu (Set.singleton_subset_iff.mpr hv)) ⟨u, Or.inl rfl⟩ hA
  have huc : u ≠ c := fun h => hcA (Or.inl h.symm)
  have hvc : v ≠ c := fun h => hcA (Or.inr h.symm)
  have hg' : ⟪v, u⟫_ℝ = -((1 + Real.sqrt 5) / 4) := by rw [real_inner_comm, hg]
  have hp' : p = u ∨ p = v := hp
  rcases hp' with h | h
  · rw [h] at hpc
    obtain ⟨h1, h2⟩ := hD.golden_third hcase hv hu hc hvc huc (golden_edge_le hg') hpc
    exact ⟨v, hv, u, hu, c, hc, hvc, huc, hg', h2, h1⟩
  · rw [h] at hpc
    obtain ⟨h1, h2⟩ := hD.golden_third hcase hu hv hc huc hvc (golden_edge_le hg) hpc
    exact ⟨u, hu, v, hv, c, hc, huc, hvc, hg, h2, h1⟩

/-- A simple frame of three vectors with diagram `5 - 3` generates the group `H_3`. -/
lemma conjugate_H3_of_path {D : Set (EuclideanVec 3)} (hD : SimpleFrame D)
    {a b c : EuclideanVec 3} (hset : ({a, b, c} : Set (EuclideanVec 3)) = D)
    (gab : ⟪a, b⟫_ℝ = -((1 + Real.sqrt 5) / 4)) (gbc : ⟪b, c⟫_ℝ = -(1 / 2))
    (gac : ⟪a, c⟫_ℝ = 0) :
    OrthogonallyConjugate (reflectionSubgroup D hD.unit) H3ReflectionGroup := by
  obtain ⟨r, hr, -, r01, r12, r02, hgroup⟩ := H3ReflectionGroup_simple_system
  rw [Real.cos_pi_div_five] at r01
  rw [Real.cos_pi_div_three] at r12
  rw [hgroup]
  have ha : ‖a‖ = 1 := hD.unit a (hset ▸ Or.inl rfl)
  have hb : ‖b‖ = 1 := hD.unit b (hset ▸ Or.inr (Or.inl rfl))
  have hc : ‖c‖ = 1 := hD.unit c (hset ▸ Or.inr (Or.inr rfl))
  have g00 := inner_self_eq_of_unit ha (hr (r 0) ⟨0, rfl⟩)
  have g11 := inner_self_eq_of_unit hb (hr (r 1) ⟨1, rfl⟩)
  have g22 := inner_self_eq_of_unit hc (hr (r 2) ⟨2, rfl⟩)
  have g01 := gab.trans r01.symm
  have g12 := gbc.trans r12.symm
  have g02 := gac.trans r02.symm
  refine orthogonallyConjugate_of_gram hD.unit hD.span ![a, b, c]
    (by rw [range_vec_three, hset]) r hr ?_
  intro i j
  fin_cases i <;> fin_cases j
  exacts [g00, g01, g02, inner_swap_eq g01, g11, g12, inner_swap_eq g02, inner_swap_eq g12, g22]

/-- A simple frame of four vectors with diagram `5 - 3 - 3` generates the group `H_4`. -/
lemma conjugate_H4_of_path {D : Set (EuclideanVec 4)} (hD : SimpleFrame D)
    {a b c e : EuclideanVec 4} (hset : ({a, b, c, e} : Set (EuclideanVec 4)) = D)
    (gab : ⟪a, b⟫_ℝ = -((1 + Real.sqrt 5) / 4)) (gbc : ⟪b, c⟫_ℝ = -(1 / 2))
    (gce : ⟪c, e⟫_ℝ = -(1 / 2)) (gac : ⟪a, c⟫_ℝ = 0) (gae : ⟪a, e⟫_ℝ = 0)
    (gbe : ⟪b, e⟫_ℝ = 0) :
    OrthogonallyConjugate (reflectionSubgroup D hD.unit) H4ReflectionGroup := by
  obtain ⟨r, hr, -, r01, r12, r23, r02, r03, r13, hgroup⟩ := H4ReflectionGroup_simple_system
  rw [Real.cos_pi_div_five] at r01
  rw [Real.cos_pi_div_three] at r12 r23
  rw [hgroup]
  have ha : ‖a‖ = 1 := hD.unit a (hset ▸ Or.inl rfl)
  have hb : ‖b‖ = 1 := hD.unit b (hset ▸ Or.inr (Or.inl rfl))
  have hc : ‖c‖ = 1 := hD.unit c (hset ▸ Or.inr (Or.inr (Or.inl rfl)))
  have he : ‖e‖ = 1 := hD.unit e (hset ▸ Or.inr (Or.inr (Or.inr rfl)))
  have g00 := inner_self_eq_of_unit ha (hr (r 0) ⟨0, rfl⟩)
  have g11 := inner_self_eq_of_unit hb (hr (r 1) ⟨1, rfl⟩)
  have g22 := inner_self_eq_of_unit hc (hr (r 2) ⟨2, rfl⟩)
  have g33 := inner_self_eq_of_unit he (hr (r 3) ⟨3, rfl⟩)
  have g01 := gab.trans r01.symm
  have g12 := gbc.trans r12.symm
  have g23 := gce.trans r23.symm
  have g02 := gac.trans r02.symm
  have g03 := gae.trans r03.symm
  have g13 := gbe.trans r13.symm
  refine orthogonallyConjugate_of_gram hD.unit hD.span ![a, b, c, e]
    (by rw [range_vec_four, hset]) r hr ?_
  intro i j
  fin_cases i <;> fin_cases j
  exacts [g00, g01, g02, g03, inner_swap_eq g01, g11, g12, g13,
    inner_swap_eq g02, inner_swap_eq g12, g22, g23,
    inner_swap_eq g03, inner_swap_eq g13, inner_swap_eq g23, g33]

/-- **The golden case.** A simple frame of rank at least three with an edge of angle `π / 5`
    generates a group orthogonally conjugate to the reflection group `H_3` or `H_4`. -/
theorem goldenFrame_conjugate {d : ℕ} (hd : 3 ≤ d) (D : Set (EuclideanVec d)) (hD : SimpleFrame D)
    (hedge : ∀ u ∈ D, ∀ v ∈ D, u ≠ v →
      ⟪u, v⟫_ℝ = 0 ∨ ⟪u, v⟫_ℝ = -(1 / 2) ∨ ⟪u, v⟫_ℝ = -(Real.sqrt 2 / 2) ∨
        ⟪u, v⟫_ℝ = -((1 + Real.sqrt 5) / 4))
    (hgold : ∃ u ∈ D, ∃ v ∈ D, u ≠ v ∧ ⟪u, v⟫_ℝ = -((1 + Real.sqrt 5) / 4)) :
    (∃ h3 : d = 3, OrthogonallyConjugate (h3 ▸ reflectionSubgroup D hD.unit) H3ReflectionGroup) ∨
    (∃ h4 : d = 4, OrthogonallyConjugate (h4 ▸ reflectionSubgroup D hD.unit) H4ReflectionGroup) := by
  have hcase : ∀ u ∈ D, ∀ v ∈ D, u ≠ v →
      ⟪u, v⟫_ℝ = 0 ∨ ⟪u, v⟫_ℝ = -(1 / 2) ∨ ⟪u, v⟫_ℝ ≤ -(7 / 10) :=
    fun _ hu _ hv huv => frame_edge_cases hedge hu hv huv
  obtain ⟨a, ha, b, hb, c, hc, hac, hbc, gab, gbc, gac⟩ := hD.exists_golden_path hd hcase hgold
  have gab' := golden_edge_le gab
  by_cases h3 : ({a, b, c} : Set (EuclideanVec d)) = D
  · left
    have hle := hD.dim_le ![a, b, c] (by rw [range_vec_three, h3])
    obtain rfl : d = 3 := by omega
    exact ⟨rfl, conjugate_H3_of_path hD h3 gab gbc gac⟩
  right
  obtain ⟨p, hp, e, he, heA, hpe⟩ := hD.touch {a, b, c}
    (Set.insert_subset ha (Set.insert_subset hb (Set.singleton_subset_iff.mpr hc)))
    ⟨a, Or.inl rfl⟩ h3
  have hae : a ≠ e := fun h => heA (Or.inl h.symm)
  have hbe : b ≠ e := fun h => heA (Or.inr (Or.inl h.symm))
  have hce : c ≠ e := fun h => heA (Or.inr (Or.inr h.symm))
  have htouch : ⟪a, e⟫_ℝ ≠ 0 ∨ ⟪b, e⟫_ℝ ≠ 0 ∨ ⟪c, e⟫_ℝ ≠ 0 := by
    have hp' : p = a ∨ p = b ∨ p = c := hp
    rcases hp' with h | h | h
    exacts [Or.inl (h ▸ hpe), Or.inr (Or.inl (h ▸ hpe)), Or.inr (Or.inr (h ▸ hpe))]
  obtain ⟨gae, gbe, gce⟩ :=
    hD.golden_fourth hcase ha hb hc he hac hae hbe hce gab' gbc htouch
  have h4 : ({a, b, c, e} : Set (EuclideanVec d)) = D := by
    by_contra h4
    obtain ⟨q, hq, f, hf, hfA, hqf⟩ := hD.touch {a, b, c, e}
      (Set.insert_subset ha (Set.insert_subset hb
        (Set.insert_subset hc (Set.singleton_subset_iff.mpr he)))) ⟨a, Or.inl rfl⟩ h4
    have haf : a ≠ f := fun h => hfA (Or.inl h.symm)
    have hbf : b ≠ f := fun h => hfA (Or.inr (Or.inl h.symm))
    have hcf : c ≠ f := fun h => hfA (Or.inr (Or.inr (Or.inl h.symm)))
    have hef : e ≠ f := fun h => hfA (Or.inr (Or.inr (Or.inr h.symm)))
    refine hD.golden_fifth hcase ha hb hc he hf hac haf hbf hcf hef gab' gbc gae gbe gce ?_
    have hq' : q = a ∨ q = b ∨ q = c ∨ q = e := hq
    rcases hq' with h | h | h | h
    exacts [Or.inl (h ▸ hqf), Or.inr (Or.inl (h ▸ hqf)), Or.inr (Or.inr (Or.inl (h ▸ hqf))),
      Or.inr (Or.inr (Or.inr (h ▸ hqf)))]
  have hle := hD.dim_le ![a, b, c, e] (by rw [range_vec_four, h4])
  have hge := four_le_of_golden_path (hD.unit a ha) (hD.unit b hb) (hD.unit c hc) (hD.unit e he)
    gab gbc gce gac gae gbe
  obtain rfl : d = 4 := by omega
  exact ⟨rfl, conjugate_H4_of_path hD h4 gab gbc gce gac gae gbe⟩

end PolyhedralBilliards
end
