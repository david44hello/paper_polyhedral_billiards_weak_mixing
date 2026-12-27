-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.UniformBilliards
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Corollaries 5.5 and 1.4: Multi-Particle Joint Uniform Distribution and Container Filling

1. Generalizes the Hilbert–Schmidt operator `hsOp` of `HaarCocycle.lean` to two distinct
   probability spaces `(X₁, μ₁)` and `(X₂, μ₂)` (`hsOp2 : Lp ℂ 2 (μ₁.prod μ₂) →L (Lp ℂ 2 μ₂ →L Lp ℂ 2 μ₁)`),
   proving compactness, injectivity, and the spectral intertwining lemma on product flows.
2. Defines the `k`-fold product flow `prodPi Φ k` on `(Fin k → X, Measure.pi fun _ => μ)` and proves
   by induction on `k` that for every bounded polytope `Q`:
   - `(Φ_Q.prodPi k).eigenspace lam = ⊥` for all `lam ≠ 0`;
   - every `K ∈ (Φ_Q.prodPi k).eigenspace 0` lies in the velocity-only subspace `VelOnlySubspace Q k`.
3. Deduces **Corollary 5.5** (`corollary_5_5_several_particles`): for every `k ≥ 1`, for almost every
   choice of `k` initial states, the positions `(x₁(t), ..., x_k(t))` of `k` noninteracting billiard
   particles in `Q` are jointly uniformly distributed in `Q^k` for all continuous `φ ∈ C(Q^k)`
   simultaneously.
4. Deduces **Corollary 1.4** (`corollary_1_4_container_filling`): for every probability density `ρ`
   on `Q × S^{d-1}` w.r.t. `billiardMeasure Q`, there is a single measurable density-one set
   `J ⊆ [0, ∞)` such that for **every** measurable set `A ⊆ Q.carrier`,
   `m_t(A) → Vol_d(A) / Vol_d(Q)` along `t → ∞, t ∈ J`.
-/

@[expose] public section

namespace PolyhedralBilliards

open scoped BigOperators InnerProductSpace ENNReal NNReal ComplexConjugate Topology Classical
open MeasureTheory Set Metric Filter

/-! ## Section 1: Product Flows, Strong Continuity, and Two-Space Hilbert–Schmidt Operators -/

section ProductFlowAndHS

variable {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
variable {μ₁ : Measure X₁} {μ₂ : Measure X₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]

/-- Product of two measure-preserving flows on `(X₁ × X₂, μ₁.prod μ₂)`. -/
def MeasurePreservingFlow.prod (Φ₁ : MeasurePreservingFlow X₁ μ₁)
    (Φ₂ : MeasurePreservingFlow X₂ μ₂) :
    MeasurePreservingFlow (X₁ × X₂) (μ₁.prod μ₂) where
  flow t p := (Φ₁.flow t p.1, Φ₂.flow t p.2)
  measurable_flow t := (Φ₁.measurable_flow t).prodMap (Φ₂.measurable_flow t)
  measurePreserving t := (Φ₁.measurePreserving t).prod (Φ₂.measurePreserving t)
  flow_zero p := Prod.ext (Φ₁.flow_zero p.1) (Φ₂.flow_zero p.2)
  flow_add s t := by
    have h1 := Measure.quasiMeasurePreserving_fst (μ := μ₁) (ν := μ₂) |>.ae (Φ₁.flow_add s t)
    have h2 := Measure.quasiMeasurePreserving_snd (μ := μ₁) (ν := μ₂) |>.ae (Φ₂.flow_add s t)
    filter_upwards [h1, h2] with p hp1 hp2
    exact Prod.ext hp1 hp2

/-- Closure of the span of measurable rectangle indicators `1_{A × B}` is all of `L²(μ₁ × μ₂)`. -/
lemma rect_span_topologicalClosure_eq_top₂ :
    (Submodule.span ℂ
      { f : Lp ℂ 2 (μ₁.prod μ₂) |
        ∃ (A : Set X₁) (B : Set X₂) (hA : MeasurableSet A) (hB : MeasurableSet B),
          f = indicatorConstLp 2 (hA.prod hB) (measure_ne_top _ _) (1 : ℂ) }).topologicalClosure = ⊤ := by
  set M : Submodule ℂ (Lp ℂ 2 (μ₁.prod μ₂)) :=
    (Submodule.span ℂ
      { f : Lp ℂ 2 (μ₁.prod μ₂) |
        ∃ (A : Set X₁) (B : Set X₂) (hA : MeasurableSet A) (hB : MeasurableSet B),
          f = indicatorConstLp 2 (hA.prod hB) (measure_ne_top _ _) (1 : ℂ) }).topologicalClosure
  have hM_closed : IsClosed (M : Set (Lp ℂ 2 (μ₁.prod μ₂))) :=
    Submodule.isClosed_topologicalClosure _
  -- Step 1: Every measurable set `E` has `1_E ∈ M` by Dynkin's `π-λ` theorem (`MeasurableSpace.induction_on_inter`).
  have hRects : IsPiSystem { s : Set (X₁ × X₂) | ∃ A B, MeasurableSet A ∧ MeasurableSet B ∧ s = A ×ˢ B } := by
    rintro _ ⟨A₁, B₁, hA₁, hB₁, rfl⟩ _ ⟨A₂, B₂, hA₂, hB₂, rfl⟩ _
    exact ⟨A₁ ∩ A₂, B₁ ∩ B₂, hA₁.inter hA₂, hB₁.inter hB₂, Set.prod_inter_prod⟩
  have hgen : (inferInstance : MeasurableSpace (X₁ × X₂)) =
      MeasurableSpace.generateFrom { s : Set (X₁ × X₂) | ∃ A B, MeasurableSet A ∧ MeasurableSet B ∧ s = A ×ˢ B } := by
    have hC : IsCountablySpanning { s : Set X₁ | MeasurableSet s } :=
      ⟨fun _ => Set.univ, fun _ => MeasurableSet.univ, Set.iUnion_const Set.univ⟩
    have hD : IsCountablySpanning { t : Set X₂ | MeasurableSet t } :=
      ⟨fun _ => Set.univ, fun _ => MeasurableSet.univ, Set.iUnion_const Set.univ⟩
    have h1 := generateFrom_prod_eq hC hD
    rw [MeasurableSpace.generateFrom_measurableSet, MeasurableSpace.generateFrom_measurableSet] at h1
    refine h1.trans ?_
    congr 1
    ext s
    constructor
    · rintro ⟨A, hA, B, hB, rfl⟩; exact ⟨A, B, hA, hB, rfl⟩
    · rintro ⟨A, B, hA, hB, rfl⟩; exact ⟨A, hA, B, hB, rfl⟩
  have hind_mem : ∀ (E : Set (X₁ × X₂)) (hE : MeasurableSet E),
      indicatorConstLp 2 hE (measure_ne_top _ _) (1 : ℂ) ∈ M := by
    intro E hE
    refine MeasurableSpace.induction_on_inter hgen hRects ?_ ?_ ?_ ?_ E hE
    · convert M.zero_mem
      apply Lp.ext
      filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := μ₁.prod μ₂) (hs := MeasurableSet.empty)
          (hμs := measure_ne_top _ _) (c := (1 : ℂ)), Lp.coeFn_zero ℂ 2 (μ₁.prod μ₂)] with p h1 h2
      simp [h1, h2]
    · rintro _ ⟨A, B, hA, hB, rfl⟩
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨A, B, hA, hB, rfl⟩)
    · intro s hs hmem
      have huniv : indicatorConstLp 2 MeasurableSet.univ (measure_ne_top (μ₁.prod μ₂) _) (1 : ℂ) ∈ M := by
        have h1 : (Set.univ : Set (X₁ × X₂)) = Set.univ ×ˢ Set.univ := Set.univ_prod_univ.symm
        have hmem' : indicatorConstLp 2 (MeasurableSet.univ.prod MeasurableSet.univ)
            (measure_ne_top (μ₁.prod μ₂) _) (1 : ℂ) ∈ M :=
          Submodule.le_topologicalClosure _
            (Submodule.subset_span ⟨Set.univ, Set.univ, MeasurableSet.univ, MeasurableSet.univ, rfl⟩)
        convert hmem' using 1
        apply Lp.ext
        filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := μ₁.prod μ₂) (hs := MeasurableSet.univ)
            (hμs := measure_ne_top _ _) (c := (1 : ℂ)),
          indicatorConstLp_coeFn (p := 2) (μ := μ₁.prod μ₂) (hs := MeasurableSet.univ.prod MeasurableSet.univ)
            (hμs := measure_ne_top _ _) (c := (1 : ℂ))] with p h1 h2
        simp [h1, h2]
      have hsub : indicatorConstLp 2 hs.compl (measure_ne_top (μ₁.prod μ₂) _) (1 : ℂ) =
          indicatorConstLp 2 MeasurableSet.univ (measure_ne_top (μ₁.prod μ₂) _) (1 : ℂ) -
          indicatorConstLp 2 hs (measure_ne_top (μ₁.prod μ₂) _) (1 : ℂ) := by
        apply Lp.ext
        filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := μ₁.prod μ₂) (hs := hs.compl)
            (hμs := measure_ne_top _ _) (c := (1 : ℂ)),
          Lp.coeFn_sub (indicatorConstLp 2 MeasurableSet.univ (measure_ne_top _ _) (1 : ℂ))
            (indicatorConstLp 2 hs (measure_ne_top _ _) (1 : ℂ)),
          indicatorConstLp_coeFn (p := 2) (μ := μ₁.prod μ₂) (hs := MeasurableSet.univ)
            (hμs := measure_ne_top _ _) (c := (1 : ℂ)),
          indicatorConstLp_coeFn (p := 2) (μ := μ₁.prod μ₂) (hs := hs)
            (hμs := measure_ne_top _ _) (c := (1 : ℂ))] with p h1 h2 h3 h4
        rw [h1, h2, Pi.sub_apply, h3, h4]
        by_cases hp : p ∈ s <;> simp [hp]
      rw [hsub]; exact M.sub_mem huniv hmem
    · intro f hdisj hfm hmem
      have hsum_mem : ∀ N : ℕ,
          (∑ k ∈ Finset.range N, indicatorConstLp 2 (hfm k) (measure_ne_top _ _) (1 : ℂ)) ∈ M :=
        fun N => M.sum_mem fun k _ => hmem k
      -- Partial sums converge in `L²` to `1_{⋃ k, f k}` by Dominated Convergence!
      have htend : Tendsto (fun N : ℕ =>
          ∑ k ∈ Finset.range N, indicatorConstLp 2 (hfm k) (measure_ne_top (μ₁.prod μ₂) _) (1 : ℂ))
          atTop (𝓝 (indicatorConstLp 2 (MeasurableSet.iUnion hfm) (measure_ne_top (μ₁.prod μ₂) _) (1 : ℂ))) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        -- `‖1_{⋃_{k≥N} f k}‖_{L²} = (μ (⋃_{k≥N} f k))^{1/2} → 0`!
        have htail_zero : Tendsto (fun N : ℕ => (μ₁.prod μ₂) (⋃ k ≥ N, f k)) atTop (𝓝 0) := by
          have hanti : Antitone (fun N : ℕ => ⋃ k ≥ N, f k) := fun a b hab p hp => by
            rcases Set.mem_iUnion₂.mp hp with ⟨k, hkb, hpk⟩
            exact Set.mem_iUnion₂.mpr ⟨k, le_trans hab hkb, hpk⟩
          have hinter : (⋂ N : ℕ, ⋃ k ≥ N, f k) = ∅ := by
            ext p
            simp only [Set.mem_iInter, Set.mem_iUnion, Set.mem_empty_iff_false, iff_false, not_forall, not_exists]
            by_cases hex : ∃ k, p ∈ f k
            · obtain ⟨k₀, hk₀⟩ := hex
              refine ⟨k₀ + 1, fun k hk hpk => ?_⟩
              exact Set.disjoint_left.mp (hdisj (show k₀ ≠ k by omega)) hk₀ hpk
            · push Not at hex
              exact ⟨0, fun k _ => hex k⟩
          have ht : Tendsto (fun N : ℕ => (μ₁.prod μ₂) (⋃ k ≥ N, f k)) atTop
              (𝓝 ((μ₁.prod μ₂) (⋂ N : ℕ, ⋃ k ≥ N, f k))) :=
            tendsto_measure_iInter_atTop (μ := μ₁.prod μ₂)
              (fun N => (MeasurableSet.biUnion (Set.to_countable _) fun k _ => hfm k).nullMeasurableSet)
              hanti ⟨0, measure_ne_top (μ₁.prod μ₂) _⟩
          rwa [hinter, measure_empty] at ht
        have hε2 : (0 : ℝ≥0∞) < ENNReal.ofReal (ε ^ 2) := ENNReal.ofReal_pos.mpr (sq_pos_of_pos hε)
        filter_upwards [htail_zero.eventually (gt_mem_nhds hε2)] with N hN
        have hdiff_eq : indicatorConstLp 2 (MeasurableSet.iUnion hfm) (measure_ne_top (μ₁.prod μ₂) _) (1 : ℂ) -
            (∑ k ∈ Finset.range N, indicatorConstLp 2 (hfm k) (measure_ne_top (μ₁.prod μ₂) _) (1 : ℂ)) =
            indicatorConstLp 2 (MeasurableSet.biUnion (Set.to_countable _) fun k (_ : k ≥ N) => hfm k)
              (measure_ne_top (μ₁.prod μ₂) _) (1 : ℂ) := by
          apply Lp.ext
          have hcoe_sum : ((∑ k ∈ Finset.range N, indicatorConstLp 2 (hfm k) (measure_ne_top (μ₁.prod μ₂) _) (1 : ℂ) :
              Lp ℂ 2 (μ₁.prod μ₂)) : X₁ × X₂ → ℂ) =ᵐ[μ₁.prod μ₂]
              fun p => ∑ k ∈ Finset.range N, (f k).indicator (fun _ => (1 : ℂ)) p := by
            have h1_all : ∀ M : ℕ, ((∑ k ∈ Finset.range M, indicatorConstLp 2 (hfm k) (measure_ne_top (μ₁.prod μ₂) _) (1 : ℂ) :
                Lp ℂ 2 (μ₁.prod μ₂)) : X₁ × X₂ → ℂ) =ᵐ[μ₁.prod μ₂]
                ∑ k ∈ Finset.range M, ((indicatorConstLp 2 (hfm k) (measure_ne_top (μ₁.prod μ₂) _) (1 : ℂ) :
                  Lp ℂ 2 (μ₁.prod μ₂)) : X₁ × X₂ → ℂ) := fun M => by
              induction M with
              | zero => simpa using Lp.coeFn_zero ℂ 2 (μ₁.prod μ₂)
              | succ n ih =>
                rw [Finset.sum_range_succ, Finset.sum_range_succ]
                filter_upwards [Lp.coeFn_add
                  (∑ k ∈ Finset.range n, indicatorConstLp 2 (hfm k) (measure_ne_top (μ₁.prod μ₂) _) (1 : ℂ))
                  (indicatorConstLp 2 (hfm n) (measure_ne_top (μ₁.prod μ₂) _) (1 : ℂ)), ih] with p hp1 hp2
                rw [hp1, Pi.add_apply, Pi.add_apply, hp2]
            have h1 := h1_all N
            have h2 : ∀ᵐ p ∂(μ₁.prod μ₂), ∀ k ∈ Finset.range N,
                (indicatorConstLp 2 (hfm k) (measure_ne_top _ _) (1 : ℂ) : X₁ × X₂ → ℂ) p =
                  (f k).indicator (fun _ => (1 : ℂ)) p :=
              (ae_ball_iff (Finset.countable_toSet _)).mpr fun k _ =>
                indicatorConstLp_coeFn (p := 2) (μ := μ₁.prod μ₂) (hs := hfm k) (hμs := measure_ne_top _ _) (c := (1 : ℂ))
            filter_upwards [h1, h2] with p hp1 hp2
            rw [hp1, Finset.sum_apply]
            exact Finset.sum_congr rfl fun k hk => hp2 k hk
          filter_upwards [Lp.coeFn_sub
              (indicatorConstLp 2 (MeasurableSet.iUnion hfm) (measure_ne_top (μ₁.prod μ₂) _) (1 : ℂ))
              (∑ k ∈ Finset.range N, indicatorConstLp 2 (hfm k) (measure_ne_top (μ₁.prod μ₂) _) (1 : ℂ)),
            indicatorConstLp_coeFn (p := 2) (μ := μ₁.prod μ₂) (hs := MeasurableSet.iUnion hfm)
              (hμs := measure_ne_top (μ₁.prod μ₂) _) (c := (1 : ℂ)),
            hcoe_sum,
            indicatorConstLp_coeFn (p := 2) (μ := μ₁.prod μ₂)
              (hs := MeasurableSet.biUnion (Set.to_countable _) fun k (_ : k ≥ N) => hfm k)
              (hμs := measure_ne_top (μ₁.prod μ₂) _) (c := (1 : ℂ))] with p h1 h2 h3 h4
          rw [h1, Pi.sub_apply, h2, h3, h4]
          by_cases hex : ∃ k, p ∈ f k
          · obtain ⟨k₀, hk₀⟩ := hex
            have huniq : ∀ k, p ∈ f k ↔ k = k₀ := fun k =>
              ⟨fun hk => by_contra fun hne => Set.disjoint_left.mp (hdisj hne) hk hk₀, fun h => h ▸ hk₀⟩
            have hmemU : p ∈ ⋃ k, f k := Set.mem_iUnion.mpr ⟨k₀, hk₀⟩
            rw [Set.indicator_of_mem hmemU]
            by_cases hklt : k₀ < N
            · have hsum1 : ∑ k ∈ Finset.range N, (f k).indicator (fun _ => (1 : ℂ)) p = 1 := by
                rw [Finset.sum_eq_single k₀]
                · simp [hk₀]
                · intro k _ hne; simp [Set.indicator_of_notMem (mt (huniq k).mp hne)]
                · intro hnot; exact absurd (Finset.mem_range.mpr hklt) hnot
              have hnot_tail : p ∉ ⋃ k ≥ N, f k := by
                simp only [Set.mem_iUnion, not_exists]
                intro k hk hpk
                have := (huniq k).mp hpk; omega
              rw [hsum1, sub_self, Set.indicator_of_notMem hnot_tail]
            · have hkge : k₀ ≥ N := Nat.le_of_not_lt hklt
              have hsum0 : ∑ k ∈ Finset.range N, (f k).indicator (fun _ => (1 : ℂ)) p = 0 := by
                refine Finset.sum_eq_zero fun k hk => ?_
                have hne : k ≠ k₀ := by have := Finset.mem_range.mp hk; omega
                simp [Set.indicator_of_notMem (mt (huniq k).mp hne)]
              have hmem_tail : p ∈ ⋃ k ≥ N, f k := Set.mem_iUnion₂.mpr ⟨k₀, hkge, hk₀⟩
              rw [hsum0, sub_zero, Set.indicator_of_mem hmem_tail]
          · push Not at hex
            have h1' : p ∉ ⋃ k, f k := by simp [hex]
            have h2' : p ∉ ⋃ k ≥ N, f k := by simp [hex]
            have hsum0 : ∑ k ∈ Finset.range N, (f k).indicator (fun _ => (1 : ℂ)) p = 0 :=
              Finset.sum_eq_zero fun k _ => by simp [Set.indicator_of_notMem (hex k)]
            rw [Set.indicator_of_notMem h1', hsum0, sub_zero, Set.indicator_of_notMem h2']
        rw [dist_comm, dist_eq_norm, hdiff_eq, norm_indicatorConstLp (by norm_num) (by norm_num)]
        simp only [norm_one, mul_one]
        have hlt : ((μ₁.prod μ₂) (⋃ k ≥ N, f k)).toReal < ε ^ 2 := by
          have := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hN
          rwa [ENNReal.toReal_ofReal (sq_nonneg ε)] at this
        have hpow : ((μ₁.prod μ₂) (⋃ k ≥ N, f k)).toReal ^ (1 / 2 : ℝ) < ε := by
          rw [← Real.sqrt_eq_rpow]
          exact Real.sqrt_lt' hε |>.mpr hlt
        simpa [measureReal_def] using hpow
      exact hM_closed.mem_of_tendsto htend (Eventually.of_forall hsum_mem)
  -- Step 2: Every simple function is a finite linear combination of `1_E`, hence in `M`; simple functions are dense in `L²`!
  rw [eq_top_iff]
  intro f _
  have hdense_M : Dense (M : Set (Lp ℂ 2 (μ₁.prod μ₂))) := by
    have hdense := Lp.simpleFunc.dense (p := 2) (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (E := ℂ) (μ := μ₁.prod μ₂)
    refine hdense.mono ?_
    intro g hg
    -- Every `g ∈ Lp.simpleFunc ℂ 2 (μ₁.prod μ₂)` is a linear combination of `indicatorConstLp`!
    refine Lp.simpleFunc.induction (p := 2) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
      (P := fun x : Lp.simpleFunc ℂ 2 (μ₁.prod μ₂) => (x : Lp ℂ 2 (μ₁.prod μ₂)) ∈ M) ?_ ?_ (⟨g, hg⟩ : Lp.simpleFunc ℂ 2 (μ₁.prod μ₂))
    · intro c E hE _
      change indicatorConstLp 2 hE (measure_ne_top (μ₁.prod μ₂) _) c ∈ M
      have hsm : indicatorConstLp 2 hE (measure_ne_top (μ₁.prod μ₂) _) c =
          c • indicatorConstLp 2 hE (measure_ne_top (μ₁.prod μ₂) _) (1 : ℂ) := by
        apply Lp.ext
        filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := μ₁.prod μ₂) (hs := hE) (hμs := measure_ne_top (μ₁.prod μ₂) _) (c := c),
          Lp.coeFn_smul c (indicatorConstLp 2 hE (measure_ne_top (μ₁.prod μ₂) _) (1 : ℂ)),
          indicatorConstLp_coeFn (p := 2) (μ := μ₁.prod μ₂) (hs := hE) (hμs := measure_ne_top (μ₁.prod μ₂) _) (c := (1 : ℂ))] with p h1 h2 h3
        rw [h1, h2, Pi.smul_apply, h3]
        by_cases hp : p ∈ E <;> simp [hp]
      rw [hsm]; exact M.smul_mem c (hind_mem E hE)
    · intro _ _ _ _ _ hf hg
      exact M.add_mem hf hg
  change f ∈ (M : Set _)
  rw [← hM_closed.closure_eq, hdense_M.closure_eq]
  exact Set.mem_univ f

private lemma L2_norm_sq_eq_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : Lp ℂ 2 μ) : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have h1 : ((‖f‖ ^ 2 : ℝ) : ℂ) = ⟪f, f⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) f, Complex.ofReal_pow]; rfl
  have h2 : ⟪f, f⟫_ℂ = ((∫ x, ‖f x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [L2.inner_def]
    calc ∫ x, ⟪f x, f x⟫_ℂ ∂μ
        = ∫ x, ((‖f x‖ ^ 2 : ℝ) : ℂ) ∂μ := by
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          dsimp only
          rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (f x), Complex.ofReal_pow]; rfl
      _ = ((∫ x, ‖f x‖ ^ 2 ∂μ : ℝ) : ℂ) := integral_ofReal
  exact Complex.ofReal_injective (h1.trans h2)

private lemma L2_norm_sq_eq_integral_real {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : Lp ℝ 2 μ) : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun x => real_inner_self_eq_norm_sq (f x))

/-- Product of two strongly continuous Koopman flows is strongly continuous. -/
theorem StronglyContinuousKoopman.prod {Φ₁ : MeasurePreservingFlow X₁ μ₁}
    {Φ₂ : MeasurePreservingFlow X₂ μ₂}
    (h₁ : Φ₁.StronglyContinuousKoopman) (h₂ : Φ₂.StronglyContinuousKoopman) :
    (Φ₁.prod Φ₂).StronglyContinuousKoopman := by
  let Φ := Φ₁.prod Φ₂
  -- Set `C := { f : L²(μ₁ × μ₂) | Continuous (fun t => Φ.koopmanOp t f) }` is a closed submodule!
  let C : Submodule ℂ (Lp ℂ 2 (μ₁.prod μ₂)) :=
    { carrier := { f | Continuous (fun t : ℝ => Φ.koopmanOp t f) }
      zero_mem' := by simp [continuous_const]
      add_mem' := fun {a b} ha hb => by
        show Continuous (fun t : ℝ => Φ.koopmanOp t (a + b))
        simp_rw [map_add]
        exact ha.add hb
      smul_mem' := fun c {a} ha => by
        show Continuous (fun t : ℝ => Φ.koopmanOp t (c • a))
        simp_rw [map_smul]
        exact ha.const_smul c }
  have hC_closed : IsClosed (C : Set (Lp ℂ 2 (μ₁.prod μ₂))) := by
    rw [← isSeqClosed_iff_isClosed]
    intro u f hu hlim
    show Continuous (fun t : ℝ => Φ.koopmanOp t f)
    rw [continuous_iff_continuousAt]
    intro t₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hlim (ε / 3) (by positivity))
    have hcontN := Metric.continuousAt_iff.mp ((hu N).continuousAt (x := t₀)) (ε / 3) (by positivity)
    obtain ⟨δ, hδ, hball⟩ := hcontN
    refine ⟨δ, hδ, fun t ht => ?_⟩
    have h1 : dist (Φ.koopmanOp t f) (Φ.koopmanOp t (u N)) < ε / 3 := by
      rw [dist_eq_norm, ← map_sub]
      change ‖Φ.koopmanIsometry t (f - u N)‖ < ε / 3
      rw [(Φ.koopmanIsometry t).norm_map, ← dist_eq_norm, dist_comm]
      exact hN N le_rfl
    have h2 : dist (Φ.koopmanOp t (u N)) (Φ.koopmanOp t₀ (u N)) < ε / 3 := hball ht
    have h3 : dist (Φ.koopmanOp t₀ (u N)) (Φ.koopmanOp t₀ f) < ε / 3 := by
      rw [dist_eq_norm, ← map_sub]
      change ‖Φ.koopmanIsometry t₀ (u N - f)‖ < ε / 3
      rw [(Φ.koopmanIsometry t₀).norm_map, ← dist_eq_norm]
      exact hN N le_rfl
    exact lt_of_le_of_lt (dist_triangle4 _ _ _ _) (by linarith)
  -- Check that every rectangle indicator `1_{A × B}` lies in `C`!
  have hrect : ∀ (A : Set X₁) (B : Set X₂) (hA : MeasurableSet A) (hB : MeasurableSet B),
      indicatorConstLp 2 (hA.prod hB) (measure_ne_top _ _) (1 : ℂ) ∈ C := by
    intro A B hA hB
    set fA : Lp ℂ 2 μ₁ := indicatorConstLp 2 hA (measure_ne_top _ _) (1 : ℂ)
    set fB : Lp ℂ 2 μ₂ := indicatorConstLp 2 hB (measure_ne_top _ _) (1 : ℂ)
    set fAB : Lp ℂ 2 (μ₁.prod μ₂) := indicatorConstLp 2 (hA.prod hB) (measure_ne_top _ _) (1 : ℂ)
    -- For any `s t : ℝ`, `‖U_t fAB - U_s fAB‖ ≤ ‖U_t fA - U_s fA‖ * ‖fB‖ + ‖fA‖ * ‖U_t fB - U_s fB‖`!
    show Continuous (fun t : ℝ => Φ.koopmanOp t fAB)
    rw [continuous_iff_continuousAt]
    intro t₀
    have hnorm_bound : ∀ t : ℝ, ‖Φ.koopmanOp t fAB - Φ.koopmanOp t₀ fAB‖ ≤
        ‖Φ₁.koopmanOp t fA - Φ₁.koopmanOp t₀ fA‖ * ‖fB‖ +
        ‖fA‖ * ‖Φ₂.koopmanOp t fB - Φ₂.koopmanOp t₀ fB‖ := by
      intro t
      -- Notice `((U_t fAB - U_{t₀} fAB) (x, y)) = (U_t fA x - U_{t₀} fA x) * U_t fB y + U_{t₀} fA x * (U_t fB y - U_{t₀} fB y)` a.e.!
      -- Use `L²` norm of product of independent functions `‖g₁ ⊗ g₂‖_{L²(μ₁ × μ₂)} = ‖g₁‖_{L²(μ₁)} * ‖g₂‖_{L²(μ₂)}`!
      have hprod_norm : ∀ (g₁ : Lp ℂ 2 μ₁) (g₂ : Lp ℂ 2 μ₂),
          ∃ g : Lp ℂ 2 (μ₁.prod μ₂),
            (g : X₁ × X₂ → ℂ) =ᵐ[μ₁.prod μ₂] (fun p => g₁ p.1 * g₂ p.2) ∧
            ‖g‖ = ‖g₁‖ * ‖g₂‖ := by
        intro g₁ g₂
        have hm : AEStronglyMeasurable (fun p : X₁ × X₂ => g₁ p.1 * g₂ p.2) (μ₁.prod μ₂) :=
          ((Lp.aestronglyMeasurable g₁).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
            ((Lp.aestronglyMeasurable g₂).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
        have hsq_int : Integrable (fun p : X₁ × X₂ => ‖g₁ p.1‖ ^ 2 * ‖g₂ p.2‖ ^ 2) (μ₁.prod μ₂) :=
          ((Lp.memLp g₁).norm.integrable_sq).mul_prod ((Lp.memLp g₂).norm.integrable_sq)
        have hmem : MemLp (fun p : X₁ × X₂ => g₁ p.1 * g₂ p.2) 2 (μ₁.prod μ₂) := by
          rw [memLp_two_iff_integrable_sq_norm hm]
          exact hsq_int.congr (Eventually.of_forall fun p => by dsimp only; rw [norm_mul, mul_pow])
        refine ⟨hmem.toLp _, hmem.coeFn_toLp, ?_⟩
        have hsq : ‖hmem.toLp _‖ ^ 2 = (‖g₁‖ * ‖g₂‖) ^ 2 := by
          rw [L2_norm_sq_eq_integral, mul_pow, L2_norm_sq_eq_integral, L2_norm_sq_eq_integral,
            ← integral_prod_mul (f := fun x => ‖g₁ x‖ ^ 2) (g := fun y => ‖g₂ y‖ ^ 2)]
          refine integral_congr_ae ?_
          filter_upwards [hmem.coeFn_toLp] with p hp
          rw [hp, norm_mul, mul_pow]
        have h12 : 0 ≤ ‖g₁‖ * ‖g₂‖ := mul_nonneg (norm_nonneg g₁) (norm_nonneg g₂)
        nlinarith [norm_nonneg (hmem.toLp _), h12]
      obtain ⟨T₁, hT₁_ae, hT₁_norm⟩ := hprod_norm (Φ₁.koopmanOp t fA - Φ₁.koopmanOp t₀ fA) (Φ₂.koopmanOp t fB)
      obtain ⟨T₂, hT₂_ae, hT₂_norm⟩ := hprod_norm (Φ₁.koopmanOp t₀ fA) (Φ₂.koopmanOp t fB - Φ₂.koopmanOp t₀ fB)
      have heq_diff : Φ.koopmanOp t fAB - Φ.koopmanOp t₀ fAB = T₁ + T₂ := by
        apply Lp.ext
        have hAB_t : (Φ.koopmanOp t fAB : X₁ × X₂ → ℂ) =ᵐ[μ₁.prod μ₂]
            fun p => (Φ₁.koopmanOp t fA) p.1 * (Φ₂.koopmanOp t fB) p.2 := by
          filter_upwards [coeFn_koopmanOp Φ t fAB,
            (Φ.measurePreserving t).quasiMeasurePreserving.ae
              (indicatorConstLp_coeFn (p := 2) (μ := μ₁.prod μ₂) (hs := hA.prod hB) (hμs := measure_ne_top _ _) (c := (1 : ℂ))),
            Measure.quasiMeasurePreserving_fst.ae (coeFn_koopmanOp Φ₁ t fA),
            Measure.quasiMeasurePreserving_fst.ae ((Φ₁.measurePreserving t).quasiMeasurePreserving.ae
              (indicatorConstLp_coeFn (p := 2) (μ := μ₁) (hs := hA) (hμs := measure_ne_top _ _) (c := (1 : ℂ)))),
            Measure.quasiMeasurePreserving_snd.ae (coeFn_koopmanOp Φ₂ t fB),
            Measure.quasiMeasurePreserving_snd.ae ((Φ₂.measurePreserving t).quasiMeasurePreserving.ae
              (indicatorConstLp_coeFn (p := 2) (μ := μ₂) (hs := hB) (hμs := measure_ne_top _ _) (c := (1 : ℂ))))]
            with p h1 h2 h3 h4 h5 h6
          rw [h1, h2, h3, h4, h5, h6]
          change (A ×ˢ B).indicator (fun _ => (1 : ℂ)) (Φ₁.flow t p.1, Φ₂.flow t p.2) =
            A.indicator (fun _ => (1 : ℂ)) (Φ₁.flow t p.1) * B.indicator (fun _ => (1 : ℂ)) (Φ₂.flow t p.2)
          by_cases h1' : Φ₁.flow t p.1 ∈ A <;> by_cases h2' : Φ₂.flow t p.2 ∈ B <;> simp [Set.mem_prod, h1', h2']
        have hAB_t0 : (Φ.koopmanOp t₀ fAB : X₁ × X₂ → ℂ) =ᵐ[μ₁.prod μ₂]
            fun p => (Φ₁.koopmanOp t₀ fA) p.1 * (Φ₂.koopmanOp t₀ fB) p.2 := by
          filter_upwards [coeFn_koopmanOp Φ t₀ fAB,
            (Φ.measurePreserving t₀).quasiMeasurePreserving.ae
              (indicatorConstLp_coeFn (p := 2) (μ := μ₁.prod μ₂) (hs := hA.prod hB) (hμs := measure_ne_top _ _) (c := (1 : ℂ))),
            Measure.quasiMeasurePreserving_fst.ae (coeFn_koopmanOp Φ₁ t₀ fA),
            Measure.quasiMeasurePreserving_fst.ae ((Φ₁.measurePreserving t₀).quasiMeasurePreserving.ae
              (indicatorConstLp_coeFn (p := 2) (μ := μ₁) (hs := hA) (hμs := measure_ne_top _ _) (c := (1 : ℂ)))),
            Measure.quasiMeasurePreserving_snd.ae (coeFn_koopmanOp Φ₂ t₀ fB),
            Measure.quasiMeasurePreserving_snd.ae ((Φ₂.measurePreserving t₀).quasiMeasurePreserving.ae
              (indicatorConstLp_coeFn (p := 2) (μ := μ₂) (hs := hB) (hμs := measure_ne_top _ _) (c := (1 : ℂ))))]
            with p h1 h2 h3 h4 h5 h6
          rw [h1, h2, h3, h4, h5, h6]
          change (A ×ˢ B).indicator (fun _ => (1 : ℂ)) (Φ₁.flow t₀ p.1, Φ₂.flow t₀ p.2) =
            A.indicator (fun _ => (1 : ℂ)) (Φ₁.flow t₀ p.1) * B.indicator (fun _ => (1 : ℂ)) (Φ₂.flow t₀ p.2)
          by_cases h1' : Φ₁.flow t₀ p.1 ∈ A <;> by_cases h2' : Φ₂.flow t₀ p.2 ∈ B <;> simp [Set.mem_prod, h1', h2']
        filter_upwards [Lp.coeFn_sub (Φ.koopmanOp t fAB) (Φ.koopmanOp t₀ fAB),
          Lp.coeFn_add T₁ T₂, hAB_t, hAB_t0, hT₁_ae, hT₂_ae,
          Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_sub (Φ₁.koopmanOp t fA) (Φ₁.koopmanOp t₀ fA)),
          Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_sub (Φ₂.koopmanOp t fB) (Φ₂.koopmanOp t₀ fB))]
          with p hsub hadd ht ht0 ht1 ht2 hs1 hs2
        rw [hsub, Pi.sub_apply, ht, ht0, hadd, Pi.add_apply, ht1, ht2, hs1, hs2, Pi.sub_apply, Pi.sub_apply]
        ring
      rw [heq_diff]
      have hnB : ‖Φ₂.koopmanOp t fB‖ = ‖fB‖ := (Φ₂.koopmanIsometry t).norm_map fB
      have hnA : ‖Φ₁.koopmanOp t₀ fA‖ = ‖fA‖ := (Φ₁.koopmanIsometry t₀).norm_map fA
      calc ‖T₁ + T₂‖ ≤ ‖T₁‖ + ‖T₂‖ := norm_add_le T₁ T₂
        _ = ‖Φ₁.koopmanOp t fA - Φ₁.koopmanOp t₀ fA‖ * ‖fB‖ +
            ‖fA‖ * ‖Φ₂.koopmanOp t fB - Φ₂.koopmanOp t₀ fB‖ := by rw [hT₁_norm, hT₂_norm, hnB, hnA]
    have htend0 : Tendsto (fun t : ℝ =>
        ‖Φ₁.koopmanOp t fA - Φ₁.koopmanOp t₀ fA‖ * ‖fB‖ +
        ‖fA‖ * ‖Φ₂.koopmanOp t fB - Φ₂.koopmanOp t₀ fB‖) (𝓝 t₀) (𝓝 0) := by
      have hA0 : Tendsto (fun t : ℝ => ‖Φ₁.koopmanOp t fA - Φ₁.koopmanOp t₀ fA‖) (𝓝 t₀) (𝓝 0) := by
        simpa [sub_self] using
          (((h₁ fA).continuousAt (x := t₀)).sub (continuousAt_const (y := Φ₁.koopmanOp t₀ fA))).norm.tendsto
      have hB0 : Tendsto (fun t : ℝ => ‖Φ₂.koopmanOp t fB - Φ₂.koopmanOp t₀ fB‖) (𝓝 t₀) (𝓝 0) := by
        simpa [sub_self] using
          (((h₂ fB).continuousAt (x := t₀)).sub (continuousAt_const (y := Φ₂.koopmanOp t₀ fB))).norm.tendsto
      simpa using (hA0.mul_const ‖fB‖).add (hB0.const_mul ‖fA‖)
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhds_nhds.mp htend0 ε hε
    refine ⟨δ, hδ, fun t ht => ?_⟩
    rw [dist_eq_norm]
    have hlt := hball ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    exact lt_of_le_of_lt (hnorm_bound t) hlt
  have hle : (Submodule.span ℂ
      { f : Lp ℂ 2 (μ₁.prod μ₂) |
        ∃ (A : Set X₁) (B : Set X₂) (hA : MeasurableSet A) (hB : MeasurableSet B),
          f = indicatorConstLp 2 (hA.prod hB) (measure_ne_top _ _) (1 : ℂ) }).topologicalClosure ≤ C := by
    refine Submodule.topologicalClosure_minimal _ ?_ hC_closed
    rw [Submodule.span_le]
    rintro _ ⟨A, B, hA, hB, rfl⟩
    exact hrect A B hA hB
  rw [rect_span_topologicalClosure_eq_top₂] at hle
  intro f
  exact hle Submodule.mem_top

/-- Two-space Hilbert–Schmidt kernel function `x₁ ↦ ∫ x₂, K (x₁, x₂) * h x₂ ∂μ₂`. -/
noncomputable def hsFun2 (K : Lp ℂ 2 (μ₁.prod μ₂)) (h : Lp ℂ 2 μ₂) : X₁ → ℂ :=
  fun x₁ => ∫ x₂, K (x₁, x₂) * h x₂ ∂μ₂

lemma hsFun2_integrable_prod (K : Lp ℂ 2 (μ₁.prod μ₂)) (h : Lp ℂ 2 μ₂) :
    Integrable (fun p : X₁ × X₂ => K p * h p.2) (μ₁.prod μ₂) := by
  have h2 : MemLp (fun p : X₁ × X₂ => h p.2) 2 (μ₁.prod μ₂) :=
    (Lp.memLp h).comp_measurePreserving MeasureTheory.measurePreserving_snd
  exact (Lp.memLp K).integrable_mul h2

lemma hsFun2_memLp (K : Lp ℂ 2 (μ₁.prod μ₂)) (h : Lp ℂ 2 μ₂) :
    MemLp (hsFun2 K h) 2 μ₁ := by
  have hprod := hsFun2_integrable_prod K h
  have hmeas : AEStronglyMeasurable (hsFun2 K h) μ₁ :=
    hprod.integral_prod_left.aestronglyMeasurable
  have hsq : Integrable (fun x₁ => ‖hsFun2 K h x₁‖ ^ 2) μ₁ := by
    have hKsq : Integrable (fun p : X₁ × X₂ => ‖K p‖ ^ 2) (μ₁.prod μ₂) :=
      (Lp.memLp K).norm.integrable_sq
    have hdom : Integrable (fun x₁ => (∫ x₂, ‖K (x₁, x₂)‖ ^ 2 ∂μ₂) * ‖h‖ ^ 2) μ₁ :=
      (hKsq.integral_prod_left).mul_const (‖h‖ ^ 2)
    refine hdom.mono' (hmeas.norm.pow 2) ?_
    filter_upwards [hKsq.prod_right_ae, hprod.prod_right_ae] with x₁ hxK hxprod
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hnorm_le : ‖hsFun2 K h x₁‖ ≤ ∫ x₂, ‖K (x₁, x₂)‖ * ‖h x₂‖ ∂μ₂ := by
      calc ‖∫ x₂, K (x₁, x₂) * h x₂ ∂μ₂‖
          ≤ ∫ x₂, ‖K (x₁, x₂) * h x₂‖ ∂μ₂ := norm_integral_le_integral_norm _
        _ = ∫ x₂, ‖K (x₁, x₂)‖ * ‖h x₂‖ ∂μ₂ := by simp_rw [norm_mul]
    have hsq_h : ∫ x₂, ‖h x₂‖ ^ 2 ∂μ₂ = ‖h‖ ^ 2 := (L2_norm_sq_eq_integral h).symm
    set A := ∫ x₂, ‖K (x₁, x₂)‖ ^ 2 ∂μ₂
    set B := ∫ x₂, ‖K (x₁, x₂)‖ * ‖h x₂‖ ∂μ₂
    set C := ∫ x₂, ‖h x₂‖ ^ 2 ∂μ₂
    have hA0 : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
    have hB0 : 0 ≤ B := integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hC0 : 0 ≤ C := integral_nonneg fun _ => sq_nonneg _
    have hprod_int_x : Integrable (fun x₂ => ‖K (x₁, x₂)‖ * ‖h x₂‖) μ₂ :=
      hxprod.norm.congr (Eventually.of_forall fun x₂ => norm_mul _ _)
    have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * B + C := fun t => by
      have hnn : 0 ≤ ∫ x₂, (t * ‖K (x₁, x₂)‖ - ‖h x₂‖) ^ 2 ∂μ₂ :=
        integral_nonneg fun _ => sq_nonneg _
      have hexp : (fun x₂ => (t * ‖K (x₁, x₂)‖ - ‖h x₂‖) ^ 2) =
          fun x₂ => t ^ 2 * ‖K (x₁, x₂)‖ ^ 2 - 2 * t * (‖K (x₁, x₂)‖ * ‖h x₂‖) + ‖h x₂‖ ^ 2 := by
        ext x₂; ring
      have h12_int : Integrable (fun x₂ => t ^ 2 * ‖K (x₁, x₂)‖ ^ 2 - 2 * t * (‖K (x₁, x₂)‖ * ‖h x₂‖)) μ₂ :=
        (hxK.const_mul (t ^ 2)).sub (hprod_int_x.const_mul (2 * t))
      rw [hexp, integral_add h12_int (Lp.memLp h).norm.integrable_sq,
        integral_sub (hxK.const_mul (t ^ 2)) (hprod_int_x.const_mul (2 * t)),
        integral_const_mul, integral_const_mul] at hnn
      exact hnn
    have hB2 : B ^ 2 ≤ A * C := by
      by_cases hA_eq : A = 0
      · by_contra hgt
        push Not at hgt
        have hBpos : 0 < B := by nlinarith
        have := hquad ((C + 1) / (2 * B))
        rw [hA_eq, mul_zero, zero_sub] at this
        have hcancel : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by field_simp [hBpos.ne']
        linarith
      · have hApos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA_eq)
        have := hquad (B / A)
        have h1 : (B / A) ^ 2 * A - 2 * (B / A) * B + C = C - B ^ 2 / A := by field_simp [hApos.ne']; ring
        rw [h1] at this
        have : B ^ 2 / A ≤ C := by linarith
        exact (div_le_iff₀ hApos).mp this |> fun h => by linarith
    rw [← hsq_h]
    exact (sq_le_sq' (by linarith [norm_nonneg (hsFun2 K h x₁)]) hnorm_le).trans hB2
  exact (memLp_two_iff_integrable_sq_norm hmeas).mpr hsq

/-- Norm bound `‖hsFun2 K h‖_{L²} ≤ ‖K‖_{L²} * ‖h‖_{L²}`. -/
lemma hsFun2_norm_le (K : Lp ℂ 2 (μ₁.prod μ₂)) (h : Lp ℂ 2 μ₂) :
    ‖(hsFun2_memLp K h).toLp (hsFun2 K h)‖ ≤ ‖K‖ * ‖h‖ := by
  have hsq : ‖(hsFun2_memLp K h).toLp (hsFun2 K h)‖ ^ 2 ≤ (‖K‖ * ‖h‖) ^ 2 := by
    rw [L2_norm_sq_eq_integral, mul_pow, L2_norm_sq_eq_integral]
    have hKsq : Integrable (fun p : X₁ × X₂ => ‖K p‖ ^ 2) (μ₁.prod μ₂) := (Lp.memLp K).norm.integrable_sq
    rw [integral_prod _ hKsq, ← integral_mul_const]
    have h1 : ∫ x₁, ‖(hsFun2_memLp K h).toLp (hsFun2 K h) x₁‖ ^ 2 ∂μ₁ =
        ∫ x₁, ‖hsFun2 K h x₁‖ ^ 2 ∂μ₁ := by
      refine integral_congr_ae ?_
      filter_upwards [(hsFun2_memLp K h).coeFn_toLp] with x₁ hx₁; rw [hx₁]
    rw [h1]
    refine integral_mono_ae ((hsFun2_memLp K h).norm.integrable_sq)
      ((hKsq.integral_prod_left).mul_const (‖h‖ ^ 2)) ?_
    filter_upwards [hKsq.prod_right_ae, (hsFun2_integrable_prod K h).prod_right_ae] with x₁ hxK hxprod
    have hnorm_le : ‖hsFun2 K h x₁‖ ≤ ∫ x₂, ‖K (x₁, x₂)‖ * ‖h x₂‖ ∂μ₂ := by
      calc ‖∫ x₂, K (x₁, x₂) * h x₂ ∂μ₂‖
          ≤ ∫ x₂, ‖K (x₁, x₂) * h x₂‖ ∂μ₂ := norm_integral_le_integral_norm _
        _ = ∫ x₂, ‖K (x₁, x₂)‖ * ‖h x₂‖ ∂μ₂ := by simp_rw [norm_mul]
    have hsq_h : ∫ x₂, ‖h x₂‖ ^ 2 ∂μ₂ = ‖h‖ ^ 2 := (L2_norm_sq_eq_integral h).symm
    set A := ∫ x₂, ‖K (x₁, x₂)‖ ^ 2 ∂μ₂
    set B := ∫ x₂, ‖K (x₁, x₂)‖ * ‖h x₂‖ ∂μ₂
    set C := ∫ x₂, ‖h x₂‖ ^ 2 ∂μ₂
    have hA0 : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
    have hB0 : 0 ≤ B := integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hC0 : 0 ≤ C := integral_nonneg fun _ => sq_nonneg _
    have hprod_int_x : Integrable (fun x₂ => ‖K (x₁, x₂)‖ * ‖h x₂‖) μ₂ :=
      hxprod.norm.congr (Eventually.of_forall fun x₂ => norm_mul _ _)
    have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * B + C := fun t => by
      have hnn : 0 ≤ ∫ x₂, (t * ‖K (x₁, x₂)‖ - ‖h x₂‖) ^ 2 ∂μ₂ :=
        integral_nonneg fun _ => sq_nonneg _
      have hexp : (fun x₂ => (t * ‖K (x₁, x₂)‖ - ‖h x₂‖) ^ 2) =
          fun x₂ => t ^ 2 * ‖K (x₁, x₂)‖ ^ 2 - 2 * t * (‖K (x₁, x₂)‖ * ‖h x₂‖) + ‖h x₂‖ ^ 2 := by
        ext x₂; ring
      have h12_int : Integrable (fun x₂ => t ^ 2 * ‖K (x₁, x₂)‖ ^ 2 - 2 * t * (‖K (x₁, x₂)‖ * ‖h x₂‖)) μ₂ :=
        (hxK.const_mul (t ^ 2)).sub (hprod_int_x.const_mul (2 * t))
      rw [hexp, integral_add h12_int (Lp.memLp h).norm.integrable_sq,
        integral_sub (hxK.const_mul (t ^ 2)) (hprod_int_x.const_mul (2 * t)),
        integral_const_mul, integral_const_mul] at hnn
      exact hnn
    have hB2 : B ^ 2 ≤ A * C := by
      by_cases hA_eq : A = 0
      · by_contra hgt; push Not at hgt
        have hBpos : 0 < B := by nlinarith
        have := hquad ((C + 1) / (2 * B))
        rw [hA_eq, mul_zero, zero_sub] at this
        have hcancel : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by field_simp [hBpos.ne']
        linarith
      · have hApos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA_eq)
        have := hquad (B / A)
        have h1 : (B / A) ^ 2 * A - 2 * (B / A) * B + C = C - B ^ 2 / A := by field_simp [hApos.ne']; ring
        rw [h1] at this
        have : B ^ 2 / A ≤ C := by linarith
        exact (div_le_iff₀ hApos).mp this |> fun h => by linarith
    rw [← hsq_h]
    exact (sq_le_sq' (by linarith [norm_nonneg (hsFun2 K h x₁)]) hnorm_le).trans hB2
  have hKh : 0 ≤ ‖K‖ * ‖h‖ := mul_nonneg (norm_nonneg K) (norm_nonneg h)
  nlinarith [norm_nonneg ((hsFun2_memLp K h).toLp (hsFun2 K h)), hKh]

/-- Two-space Hilbert–Schmidt integral operator `hsOp2 K : L²(μ₂) →L[ℂ] L²(μ₁)`. -/
noncomputable def hsOp2Linear (K : Lp ℂ 2 (μ₁.prod μ₂)) : Lp ℂ 2 μ₂ →L[ℂ] Lp ℂ 2 μ₁ :=
  LinearMap.mkContinuous
    { toFun := fun h => (hsFun2_memLp K h).toLp (hsFun2 K h)
      map_add' := fun h₁ h₂ => by
        apply Lp.ext
        filter_upwards [(hsFun2_memLp K (h₁ + h₂)).coeFn_toLp,
          Lp.coeFn_add ((hsFun2_memLp K h₁).toLp _) ((hsFun2_memLp K h₂).toLp _),
          (hsFun2_memLp K h₁).coeFn_toLp, (hsFun2_memLp K h₂).coeFn_toLp,
          (hsFun2_integrable_prod K h₁).prod_right_ae,
          (hsFun2_integrable_prod K h₂).prod_right_ae] with x₁ h0 hadd h1 h2 hi1 hi2
        rw [h0, hadd, Pi.add_apply, h1, h2]
        simp only [hsFun2]
        rw [← integral_add hi1 hi2]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add h₁ h₂] with x₂ hx₂
        rw [hx₂, Pi.add_apply, mul_add]
      map_smul' := fun c h => by
        apply Lp.ext
        filter_upwards [(hsFun2_memLp K (c • h)).coeFn_toLp,
          Lp.coeFn_smul c ((hsFun2_memLp K h).toLp _),
          (hsFun2_memLp K h).coeFn_toLp] with x₁ h0 hsm h1
        rw [RingHom.id_apply, h0, hsm, Pi.smul_apply, h1, smul_eq_mul]
        simp only [hsFun2]
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c h] with x₂ hx₂
        rw [hx₂, Pi.smul_apply, smul_eq_mul]; ring }
    ‖K‖ (fun h => hsFun2_norm_le K h)

lemma coeFn_hsOp2Linear (K : Lp ℂ 2 (μ₁.prod μ₂)) (h : Lp ℂ 2 μ₂) :
    (hsOp2Linear K h : X₁ → ℂ) =ᵐ[μ₁] hsFun2 K h :=
  (hsFun2_memLp K h).coeFn_toLp

/-- `hsOp2` as a bounded linear map `K ↦ hsOp2Linear K`. -/
noncomputable def hsOp2 : Lp ℂ 2 (μ₁.prod μ₂) →L[ℂ] (Lp ℂ 2 μ₂ →L[ℂ] Lp ℂ 2 μ₁) :=
  LinearMap.mkContinuous
    { toFun := hsOp2Linear
      map_add' := fun K₁ K₂ => by
        ext h : 1; apply Lp.ext
        filter_upwards [coeFn_hsOp2Linear (K₁ + K₂) h,
          Lp.coeFn_add (hsOp2Linear K₁ h) (hsOp2Linear K₂ h),
          coeFn_hsOp2Linear K₁ h, coeFn_hsOp2Linear K₂ h,
          (hsFun2_integrable_prod K₁ h).prod_right_ae,
          (hsFun2_integrable_prod K₂ h).prod_right_ae,
          Measure.ae_ae_of_ae_prod (Lp.coeFn_add K₁ K₂)] with x₁ h0 hadd h1 h2 hi1 hi2 hk
        change (hsOp2Linear (K₁ + K₂) h : X₁ → ℂ) x₁ = ((hsOp2Linear K₁ h + hsOp2Linear K₂ h : Lp ℂ 2 μ₁) : X₁ → ℂ) x₁
        rw [h0, hadd, Pi.add_apply, h1, h2]
        simp only [hsFun2, ← integral_add hi1 hi2]
        refine integral_congr_ae ?_
        filter_upwards [hk] with x₂ hx₂
        rw [hx₂, Pi.add_apply, add_mul]
      map_smul' := fun c K => by
        ext h : 1; apply Lp.ext
        filter_upwards [coeFn_hsOp2Linear (c • K) h,
          Lp.coeFn_smul c (hsOp2Linear K h),
          coeFn_hsOp2Linear K h,
          Measure.ae_ae_of_ae_prod (Lp.coeFn_smul c K)] with x₁ h0 hsm h1 hk
        change (hsOp2Linear (c • K) h : X₁ → ℂ) x₁ = ((c • hsOp2Linear K h : Lp ℂ 2 μ₁) : X₁ → ℂ) x₁
        rw [h0, hsm, Pi.smul_apply, h1, smul_eq_mul]
        simp only [hsFun2]
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [hk] with x₂ hx₂
        rw [hx₂, Pi.smul_apply, smul_eq_mul]; ring }
    1 (fun K => by
      rw [one_mul]
      exact ContinuousLinearMap.opNorm_le_bound (hsOp2Linear K) (norm_nonneg K) (fun h => hsFun2_norm_le K h))

lemma hsOp2_rect {A : Set X₁} {B : Set X₂} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    hsOp2 (μ₁ := μ₁) (μ₂ := μ₂)
      (indicatorConstLp 2 (hA.prod hB) (measure_ne_top (μ₁.prod μ₂) _) (1 : ℂ)) =
      (innerSL ℂ (indicatorConstLp 2 hB (measure_ne_top μ₂ _) (1 : ℂ))).smulRight
        (indicatorConstLp 2 hA (measure_ne_top μ₁ _) (1 : ℂ)) := by
  ext h : 1; apply Lp.ext
  filter_upwards [coeFn_hsOp2Linear
      (indicatorConstLp 2 (hA.prod hB) (measure_ne_top (μ₁.prod μ₂) _) (1 : ℂ)) h,
    Lp.coeFn_smul (⟪indicatorConstLp 2 hB (measure_ne_top μ₂ _) (1 : ℂ), h⟫_ℂ)
      (indicatorConstLp 2 hA (measure_ne_top μ₁ _) (1 : ℂ)),
    indicatorConstLp_coeFn (p := 2) (μ := μ₁) (hs := hA) (hμs := measure_ne_top μ₁ _) (c := (1 : ℂ)),
    Measure.ae_ae_of_ae_prod (indicatorConstLp_coeFn (p := 2) (μ := μ₁.prod μ₂)
      (hs := hA.prod hB) (hμs := measure_ne_top (μ₁.prod μ₂) _) (c := (1 : ℂ)))] with x₁ h1 h2 h3 h4
  change (hsOp2Linear (indicatorConstLp 2 (hA.prod hB) (measure_ne_top (μ₁.prod μ₂) _) (1 : ℂ)) h : X₁ → ℂ) x₁ =
    ((⟪indicatorConstLp 2 hB (measure_ne_top μ₂ _) (1 : ℂ), h⟫_ℂ •
      indicatorConstLp 2 hA (measure_ne_top μ₁ _) (1 : ℂ) : Lp ℂ 2 μ₁) : X₁ → ℂ) x₁
  rw [h1, h2, Pi.smul_apply, h3]
  simp only [hsFun2, L2.inner_def, smul_eq_mul]
  have hRHS : ∫ x₂, ⟪(indicatorConstLp 2 hB (measure_ne_top μ₂ _) (1 : ℂ)) x₂, h x₂⟫_ℂ ∂μ₂ =
      ∫ x₂, B.indicator (fun _ => (1 : ℂ)) x₂ * h x₂ ∂μ₂ := by
    refine integral_congr_ae ?_
    filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := μ₂) (hs := hB)
        (hμs := measure_ne_top μ₂ _) (c := (1 : ℂ))] with x₂ hx₂
    rw [hx₂, RCLike.inner_apply, mul_comm]
    by_cases hb : x₂ ∈ B <;> simp [hb]
  rw [hRHS]
  by_cases ha : x₁ ∈ A
  · simp only [Set.indicator_of_mem ha, mul_one]
    refine integral_congr_ae ?_
    filter_upwards [h4] with x₂ hx₂
    rw [hx₂]
    by_cases hb : x₂ ∈ B <;> simp [Set.mem_prod, ha, hb]
  · simp only [Set.indicator_of_notMem ha, mul_zero]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h4] with x₂ hx₂
    rw [hx₂]; simp [Set.mem_prod, ha]

/-- Every two-space Hilbert–Schmidt operator `hsOp2 K` is compact. -/
lemma isCompactOperator_hsOp2 (K : Lp ℂ 2 (μ₁.prod μ₂)) :
    IsCompactOperator (hsOp2 K) := by
  let N : Submodule ℂ (Lp ℂ 2 (μ₁.prod μ₂)) :=
    { carrier := { K | IsCompactOperator (hsOp2 K) }
      add_mem' := fun {a b} ha hb => by show IsCompactOperator (hsOp2 (a + b)); rw [map_add]; exact ha.add hb
      zero_mem' := by show IsCompactOperator (hsOp2 0); rw [map_zero]; exact isCompactOperator_zero
      smul_mem' := fun c {a} ha => by show IsCompactOperator (hsOp2 (c • a)); rw [map_smul]; exact ha.smul c }
  have hN_closed : IsClosed (N : Set (Lp ℂ 2 (μ₁.prod μ₂))) :=
    isClosed_setOfPred_isCompactOperator.preimage hsOp2.continuous
  have hle : (Submodule.span ℂ
      { f : Lp ℂ 2 (μ₁.prod μ₂) |
        ∃ (A : Set X₁) (B : Set X₂) (hA : MeasurableSet A) (hB : MeasurableSet B),
          f = indicatorConstLp 2 (hA.prod hB) (measure_ne_top _ _) (1 : ℂ) }).topologicalClosure ≤ N := by
    refine Submodule.topologicalClosure_minimal _ ?_ hN_closed
    rw [Submodule.span_le]
    rintro _ ⟨A, B, hA, hB, rfl⟩
    show IsCompactOperator (hsOp2 _)
    rw [hsOp2_rect hA hB]
    have hid : IsCompactOperator (id : ℂ → ℂ) :=
      (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℂ) (E := ℂ)).mpr inferInstance
    let f : ℂ →L[ℂ] Lp ℂ 2 μ₁ :=
      (ContinuousLinearMap.id ℂ ℂ).smulRight (indicatorConstLp 2 hA (measure_ne_top _ _) (1 : ℂ))
    have hcomp : (((innerSL ℂ (indicatorConstLp 2 hB (measure_ne_top _ _) (1 : ℂ))).smulRight
        (indicatorConstLp 2 hA (measure_ne_top _ _) (1 : ℂ))) : Lp ℂ 2 μ₂ → Lp ℂ 2 μ₁) =
        (f : ℂ → Lp ℂ 2 μ₁) ∘ (id : ℂ → ℂ) ∘ (innerSL ℂ (indicatorConstLp 2 hB (measure_ne_top _ _) (1 : ℂ))) := by
      ext x; simp [f]
    rw [hcomp]
    exact (hid.comp_clm _).clm_comp f
  rw [rect_span_topologicalClosure_eq_top₂] at hle
  exact hle Submodule.mem_top

/-- Inner product formula `⟪f₁, hsOp2 K f₂⟫_ℂ = ∫ p, conj (f₁ p.1) * K p * f₂ p.2 ∂(μ₁ × μ₂)`. -/
lemma inner_hsOp2_eq (K : Lp ℂ 2 (μ₁.prod μ₂)) (f₁ : Lp ℂ 2 μ₁) (f₂ : Lp ℂ 2 μ₂) :
    ⟪f₁, hsOp2 K f₂⟫_ℂ = ∫ p, conj (f₁ p.1) * K p * f₂ p.2 ∂(μ₁.prod μ₂) := by
  have hint_prod : Integrable (fun p : X₁ × X₂ => conj (f₁ p.1) * K p * f₂ p.2) (μ₁.prod μ₂) := by
    -- `‖conj(f₁ p.1) * K p * f₂ p.2‖ = ‖K p‖ * (‖f₁ p.1‖ * ‖f₂ p.2‖)` — product of two `L²` functions!
    have hf12 : MemLp (fun p : X₁ × X₂ => conj (f₁ p.1) * f₂ p.2) 2 (μ₁.prod μ₂) := by
      have hm : AEStronglyMeasurable (fun p : X₁ × X₂ => conj (f₁ p.1) * f₂ p.2) (μ₁.prod μ₂) :=
        ((Complex.conjCLE.continuous.comp_aestronglyMeasurable
            (Lp.aestronglyMeasurable f₁)).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
          ((Lp.aestronglyMeasurable f₂).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
      rw [memLp_two_iff_integrable_sq_norm hm]
      have hsq : Integrable (fun p : X₁ × X₂ => ‖f₁ p.1‖ ^ 2 * ‖f₂ p.2‖ ^ 2) (μ₁.prod μ₂) :=
        ((Lp.memLp f₁).norm.integrable_sq).mul_prod ((Lp.memLp f₂).norm.integrable_sq)
      exact hsq.congr (Eventually.of_forall fun p => by simp [norm_mul, mul_pow])
    exact ((Lp.memLp K).integrable_mul hf12).congr (Eventually.of_forall fun p => by dsimp only [Pi.mul_apply]; ring)
  rw [L2.inner_def, integral_prod _ hint_prod]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_hsOp2Linear K f₂] with x₁ hx₁
  change ⟪f₁ x₁, (hsOp2Linear K f₂ : X₁ → ℂ) x₁⟫_ℂ = _
  rw [hx₁, RCLike.inner_apply, hsFun2, mul_comm, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x₂ => by ring)

/-- Injectivity of `hsOp2`: if `hsOp2 K = 0`, then `K = 0` in `L²(μ₁ × μ₂)`. -/
lemma eq_zero_of_hsOp2_eq_zero {K : Lp ℂ 2 (μ₁.prod μ₂)} (hK : hsOp2 K = 0) : K = 0 := by
  let N : Submodule ℂ (Lp ℂ 2 (μ₁.prod μ₂)) :=
    { carrier := { f | ⟪f, K⟫_ℂ = 0 }
      add_mem' := fun {a b} ha hb => by show ⟪a + b, K⟫_ℂ = 0; rw [inner_add_left, ha, hb, add_zero]
      zero_mem' := inner_zero_left K
      smul_mem' := fun c {a} ha => by show ⟪c • a, K⟫_ℂ = 0; rw [inner_smul_left, ha, mul_zero] }
  have hN_closed : IsClosed (N : Set (Lp ℂ 2 (μ₁.prod μ₂))) :=
    isClosed_eq (Continuous.inner continuous_id continuous_const) continuous_const
  have hle : (Submodule.span ℂ
      { f : Lp ℂ 2 (μ₁.prod μ₂) |
        ∃ (A : Set X₁) (B : Set X₂) (hA : MeasurableSet A) (hB : MeasurableSet B),
          f = indicatorConstLp 2 (hA.prod hB) (measure_ne_top _ _) (1 : ℂ) }).topologicalClosure ≤ N := by
    refine Submodule.topologicalClosure_minimal _ ?_ hN_closed
    rw [Submodule.span_le]
    rintro _ ⟨A, B, hA, hB, rfl⟩
    show ⟪indicatorConstLp 2 (hA.prod hB) (measure_ne_top _ _) (1 : ℂ), K⟫_ℂ = 0
    have h0 : ⟪indicatorConstLp 2 hA (measure_ne_top _ _) (1 : ℂ),
        hsOp2 K (indicatorConstLp 2 hB (measure_ne_top _ _) (1 : ℂ))⟫_ℂ = 0 := by simp [hK]
    rw [inner_hsOp2_eq] at h0
    rw [L2.inner_def, ← h0]
    refine integral_congr_ae ?_
    filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := μ₁.prod μ₂) (hs := hA.prod hB)
        (hμs := measure_ne_top _ _) (c := (1 : ℂ)),
      Measure.quasiMeasurePreserving_fst.ae (indicatorConstLp_coeFn (p := 2) (μ := μ₁)
        (hs := hA) (hμs := measure_ne_top _ _) (c := (1 : ℂ))),
      Measure.quasiMeasurePreserving_snd.ae (indicatorConstLp_coeFn (p := 2) (μ := μ₂)
        (hs := hB) (hμs := measure_ne_top _ _) (c := (1 : ℂ)))] with p hp h1 h2
    rw [RCLike.inner_apply, hp, h1, h2]
    by_cases ha : p.1 ∈ A <;> by_cases hb : p.2 ∈ B <;> simp [Set.mem_prod, ha, hb]
  rw [rect_span_topologicalClosure_eq_top₂] at hle
  exact inner_self_eq_zero.mp (hle Submodule.mem_top)

/-- Spectral intertwining for two-space Hilbert–Schmidt operators:
    if `K ∈ (Φ₁.prod Φ₂).eigenspace lam`, then `U₁(t) ∘ T = exp(i λ t) • (T ∘ U₂(t))`. -/
lemma hsOp2_intertwine (Φ₁ : MeasurePreservingFlow X₁ μ₁) (Φ₂ : MeasurePreservingFlow X₂ μ₂)
    {lam : ℝ} {K : Lp ℂ 2 (μ₁.prod μ₂)} (hK : K ∈ (Φ₁.prod Φ₂).eigenspace lam) (t : ℝ) :
    (Φ₁.koopmanOp t).comp (hsOp2 K) =
      Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)) • ((hsOp2 K).comp (Φ₂.koopmanOp t)) := by
  have hK_ae : ∀ᵐ p ∂(μ₁.prod μ₂),
      K (Φ₁.flow t p.1, Φ₂.flow t p.2) =
        Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)) * K p := by
    have h1 := Lp.ext_iff.mp (hK t)
    filter_upwards [coeFn_koopmanOp (Φ₁.prod Φ₂) t K,
      Lp.coeFn_smul (Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ))) K, h1] with p hp1 hp2 hp3
    change K ((Φ₁.prod Φ₂).flow t p) = _
    rw [← hp1, hp3, hp2]; rfl
  ext h : 1; apply Lp.ext
  have hae_K : ∀ᵐ x₁ ∂μ₁, ∀ᵐ x₂ ∂μ₂,
      K (Φ₁.flow t x₁, Φ₂.flow t x₂) =
        Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)) * K (x₁, x₂) :=
    Measure.ae_ae_of_ae_prod hK_ae
  have hInt_x := (Φ₁.measurePreserving t).quasiMeasurePreserving.ae
    (hsFun2_integrable_prod K h).prod_right_ae
  filter_upwards [coeFn_koopmanOp Φ₁ t (hsOp2 K h),
    (Φ₁.measurePreserving t).quasiMeasurePreserving.ae (coeFn_hsOp2Linear K h),
    Lp.coeFn_smul (Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ))) (hsOp2 K (Φ₂.koopmanOp t h)),
    coeFn_hsOp2Linear K (Φ₂.koopmanOp t h), hae_K, hInt_x] with x₁ h1 h2 h3 h4 hxK hxInt
  change (Φ₁.koopmanOp t (hsOp2 K h) : X₁ → ℂ) x₁ =
    ((Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)) • hsOp2 K (Φ₂.koopmanOp t h) : Lp ℂ 2 μ₁) : X₁ → ℂ) x₁
  rw [h1, h3, Pi.smul_apply]
  change (hsOp2Linear K h : X₁ → ℂ) (Φ₁.flow t x₁) =
    Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)) • (hsOp2Linear K (Φ₂.koopmanOp t h) : X₁ → ℂ) x₁
  rw [h2, h4]
  simp only [hsFun2, smul_eq_mul, ← integral_const_mul]
  have hchg : ∫ x₂, K (Φ₁.flow t x₁, x₂) * h x₂ ∂μ₂ =
      ∫ x₂, K (Φ₁.flow t x₁, Φ₂.flow t x₂) * h (Φ₂.flow t x₂) ∂μ₂ := by
    have hmap := integral_map (Φ₂.measurable_flow t).aemeasurable
      (f := fun x₂ => K (Φ₁.flow t x₁, x₂) * h x₂)
      (by rw [(Φ₂.measurePreserving t).map_eq]; exact hxInt.aestronglyMeasurable)
    rw [(Φ₂.measurePreserving t).map_eq] at hmap
    exact hmap
  rw [hchg]
  refine integral_congr_ae ?_
  filter_upwards [hxK, coeFn_koopmanOp Φ₂ t h] with x₂ hyK hyh
  rw [hyK, hyh]; ring

/-- **Key spectral factorization lemma for product flows**:
    if `Φ₂` is strongly continuous with no nonzero eigenfrequencies (`∀ μ ≠ 0, Φ₂.eigenspace μ = ⊥`),
    and `K ∈ (Φ₁.prod Φ₂).eigenspace lam`, then:
    1. `hsOp2 K h = 0` for EVERY `h ∈ (Φ₂.eigenspace 0)ᗮ`;
    2. `hsOp2 K h ∈ Φ₁.eigenspace lam` for EVERY `h ∈ Φ₂.eigenspace 0`. -/
theorem hsOp2_spectral_factorization
    (Φ₁ : MeasurePreservingFlow X₁ μ₁) (Φ₂ : MeasurePreservingFlow X₂ μ₂)
    (hstrong₂ : Φ₂.StronglyContinuousKoopman)
    (hno_nz₂ : ∀ lam' : ℝ, lam' ≠ 0 → Φ₂.eigenspace lam' = ⊥)
    {lam : ℝ} {K : Lp ℂ 2 (μ₁.prod μ₂)} (hK : K ∈ (Φ₁.prod Φ₂).eigenspace lam) :
    (∀ h ∈ (Φ₂.eigenspace 0)ᗮ, hsOp2 K h = 0) ∧
    (∀ h ∈ Φ₂.eigenspace 0, hsOp2 K h ∈ Φ₁.eigenspace lam) := by
  set T : Lp ℂ 2 μ₂ →L[ℂ] Lp ℂ 2 μ₁ := hsOp2 K
  have hpart2 : ∀ h ∈ Φ₂.eigenspace 0, T h ∈ Φ₁.eigenspace lam := by
    intro h hh t
    have hi := DFunLike.congr_fun (hsOp2_intertwine Φ₁ Φ₂ hK t) h
    have hh0 : Φ₂.koopmanOp t h = h := by simpa using hh t
    simpa [T, hh0] using hi
  -- Now prove `T h = 0` for every `h ∈ (Φ₂.eigenspace 0)ᗮ`!
  set S : Lp ℂ 2 μ₂ →L[ℂ] Lp ℂ 2 μ₂ := T.adjoint.comp T
  have hS_compact : IsCompactOperator S := (isCompactOperator_hsOp2 K).clm_comp T.adjoint
  have hS_symm : S.IsSymmetric := fun f g => by
    change ⟪T.adjoint (T f), g⟫_ℂ = ⟪f, T.adjoint (T g)⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  have hS_comm : ∀ t : ℝ, (Φ₂.koopmanOp t).comp S = S.comp (Φ₂.koopmanOp t) := by
    intro t
    have hi := hsOp2_intertwine Φ₁ Φ₂ hK t
    -- Adjoint of `U₁(t) ∘ T = e^{iλt} T ∘ U₂(t)` gives `T^* ∘ U₁(-t) = e^{-iλt} U₂(-t) ∘ T^*`,
    -- hence `T^* ∘ U₁(t) = e^{iλt} U₂(t) ∘ T^*`.
    have hi_neg := congrArg ContinuousLinearMap.adjoint (hsOp2_intertwine Φ₁ Φ₂ hK (-t))
    rw [ContinuousLinearMap.adjoint_comp, map_smulₛₗ, ContinuousLinearMap.adjoint_comp,
      koopmanOp_adjoint, koopmanOp_adjoint, neg_neg] at hi_neg
    have hconj : starRingEnd ℂ (Complex.exp (Complex.I * (lam : ℂ) * ((-t : ℝ) : ℂ))) =
        Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)) := by
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg, map_neg]
      ring
    rw [hconj] at hi_neg
    -- `T^* ∘ U₁(t) = e^{iλt} U₂(t) ∘ T^*`, multiply by `T` on the right!
    have hmul : (T.adjoint.comp (Φ₁.koopmanOp t)).comp T =
        (Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)) • ((Φ₂.koopmanOp t).comp T.adjoint)).comp T :=
      congrArg (fun L => L.comp T) hi_neg
    have hLHS : (T.adjoint.comp (Φ₁.koopmanOp t)).comp T =
        Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)) • (S.comp (Φ₂.koopmanOp t)) := by
      rw [ContinuousLinearMap.comp_assoc, hi, ContinuousLinearMap.comp_smul,
        ContinuousLinearMap.comp_assoc]
    have hRHS : (Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)) • ((Φ₂.koopmanOp t).comp T.adjoint)).comp T =
        Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)) • ((Φ₂.koopmanOp t).comp S) := by
      rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_assoc]
    rw [hLHS, hRHS] at hmul
    exact (smul_right_injective (Lp ℂ 2 μ₂ →L[ℂ] Lp ℂ 2 μ₂) (Complex.exp_ne_zero _)) hmul.symm
  -- Every nonzero eigenspace `E_r` of `S` lies inside `Φ₂.eigenspace 0`!
  have heig_sub : ∀ (r : ℂ), r ≠ 0 →
      Module.End.eigenspace (S : Module.End ℂ (Lp ℂ 2 μ₂)) r ≤ Φ₂.eigenspace 0 := by
    intro r hr
    set E : Submodule ℂ (Lp ℂ 2 μ₂) := Module.End.eigenspace (S : Module.End ℂ (Lp ℂ 2 μ₂)) r
    haveI : FiniteDimensional ℂ E := ContinuousLinearMap.finite_dimensional_eigenspace hS_compact r hr
    set W : Submodule ℂ (Lp ℂ 2 μ₂) := E ⊓ (Φ₂.eigenspace 0)ᗮ
    haveI : FiniteDimensional ℂ W := FiniteDimensional.of_injective
      (Submodule.inclusion inf_le_left) (Submodule.inclusion_injective inf_le_left)
    have hW_bot : W = ⊥ := by
      by_contra hne
      haveI : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hne
      have hW_inv : ∀ t : ℝ, ∀ f ∈ W, Φ₂.koopmanOp t f ∈ W := by
        intro t f ⟨hfE, hfO⟩
        refine ⟨?_, ?_⟩
        · change f ∈ Module.End.eigenspace (S : Module.End ℂ (Lp ℂ 2 μ₂)) r at hfE
          change Φ₂.koopmanOp t f ∈ Module.End.eigenspace (S : Module.End ℂ (Lp ℂ 2 μ₂)) r
          rw [Module.End.mem_eigenspace_iff] at hfE ⊢
          change S (Φ₂.koopmanOp t f) = r • Φ₂.koopmanOp t f
          have hc := DFunLike.congr_fun (hS_comm t) f
          simp only [ContinuousLinearMap.comp_apply] at hc
          rw [← hc]
          change Φ₂.koopmanOp t (S f) = r • Φ₂.koopmanOp t f
          rw [show S f = r • f from hfE, map_smul]
        · intro g hg
          change ⟪g, Φ₂.koopmanOp t f⟫_ℂ = 0
          rw [← ContinuousLinearMap.adjoint_inner_left, koopmanOp_adjoint Φ₂ t]
          have hgt : Φ₂.koopmanOp (-t) g = g := by simpa using hg (-t)
          rw [hgt]
          exact hfO g hg
      let F : ℝ → Module.End ℂ W := fun t => (Φ₂.koopmanOp t).toLinearMap.restrict (hW_inv t)
      have hF_comm : ∀ s t : ℝ, F s ∘ₗ F t = F t ∘ₗ F s := fun s t =>
        LinearMap.ext fun ⟨f, _⟩ => Subtype.ext (koopmanOp_comm Φ₂ s t f)
      obtain ⟨h, hh_ne, hχ_ex⟩ := exists_common_eigenvector_of_commute (Module.finrank ℂ W) le_rfl F hF_comm
      choose χ hχ using hχ_ex
      have hh_val_ne : (h : Lp ℂ 2 μ₂) ≠ 0 := fun h0 => hh_ne (Subtype.ext h0)
      have hU_h : ∀ t : ℝ, Φ₂.koopmanOp t h.1 = χ t • h.1 := fun t => congrArg Subtype.val (hχ t)
      have hχ_0 : χ 0 = 1 := by
        have h1 := hU_h 0; rw [haar_koopmanOp_zero] at h1
        exact smul_left_injective ℂ hh_val_ne (by simpa using h1.symm)
      have hχ_add : ∀ s t : ℝ, χ (s + t) = χ s * χ t := fun s t => by
        have h1 : χ (s + t) • h.1 = (χ s * χ t) • h.1 := by
          calc χ (s + t) • h.1 = Φ₂.koopmanOp (s + t) h.1 := (hU_h (s + t)).symm
            _ = Φ₂.koopmanOp t (Φ₂.koopmanOp s h.1) := haar_koopmanOp_add Φ₂ s t h.1
            _ = Φ₂.koopmanOp t (χ s • h.1) := by rw [hU_h s]
            _ = χ s • Φ₂.koopmanOp t h.1 := map_smul (Φ₂.koopmanOp t) _ _
            _ = χ s • (χ t • h.1) := by rw [hU_h t]
            _ = (χ s * χ t) • h.1 := by rw [smul_smul]
        exact smul_left_injective ℂ hh_val_ne h1
      have hχ_norm : ∀ t : ℝ, ‖χ t‖ = 1 := fun t => by
        have h1 : ‖h.1‖ = ‖χ t‖ * ‖h.1‖ := by
          calc ‖h.1‖ = ‖Φ₂.koopmanOp t h.1‖ := ((Φ₂.koopmanIsometry t).norm_map h.1).symm
            _ = ‖χ t • h.1‖ := by rw [hU_h t]
            _ = ‖χ t‖ * ‖h.1‖ := norm_smul _ _
        exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hh_val_ne) (by simpa using h1.symm)
      have hχ_cont : Continuous χ := by
        have hinner_ne : ⟪h.1, h.1⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hh_val_ne
        have hχ_eq : χ = fun t : ℝ => (⟪h.1, h.1⟫_ℂ)⁻¹ * ⟪h.1, Φ₂.koopmanOp t h.1⟫_ℂ := by
          ext t; rw [hU_h t, inner_smul_right, mul_comm (χ t), ← mul_assoc, inv_mul_cancel₀ hinner_ne, one_mul]
        rw [hχ_eq]
        exact continuous_const.mul (Continuous.inner continuous_const (hstrong₂ h.1))
      obtain ⟨lam', hlam'⟩ := exists_exp_of_continuous_hom_unitary χ hχ_cont hχ_0 hχ_add hχ_norm
      have hh_eig : h.1 ∈ Φ₂.eigenspace lam' := fun t => by rw [hU_h t, hlam' t]
      by_cases hl0 : lam' = 0
      · rw [hl0] at hh_eig
        have h0 : ⟪h.1, h.1⟫_ℂ = 0 := h.2.2 h.1 hh_eig
        exact hh_val_ne (inner_self_eq_zero.mp h0)
      · rw [hno_nz₂ lam' hl0] at hh_eig
        exact hh_val_ne hh_eig
    -- Since `E` is `S`-eigenspace and `Φ₂.eigenspace 0` is closed and `U_t`-invariant, decompose `f ∈ E`
    -- into `p + q` with `p ∈ Φ₂.eigenspace 0`, `q ∈ (Φ₂.eigenspace 0)ᗮ`; since `S` commutes with `U_t`,
    -- `S` preserves BOTH `Φ₂.eigenspace 0` and `(Φ₂.eigenspace 0)ᗮ`, so `q ∈ E ⊓ (Φ₂.eigenspace 0)ᗮ = ⊥`!
    intro f hfE
    haveI : CompleteSpace (Φ₂.eigenspace 0) := (isClosed_eigenspace_zero Φ₂).completeSpace_coe
    set p : Lp ℂ 2 μ₂ := ((Φ₂.eigenspace 0).starProjection f : Lp ℂ 2 μ₂)
    set q : Lp ℂ 2 μ₂ := f - p
    have hp_mem : p ∈ Φ₂.eigenspace 0 := Submodule.starProjection_apply_mem _ f
    have hq_orth : q ∈ (Φ₂.eigenspace 0)ᗮ := Submodule.sub_starProjection_mem_orthogonal f
    have hSp_mem : S p ∈ Φ₂.eigenspace 0 := by
      intro t
      have hc := DFunLike.congr_fun (hS_comm t) p
      simp only [ContinuousLinearMap.comp_apply] at hc
      have hpt : Φ₂.koopmanOp t p = p := by simpa using hp_mem t
      simpa [hpt] using hc
    have hSq_orth : S q ∈ (Φ₂.eigenspace 0)ᗮ := by
      intro g hg
      change ⟪g, (S : Module.End ℂ (Lp ℂ 2 μ₂)) q⟫_ℂ = 0
      rw [← hS_symm g q]
      have hSg : S g ∈ Φ₂.eigenspace 0 := by
        intro t
        have hc := DFunLike.congr_fun (hS_comm t) g
        simp only [ContinuousLinearMap.comp_apply] at hc
        have hgt : Φ₂.koopmanOp t g = g := by simpa using hg t
        simpa [hgt] using hc
      exact hq_orth (S g) hSg
    have hSf : S f = r • f := Module.End.mem_eigenspace_iff.mp hfE
    have hdiff_eq : (S p - r • p) + (S q - r • q) = 0 := by
      have hf_pq : f = p + q := by simp [q]
      have h1 : S p + S q = r • p + r • q := by
        rw [← map_add, ← smul_add, ← hf_pq, hSf]
      calc (S p - r • p) + (S q - r • q) = (S p + S q) - (r • p + r • q) := by abel
        _ = 0 := sub_eq_zero.mpr h1
    have hq_in_E : q ∈ E := by
      rw [Module.End.mem_eigenspace_iff]
      change S q = r • q
      have h1 : S p - r • p ∈ Φ₂.eigenspace 0 := (Φ₂.eigenspace 0).sub_mem hSp_mem ((Φ₂.eigenspace 0).smul_mem r hp_mem)
      have h2 : S q - r • q ∈ (Φ₂.eigenspace 0)ᗮ := ((Φ₂.eigenspace 0)ᗮ).sub_mem hSq_orth (((Φ₂.eigenspace 0)ᗮ).smul_mem r hq_orth)
      have hneg : S q - r • q = -(S p - r • p) := eq_neg_of_add_eq_zero_right hdiff_eq
      have hmem0 : S q - r • q ∈ Φ₂.eigenspace 0 := hneg ▸ (Φ₂.eigenspace 0).neg_mem h1
      have h0 : ⟪S q - r • q, S q - r • q⟫_ℂ = 0 := h2 _ hmem0
      exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
    have hq_in_W : q ∈ W := ⟨hq_in_E, hq_orth⟩
    rw [hW_bot] at hq_in_W
    have hfp : f = p := sub_eq_zero.mp hq_in_W
    exact hfp ▸ hp_mem
  -- Now let `P_orth` be the orthogonal projection onto `(Φ₂.eigenspace 0)ᗮ`:
  -- `S_orth := P_orth ∘ S ∘ P_orth` is compact, self-adjoint, and has NO nonzero eigenvalues -> `S_orth = 0`!
  have hpart1 : ∀ h ∈ (Φ₂.eigenspace 0)ᗮ, T h = 0 := by
    haveI : CompleteSpace (Φ₂.eigenspace 0) := (isClosed_eigenspace_zero Φ₂).completeSpace_coe
    let P₀ : Lp ℂ 2 μ₂ →L[ℂ] Lp ℂ 2 μ₂ := (Φ₂.eigenspace 0).starProjection
    let Q₀ : Lp ℂ 2 μ₂ →L[ℂ] Lp ℂ 2 μ₂ := ContinuousLinearMap.id ℂ _ - P₀
    have hP₀_symm : ∀ x y, ⟪P₀ x, y⟫_ℂ = ⟪x, P₀ y⟫_ℂ := fun x y => by
      have h1 : ⟪P₀ x, y - P₀ y⟫_ℂ = 0 :=
        Submodule.sub_starProjection_mem_orthogonal y (P₀ x) (Submodule.starProjection_apply_mem _ x)
      have h2 : ⟪x - P₀ x, P₀ y⟫_ℂ = 0 :=
        inner_eq_zero_symm.mp (Submodule.sub_starProjection_mem_orthogonal x (P₀ y) (Submodule.starProjection_apply_mem _ y))
      rw [inner_sub_right, sub_eq_zero] at h1
      rw [inner_sub_left, sub_eq_zero] at h2
      exact h1.trans h2.symm
    have hQ₀_symm : ∀ x y, ⟪Q₀ x, y⟫_ℂ = ⟪x, Q₀ y⟫_ℂ := fun x y => by
      change ⟪x - P₀ x, y⟫_ℂ = ⟪x, y - P₀ y⟫_ℂ
      rw [inner_sub_left, inner_sub_right, hP₀_symm x y]
    have hQ₀_mem : ∀ x, Q₀ x ∈ (Φ₂.eigenspace 0)ᗮ := fun x =>
      Submodule.sub_starProjection_mem_orthogonal x
    have hQ₀_fix : ∀ x ∈ (Φ₂.eigenspace 0)ᗮ, Q₀ x = x := fun x hx => by
      change x - P₀ x = x
      have hP0 : P₀ x = 0 := by
        have h1 : ⟪P₀ x, x - P₀ x⟫_ℂ = 0 :=
          Submodule.sub_starProjection_mem_orthogonal x (P₀ x) (Submodule.starProjection_apply_mem _ x)
        have h2 : ⟪P₀ x, x⟫_ℂ = 0 := hx (P₀ x) (Submodule.starProjection_apply_mem _ x)
        rw [inner_sub_right, h2, zero_sub, neg_eq_zero, inner_self_eq_zero] at h1
        exact h1
      rw [hP0, sub_zero]
    let S' : Lp ℂ 2 μ₂ →L[ℂ] Lp ℂ 2 μ₂ := Q₀.comp (S.comp Q₀)
    have hS'_compact : IsCompactOperator S' := ((hS_compact.comp_clm Q₀).clm_comp Q₀)
    have hS_symm' : ∀ x y, ⟪S x, y⟫_ℂ = ⟪x, S y⟫_ℂ := fun x y => hS_symm x y
    have hS'_symm : S'.IsSymmetric := fun x y => by
      change ⟪Q₀ (S (Q₀ x)), y⟫_ℂ = ⟪x, Q₀ (S (Q₀ y))⟫_ℂ
      rw [hQ₀_symm, hS_symm', hQ₀_symm]
    have hS'_zero : S' = 0 := by
      apply (ContinuousLinearMap.eq_zero_of_forall_hasEigenvalue_eq_zero hS'_compact hS'_symm).mp
      intro r hr
      by_contra hr_ne
      obtain ⟨v, hv_mem, hv_ne⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hr
      have hv_eq : S' v = r • v := Module.End.mem_eigenspace_iff.mp hv_mem
      have hv_orth : v ∈ (Φ₂.eigenspace 0)ᗮ := by
        have h1 : r • v ∈ (Φ₂.eigenspace 0)ᗮ := hv_eq ▸ hQ₀_mem (S (Q₀ v))
        have h2 := ((Φ₂.eigenspace 0)ᗮ).smul_mem r⁻¹ h1
        rwa [smul_smul, inv_mul_cancel₀ hr_ne, one_smul] at h2
      have hSq_orth : S v ∈ (Φ₂.eigenspace 0)ᗮ := by
        intro g hg
        change ⟪g, S v⟫_ℂ = 0
        rw [← hS_symm' g v]
        have hSg : S g ∈ Φ₂.eigenspace 0 := by
          intro t
          have hc := DFunLike.congr_fun (hS_comm t) g
          simp only [ContinuousLinearMap.comp_apply] at hc
          have hgt : Φ₂.koopmanOp t g = g := by simpa using hg t
          simpa [hgt] using hc
        exact hv_orth (S g) hSg
      have hSv : S v = r • v := by
        have h1 : Q₀ (S (Q₀ v)) = r • v := hv_eq
        rwa [hQ₀_fix v hv_orth, hQ₀_fix (S v) hSq_orth] at h1
      have hv_in0 : v ∈ Φ₂.eigenspace 0 := heig_sub r hr_ne (Module.End.mem_eigenspace_iff.mpr hSv)
      exact hv_ne (inner_self_eq_zero.mp (hv_orth v hv_in0))
    intro h hh
    have h0 : ⟪S' h, h⟫_ℂ = 0 := by rw [hS'_zero]; simp
    have h1 : ⟪S' h, h⟫_ℂ = ⟪T h, T h⟫_ℂ := by
      change ⟪Q₀ (S (Q₀ h)), h⟫_ℂ = ⟪T h, T h⟫_ℂ
      rw [hQ₀_symm, hQ₀_fix h hh]
      change ⟪T.adjoint (T h), h⟫_ℂ = ⟪T h, T h⟫_ℂ
      rw [ContinuousLinearMap.adjoint_inner_left]
    rw [h1, inner_self_eq_zero] at h0
    exact h0
  exact ⟨hpart1, hpart2⟩

end ProductFlowAndHS

/-! ## Section 2: Corollary 1.4 (A Cloud of Particles Fills Its Container) -/

section Corollary14

variable {d : ℕ} {hd : 2 ≤ d}

/-- **Corollary 1.4 (A cloud of particles fills its container).**
    For every bounded polytope `Q ⊂ ℝ^d` (`d ≥ 2`) with connected interior and every probability
    density `ρ` on `Q × S^{d-1}` with respect to `billiardMeasure Q`, there is a single
    measurable set `J ⊆ [0, ∞)` of density one (`HasDensityOne J`) such that for **every**
    measurable subset `A ⊆ Q.carrier`, the probability `m_t(A)` that the particle lies in `A`
    at time `t` converges to `Vol_d(A) / Vol_d(Q)` as `t → ∞` along `J`. -/
private theorem corollary_1_4_container_filling_borel (Q : BoundedPolytope d hd)
    (ρ : BilliardPhase d → ℝ)
    (hρ_int : Integrable ρ (billiardMeasure Q))
    (hρ_nonneg : ∀ᵐ z ∂(billiardMeasure Q), 0 ≤ ρ z)
    (hρ_one : ∫ z, ρ z ∂(billiardMeasure Q) = 1) :
    ∃ J : Set ℝ, HasDensityOne J ∧
      ∀ A : Set (EuclideanVec d), MeasurableSet A → A ⊆ Q.carrier →
        Tendsto
          (fun t : ℝ =>
            ∫ z, (A.indicator (fun _ => (1 : ℝ)) (billiardFlowMap Q t z).1) * ρ z ∂(billiardMeasure Q))
          (atTop ⊓ 𝓟 J)
          (𝓝 ((volume A).toReal / (volume Q.carrier).toReal)) := by
  letI : IsProbabilityMeasure (billiardMeasure Q) := billiardMeasure_isProbabilityMeasure Q
  letI : IsProbabilityMeasure (polytopeProbMeasure Q) := isProbabilityMeasure_polytopeProbMeasure Q
  letI : IsProbabilityMeasure (sphereProbMeasure d) :=
    isProbabilityMeasure_sphereProbMeasure (by omega)
  letI : CompactSpace Q.carrier := isCompact_iff_compactSpace.mp (isCompact_carrier_polytope Q)
  obtain ⟨Φ_Q, hstrong, hagree, hno_nz, hE0⟩ := exists_strong_billiard_flow Q
  have hstrong2 : (Φ_Q.prod Φ_Q).StronglyContinuousKoopman := StronglyContinuousKoopman.prod hstrong hstrong
  -- Step 1: For ANY `φ ∈ L²(polytopeProbMeasure Q; ℝ)` with `∫ φ = 0` and ANY `σ ∈ L²(billiardMeasure Q; ℝ)`,
  -- `T⁻¹ ∫_0^T |∫ φ((Φ_Q.flow t z).1) * σ z dμ_Q|^2 dt → 0`!
  have hcesaro_sq : ∀ (φ : EuclideanVec d → ℝ) (σ : BilliardPhase d → ℝ),
      MemLp φ 2 (polytopeProbMeasure Q) →
      (∫ y, φ y ∂(polytopeProbMeasure Q) = 0) →
      MemLp σ 2 (billiardMeasure Q) →
      Continuous (fun t : ℝ => (∫ z, φ (Φ_Q.flow t z).1 * σ z ∂(billiardMeasure Q)) ^ 2) ∧
      Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T,
        (∫ z, φ (Φ_Q.flow t z).1 * σ z ∂(billiardMeasure Q)) ^ 2) atTop (𝓝 0) := by
    intro φ σ hφ_lp hφ_zero hσ_lp
    have hf_lp : MemLp (fun z : BilliardPhase d => (φ z.1 : ℂ)) 2 (billiardMeasure Q) :=
      (hφ_lp.comp_measurePreserving MeasureTheory.measurePreserving_fst).norm.mono'
        (Complex.continuous_ofReal.comp_aestronglyMeasurable
          (hφ_lp.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst))
        (Eventually.of_forall fun z => by simp)
    have hσC_lp : MemLp (fun z : BilliardPhase d => (σ z : ℂ)) 2 (billiardMeasure Q) :=
      hσ_lp.norm.mono' (Complex.continuous_ofReal.comp_aestronglyMeasurable hσ_lp.aestronglyMeasurable)
        (Eventually.of_forall fun z => by simp)
    let f : Lp ℂ 2 (billiardMeasure Q) := hf_lp.toLp _
    let r : Lp ℂ 2 (billiardMeasure Q) := hσC_lp.toLp _
    -- Check `f ∈ (Φ_Q.eigenspace 0)ᗮ`!
    have hf_orth : f ∈ (Φ_Q.eigenspace 0)ᗮ := by
      intro h hh
      obtain ⟨c, _, hhc⟩ := (hE0 h).mp hh
      rw [L2.inner_def]
      have hcongr : ∫ z, ⟪h z, f z⟫_ℂ ∂(billiardMeasure Q) =
          ∫ z, ((φ z.1 : ℂ)) * conj (c z.2) ∂((polytopeProbMeasure Q).prod (sphereProbMeasure d)) := by
        rw [← billiardMeasure_eq_prod]
        refine integral_congr_ae ?_
        filter_upwards [hhc, hf_lp.coeFn_toLp] with z h1 h2
        rw [RCLike.inner_apply, h1, h2]
      rw [hcongr, integral_prod_mul (f := fun y => (φ y : ℂ)) (g := fun v => conj (c v))]
      have h0 : ∫ y, ((φ y : ℝ) : ℂ) ∂(polytopeProbMeasure Q) = 0 :=
        (integral_ofReal (f := φ)).trans (by simp [hφ_zero])
      rw [h0, zero_mul]
    -- Tensor `F₂ := f ⊗ f` and `R₂ := r ⊗ r` in `L²(μ_Q × μ_Q)`!
    have hF₂_lp : MemLp (fun p : BilliardPhase d × BilliardPhase d => f p.1 * f p.2) 2
        ((billiardMeasure Q).prod (billiardMeasure Q)) := by
      have hm : AEStronglyMeasurable (fun p : BilliardPhase d × BilliardPhase d => f p.1 * f p.2)
          ((billiardMeasure Q).prod (billiardMeasure Q)) :=
        ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
          ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
      rw [memLp_two_iff_integrable_sq_norm hm]
      exact (((Lp.memLp f).norm.integrable_sq).mul_prod ((Lp.memLp f).norm.integrable_sq)).congr
        (Eventually.of_forall fun p => by dsimp only; rw [norm_mul, mul_pow])
    have hR₂_lp : MemLp (fun p : BilliardPhase d × BilliardPhase d => r p.1 * r p.2) 2
        ((billiardMeasure Q).prod (billiardMeasure Q)) := by
      have hm : AEStronglyMeasurable (fun p : BilliardPhase d × BilliardPhase d => r p.1 * r p.2)
          ((billiardMeasure Q).prod (billiardMeasure Q)) :=
        ((Lp.aestronglyMeasurable r).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
          ((Lp.aestronglyMeasurable r).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
      rw [memLp_two_iff_integrable_sq_norm hm]
      exact (((Lp.memLp r).norm.integrable_sq).mul_prod ((Lp.memLp r).norm.integrable_sq)).congr
        (Eventually.of_forall fun p => by dsimp only; rw [norm_mul, mul_pow])
    let F₂ : Lp ℂ 2 ((billiardMeasure Q).prod (billiardMeasure Q)) := hF₂_lp.toLp _
    let R₂ : Lp ℂ 2 ((billiardMeasure Q).prod (billiardMeasure Q)) := hR₂_lp.toLp _
    -- Show `F₂ ∈ ((Φ_Q.prod Φ_Q).eigenspace 0)ᗮ` using `hsOp2_spectral_factorization`!
    have hF₂_orth : F₂ ∈ ((Φ_Q.prod Φ_Q).eigenspace 0)ᗮ := by
      intro K hK
      -- `⟪K, F₂⟫_ℂ = conj ⟪F₂, K⟫_ℂ`; compute `⟪F₂, K⟫_ℂ = ⟪f, hsOp2 K f⟫_ℂ = 0` since `f ∈ (Φ_Q.eigenspace 0)ᗮ`!
      have hconj_f : f = f := rfl
      have h1 : ⟪F₂, K⟫_ℂ = ⟪f, hsOp2 K f⟫_ℂ := by
        rw [inner_hsOp2_eq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hF₂_lp.coeFn_toLp,
          Measure.quasiMeasurePreserving_fst.ae hf_lp.coeFn_toLp,
          Measure.quasiMeasurePreserving_snd.ae hf_lp.coeFn_toLp] with p hp h1 h2
        rw [RCLike.inner_apply, hp, map_mul, h2, Complex.conj_ofReal]
        ring
      have hT0 : hsOp2 K f = 0 := (hsOp2_spectral_factorization Φ_Q Φ_Q hstrong hno_nz hK).1 f hf_orth
      rw [hT0, inner_zero_right] at h1
      rw [← inner_conj_symm, h1, map_zero]
    -- Identify `((∫ φ(Φ_t z).1 * σ z)^2 : ℂ) = ⟪R₂, (Φ_Q.prod Φ_Q).koopmanOp t F₂⟫_ℂ`!
    have hsq_eq : ∀ t : ℝ,
        (((∫ z, φ (Φ_Q.flow t z).1 * σ z ∂(billiardMeasure Q)) ^ 2 : ℝ) : ℂ) =
        ⟪R₂, (Φ_Q.prod Φ_Q).koopmanOp t F₂⟫_ℂ := by
      intro t
      have h1 : ((∫ z, φ (Φ_Q.flow t z).1 * σ z ∂(billiardMeasure Q) : ℝ) : ℂ) =
          ⟪r, Φ_Q.koopmanOp t f⟫_ℂ := by
        rw [L2.inner_def]
        calc ((∫ z, φ (Φ_Q.flow t z).1 * σ z ∂(billiardMeasure Q) : ℝ) : ℂ)
            = ∫ z, ((φ (Φ_Q.flow t z).1 * σ z : ℝ) : ℂ) ∂(billiardMeasure Q) :=
              (integral_ofReal (f := fun z : BilliardPhase d => φ (Φ_Q.flow t z).1 * σ z)).symm
          _ = ∫ z, ⟪r z, (Φ_Q.koopmanOp t f) z⟫_ℂ ∂(billiardMeasure Q) := by
              refine integral_congr_ae ?_
              filter_upwards [coeFn_koopmanOp Φ_Q t f,
                (Φ_Q.measurePreserving t).quasiMeasurePreserving.ae hf_lp.coeFn_toLp,
                hσC_lp.coeFn_toLp] with z hz1 hz2 hz3
              rw [RCLike.inner_apply, hz1, hz2, hz3, Complex.conj_ofReal]
              push_cast; ring
      have h2 : ⟪R₂, (Φ_Q.prod Φ_Q).koopmanOp t F₂⟫_ℂ = ⟪r, Φ_Q.koopmanOp t f⟫_ℂ ^ 2 := by
        rw [L2.inner_def, sq, L2.inner_def, ← integral_prod_mul]
        refine integral_congr_ae ?_
        filter_upwards [hR₂_lp.coeFn_toLp,
          coeFn_koopmanOp (Φ_Q.prod Φ_Q) t F₂,
          ((Φ_Q.prod Φ_Q).measurePreserving t).quasiMeasurePreserving.ae hF₂_lp.coeFn_toLp,
          Measure.quasiMeasurePreserving_fst.ae (coeFn_koopmanOp Φ_Q t f),
          Measure.quasiMeasurePreserving_snd.ae (coeFn_koopmanOp Φ_Q t f)] with p hp1 hp2 hp3 hp4 hp5
        rw [RCLike.inner_apply, RCLike.inner_apply, RCLike.inner_apply, hp1, hp2, hp3, hp4, hp5, map_mul]
        dsimp only [MeasurePreservingFlow.prod]
        ring
      rw [Complex.ofReal_pow, h1, h2]
    have hcont_sq : Continuous (fun t : ℝ => (∫ z, φ (Φ_Q.flow t z).1 * σ z ∂(billiardMeasure Q)) ^ 2) := by
      have hC : Continuous (fun t : ℝ => ⟪R₂, (Φ_Q.prod Φ_Q).koopmanOp t F₂⟫_ℂ) :=
        Continuous.inner continuous_const (hstrong2 F₂)
      have heq : (fun t : ℝ => (∫ z, φ (Φ_Q.flow t z).1 * σ z ∂(billiardMeasure Q)) ^ 2) =
          fun t => (⟪R₂, (Φ_Q.prod Φ_Q).koopmanOp t F₂⟫_ℂ).re := by
        ext t; rw [← hsq_eq t, Complex.ofReal_re]
      rw [heq]; exact Complex.continuous_re.comp hC
    refine ⟨hcont_sq, ?_⟩
    -- Apply continuous-time Mean Ergodic Theorem to `F₂`!
    haveI : CompleteSpace ((Φ_Q.prod Φ_Q).eigenspace 0) :=
      (isClosed_eigenspace_zero (Φ_Q.prod Φ_Q)).completeSpace_coe
    have hmet := tendsto_timeAvg_orthogonalProjection (Φ_Q.prod Φ_Q) hstrong2 F₂
    have hproj0 : (((Φ_Q.prod Φ_Q).eigenspace 0).starProjection F₂ :
        Lp ℂ 2 ((billiardMeasure Q).prod (billiardMeasure Q))) = 0 := by
      set P₂ := (((Φ_Q.prod Φ_Q).eigenspace 0).starProjection F₂ :
        Lp ℂ 2 ((billiardMeasure Q).prod (billiardMeasure Q)))
      have h1 : ⟪P₂, F₂ - P₂⟫_ℂ = 0 :=
        Submodule.sub_starProjection_mem_orthogonal F₂ P₂ (Submodule.starProjection_apply_mem _ F₂)
      have h2 : ⟪P₂, F₂⟫_ℂ = 0 := hF₂_orth P₂ (Submodule.starProjection_apply_mem _ F₂)
      rw [inner_sub_right, h2, zero_sub, neg_eq_zero, inner_self_eq_zero] at h1
      exact h1
    rw [hproj0] at hmet
    have hinner_met := ((innerSL ℂ R₂).continuous.continuousAt.tendsto.comp hmet)
    rw [map_zero] at hinner_met
    have hre_met := (Complex.continuous_re.continuousAt.tendsto.comp hinner_met)
    rw [Complex.zero_re] at hre_met
    refine hre_met.congr fun T => ?_
    change ((innerSL ℂ R₂) ((T⁻¹ : ℂ) • ∫ t in (0 : ℝ)..T, (Φ_Q.prod Φ_Q).koopmanOp t F₂)).re =
      T⁻¹ * ∫ t in (0 : ℝ)..T, (∫ z, φ (Φ_Q.flow t z).1 * σ z ∂(billiardMeasure Q)) ^ 2
    rw [map_smul, ← (innerSL ℂ R₂).intervalIntegral_comp_comm ((hstrong2 F₂).intervalIntegrable 0 T)]
    have hcongr_t : (fun t : ℝ => (innerSL ℂ R₂) ((Φ_Q.prod Φ_Q).koopmanOp t F₂)) =
        fun t => (((∫ z, φ (Φ_Q.flow t z).1 * σ z ∂(billiardMeasure Q)) ^ 2 : ℝ) : ℂ) := by
      ext t; exact (hsq_eq t).symm
    rw [hcongr_t, intervalIntegral.integral_ofReal, smul_eq_mul]
    simp [Complex.mul_re]
  -- Step 2: Countable dense family `D` of `C(Q.carrier, ℝ)` + truncated `L²` densities `ρ_r(z) = min (ρ z) (r + 1)`!
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense C(Q.carrier, ℝ)
  have hD_ne : D.Nonempty := by
    obtain ⟨ψ, hψ, _⟩ := Metric.mem_closure_iff.mp (hD_dense 0) 1 one_pos
    exact ⟨ψ, hψ⟩
  obtain ⟨ψ_seq, hψ_range⟩ := hD_count.exists_eq_range hD_ne
  let φ_seq : ℕ → EuclideanVec d → ℝ := fun m y =>
    let f : EuclideanVec d → ℝ := fun x => if h : x ∈ Q.carrier then ψ_seq m ⟨x, h⟩ else 0
    f y - ∫ x, f x ∂(polytopeProbMeasure Q)
  let ρ_seq : ℕ → BilliardPhase d → ℝ := fun r z => min (max (ρ z) 0) ((r : ℝ) + 1)
  have hφ_seq_lp : ∀ m : ℕ, MemLp (φ_seq m) 2 (polytopeProbMeasure Q) := fun m => by
    let f : EuclideanVec d → ℝ := fun x => if h : x ∈ Q.carrier then ψ_seq m ⟨x, h⟩ else 0
    have hf_meas : Measurable f := by
      have hcl : IsClosed Q.carrier := (isCompact_carrier_polytope Q).isClosed
      refine measurable_of_isOpen fun U hU => ?_
      have hsplit : f ⁻¹' U = (Subtype.val '' ((ψ_seq m) ⁻¹' U)) ∪ (Q.carrierᶜ ∩ if (0 : ℝ) ∈ U then Set.univ else ∅) := by
        ext y
        by_cases hy : y ∈ Q.carrier
        · simp only [Set.mem_preimage, f, hy, ↓reduceDIte, Set.mem_union, Set.mem_image,
            Set.mem_inter_iff, Set.mem_compl_iff, not_true_eq_false, false_and, or_false]
          exact ⟨fun h => ⟨⟨y, hy⟩, h, rfl⟩, fun ⟨⟨y', _⟩, h, heq⟩ => heq ▸ h⟩
        · simp only [Set.mem_preimage, f, hy, ↓reduceDIte, Set.mem_union, Set.mem_image,
            Set.mem_inter_iff, Set.mem_compl_iff, not_false_eq_true, true_and]
          constructor
          · intro h; right; simp [h]
          · rintro (⟨⟨y', hy'⟩, _, rfl⟩ | h)
            · exact absurd hy' hy
            · split_ifs at h with h0; exact h0; exact absurd h (Set.notMem_empty _)
      rw [hsplit]
      refine MeasurableSet.union ?_ (hcl.measurableSet.compl.inter (by split_ifs <;> simp))
      exact (MeasurableEmbedding.subtypeVal hcl.measurableSet).measurableSet_image.mpr (hU.preimage (ψ_seq m).continuous).measurableSet
    have hf_lp : MemLp f 2 (polytopeProbMeasure Q) :=
      MemLp.of_bound hf_meas.aestronglyMeasurable ‖ψ_seq m‖ (Eventually.of_forall fun y => by
        dsimp only [f]; split_ifs with hy
        · exact ContinuousMap.norm_coe_le_norm (ψ_seq m) ⟨y, hy⟩
        · simp)
    exact hf_lp.sub (memLp_const _)
  have hφ_seq_zero : ∀ m : ℕ, ∫ y, φ_seq m y ∂(polytopeProbMeasure Q) = 0 := fun m => by
    let f : EuclideanVec d → ℝ := fun x => if h : x ∈ Q.carrier then ψ_seq m ⟨x, h⟩ else 0
    have hf_int : Integrable f (polytopeProbMeasure Q) := by
      have h1 : MemLp (fun y => φ_seq m y + ∫ x, f x ∂(polytopeProbMeasure Q)) 2 (polytopeProbMeasure Q) :=
        (hφ_seq_lp m).add (memLp_const (∫ x, f x ∂(polytopeProbMeasure Q)))
      have heq : (fun y => φ_seq m y + ∫ x, f x ∂(polytopeProbMeasure Q)) = f := funext fun y => by simp [φ_seq, f]
      exact (heq ▸ h1).integrable one_le_two
    simp only [φ_seq]
    rw [integral_sub hf_int (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
  have hρ_seq_lp : ∀ r : ℕ, MemLp (ρ_seq r) 2 (billiardMeasure Q) := fun r =>
    MemLp.of_bound
      ((hρ_int.aestronglyMeasurable.sup aestronglyMeasurable_const).inf aestronglyMeasurable_const)
      ((r : ℝ) + 1)
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (le_max_right _ _) (by positivity))]
        exact min_le_right _ _)
  -- Pair `(m, r) : ℕ × ℕ` via `Nat.unpair` and apply `exists_densityOne_of_countable_cesaro_zero`!
  let g_pair : ℕ → ℝ → ℝ := fun k t =>
    let mr := Nat.unpair k
    (∫ z, φ_seq mr.1 (Φ_Q.flow t z).1 * ρ_seq mr.2 z ∂(billiardMeasure Q)) ^ 2
  have hg_nonneg : ∀ k t, 0 ≤ g_pair k t := fun _ _ => sq_nonneg _
  have hg_cont : ∀ k, Continuous (g_pair k) := fun k =>
    (hcesaro_sq (φ_seq (Nat.unpair k).1) (ρ_seq (Nat.unpair k).2)
      (hφ_seq_lp _) (hφ_seq_zero _) (hρ_seq_lp _)).1
  have hg_cesaro : ∀ k, Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, g_pair k t) atTop (𝓝 0) := fun k =>
    (hcesaro_sq (φ_seq (Nat.unpair k).1) (ρ_seq (Nat.unpair k).2)
      (hφ_seq_lp _) (hφ_seq_zero _) (hρ_seq_lp _)).2
  obtain ⟨J, hJ_dens, hJ_tend⟩ := exists_densityOne_of_countable_cesaro_zero g_pair hg_nonneg hg_cont hg_cesaro
  refine ⟨J, hJ_dens, fun A hAm hAsub => ?_⟩
  -- Step 3: Show `m_t(A) → Vol(A) / Vol(Q)` along `atTop ⊓ 𝓟 J`!
  -- First check `‖ρ - ρ_seq r‖_{L¹} → 0` as `r → ∞` by Dominated Convergence!
  have hρ_approx : Tendsto (fun r : ℕ => ∫ z, |ρ z - ρ_seq r z| ∂(billiardMeasure Q)) atTop (𝓝 0) := by
    have h0 : ∫ _z, (0 : ℝ) ∂(billiardMeasure Q) = 0 := integral_zero _ _
    rw [← h0]
    refine tendsto_integral_of_dominated_convergence (fun z => |ρ z|)
      (fun r => continuous_abs.comp_aestronglyMeasurable (hρ_int.aestronglyMeasurable.sub (hρ_seq_lp r).aestronglyMeasurable))
      hρ_int.abs (fun r => ?_) ?_
    · filter_upwards [hρ_nonneg] with z hz
      have hmax : max (ρ z) 0 = ρ z := max_eq_left hz
      have hle : ρ_seq r z ≤ ρ z := by simp [ρ_seq, hmax]
      have hnn : 0 ≤ ρ_seq r z := le_min (le_max_right _ _) (by positivity)
      rw [Real.norm_eq_abs, abs_abs, abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg hz]
      linarith
    · filter_upwards [hρ_nonneg] with z hz
      have hmax : max (ρ z) 0 = ρ z := max_eq_left hz
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨r₀, hr₀⟩ := exists_nat_gt (ρ z)
      filter_upwards [eventually_ge_atTop r₀] with r hr
      have hlt : ρ z ≤ (r : ℝ) + 1 := by
        have : (r₀ : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        linarith
      simp [ρ_seq, hmax, min_eq_left hlt]
  -- Also `C(Q.carrier, ℝ)` is dense in `L²(polytopeProbMeasure Q; ℝ)`!
  -- Specifically, for `1_A - Vol(A)/Vol(Q)`, approximate `1_A` in `L²(polytopeProbMeasure Q)` by `ψ_seq m`!
  set cA : ℝ := (volume A).toReal / (volume Q.carrier).toReal
  have hcA_eq : cA = ∫ y, A.indicator (fun _ => (1 : ℝ)) y ∂(polytopeProbMeasure Q) := by
    rw [integral_polytopeProbMeasure, integral_indicator hAm, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_def, Measure.restrict_apply hAm, Set.inter_eq_self_of_subset_left hAsub]
    simp only [cA, div_eq_inv_mul, mul_comm]
  have h1A_lp : MemLp (A.indicator (fun _ => (1 : ℝ))) 2 (polytopeProbMeasure Q) :=
    MemLp.of_bound (measurable_const.indicator hAm).aestronglyMeasurable 1
      (Eventually.of_forall fun y => by by_cases hy : y ∈ A <;> simp [hy])
  -- Approximate `1_A` in `L²(polytopeProbMeasure Q)` by a continuous function on `Q.carrier` (`ContinuousMap`), hence by some `ψ_seq m`!
  have h1A_dense : ∀ δ > 0, ∃ m : ℕ,
      (∫ y, ((A.indicator (fun _ => (1 : ℝ)) y - cA) - φ_seq m y) ^ 2 ∂(polytopeProbMeasure Q)) ^ (1 / 2 : ℝ) < δ := by
    intro δ hδ
    -- `polytopeProbMeasure Q` is a finite Borel measure on `ℝ^d`, so `ContinuousMap` (compactly supported continuous functions) is dense in `L²`!
    have hcont_approx : ∃ g : EuclideanVec d → ℝ, Continuous g ∧
        (∫ y, (A.indicator (fun _ => (1 : ℝ)) y - g y) ^ 2 ∂(polytopeProbMeasure Q)) ^ (1 / 2 : ℝ) < δ / 4 := by
      haveI : IsFiniteMeasure (polytopeProbMeasure Q) := inferInstance
      obtain ⟨g, _, hg_dist, hg_cont, hg_lp⟩ :=
        h1A_lp.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
          (ENNReal.ofReal_pos.mpr (show 0 < δ / 8 by positivity)).ne'
      refine ⟨g, hg_cont, ?_⟩
      -- Convert `eLpNorm (1_A - g) 2 ≤ ofReal (δ / 8)` to `(∫ (1_A - g)^2)^{1/2} < δ / 4`!
      have hsub_lp : MemLp (A.indicator (fun _ => (1 : ℝ)) - g) 2 (polytopeProbMeasure Q) :=
        h1A_lp.sub hg_lp
      let w : Lp ℝ 2 (polytopeProbMeasure Q) := hsub_lp.toLp _
      have hw_norm : ‖w‖ ≤ δ / 8 := by
        rw [Lp.norm_toLp]
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hg_dist
        rwa [ENNReal.toReal_ofReal (by positivity)] at this
      have hw_sq : ‖w‖ ^ 2 = ∫ y, (A.indicator (fun _ => (1 : ℝ)) y - g y) ^ 2 ∂(polytopeProbMeasure Q) := by
        rw [L2_norm_sq_eq_integral_real]
        refine integral_congr_ae ?_
        filter_upwards [hsub_lp.coeFn_toLp] with y hy
        rw [hy, Pi.sub_apply, Real.norm_eq_abs, sq_abs]
      rw [← hw_sq, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg w)]
      linarith
    obtain ⟨g, hg_cont, hg_err⟩ := hcont_approx
    let gC : C(Q.carrier, ℝ) := ⟨Q.carrier.domRestrict g, hg_cont.comp continuous_subtypeVal⟩
    obtain ⟨ψ, hψD, hψ_dist⟩ := Metric.mem_closure_iff.mp (hD_dense gC) (δ / 4) (by positivity)
    rw [hψ_range] at hψD
    obtain ⟨m, rfl⟩ := hψD
    refine ⟨m, ?_⟩
    let fm : EuclideanVec d → ℝ := fun x => if h : x ∈ Q.carrier then ψ_seq m ⟨x, h⟩ else 0
    -- `‖(1_A - fm) - ∫ (1_A - fm)‖_{L²} ≤ ‖1_A - fm‖_{L²} ≤ ‖1_A - g‖_{L²} + ‖g - fm‖_{L²} < δ/4 + δ/4 = δ/2 < δ`!
    have hfm_lp : MemLp fm 2 (polytopeProbMeasure Q) := by
      have h1 : MemLp (fun y => φ_seq m y + ∫ x, fm x ∂(polytopeProbMeasure Q)) 2 (polytopeProbMeasure Q) :=
        (hφ_seq_lp m).add (memLp_const (∫ x, fm x ∂(polytopeProbMeasure Q)))
      have heq : (fun y => φ_seq m y + ∫ x, fm x ∂(polytopeProbMeasure Q)) = fm := funext fun y => by simp [φ_seq, fm]
      exact heq ▸ h1
    have hg_lp : MemLp g 2 (polytopeProbMeasure Q) := by
      have hmem : ∀ᵐ y ∂(polytopeProbMeasure Q), y ∈ Q.carrier := by
        unfold polytopeProbMeasure; rw [← restrict_carrier_eq_interior Q]
        exact Measure.ae_smul_measure (ae_restrict_mem (isCompact_carrier_polytope Q).isClosed.measurableSet) _
      exact MemLp.of_bound hg_cont.aestronglyMeasurable ‖gC‖ (hmem.mono fun y hy => by
        change ‖gC ⟨y, hy⟩‖ ≤ ‖gC‖
        exact ContinuousMap.norm_coe_le_norm gC ⟨y, hy⟩)
    -- Triangle inequality in `Lp ℝ 2`:
    let u₁ : Lp ℝ 2 (polytopeProbMeasure Q) := (h1A_lp.sub hg_lp).toLp _
    let u₂ : Lp ℝ 2 (polytopeProbMeasure Q) := (hg_lp.sub hfm_lp).toLp _
    let u₃ : Lp ℝ 2 (polytopeProbMeasure Q) := (h1A_lp.sub hfm_lp).toLp _
    have hu_eq : u₃ = u₁ + u₂ := by
      apply Lp.ext
      filter_upwards [(h1A_lp.sub hfm_lp).coeFn_toLp, Lp.coeFn_add u₁ u₂,
        (h1A_lp.sub hg_lp).coeFn_toLp, (hg_lp.sub hfm_lp).coeFn_toLp] with y h0 ha h1 h2
      rw [h0, ha, Pi.add_apply, h1, h2, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply]; ring
    have hnorm_u1 : ‖u₁‖ < δ / 4 := by
      have hsq : ‖u₁‖ ^ 2 = ∫ y, (A.indicator (fun _ => (1 : ℝ)) y - g y) ^ 2 ∂(polytopeProbMeasure Q) := by
        rw [L2_norm_sq_eq_integral_real]
        refine integral_congr_ae ?_
        filter_upwards [(h1A_lp.sub hg_lp).coeFn_toLp] with y hy
        rw [hy, Pi.sub_apply, Real.norm_eq_abs, sq_abs]
      rw [← Real.sqrt_sq (norm_nonneg u₁), hsq, Real.sqrt_eq_rpow]
      exact hg_err
    have hnorm_u2 : ‖u₂‖ ≤ δ / 4 := by
      have hmem : ∀ᵐ y ∂(polytopeProbMeasure Q), y ∈ Q.carrier := by
        unfold polytopeProbMeasure; rw [← restrict_carrier_eq_interior Q]
        exact Measure.ae_smul_measure (ae_restrict_mem (isCompact_carrier_polytope Q).isClosed.measurableSet) _
      have hsq : ‖u₂‖ ^ 2 ≤ (δ / 4) ^ 2 := by
        rw [L2_norm_sq_eq_integral_real]
        have hle : ∫ y, ‖u₂ y‖ ^ 2 ∂(polytopeProbMeasure Q) ≤ ∫ _y, (δ / 4) ^ 2 ∂(polytopeProbMeasure Q) := by
          refine integral_mono_ae ((Lp.memLp u₂).norm.integrable_sq) (integrable_const _) ?_
          filter_upwards [(hg_lp.sub hfm_lp).coeFn_toLp, hmem] with y hy hyQ
          rw [hy, Pi.sub_apply, Real.norm_eq_abs, sq_abs]
          have hpt : |g y - fm y| ≤ δ / 4 := by
            have h1 : dist (gC ⟨y, hyQ⟩) (ψ_seq m ⟨y, hyQ⟩) ≤ dist gC (ψ_seq m) :=
              ContinuousMap.dist_apply_le_dist (⟨y, hyQ⟩ : Q.carrier)
            simp only [fm, hyQ, ↓reduceDIte]
            change |gC ⟨y, hyQ⟩ - ψ_seq m ⟨y, hyQ⟩| ≤ δ / 4
            rw [← Real.dist_eq]
            exact h1.trans hψ_dist.le
          exact sq_le_sq' (by linarith [abs_le.mp hpt]) (abs_le.mp hpt).2
        simpa using hle
      nlinarith [norm_nonneg u₂]
    have hnorm_u3 : ‖u₃‖ < δ / 2 := by
      calc ‖u₃‖ = ‖u₁ + u₂‖ := by rw [hu_eq]
        _ ≤ ‖u₁‖ + ‖u₂‖ := norm_add_le u₁ u₂
        _ < δ / 4 + δ / 4 := by linarith
        _ = δ / 2 := by ring
    -- Subtracting the mean only decreases `L²` norm: `∫ (h - ∫ h)^2 = ∫ h^2 - (∫ h)^2 ≤ ∫ h^2`!
    have hvar : ∫ y, ((A.indicator (fun _ => (1 : ℝ)) y - cA) - φ_seq m y) ^ 2 ∂(polytopeProbMeasure Q) ≤
        ‖u₃‖ ^ 2 := by
      set d_fun : EuclideanVec d → ℝ := fun y => A.indicator (fun _ => (1 : ℝ)) y - fm y
      set μd : ℝ := ∫ y, d_fun y ∂(polytopeProbMeasure Q)
      have hd_lp : MemLp d_fun 2 (polytopeProbMeasure Q) := h1A_lp.sub hfm_lp
      have hd_int : Integrable d_fun (polytopeProbMeasure Q) := hd_lp.integrable one_le_two
      have hμd_eq : μd = cA - ∫ y, fm y ∂(polytopeProbMeasure Q) := by
        simp only [μd, d_fun, integral_sub (h1A_lp.integrable one_le_two) (hfm_lp.integrable one_le_two), hcA_eq]
      have hrew : (fun y => ((A.indicator (fun _ => (1 : ℝ)) y - cA) - φ_seq m y) ^ 2) =
          fun y => d_fun y ^ 2 - 2 * μd * d_fun y + μd ^ 2 := by
        ext y; simp only [d_fun, φ_seq, fm, hμd_eq]; ring
      have hd_sq_int : Integrable (fun y => d_fun y ^ 2) (polytopeProbMeasure Q) :=
        hd_lp.integrable_sq
      have h12_int : Integrable (fun y => d_fun y ^ 2 - 2 * μd * d_fun y) (polytopeProbMeasure Q) :=
        hd_sq_int.sub (hd_int.const_mul (2 * μd))
      rw [hrew, integral_add h12_int (integrable_const _),
          integral_sub hd_sq_int (hd_int.const_mul (2 * μd)),
          integral_const_mul, integral_const, probReal_univ, one_smul]
      have hu3_sq : ‖u₃‖ ^ 2 = ∫ y, d_fun y ^ 2 ∂(polytopeProbMeasure Q) := by
        rw [L2_norm_sq_eq_integral_real]
        refine integral_congr_ae ?_
        filter_upwards [(h1A_lp.sub hfm_lp).coeFn_toLp] with y hy
        rw [hy, Pi.sub_apply, Real.norm_eq_abs, sq_abs]
      rw [hu3_sq]
      nlinarith [sq_nonneg μd]
    rw [← Real.sqrt_eq_rpow]
    calc Real.sqrt (∫ y, ((A.indicator (fun _ => (1 : ℝ)) y - cA) - φ_seq m y) ^ 2 ∂(polytopeProbMeasure Q))
        ≤ Real.sqrt (‖u₃‖ ^ 2) := Real.sqrt_le_sqrt hvar
      _ = ‖u₃‖ := Real.sqrt_sq (norm_nonneg u₃)
      _ < δ / 2 := hnorm_u3
      _ < δ := half_lt_self hδ
  -- Step 4: Conclude convergence along `atTop ⊓ 𝓟 J` for arbitrary `ε > 0`!
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- Pick `r` so `∫ |ρ - ρ_seq r| < ε / 6`.
  obtain ⟨r, hr⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hρ_approx (ε / 6) (by positivity))
  have hr_err : ∫ z, |ρ z - ρ_seq r z| ∂(billiardMeasure Q) < ε / 6 := by
    have := hr r le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at this
    exact this
  -- Pick `m` so `‖(1_A - cA) - φ_seq m‖_{L²} < ε / (3 * (r + 2))`!
  have hr_pos : (0 : ℝ) < (r : ℝ) + 2 := by positivity
  obtain ⟨m, hm_err⟩ := h1A_dense (ε / (3 * ((r : ℝ) + 2))) (by positivity)
  -- For `k = Nat.pair m r`, `g_pair k t → 0` along `atTop ⊓ 𝓟 J`!
  have hk_tend := Metric.tendsto_nhds.mp (hJ_tend (Nat.pair m r)) ((ε / 3) ^ 2) (by positivity)
  filter_upwards [hk_tend] with t ht
  -- Rewrite `billiardFlowMap Q t` as `Φ_Q.flow t` inside the integral (`hagree t`)!
  have hmt_eq : ∫ z, A.indicator (fun _ => (1 : ℝ)) (billiardFlowMap Q t z).1 * ρ z ∂(billiardMeasure Q) - cA =
      ∫ z, (A.indicator (fun _ => (1 : ℝ)) (Φ_Q.flow t z).1 - cA) * ρ z ∂(billiardMeasure Q) := by
    have hint1 : Integrable (fun z => A.indicator (fun _ => (1 : ℝ)) (Φ_Q.flow t z).1 * ρ z) (billiardMeasure Q) := by
      refine hρ_int.abs.mono'
        (((measurable_const.indicator hAm).comp (measurable_fst.comp (Φ_Q.measurable_flow t))).aestronglyMeasurable.mul
          hρ_int.aestronglyMeasurable)
        (Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      by_cases h : (Φ_Q.flow t z).1 ∈ A <;> simp [h]
    have hcongr : ∫ z, A.indicator (fun _ => (1 : ℝ)) (billiardFlowMap Q t z).1 * ρ z ∂(billiardMeasure Q) =
        ∫ z, A.indicator (fun _ => (1 : ℝ)) (Φ_Q.flow t z).1 * ρ z ∂(billiardMeasure Q) := by
      refine integral_congr_ae ?_
      filter_upwards [hagree t] with z hz; rw [hz]
    rw [hcongr, show (fun z => (A.indicator (fun _ => (1 : ℝ)) (Φ_Q.flow t z).1 - cA) * ρ z) =
        fun z => A.indicator (fun _ => (1 : ℝ)) (Φ_Q.flow t z).1 * ρ z - cA * ρ z from by ext z; ring,
      integral_sub hint1 (hρ_int.const_mul cA), integral_const_mul, hρ_one, mul_one]
  rw [Real.dist_eq, hmt_eq]
  -- Split `(1_A - cA) * ρ = (1_A - cA) * (ρ - ρ_seq r) + ((1_A - cA) - φ_seq m) * ρ_seq r + φ_seq m * ρ_seq r`!
  have hterm1 : |∫ z, (A.indicator (fun _ => (1 : ℝ)) (Φ_Q.flow t z).1 - cA) * (ρ z - ρ_seq r z) ∂(billiardMeasure Q)| < ε / 3 := by
    have hcA_bdd : 0 ≤ cA ∧ cA ≤ 1 := by
      refine ⟨div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg, (div_le_one (volume_carrier_pos Q)).mpr ?_⟩
      exact ENNReal.toReal_mono ((isCompact_carrier_polytope Q).measure_lt_top.ne) (measure_mono hAsub)
    have hpt : ∀ z, |(A.indicator (fun _ => (1 : ℝ)) (Φ_Q.flow t z).1 - cA) * (ρ z - ρ_seq r z)| ≤
        2 * |ρ z - ρ_seq r z| := fun z => by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      by_cases h : (Φ_Q.flow t z).1 ∈ A
      · simp only [Set.indicator_of_mem h]; rw [abs_le]; constructor <;> linarith
      · simp only [Set.indicator_of_notMem h, zero_sub, abs_neg, abs_of_nonneg hcA_bdd.1]; linarith
    calc |∫ z, (A.indicator (fun _ => (1 : ℝ)) (Φ_Q.flow t z).1 - cA) * (ρ z - ρ_seq r z) ∂(billiardMeasure Q)|
        ≤ ∫ z, |(A.indicator (fun _ => (1 : ℝ)) (Φ_Q.flow t z).1 - cA) * (ρ z - ρ_seq r z)| ∂(billiardMeasure Q) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ z, 2 * |ρ z - ρ_seq r z| ∂(billiardMeasure Q) := by
          refine integral_mono_ae ?_ ((hρ_int.sub ((hρ_seq_lp r).integrable one_le_two)).abs.const_mul 2)
            (Eventually.of_forall hpt)
          refine ((hρ_int.sub ((hρ_seq_lp r).integrable one_le_two)).abs.const_mul 2).mono' ?_
            (Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hpt z)
          exact continuous_abs.comp_aestronglyMeasurable
            ((((measurable_const.indicator hAm).comp (measurable_fst.comp (Φ_Q.measurable_flow t))).aestronglyMeasurable.sub
              aestronglyMeasurable_const).mul (hρ_int.aestronglyMeasurable.sub (hρ_seq_lp r).aestronglyMeasurable))
      _ = 2 * ∫ z, |ρ z - ρ_seq r z| ∂(billiardMeasure Q) := integral_const_mul _ _
      _ < ε / 3 := by linarith
  have hterm2 : |∫ z, ((A.indicator (fun _ => (1 : ℝ)) (Φ_Q.flow t z).1 - cA) - φ_seq m (Φ_Q.flow t z).1) * ρ_seq r z ∂(billiardMeasure Q)| < ε / 3 := by
    have hρr_le : ∀ z, |ρ_seq r z| ≤ (r : ℝ) + 1 := fun z => by
      rw [abs_of_nonneg (le_min (le_max_right _ _) (by positivity))]; exact min_le_right _ _
    set ψ_err : EuclideanVec d → ℝ := fun y => (A.indicator (fun _ => (1 : ℝ)) y - cA) - φ_seq m y
    have hψ_lp : MemLp ψ_err 2 (polytopeProbMeasure Q) := (h1A_lp.sub (memLp_const cA)).sub (hφ_seq_lp m)
    have hmp_fst_Q : MeasurePreserving (Prod.fst : BilliardPhase d → EuclideanVec d)
        (billiardMeasure Q) (polytopeProbMeasure Q) := by
      rw [billiardMeasure_eq_prod Q]; exact MeasureTheory.measurePreserving_fst
    -- Bound by `((r + 1)) * ∫ |ψ_err (Φ_t z).1| = (r + 1) * ∫ |ψ_err y| d(polytopeProbMeasure Q) ≤ (r + 1) * (∫ ψ_err^2)^{1/2}`!
    have hstep1 : |∫ z, ψ_err (Φ_Q.flow t z).1 * ρ_seq r z ∂(billiardMeasure Q)| ≤
        ((r : ℝ) + 1) * ∫ y, |ψ_err y| ∂(polytopeProbMeasure Q) := by
      have hint_abs : Integrable (fun z => |ψ_err (Φ_Q.flow t z).1|) (billiardMeasure Q) :=
        ((hψ_lp.comp_measurePreserving hmp_fst_Q).comp_measurePreserving
          (Φ_Q.measurePreserving t)).integrable one_le_two |>.abs
      have h1 : |∫ z, ψ_err (Φ_Q.flow t z).1 * ρ_seq r z ∂(billiardMeasure Q)| ≤
          ∫ z, ((r : ℝ) + 1) * |ψ_err (Φ_Q.flow t z).1| ∂(billiardMeasure Q) := by
        refine le_trans abs_integral_le_integral_abs (integral_mono_ae ?_ (hint_abs.const_mul _) (Eventually.of_forall fun z => ?_))
        · exact ((hψ_lp.comp_measurePreserving hmp_fst_Q).comp_measurePreserving
            (Φ_Q.measurePreserving t) |>.integrable_mul (hρ_seq_lp r)).abs
        · dsimp only; rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hρr_le z) (abs_nonneg _)
      rw [integral_const_mul] at h1
      have hmp_comp : MeasurePreserving (fun z : BilliardPhase d => (Φ_Q.flow t z).1)
          (billiardMeasure Q) (polytopeProbMeasure Q) :=
        hmp_fst_Q.comp (Φ_Q.measurePreserving t)
      have heq_int : ∫ z, |ψ_err (Φ_Q.flow t z).1| ∂(billiardMeasure Q) =
          ∫ y, |ψ_err y| ∂(polytopeProbMeasure Q) := by
        have hch := integral_map hmp_comp.measurable.aemeasurable
          (f := fun y => |ψ_err y|)
          (by rw [hmp_comp.map_eq]; exact (hψ_lp.integrable one_le_two).abs.aestronglyMeasurable)
        rw [hmp_comp.map_eq] at hch
        exact hch.symm
      rwa [heq_int] at h1
    -- By Cauchy–Schwarz (`(∫ |ψ_err|)^2 ≤ ∫ ψ_err^2` on probability space):
    have hcs : ∫ y, |ψ_err y| ∂(polytopeProbMeasure Q) ≤
        (∫ y, ψ_err y ^ 2 ∂(polytopeProbMeasure Q)) ^ (1 / 2 : ℝ) := by
      have hsq : (∫ y, |ψ_err y| ∂(polytopeProbMeasure Q)) ^ 2 ≤ ∫ y, ψ_err y ^ 2 ∂(polytopeProbMeasure Q) := by
        set B := ∫ y, |ψ_err y| ∂(polytopeProbMeasure Q)
        have hnn : 0 ≤ ∫ y, (|ψ_err y| - B) ^ 2 ∂(polytopeProbMeasure Q) := integral_nonneg fun _ => sq_nonneg _
        have hexp : (fun y => (|ψ_err y| - B) ^ 2) = fun y => ψ_err y ^ 2 - 2 * B * |ψ_err y| + B ^ 2 := by
          ext y; rw [sub_sq, sq_abs]; ring
        have hψsq_int : Integrable (fun y => ψ_err y ^ 2) (polytopeProbMeasure Q) :=
          hψ_lp.integrable_sq
        have h12_int : Integrable (fun y => ψ_err y ^ 2 - 2 * B * |ψ_err y|) (polytopeProbMeasure Q) :=
          hψsq_int.sub ((hψ_lp.integrable one_le_two).abs.const_mul (2 * B))
        rw [hexp, integral_add h12_int (integrable_const _),
          integral_sub hψsq_int ((hψ_lp.integrable one_le_two).abs.const_mul (2 * B)),
          integral_const_mul, integral_const, probReal_univ, one_smul] at hnn
        nlinarith
      rw [← Real.sqrt_eq_rpow]
      exact (Real.sqrt_sq (integral_nonneg fun _ => abs_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hsq)
    calc |∫ z, ψ_err (Φ_Q.flow t z).1 * ρ_seq r z ∂(billiardMeasure Q)|
        ≤ ((r : ℝ) + 1) * (∫ y, ψ_err y ^ 2 ∂(polytopeProbMeasure Q)) ^ (1 / 2 : ℝ) :=
          hstep1.trans (mul_le_mul_of_nonneg_left hcs (by positivity))
      _ ≤ ((r : ℝ) + 2) * (∫ y, ψ_err y ^ 2 ∂(polytopeProbMeasure Q)) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (integral_nonneg fun _ => sq_nonneg _) _)
      _ < ((r : ℝ) + 2) * (ε / (3 * ((r : ℝ) + 2))) := mul_lt_mul_of_pos_left hm_err hr_pos
      _ = ε / 3 := by field_simp [hr_pos.ne']
  have hterm3 : |∫ z, φ_seq m (Φ_Q.flow t z).1 * ρ_seq r z ∂(billiardMeasure Q)| < ε / 3 := by
    simp only [g_pair, Nat.unpair_pair, Real.dist_eq, sub_zero] at ht
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs] at ht
    nlinarith [abs_nonneg (∫ z, φ_seq m (Φ_Q.flow t z).1 * ρ_seq r z ∂(billiardMeasure Q)), hε]
  -- Combine the 3 terms!
  have hmp_fst_Q : MeasurePreserving (Prod.fst : BilliardPhase d → EuclideanVec d)
      (billiardMeasure Q) (polytopeProbMeasure Q) := by
    rw [billiardMeasure_eq_prod Q]; exact MeasureTheory.measurePreserving_fst
  have hintA : Integrable (fun z => (A.indicator (fun _ => (1 : ℝ)) (Φ_Q.flow t z).1 - cA) * (ρ z - ρ_seq r z))
      (billiardMeasure Q) := by
    have hcA_bdd : 0 ≤ cA ∧ cA ≤ 1 := by
      refine ⟨div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg, (div_le_one (volume_carrier_pos Q)).mpr ?_⟩
      exact ENNReal.toReal_mono ((isCompact_carrier_polytope Q).measure_lt_top.ne) (measure_mono hAsub)
    refine ((hρ_int.sub ((hρ_seq_lp r).integrable one_le_two)).abs.const_mul 2).mono'
      ((((measurable_const.indicator hAm).comp (measurable_fst.comp (Φ_Q.measurable_flow t))).aestronglyMeasurable.sub
        aestronglyMeasurable_const).mul (hρ_int.aestronglyMeasurable.sub (hρ_seq_lp r).aestronglyMeasurable))
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        by_cases h : (Φ_Q.flow t z).1 ∈ A
        · simp only [Set.indicator_of_mem h]; rw [abs_le]; constructor <;> linarith
        · simp only [Set.indicator_of_notMem h, zero_sub, abs_neg, abs_of_nonneg hcA_bdd.1]; linarith)
  have hintB : Integrable (fun z => ((A.indicator (fun _ => (1 : ℝ)) (Φ_Q.flow t z).1 - cA) - φ_seq m (Φ_Q.flow t z).1) * ρ_seq r z)
      (billiardMeasure Q) :=
    (((h1A_lp.sub (memLp_const cA)).sub (hφ_seq_lp m)).comp_measurePreserving
      hmp_fst_Q |>.comp_measurePreserving (Φ_Q.measurePreserving t)).integrable_mul (hρ_seq_lp r)
  have hintC : Integrable (fun z => φ_seq m (Φ_Q.flow t z).1 * ρ_seq r z) (billiardMeasure Q) :=
    (((hφ_seq_lp m).comp_measurePreserving hmp_fst_Q).comp_measurePreserving
      (Φ_Q.measurePreserving t)).integrable_mul (hρ_seq_lp r)
  have hsum_fun : (fun z => (A.indicator (fun _ => (1 : ℝ)) (Φ_Q.flow t z).1 - cA) * ρ z) =
      fun z => (A.indicator (fun _ => (1 : ℝ)) (Φ_Q.flow t z).1 - cA) * (ρ z - ρ_seq r z) +
        (((A.indicator (fun _ => (1 : ℝ)) (Φ_Q.flow t z).1 - cA) - φ_seq m (Φ_Q.flow t z).1) * ρ_seq r z +
        φ_seq m (Φ_Q.flow t z).1 * ρ_seq r z) := by
    ext z; ring
  have hintBC : Integrable (fun z : BilliardPhase d =>
      ((A.indicator (fun _ => (1 : ℝ)) (Φ_Q.flow t z).1 - cA) - φ_seq m (Φ_Q.flow t z).1) * ρ_seq r z +
      φ_seq m (Φ_Q.flow t z).1 * ρ_seq r z) (billiardMeasure Q) := hintB.add hintC
  rw [hsum_fun, integral_add hintA hintBC, integral_add hintB hintC]
  calc _ ≤ |∫ z, (A.indicator (fun _ => (1 : ℝ)) (Φ_Q.flow t z).1 - cA) * (ρ z - ρ_seq r z) ∂(billiardMeasure Q)| +
           (|∫ z, ((A.indicator (fun _ => (1 : ℝ)) (Φ_Q.flow t z).1 - cA) - φ_seq m (Φ_Q.flow t z).1) * ρ_seq r z ∂(billiardMeasure Q)| +
           |∫ z, φ_seq m (Φ_Q.flow t z).1 * ρ_seq r z ∂(billiardMeasure Q)|) :=
        le_trans (abs_add_le _ _) (add_le_add le_rfl (abs_add_le _ _))
    _ < ε / 3 + (ε / 3 + ε / 3) := by linarith
    _ = ε := by ring

/-- **Corollary 1.4 (A cloud of particles fills its container).**
    For every bounded polytope `Q ⊂ ℝ^d` (`d ≥ 2`) with connected interior and every probability
    density `ρ` on `Q × S^{d-1}` with respect to `billiardMeasure Q`, there is a single
    measurable set `J ⊆ [0, ∞)` of density one (`HasDensityOne J`) such that for **every**
    Lebesgue-measurable subset `A ⊆ Q.carrier` (`NullMeasurableSet A volume`), the probability
    `m_t(A)` that the particle lies in `A` at time `t` converges to `Vol_d(A) / Vol_d(Q)` as
    `t → ∞` along `J`. -/
theorem corollary_1_4_container_filling (Q : BoundedPolytope d hd)
    (ρ : BilliardPhase d → ℝ)
    (hρ_int : Integrable ρ (billiardMeasure Q))
    (hρ_nonneg : ∀ᵐ z ∂(billiardMeasure Q), 0 ≤ ρ z)
    (hρ_one : ∫ z, ρ z ∂(billiardMeasure Q) = 1) :
    ∃ J : Set ℝ, HasDensityOne J ∧
      ∀ A : Set (EuclideanVec d), NullMeasurableSet A volume → A ⊆ Q.carrier →
        Tendsto
          (fun t : ℝ =>
            ∫ z, (A.indicator (fun _ => (1 : ℝ)) (billiardFlowMap Q t z).1) * ρ z ∂(billiardMeasure Q))
          (atTop ⊓ 𝓟 J)
          (𝓝 ((volume A).toReal / (volume Q.carrier).toReal)) := by
  letI : IsProbabilityMeasure (billiardMeasure Q) := billiardMeasure_isProbabilityMeasure Q
  letI : IsProbabilityMeasure (polytopeProbMeasure Q) := isProbabilityMeasure_polytopeProbMeasure Q
  letI : IsProbabilityMeasure (sphereProbMeasure d) :=
    isProbabilityMeasure_sphereProbMeasure (by omega)
  obtain ⟨Φ_Q, _, hagree, _, _⟩ := exists_strong_billiard_flow Q
  obtain ⟨J, hJ_dens, hJ_borel⟩ := corollary_1_4_container_filling_borel Q ρ hρ_int hρ_nonneg hρ_one
  refine ⟨J, hJ_dens, fun A hA_null hAsub => ?_⟩
  rcases hA_null with ⟨B₀, hB₀_meas, hAB₀⟩
  let B : Set (EuclideanVec d) := B₀ ∩ Q.carrier
  have hB_meas : MeasurableSet B := hB₀_meas.inter (isCompact_carrier_polytope Q).isClosed.measurableSet
  have hB_sub : B ⊆ Q.carrier := Set.inter_subset_right
  have hAB : (A : Set (EuclideanVec d)) =ᵐ[volume] B := by
    filter_upwards [hAB₀] with y hy
    exact ⟨fun h => ⟨hy.mp h, hAsub h⟩, fun h => hy.mpr h.1⟩
  have hvol_eq : volume A = volume B := measure_congr hAB
  have hpoly_ac : polytopeProbMeasure Q ≪ volume := by
    unfold polytopeProbMeasure
    exact Measure.AbsolutelyContinuous.smul_left Measure.restrict_le_self.absolutelyContinuous _
  have hmp_fst_Q : MeasurePreserving (Prod.fst : BilliardPhase d → EuclideanVec d)
      (billiardMeasure Q) (polytopeProbMeasure Q) := by
    rw [billiardMeasure_eq_prod Q]; exact MeasureTheory.measurePreserving_fst
  have hint_eq : ∀ t : ℝ,
      ∫ z, (A.indicator (fun _ => (1 : ℝ)) (billiardFlowMap Q t z).1) * ρ z ∂(billiardMeasure Q) =
      ∫ z, (B.indicator (fun _ => (1 : ℝ)) (billiardFlowMap Q t z).1) * ρ z ∂(billiardMeasure Q) := by
    intro t
    have hmp_t : MeasurePreserving (fun z : BilliardPhase d => (Φ_Q.flow t z).1)
        (billiardMeasure Q) (polytopeProbMeasure Q) :=
      hmp_fst_Q.comp (Φ_Q.measurePreserving t)
    have hAB_poly : ∀ᵐ y ∂(polytopeProbMeasure Q), (y ∈ A) ↔ (y ∈ B) := hpoly_ac hAB
    have hAB_flow : ∀ᵐ z ∂(billiardMeasure Q), ((Φ_Q.flow t z).1 ∈ A) ↔ ((Φ_Q.flow t z).1 ∈ B) :=
      hmp_t.quasiMeasurePreserving.ae hAB_poly
    refine integral_congr_ae ?_
    filter_upwards [hagree t, hAB_flow] with z hz hiff
    rw [← hz]
    by_cases h : (Φ_Q.flow t z).1 ∈ A
    · simp [Set.indicator_of_mem h, Set.indicator_of_mem (hiff.mp h)]
    · simp [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hiff.mpr h)]
  simp_rw [hint_eq, hvol_eq]
  exact hJ_borel B hB_meas hB_sub

end Corollary14

/-! ## Section 3: Corollary 5.5 (Several Noninteracting Particles) -/

section Corollary55

variable {d : ℕ} {hd : 2 ≤ d}

/-- `k`-fold product of a measure-preserving flow on `(Fin k → X, Measure.pi fun _ => μ)`. -/
def MeasurePreservingFlow.prodPi {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] (Φ : MeasurePreservingFlow X μ) (k : ℕ) :
    MeasurePreservingFlow (Fin k → X) (Measure.pi fun _ : Fin k => μ) where
  flow t z i := Φ.flow t (z i)
  measurable_flow t := measurable_pi_iff.mpr fun i => (Φ.measurable_flow t).comp (measurable_pi_apply i)
  measurePreserving t := by
    refine ⟨measurable_pi_iff.mpr fun i => (Φ.measurable_flow t).comp (measurable_pi_apply i), ?_⟩
    rw [Measure.pi_map_pi (fun _ => (Φ.measurable_flow t).aemeasurable)]
    congr 1; funext i; exact (Φ.measurePreserving t).map_eq
  flow_zero z := funext fun i => Φ.flow_zero (z i)
  flow_add s t := by
    have hcoord : ∀ i : Fin k, (fun z : Fin k → X => Φ.flow (s + t) (z i)) =ᵐ[Measure.pi fun _ : Fin k => μ]
        (fun z => Φ.flow s (Φ.flow t (z i))) := fun i =>
      (MeasureTheory.measurePreserving_eval (fun _ : Fin k => μ) i).quasiMeasurePreserving.ae (Φ.flow_add s t)
    filter_upwards [ae_all_iff.mpr hcoord] with z hz
    exact funext hz

/-- Measure-preserving equivalence `(Fin (k + 1) → X) ≃ᵐ (Fin k → X) × X` splitting off the last coordinate. -/
noncomputable def piSplitLastEquiv (X : Type*) [MeasurableSpace X] (k : ℕ) :
    (Fin (k + 1) → X) ≃ᵐ (Fin k → X) × X :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => X) (Fin.last k)).trans
    (MeasurableEquiv.prodComm)

lemma measurePreserving_piSplitLast {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (k : ℕ) :
    MeasurePreserving (piSplitLastEquiv X k)
      (Measure.pi fun _ : Fin (k + 1) => μ)
      ((Measure.pi fun _ : Fin k => μ).prod μ) :=
  Measure.measurePreserving_swap.comp
    (MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => μ) (Fin.last k))

/-- Strong continuity of `Φ.prodPi k` for every `k : ℕ`. -/
theorem StronglyContinuousKoopman.prodPi {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {Φ : MeasurePreservingFlow X μ}
    (hstrong : Φ.StronglyContinuousKoopman) :
    ∀ k : ℕ, (Φ.prodPi k).StronglyContinuousKoopman := by
  intro k
  induction k with
  | zero =>
    intro f
    have hconst : ∀ t : ℝ, (Φ.prodPi 0).koopmanOp t f = f := fun t => by
      apply Lp.ext
      filter_upwards [coeFn_koopmanOp (Φ.prodPi 0) t f] with z hz
      rw [hz]; congr 1; exact Subsingleton.elim _ _
    simp_rw [hconst]; exact continuous_const
  | succ k ih =>
    have hprod_strong : ((Φ.prodPi k).prod Φ).StronglyContinuousKoopman :=
      StronglyContinuousKoopman.prod ih hstrong
    let e := piSplitLastEquiv X k
    have hmp := measurePreserving_piSplitLast μ k
    have hcomm_pt : ∀ (t : ℝ) (z : Fin (k + 1) → X),
        e ((Φ.prodPi (k + 1)).flow t z) = ((Φ.prodPi k).prod Φ).flow t (e z) := fun t z => by
      apply Prod.ext
      · funext i; rfl
      · rfl
    -- `lpPullback e.symm hmp.symm` is a linear isometry intertwining `(Φ.prodPi (k+1)).koopmanOp t` and `((Φ.prodPi k).prod Φ).koopmanOp t`!
    have hmp_inv : MeasurePreserving e.symm ((Measure.pi fun _ : Fin k => μ).prod μ)
        (Measure.pi fun _ : Fin (k + 1) => μ) := hmp.symm e
    have hcomm_inv : ∀ t : ℝ, (e.symm : (Fin k → X) × X → (Fin (k + 1) → X)) ∘ ((Φ.prodPi k).prod Φ).flow t =ᵐ[(Measure.pi fun _ => μ).prod μ]
        (Φ.prodPi (k + 1)).flow t ∘ e.symm := fun t => Eventually.of_forall fun p => by
      apply e.injective
      change e (e.symm (((Φ.prodPi k).prod Φ).flow t p)) = e ((Φ.prodPi (k + 1)).flow t (e.symm p))
      rw [e.apply_symm_apply, hcomm_pt t (e.symm p), e.apply_symm_apply]
    intro g
    have hcont := hprod_strong (MeasurePreservingFlow.lpPullback e.symm hmp_inv g)
    have hisom : Isometry (MeasurePreservingFlow.lpPullback e.symm hmp_inv) :=
      (MeasurePreservingFlow.lpPullback e.symm hmp_inv).isometry
    have heq : (fun t => MeasurePreservingFlow.lpPullback e.symm hmp_inv ((Φ.prodPi (k + 1)).koopmanOp t g)) =
        fun t => ((Φ.prodPi k).prod Φ).koopmanOp t (MeasurePreservingFlow.lpPullback e.symm hmp_inv g) :=
      funext fun t => (MeasurePreservingFlow.koopmanOp_lpPullback ((Φ.prodPi k).prod Φ) (Φ.prodPi (k + 1)) e.symm hmp_inv hcomm_inv t g).symm
    rw [Metric.continuous_iff]
    intro t₀ ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.mp (heq ▸ hcont) t₀ ε hε
    refine ⟨δ, hδ, fun t ht => ?_⟩
    rw [← hisom.dist_eq]
    exact hball t ht

/-- Closed velocity-only subspace of `L²((Q × S^{d-1})^k, μ_Q^k)`: functions depending only on `(v₁, ..., v_k)`. -/
noncomputable def velOnlySubspace (Q : BoundedPolytope d hd) (k : ℕ) :
    Submodule ℂ (Lp ℂ 2 (Measure.pi fun _ : Fin k => billiardMeasure Q)) :=
  letI : IsProbabilityMeasure (billiardMeasure Q) := billiardMeasure_isProbabilityMeasure Q
  letI : IsProbabilityMeasure (polytopeProbMeasure Q) := isProbabilityMeasure_polytopeProbMeasure Q
  letI : IsProbabilityMeasure (sphereProbMeasure d) := isProbabilityMeasure_sphereProbMeasure (by omega)
  let projVel : (Fin k → BilliardPhase d) → (Fin k → Metric.sphere (0 : EuclideanVec d) 1) :=
    fun z i => (z i).2
  have hmp : MeasurePreserving projVel (Measure.pi fun _ : Fin k => billiardMeasure Q)
      (Measure.pi fun _ : Fin k => sphereProbMeasure d) := by
    refine ⟨measurable_pi_iff.mpr fun i => measurable_snd.comp (measurable_pi_apply i), ?_⟩
    rw [Measure.pi_map_pi (fun _ => measurable_snd.aemeasurable)]
    congr 1; funext i
    rw [billiardMeasure_eq_prod]
    exact MeasureTheory.measurePreserving_snd.map_eq
  LinearMap.range (MeasurePreservingFlow.lpPullback projVel hmp).toLinearMap

private lemma isClosed_image_of_isometry {E F : Type*} [MetricSpace E] [CompleteSpace E]
    [MetricSpace F] {f : E → F} (hf : Isometry f) {S : Set E} (hS : IsClosed S) :
    IsClosed (f '' S) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u y hu hy
  choose x hxS hfx using hu
  have hCauchy : CauchySeq x := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hy.cauchySeq ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [← hf.dist_eq, hfx m, hfx n]
    exact hN m hm n hn
  obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hCauchy
  have hx₀S : x₀ ∈ S := hS.mem_of_tendsto hx₀ (Eventually.of_forall hxS)
  have hfy : Tendsto u atTop (𝓝 (f x₀)) := by
    have h1 : u = f ∘ x := funext fun n => (hfx n).symm
    rw [h1]; exact (hf.continuous.continuousAt.tendsto).comp hx₀
  exact ⟨x₀, hx₀S, tendsto_nhds_unique hfy hy⟩

/-- Inductive spectral rigidity on `(Q × S^{d-1})^k`:
    for every `k : ℕ`, `(Φ_Q.prodPi k)` has NO nonzero eigenfrequencies, and every invariant
    `L²` function lies in `velOnlySubspace Q k` (depends only on velocities)! -/
theorem prodPi_billiard_spectral_rigidity (Q : BoundedPolytope d hd)
    [IsProbabilityMeasure (billiardMeasure Q)]
    (Φ_Q : MeasurePreservingFlow (BilliardPhase d) (billiardMeasure Q))
    (hstrong : Φ_Q.StronglyContinuousKoopman)
    (hno_nz : ∀ lam : ℝ, lam ≠ 0 → Φ_Q.eigenspace lam = ⊥)
    (hE0 : ∀ g : Lp ℂ 2 (billiardMeasure Q), g ∈ Φ_Q.eigenspace 0 →
      ∃ c : Lp ℂ 2 (sphereProbMeasure d), g =ᵐ[billiardMeasure Q] fun p => c p.2) :
    ∀ k : ℕ,
      (∀ lam : ℝ, lam ≠ 0 → (Φ_Q.prodPi k).eigenspace lam = ⊥) ∧
      (∀ K : Lp ℂ 2 (Measure.pi fun _ : Fin k => billiardMeasure Q),
        K ∈ (Φ_Q.prodPi k).eigenspace 0 → K ∈ velOnlySubspace Q k) := by
  letI : IsProbabilityMeasure (polytopeProbMeasure Q) := isProbabilityMeasure_polytopeProbMeasure Q
  letI : IsProbabilityMeasure (sphereProbMeasure d) := isProbabilityMeasure_sphereProbMeasure (by omega)
  intro k
  induction k with
  | zero =>
    constructor
    · intro lam hlam
      rw [Submodule.eq_bot_iff]
      intro f hf
      have h1 := hf (Real.pi / lam)
      have hfix : (Φ_Q.prodPi 0).koopmanOp (Real.pi / lam) f = f := by
        apply Lp.ext
        filter_upwards [coeFn_koopmanOp (Φ_Q.prodPi 0) (Real.pi / lam) f] with z hz
        rw [hz]; congr 1; exact Subsingleton.elim _ _
      rw [hfix] at h1
      have hexp : Complex.exp (Complex.I * (lam : ℂ) * ((Real.pi / lam : ℝ) : ℂ)) = -1 := by
        have : Complex.I * (lam : ℂ) * ((Real.pi / lam : ℝ) : ℂ) = Real.pi * Complex.I := by
          rw [Complex.ofReal_div]; field_simp [Complex.ofReal_ne_zero.mpr hlam]
        rw [this, Complex.exp_pi_mul_I]
      rw [hexp, neg_one_smul] at h1
      have h2f : (2 : ℂ) • f = 0 := by
        calc (2 : ℂ) • f = f + f := two_smul ℂ f
          _ = f + (-f) := by conv_rhs => rw [← h1]
          _ = 0 := add_neg_cancel f
      exact (smul_eq_zero.mp h2f).resolve_left two_ne_zero
    · intro K _
      -- On `Fin 0 → X` (a singleton!), `K` is constant, hence in `velOnlySubspace Q 0`!
      let projVel : (Fin 0 → BilliardPhase d) → (Fin 0 → Metric.sphere (0 : EuclideanVec d) 1) :=
        fun z i => (z i).2
      have hmp : MeasurePreserving projVel (Measure.pi fun _ : Fin 0 => billiardMeasure Q)
          (Measure.pi fun _ : Fin 0 => sphereProbMeasure d) := by
        refine ⟨measurable_pi_iff.mpr fun i => measurable_snd.comp (measurable_pi_apply i), ?_⟩
        rw [Measure.pi_map_pi (fun _ => measurable_snd.aemeasurable)]
        congr 1; funext i; exact Fin.elim0 i
      refine ⟨constLp _ (K Fin.elim0), ?_⟩
      apply Lp.ext
      filter_upwards [Lp.coeFn_compMeasurePreserving (constLp _ (K Fin.elim0)) hmp,
        hmp.quasiMeasurePreserving.ae (coeFn_constLp (μ := Measure.pi fun _ : Fin 0 => sphereProbMeasure d) (K Fin.elim0))] with z h1 h2
      change (Lp.compMeasurePreserving projVel hmp (constLp _ (K Fin.elim0)) : (Fin 0 → BilliardPhase d) → ℂ) z = K z
      rw [h1, Function.comp_apply, h2]; congr 1; exact Subsingleton.elim _ _
  | succ k ih =>
    obtain ⟨ih_nz, ih_vel⟩ := ih
    let e := piSplitLastEquiv (BilliardPhase d) k
    have hmp := measurePreserving_piSplitLast (billiardMeasure Q) k
    have hmp_inv : MeasurePreserving e.symm
        ((Measure.pi fun _ : Fin k => billiardMeasure Q).prod (billiardMeasure Q))
        (Measure.pi fun _ : Fin (k + 1) => billiardMeasure Q) := hmp.symm e
    have hcomm_inv : ∀ t : ℝ,
        (e.symm : (Fin k → BilliardPhase d) × BilliardPhase d → (Fin (k + 1) → BilliardPhase d)) ∘
          ((Φ_Q.prodPi k).prod Φ_Q).flow t =ᵐ[(Measure.pi fun _ => billiardMeasure Q).prod (billiardMeasure Q)]
        (Φ_Q.prodPi (k + 1)).flow t ∘ e.symm := fun t => Eventually.of_forall fun p => by
      apply e.injective
      have h1 : ∀ z, e ((Φ_Q.prodPi (k + 1)).flow t z) = ((Φ_Q.prodPi k).prod Φ_Q).flow t (e z) := fun z => by
        apply Prod.ext
        · funext i; rfl
        · rfl
      change e (e.symm (((Φ_Q.prodPi k).prod Φ_Q).flow t p)) = e ((Φ_Q.prodPi (k + 1)).flow t (e.symm p))
      rw [e.apply_symm_apply, h1 (e.symm p), e.apply_symm_apply]
    constructor
    · -- Part (a): `∀ lam ≠ 0, (Φ_Q.prodPi (k+1)).eigenspace lam = ⊥`
      intro lam hlam
      rw [Submodule.eq_bot_iff]
      intro K hK
      let K' : Lp ℂ 2 ((Measure.pi fun _ : Fin k => billiardMeasure Q).prod (billiardMeasure Q)) :=
        MeasurePreservingFlow.lpPullback e.symm hmp_inv K
      have hK'_eig : K' ∈ ((Φ_Q.prodPi k).prod Φ_Q).eigenspace lam :=
        (MeasurePreservingFlow.eigenspace_pullback ((Φ_Q.prodPi k).prod Φ_Q) (Φ_Q.prodPi (k + 1))
          e.symm hmp_inv hcomm_inv lam ⟨K, hK⟩).2
      have hfac := hsOp2_spectral_factorization (Φ_Q.prodPi k) Φ_Q hstrong hno_nz hK'_eig
      have hT0 : hsOp2 K' = 0 := by
        ext h : 1
        haveI : CompleteSpace (Φ_Q.eigenspace 0) := (isClosed_eigenspace_zero Φ_Q).completeSpace_coe
        set h0 : Lp ℂ 2 (billiardMeasure Q) := ((Φ_Q.eigenspace 0).starProjection h : Lp ℂ 2 (billiardMeasure Q))
        set h1 : Lp ℂ 2 (billiardMeasure Q) := h - h0
        have hh_eq : h = h0 + h1 := by simp [h1]
        have hT_h0 : hsOp2 K' h0 = 0 := by
          have hmem := hfac.2 h0 (Submodule.starProjection_apply_mem _ h)
          rw [ih_nz lam hlam] at hmem; exact hmem
        have hT_h1 : hsOp2 K' h1 = 0 := hfac.1 h1 (Submodule.sub_starProjection_mem_orthogonal h)
        rw [hh_eq, map_add, hT_h0, hT_h1, add_zero]; rfl
      have hK'0 : K' = 0 := eq_zero_of_hsOp2_eq_zero hT0
      exact (MeasurePreservingFlow.lpPullback e.symm hmp_inv).injective (by simpa [K'] using hK'0)
    · -- Part (b): `K ∈ (Φ_Q.prodPi (k+1)).eigenspace 0 → K ∈ velOnlySubspace Q (k+1)`!
      intro K hK
      let K' : Lp ℂ 2 ((Measure.pi fun _ : Fin k => billiardMeasure Q).prod (billiardMeasure Q)) :=
        MeasurePreservingFlow.lpPullback e.symm hmp_inv K
      have hK'_eig : K' ∈ ((Φ_Q.prodPi k).prod Φ_Q).eigenspace 0 :=
        (MeasurePreservingFlow.eigenspace_pullback ((Φ_Q.prodPi k).prod Φ_Q) (Φ_Q.prodPi (k + 1))
          e.symm hmp_inv hcomm_inv 0 ⟨K, hK⟩).2
      have hfac := hsOp2_spectral_factorization (Φ_Q.prodPi k) Φ_Q hstrong hno_nz hK'_eig
      -- Show `K ∈ velOnlySubspace Q (k+1)` by proving `K` is orthogonal to `(velOnlySubspace Q (k+1))ᗮ`!
      -- Wait: `velOnlySubspace Q (k+1)` is the range of a linear isometry `L²((S^{d-1})^{k+1}) →ₗᵢ L²(Y^{k+1})`, hence CLOSED!
      let projVel : (Fin (k + 1) → BilliardPhase d) → (Fin (k + 1) → Metric.sphere (0 : EuclideanVec d) 1) :=
        fun z i => (z i).2
      have hmp_snd_Q : MeasurePreserving (Prod.snd : BilliardPhase d → Metric.sphere (0 : EuclideanVec d) 1)
          (billiardMeasure Q) (sphereProbMeasure d) := by
        rw [billiardMeasure_eq_prod Q]; exact MeasureTheory.measurePreserving_snd
      have hmpV : MeasurePreserving projVel (Measure.pi fun _ : Fin (k + 1) => billiardMeasure Q)
          (Measure.pi fun _ : Fin (k + 1) => sphereProbMeasure d) := by
        refine ⟨measurable_pi_iff.mpr fun i => measurable_snd.comp (measurable_pi_apply i), ?_⟩
        rw [Measure.pi_map_pi (fun _ => measurable_snd.aemeasurable)]
        congr 1; funext i; exact hmp_snd_Q.map_eq
      have hV_closed : IsClosed (velOnlySubspace Q (k + 1) : Set (Lp ℂ 2 (Measure.pi fun _ : Fin (k + 1) => billiardMeasure Q))) := by
        change IsClosed (Set.range (MeasurePreservingFlow.lpPullback projVel hmpV))
        rw [← Set.image_univ]
        exact isClosed_image_of_isometry (MeasurePreservingFlow.lpPullback projVel hmpV).isometry isClosed_univ
      haveI : CompleteSpace (velOnlySubspace Q (k + 1)) := hV_closed.completeSpace_coe
      -- Equivalently, `K ∈ (velOnlySubspace Q (k+1))` iff `K' ∈ V_prod` (image of `velOnlySubspace Q (k+1)` under `lpPullback e.symm`)!
      let V_prod : Submodule ℂ (Lp ℂ 2 ((Measure.pi fun _ : Fin k => billiardMeasure Q).prod (billiardMeasure Q))) :=
        (velOnlySubspace Q (k + 1)).map (MeasurePreservingFlow.lpPullback e.symm hmp_inv).toLinearMap
      have hV_prod_closed : IsClosed (V_prod : Set (Lp ℂ 2 ((Measure.pi fun _ : Fin k => billiardMeasure Q).prod (billiardMeasure Q)))) := by
        have h1 : (V_prod : Set (Lp ℂ 2 ((Measure.pi fun _ : Fin k => billiardMeasure Q).prod (billiardMeasure Q)))) =
            (MeasurePreservingFlow.lpPullback e.symm hmp_inv) ''
            (velOnlySubspace Q (k + 1) : Set (Lp ℂ 2 (Measure.pi fun _ : Fin (k + 1) => billiardMeasure Q))) := rfl
        rw [h1]
        exact isClosed_image_of_isometry (MeasurePreservingFlow.lpPullback e.symm hmp_inv).isometry hV_closed
      haveI : CompleteSpace V_prod := hV_prod_closed.completeSpace_coe
      let R : Lp ℂ 2 ((Measure.pi fun _ : Fin k => billiardMeasure Q).prod (billiardMeasure Q)) :=
        K' - (V_prod.starProjection K' : Lp ℂ 2 _)
      have hR_orth : R ∈ V_prodᗮ := Submodule.sub_starProjection_mem_orthogonal K'
      -- Helper: tensor product of `f₁ ∈ L²(Y^k)` and `f₂ ∈ L²(Y)` in `L²(Y^k × Y)`.
      have htensor : ∀ (f₁ : Lp ℂ 2 (Measure.pi fun _ : Fin k => billiardMeasure Q))
          (f₂ : Lp ℂ 2 (billiardMeasure Q)),
          ∃ f : Lp ℂ 2 ((Measure.pi fun _ : Fin k => billiardMeasure Q).prod (billiardMeasure Q)),
            (f : (Fin k → BilliardPhase d) × BilliardPhase d → ℂ) =ᵐ[(Measure.pi fun _ : Fin k => billiardMeasure Q).prod (billiardMeasure Q)]
              (fun p => f₁ p.1 * f₂ p.2) := fun f₁ f₂ => by
        have hm : AEStronglyMeasurable (fun p : (Fin k → BilliardPhase d) × BilliardPhase d => f₁ p.1 * f₂ p.2)
            ((Measure.pi fun _ : Fin k => billiardMeasure Q).prod (billiardMeasure Q)) :=
          ((Lp.aestronglyMeasurable f₁).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
            ((Lp.aestronglyMeasurable f₂).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
        have hmem : MemLp (fun p : (Fin k → BilliardPhase d) × BilliardPhase d => f₁ p.1 * f₂ p.2) 2
            ((Measure.pi fun _ : Fin k => billiardMeasure Q).prod (billiardMeasure Q)) := by
          rw [memLp_two_iff_integrable_sq_norm hm]
          exact (((Lp.memLp f₁).norm.integrable_sq).mul_prod ((Lp.memLp f₂).norm.integrable_sq)).congr
            (Eventually.of_forall fun p => by dsimp only; rw [norm_mul, mul_pow])
        exact ⟨hmem.toLp _, hmem.coeFn_toLp⟩
      -- Helper: `f₁ ∈ velOnlySubspace Q k` and `f₂ ∈ velOnlySubspace Q 1` implies `f₁ ⊗ f₂ ∈ V_prod`!
      let V₁ : Submodule ℂ (Lp ℂ 2 (billiardMeasure Q)) :=
        LinearMap.range (MeasurePreservingFlow.lpPullback (Prod.snd : BilliardPhase d → Metric.sphere (0 : EuclideanVec d) 1)
          hmp_snd_Q).toLinearMap
      have hV₁_closed : IsClosed (V₁ : Set (Lp ℂ 2 (billiardMeasure Q))) := by
        change IsClosed (Set.range (MeasurePreservingFlow.lpPullback Prod.snd hmp_snd_Q))
        rw [← Set.image_univ]
        exact isClosed_image_of_isometry (MeasurePreservingFlow.lpPullback Prod.snd hmp_snd_Q).isometry isClosed_univ
      haveI : CompleteSpace V₁ := hV₁_closed.completeSpace_coe
      have hE0_sub_V₁ : Φ_Q.eigenspace 0 ≤ V₁ := by
        intro g hg
        obtain ⟨c, hgc⟩ := hE0 g hg
        refine ⟨c, ?_⟩
        apply Lp.ext
        filter_upwards [Lp.coeFn_compMeasurePreserving c hmp_snd_Q, hgc] with p h1 h2
        exact h1.trans h2.symm
      let projVel_k : (Fin k → BilliardPhase d) → (Fin k → Metric.sphere (0 : EuclideanVec d) 1) :=
        fun z i => (z i).2
      have hmpV_k : MeasurePreserving projVel_k (Measure.pi fun _ : Fin k => billiardMeasure Q)
          (Measure.pi fun _ : Fin k => sphereProbMeasure d) := by
        refine ⟨measurable_pi_iff.mpr fun i => measurable_snd.comp (measurable_pi_apply i), ?_⟩
        rw [Measure.pi_map_pi (fun _ => measurable_snd.aemeasurable)]
        congr 1; funext i; exact hmp_snd_Q.map_eq
      have hVk_closed : IsClosed (velOnlySubspace Q k : Set (Lp ℂ 2 (Measure.pi fun _ : Fin k => billiardMeasure Q))) := by
        change IsClosed (Set.range (MeasurePreservingFlow.lpPullback projVel_k hmpV_k))
        rw [← Set.image_univ]
        exact isClosed_image_of_isometry (MeasurePreservingFlow.lpPullback projVel_k hmpV_k).isometry isClosed_univ
      haveI : CompleteSpace (velOnlySubspace Q k) := hVk_closed.completeSpace_coe
      have htensor_in_Vprod : ∀ (f₁ : Lp ℂ 2 (Measure.pi fun _ : Fin k => billiardMeasure Q))
          (f₂ : Lp ℂ 2 (billiardMeasure Q))
          (f : Lp ℂ 2 ((Measure.pi fun _ : Fin k => billiardMeasure Q).prod (billiardMeasure Q))),
          (f : (Fin k → BilliardPhase d) × BilliardPhase d → ℂ) =ᵐ[(Measure.pi fun _ : Fin k => billiardMeasure Q).prod (billiardMeasure Q)]
            (fun p => f₁ p.1 * f₂ p.2) →
          f₁ ∈ velOnlySubspace Q k → f₂ ∈ V₁ → f ∈ V_prod := by
        rintro f₁ f₂ f hf ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩
        -- Build `c ∈ L²((S^{d-1})^{k+1})` as `c(v) = c₁(v.init) * c₂(v.last)`!
        let eS := piSplitLastEquiv (Metric.sphere (0 : EuclideanVec d) 1) k
        have hmpS := measurePreserving_piSplitLast (sphereProbMeasure d) k
        have hc_lp : MemLp (fun v : Fin (k + 1) → Metric.sphere (0 : EuclideanVec d) 1 =>
            c₁ (eS v).1 * c₂ (eS v).2) 2 (Measure.pi fun _ : Fin (k + 1) => sphereProbMeasure d) := by
          have hm : AEStronglyMeasurable (fun q : (Fin k → Metric.sphere (0 : EuclideanVec d) 1) × Metric.sphere (0 : EuclideanVec d) 1 =>
              c₁ q.1 * c₂ q.2) ((Measure.pi fun _ : Fin k => sphereProbMeasure d).prod (sphereProbMeasure d)) :=
            ((Lp.aestronglyMeasurable c₁).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
              ((Lp.aestronglyMeasurable c₂).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
          have hmem_prod : MemLp (fun q : (Fin k → Metric.sphere (0 : EuclideanVec d) 1) × Metric.sphere (0 : EuclideanVec d) 1 =>
              c₁ q.1 * c₂ q.2) 2 ((Measure.pi fun _ : Fin k => sphereProbMeasure d).prod (sphereProbMeasure d)) := by
            rw [memLp_two_iff_integrable_sq_norm hm]
            exact (((Lp.memLp c₁).norm.integrable_sq).mul_prod ((Lp.memLp c₂).norm.integrable_sq)).congr
              (Eventually.of_forall fun q => by dsimp only; rw [norm_mul, mul_pow])
          exact hmem_prod.comp_measurePreserving hmpS
        let c : Lp ℂ 2 (Measure.pi fun _ : Fin (k + 1) => sphereProbMeasure d) := hc_lp.toLp _
        refine ⟨MeasurePreservingFlow.lpPullback projVel hmpV c, ⟨c, rfl⟩, ?_⟩
        apply Lp.ext
        filter_upwards [Lp.coeFn_compMeasurePreserving (MeasurePreservingFlow.lpPullback projVel hmpV c) hmp_inv,
          hmp_inv.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving c hmpV),
          (hmpV.comp hmp_inv).quasiMeasurePreserving.ae hc_lp.coeFn_toLp,
          hf,
          Measure.quasiMeasurePreserving_fst.ae (Lp.ext_iff.mp hc₁),
          Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_compMeasurePreserving c₁ hmpV_k),
          Measure.quasiMeasurePreserving_snd.ae (Lp.ext_iff.mp hc₂),
          Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_compMeasurePreserving c₂ hmp_snd_Q)]
          with p h1 h2 h3 h4 h5 h6 h7 h8
        change (Lp.compMeasurePreserving e.symm hmp_inv (MeasurePreservingFlow.lpPullback projVel hmpV c) : _ → ℂ) p = f p
        rw [h1]
        change (Lp.compMeasurePreserving projVel hmpV c : _ → ℂ) (e.symm p) = f p
        rw [h2, Function.comp_apply]
        change (c : _ → ℂ) ((projVel ∘ e.symm) p) = f p
        have h5' : (Lp.compMeasurePreserving projVel_k hmpV_k c₁ : (Fin k → BilliardPhase d) → ℂ) p.1 = f₁ p.1 := h5
        have h7' : (Lp.compMeasurePreserving Prod.snd hmp_snd_Q c₂ : BilliardPhase d → ℂ) p.2 = f₂ p.2 := h7
        rw [h3, h4, ← h5', h6, ← h7', h8]
        have heS_eq : eS (projVel (e.symm p)) = (projVel_k p.1, p.2.2) := by
          have hcomm_v : ∀ z : Fin (k + 1) → BilliardPhase d,
              eS (projVel z) = (projVel_k (e z).1, (e z).2.2) := fun z => by
            apply Prod.ext
            · funext i; rfl
            · rfl
          simpa using hcomm_v (e.symm p)
        dsimp only [Function.comp_apply]
        rw [heS_eq]
      -- Helper: if `f₁ ∈ (velOnlySubspace Q k)ᗮ` OR `f₂ ∈ V₁ᗮ`, then `f₁ ⊗ f₂ ∈ V_prodᗮ`!
      have htensor_in_Vprod_orth : ∀ (f₁ : Lp ℂ 2 (Measure.pi fun _ : Fin k => billiardMeasure Q))
          (f₂ : Lp ℂ 2 (billiardMeasure Q))
          (f : Lp ℂ 2 ((Measure.pi fun _ : Fin k => billiardMeasure Q).prod (billiardMeasure Q))),
          (f : (Fin k → BilliardPhase d) × BilliardPhase d → ℂ) =ᵐ[(Measure.pi fun _ : Fin k => billiardMeasure Q).prod (billiardMeasure Q)]
            (fun p => f₁ p.1 * f₂ p.2) →
          (f₁ ∈ (velOnlySubspace Q k)ᗮ ∨ f₂ ∈ V₁ᗮ) → f ∈ V_prodᗮ := by
        intro f₁ f₂ f hf horth
        rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
        -- `⟪g, f⟫ = ∫ p, conj (c (projVel (e.symm p))) * f₁ p.1 * f₂ p.2`!
        -- Express `c` as a limit of rectangle sums in `L²((S^{d-1})^k × S^{d-1})`, or directly by Fubini!
        -- WAIT: even cleaner! By Fubini on `(Q^k × (S^{d-1})^k) × (Q × S^{d-1})`:
        -- `⟪c, f₁ ⊗ f₂⟫ = ∫_{v₁, v₂} conj(c(v₁, v₂)) * (∫_{x₁} f₁(x₁, v₁)) * (∫_{x₂} f₂(x₂, v₂))`!
        -- Wait: `f₁ ∈ (velOnlySubspace Q k)ᗮ` iff `∫_{x₁} f₁(x₁, v₁) dx₁ = 0` for a.e. `v₁`,
        -- AND `f₂ ∈ V₁ᗮ` iff `∫_{x₂} f₂(x₂, v₂) dx₂ = 0` for a.e. `v₂`!
        -- EVEN SIMPLER without disintegrating `Q^k`:
        -- `L²((S^{d-1})^{k+1})` is the closed span of rectangle indicators `1_{A₁ × A₂} = 1_{A₁} ⊗ 1_{A₂}` (`rect_span_topologicalClosure_eq_top₂`)!
        -- And on EVERY `1_{A₁} ⊗ 1_{A₂}`, `⟪(1_{A₁} ⊗ 1_{A₂}), f₁ ⊗ f₂⟫ = ⟪1_{A₁}, f₁⟫ * ⟪1_{A₂}, f₂⟫ = 0`!!
        -- OH!! ONE LINE FROM `rect_span_topologicalClosure_eq_top₂`!!
        let eS := piSplitLastEquiv (Metric.sphere (0 : EuclideanVec d) 1) k
        have hmpS := measurePreserving_piSplitLast (sphereProbMeasure d) k
        have hmpS_inv := hmpS.symm eS
        let c' : Lp ℂ 2 ((Measure.pi fun _ : Fin k => sphereProbMeasure d).prod (sphereProbMeasure d)) :=
          MeasurePreservingFlow.lpPullback eS.symm hmpS_inv c
        -- Define closed submodule `N := { w ∈ L²((S^{d-1})^k × S^{d-1}) | ⟪pullback w, f⟫ = 0 }`!
        let toProd : Lp ℂ 2 ((Measure.pi fun _ : Fin k => sphereProbMeasure d).prod (sphereProbMeasure d)) →L[ℂ]
            Lp ℂ 2 ((Measure.pi fun _ : Fin k => billiardMeasure Q).prod (billiardMeasure Q)) :=
          ((MeasurePreservingFlow.lpPullback e.symm hmp_inv).comp
            ((MeasurePreservingFlow.lpPullback projVel hmpV).comp
              (MeasurePreservingFlow.lpPullback eS hmpS))).toContinuousLinearMap
        have htoProd_c' : toProd c' = MeasurePreservingFlow.lpPullback e.symm hmp_inv
            (MeasurePreservingFlow.lpPullback projVel hmpV c) := by
          change MeasurePreservingFlow.lpPullback e.symm hmp_inv
            (MeasurePreservingFlow.lpPullback projVel hmpV
              (MeasurePreservingFlow.lpPullback eS hmpS
                (MeasurePreservingFlow.lpPullback eS.symm hmpS_inv c))) = _
          congr 2
          apply Lp.ext
          filter_upwards [Lp.coeFn_compMeasurePreserving (MeasurePreservingFlow.lpPullback eS.symm hmpS_inv c) hmpS,
            hmpS.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving c hmpS_inv)] with v h1 h2
          change (Lp.compMeasurePreserving eS hmpS (MeasurePreservingFlow.lpPullback eS.symm hmpS_inv c) : _ → ℂ) v = c v
          rw [h1, Function.comp_apply]
          change (Lp.compMeasurePreserving eS.symm hmpS_inv c : _ → ℂ) (eS v) = c v
          rw [h2, Function.comp_apply, eS.symm_apply_apply]
        change ⟪MeasurePreservingFlow.lpPullback e.symm hmp_inv
            (MeasurePreservingFlow.lpPullback projVel hmpV c), f⟫_ℂ = 0
        rw [← htoProd_c']
        let N : Submodule ℂ (Lp ℂ 2 ((Measure.pi fun _ : Fin k => sphereProbMeasure d).prod (sphereProbMeasure d))) :=
          { carrier := { w | ⟪toProd w, f⟫_ℂ = 0 }
            add_mem' := fun {a b} ha hb => by show ⟪toProd (a + b), f⟫_ℂ = 0; rw [map_add, inner_add_left, ha, hb, add_zero]
            zero_mem' := by show ⟪toProd 0, f⟫_ℂ = 0; rw [map_zero, inner_zero_left]
            smul_mem' := fun r {a} ha => by show ⟪toProd (r • a), f⟫_ℂ = 0; rw [map_smul, inner_smul_left, ha, mul_zero] }
        have hN_closed : IsClosed (N : Set (Lp ℂ 2 ((Measure.pi fun _ : Fin k => sphereProbMeasure d).prod (sphereProbMeasure d)))) :=
          isClosed_eq (Continuous.inner toProd.continuous continuous_const) continuous_const
        have hle : (Submodule.span ℂ
            { w : Lp ℂ 2 ((Measure.pi fun _ : Fin k => sphereProbMeasure d).prod (sphereProbMeasure d)) |
              ∃ (A₁ : Set (Fin k → Metric.sphere (0 : EuclideanVec d) 1))
                (A₂ : Set (Metric.sphere (0 : EuclideanVec d) 1))
                (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂),
                w = indicatorConstLp 2 (hA₁.prod hA₂) (measure_ne_top _ _) (1 : ℂ) }).topologicalClosure ≤ N := by
          refine Submodule.topologicalClosure_minimal _ ?_ hN_closed
          rw [Submodule.span_le]
          rintro _ ⟨A₁, A₂, hA₁, hA₂, rfl⟩
          show ⟪toProd (indicatorConstLp 2 (hA₁.prod hA₂) (measure_ne_top _ _) (1 : ℂ)), f⟫_ℂ = 0
          let g₁ : Lp ℂ 2 (Measure.pi fun _ : Fin k => billiardMeasure Q) :=
            MeasurePreservingFlow.lpPullback projVel_k hmpV_k
              (indicatorConstLp 2 hA₁ (measure_ne_top _ _) (1 : ℂ))
          let g₂ : Lp ℂ 2 (billiardMeasure Q) :=
            MeasurePreservingFlow.lpPullback Prod.snd hmp_snd_Q
              (indicatorConstLp 2 hA₂ (measure_ne_top _ _) (1 : ℂ))
          let w12 : Lp ℂ 2 ((Measure.pi fun _ : Fin k => sphereProbMeasure d).prod (sphereProbMeasure d)) :=
            indicatorConstLp 2 (hA₁.prod hA₂) (measure_ne_top _ _) (1 : ℂ)
          let w12_S : Lp ℂ 2 (Measure.pi fun _ : Fin (k + 1) => sphereProbMeasure d) :=
            MeasurePreservingFlow.lpPullback eS hmpS w12
          let w12_V : Lp ℂ 2 (Measure.pi fun _ : Fin (k + 1) => billiardMeasure Q) :=
            MeasurePreservingFlow.lpPullback projVel hmpV w12_S
          let w1 : Lp ℂ 2 (Measure.pi fun _ : Fin k => sphereProbMeasure d) :=
            indicatorConstLp 2 hA₁ (measure_ne_top _ _) (1 : ℂ)
          let w2 : Lp ℂ 2 (sphereProbMeasure d) :=
            indicatorConstLp 2 hA₂ (measure_ne_top _ _) (1 : ℂ)
          have hinner_fac : ⟪toProd w12, f⟫_ℂ =
              ⟪g₁, f₁⟫_ℂ * ⟪g₂, f₂⟫_ℂ := by
            rw [L2.inner_def, L2.inner_def, L2.inner_def, ← integral_prod_mul]
            refine integral_congr_ae ?_
            filter_upwards [hf,
              Lp.coeFn_compMeasurePreserving w12_V hmp_inv,
              hmp_inv.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving w12_S hmpV),
              (hmpV.comp hmp_inv).quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving w12 hmpS),
              ((hmpS.comp hmpV).comp hmp_inv).quasiMeasurePreserving.ae
                (indicatorConstLp_coeFn (p := 2) (hs := hA₁.prod hA₂) (hμs := measure_ne_top _ _) (c := (1 : ℂ))),
              Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_compMeasurePreserving w1 hmpV_k),
              Measure.quasiMeasurePreserving_fst.ae (hmpV_k.quasiMeasurePreserving.ae
                (indicatorConstLp_coeFn (p := 2) (hs := hA₁) (hμs := measure_ne_top _ _) (c := (1 : ℂ)))),
              Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_compMeasurePreserving w2 hmp_snd_Q),
              Measure.quasiMeasurePreserving_snd.ae (hmp_snd_Q.quasiMeasurePreserving.ae
                (indicatorConstLp_coeFn (p := 2) (hs := hA₂) (hμs := measure_ne_top _ _) (c := (1 : ℂ))))]
              with p hp h1 h2 h3 h4 hg1 hi1 hg2 hi2
            have heS_eq : eS (projVel (e.symm p)) = (projVel_k p.1, p.2.2) := by
              have hcomm_v : ∀ z : Fin (k + 1) → BilliardPhase d,
                  eS (projVel z) = (projVel_k (e z).1, (e z).2.2) := fun z => by
                apply Prod.ext
                · funext i; rfl
                · rfl
              simpa using hcomm_v (e.symm p)
            have h1' : (toProd w12 : _ → ℂ) p =
                (A₁ ×ˢ A₂).indicator (fun _ => (1 : ℂ)) (eS (projVel (e.symm p))) := by
              change (Lp.compMeasurePreserving e.symm hmp_inv w12_V : _ → ℂ) p = _
              rw [h1, Function.comp_apply]
              change (Lp.compMeasurePreserving projVel hmpV w12_S : _ → ℂ) (e.symm p) = _
              rw [h2, Function.comp_apply]
              change (Lp.compMeasurePreserving eS hmpS w12 : _ → ℂ) ((projVel ∘ e.symm) p) = _
              rw [h3, Function.comp_apply]
              exact h4
            have hg1' : g₁ p.1 = A₁.indicator (fun _ => (1 : ℂ)) (projVel_k p.1) := by
              change (Lp.compMeasurePreserving projVel_k hmpV_k w1 : _ → ℂ) p.1 = _
              rw [hg1, Function.comp_apply, hi1]
            have hg2' : g₂ p.2 = A₂.indicator (fun _ => (1 : ℂ)) p.2.2 := by
              change (Lp.compMeasurePreserving Prod.snd hmp_snd_Q w2 : _ → ℂ) p.2 = _
              rw [hg2, Function.comp_apply, hi2]
            rw [RCLike.inner_apply, RCLike.inner_apply, RCLike.inner_apply, hp, h1', heS_eq, hg1', hg2']
            by_cases h1'' : projVel_k p.1 ∈ A₁ <;> by_cases h2'' : p.2.2 ∈ A₂ <;> simp [Set.mem_prod, h1'', h2'']
          rw [hinner_fac]
          rcases horth with h1 | h2
          · rw [h1 g₁ ⟨_, rfl⟩, zero_mul]
          · rw [h2 g₂ ⟨_, rfl⟩, mul_zero]
        rw [rect_span_topologicalClosure_eq_top₂] at hle
        exact hle Submodule.mem_top
      -- Now prove `hsOp2 R = 0` by checking `⟪f₁, hsOp2 R f₂⟫ = 0` for all `f₁, f₂`!
      have hR0 : hsOp2 R = 0 := by
        ext f₂ : 1
        apply ext_inner_left ℂ
        intro f₁
        -- Define `conjLp f₂` (`z ↦ conj (f₂ z)`) so `⟪f₁, hsOp2 R f₂⟫ = ⟪f₁ ⊗ conj f₂, R⟫`!
        have hcf₂_lp : MemLp (fun y => conj (f₂ y)) 2 (billiardMeasure Q) :=
          (Lp.memLp f₂).norm.mono'
            (Complex.conjCLE.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f₂))
            (Eventually.of_forall fun y => by simp)
        let cf₂ : Lp ℂ 2 (billiardMeasure Q) := hcf₂_lp.toLp _
        -- Decompose `f₁ = u₁ + w₁` (`velOnlySubspace Q k` + orth) and `cf₂ = u₂ + w₂` (`V₁` + orth)!
        let u₁ : Lp ℂ 2 (Measure.pi fun _ : Fin k => billiardMeasure Q) := ((velOnlySubspace Q k).starProjection f₁ : Lp ℂ 2 _)
        let w₁ : Lp ℂ 2 (Measure.pi fun _ : Fin k => billiardMeasure Q) := f₁ - u₁
        let u₂ : Lp ℂ 2 (billiardMeasure Q) := (V₁.starProjection cf₂ : Lp ℂ 2 _)
        let w₂ : Lp ℂ 2 (billiardMeasure Q) := cf₂ - u₂
        -- For any `a₁, a₂`, let `g = a₁ ⊗ conj a₂`!
        have hpair : ∀ (a₁ : Lp ℂ 2 (Measure.pi fun _ : Fin k => billiardMeasure Q))
            (a₂ : Lp ℂ 2 (billiardMeasure Q))
            (ca₂_lp : MemLp (fun y => conj (a₂ y)) 2 (billiardMeasure Q)),
            (a₁ ∈ velOnlySubspace Q k ∨ a₁ ∈ (velOnlySubspace Q k)ᗮ) →
            (a₂ ∈ V₁ ∨ a₂ ∈ V₁ᗮ) →
            ⟪a₁, hsOp2 R (ca₂_lp.toLp _)⟫_ℂ = 0 := by
          intro a₁ a₂ ca₂_lp ha₁ ha₂
          set ca₂ : Lp ℂ 2 (billiardMeasure Q) := ca₂_lp.toLp _
          obtain ⟨t_a, ht_a⟩ := htensor a₁ a₂
          have hinner_t : ⟪a₁, hsOp2 R ca₂⟫_ℂ = ⟪t_a, R⟫_ℂ := by
            rw [inner_hsOp2_eq, L2.inner_def]
            refine integral_congr_ae ?_
            filter_upwards [ht_a, Measure.quasiMeasurePreserving_snd.ae ca₂_lp.coeFn_toLp] with p hp hca
            rw [RCLike.inner_apply, hp, map_mul, hca]; ring
          rw [hinner_t]
          rcases ha₁ with h1 | h1 <;> rcases ha₂ with h2 | h2
          · -- `a₁ ∈ V_k`, `a₂ ∈ V₁` → `t_a ∈ V_prod`, and `R ∈ V_prodᗮ`!
            exact hR_orth t_a (htensor_in_Vprod a₁ a₂ t_a ht_a h1 h2)
          · -- `a₂ ∈ V₁ᗮ` → `t_a ∈ V_prodᗮ`, AND `ca₂ ∈ V₁ᗮ ≤ (Φ_Q.eigenspace 0)ᗮ`, so `hsOp2 K' ca₂ = 0`!
            have ht_orth : t_a ∈ V_prodᗮ := htensor_in_Vprod_orth a₁ a₂ t_a ht_a (Or.inr h2)
            have hproj0 : ⟪t_a, (V_prod.starProjection K' : Lp ℂ 2 _)⟫_ℂ = 0 := by
              rw [← inner_conj_symm, ht_orth _ (Submodule.starProjection_apply_mem V_prod K'), map_zero]
            have hca₂_orth : ca₂ ∈ (Φ_Q.eigenspace 0)ᗮ := by
              intro g hg
              -- `conj g ∈ V₁` since `g ∈ Φ_Q.eigenspace 0 ≤ V₁`!
              obtain ⟨c, hgc⟩ := hE0 g hg
              have hcg_lp : MemLp (fun y => conj (c y)) 2 (sphereProbMeasure d) :=
                (Lp.memLp c).norm.mono'
                  (Complex.conjCLE.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable c))
                  (Eventually.of_forall fun y => by simp)
              let cg : Lp ℂ 2 (billiardMeasure Q) :=
                MeasurePreservingFlow.lpPullback Prod.snd hmp_snd_Q (hcg_lp.toLp _)
              have hcg_mem : cg ∈ V₁ := ⟨hcg_lp.toLp _, rfl⟩
              have h0 := h2 cg hcg_mem
              rw [L2.inner_def] at h0 ⊢
              have h0' : (starRingEnd ℂ) (∫ p, ⟪cg p, a₂ p⟫_ℂ ∂(billiardMeasure Q)) = 0 := by
                rw [h0, map_zero]
              rw [← h0', ← integral_conj]
              refine integral_congr_ae ?_
              filter_upwards [hgc, ca₂_lp.coeFn_toLp,
                Lp.coeFn_compMeasurePreserving (hcg_lp.toLp _) hmp_snd_Q,
                hmp_snd_Q.quasiMeasurePreserving.ae hcg_lp.coeFn_toLp] with p h1' h2' h3' h4'
              have h3'' : cg p = (hcg_lp.toLp _ : Metric.sphere (0 : EuclideanVec d) 1 → ℂ) p.2 := h3'
              rw [RCLike.inner_apply, RCLike.inner_apply, h1', h2', h3'', h4',
                map_mul, starRingEnd_self_apply]
            have hK'0 : ⟪t_a, K'⟫_ℂ = 0 := by
              have h1' : ⟪t_a, K'⟫_ℂ = ⟪a₁, hsOp2 K' ca₂⟫_ℂ := by
                rw [inner_hsOp2_eq, L2.inner_def]
                refine integral_congr_ae ?_
                filter_upwards [ht_a, Measure.quasiMeasurePreserving_snd.ae ca₂_lp.coeFn_toLp] with p hp hca
                rw [RCLike.inner_apply, hp, map_mul, hca]; ring
              rw [h1', hfac.1 ca₂ hca₂_orth, inner_zero_right]
            change ⟪t_a, K' - (V_prod.starProjection K' : Lp ℂ 2 _)⟫_ℂ = 0
            rw [inner_sub_right, hK'0, hproj0, sub_self]
          · -- `a₁ ∈ V_kᗮ`, `a₂ ∈ V₁`: `t_a ∈ V_prodᗮ`, AND `hsOp2 K' ca₂ ∈ (Φ_Q.prodPi k).eigenspace 0 ≤ V_k`!
            have ht_orth : t_a ∈ V_prodᗮ := htensor_in_Vprod_orth a₁ a₂ t_a ht_a (Or.inl h1)
            have hproj0 : ⟪t_a, (V_prod.starProjection K' : Lp ℂ 2 _)⟫_ℂ = 0 := by
              rw [← inner_conj_symm, ht_orth _ (Submodule.starProjection_apply_mem V_prod K'), map_zero]
            have hK'0 : ⟪t_a, K'⟫_ℂ = 0 := by
              have h1' : ⟪t_a, K'⟫_ℂ = ⟪a₁, hsOp2 K' ca₂⟫_ℂ := by
                rw [inner_hsOp2_eq, L2.inner_def]
                refine integral_congr_ae ?_
                filter_upwards [ht_a, Measure.quasiMeasurePreserving_snd.ae ca₂_lp.coeFn_toLp] with p hp hca
                rw [RCLike.inner_apply, hp, map_mul, hca]; ring
              haveI : CompleteSpace (Φ_Q.eigenspace 0) := (isClosed_eigenspace_zero Φ_Q).completeSpace_coe
              set q0 : Lp ℂ 2 (billiardMeasure Q) := ((Φ_Q.eigenspace 0).starProjection ca₂ : Lp ℂ 2 _)
              set q1 : Lp ℂ 2 (billiardMeasure Q) := ca₂ - q0
              have hsplit : ca₂ = q0 + q1 := by simp [q1]
              have hT_eq : hsOp2 K' ca₂ = hsOp2 K' q0 := by
                rw [hsplit, map_add, hfac.1 q1 (Submodule.sub_starProjection_mem_orthogonal ca₂), add_zero]
              have hT_in_Vk : hsOp2 K' q0 ∈ velOnlySubspace Q k :=
                ih_vel _ (hfac.2 q0 (Submodule.starProjection_apply_mem _ ca₂))
              rw [h1', hT_eq, ← inner_conj_symm, h1 _ hT_in_Vk, map_zero]
            change ⟪t_a, K' - (V_prod.starProjection K' : Lp ℂ 2 _)⟫_ℂ = 0
            rw [inner_sub_right, hK'0, hproj0, sub_self]
          · -- `a₁ ∈ V_kᗮ`, `a₂ ∈ V₁ᗮ`: identical to case 2!
            have ht_orth : t_a ∈ V_prodᗮ := htensor_in_Vprod_orth a₁ a₂ t_a ht_a (Or.inl h1)
            have hproj0 : ⟪t_a, (V_prod.starProjection K' : Lp ℂ 2 _)⟫_ℂ = 0 := by
              rw [← inner_conj_symm, ht_orth _ (Submodule.starProjection_apply_mem V_prod K'), map_zero]
            have hK'0 : ⟪t_a, K'⟫_ℂ = 0 := by
              have h1' : ⟪t_a, K'⟫_ℂ = ⟪a₁, hsOp2 K' ca₂⟫_ℂ := by
                rw [inner_hsOp2_eq, L2.inner_def]
                refine integral_congr_ae ?_
                filter_upwards [ht_a, Measure.quasiMeasurePreserving_snd.ae ca₂_lp.coeFn_toLp] with p hp hca
                rw [RCLike.inner_apply, hp, map_mul, hca]; ring
              haveI : CompleteSpace (Φ_Q.eigenspace 0) := (isClosed_eigenspace_zero Φ_Q).completeSpace_coe
              set q0 : Lp ℂ 2 (billiardMeasure Q) := ((Φ_Q.eigenspace 0).starProjection ca₂ : Lp ℂ 2 _)
              set q1 : Lp ℂ 2 (billiardMeasure Q) := ca₂ - q0
              have hsplit : ca₂ = q0 + q1 := by simp [q1]
              have hT_eq : hsOp2 K' ca₂ = hsOp2 K' q0 := by
                rw [hsplit, map_add, hfac.1 q1 (Submodule.sub_starProjection_mem_orthogonal ca₂), add_zero]
              have hT_in_Vk : hsOp2 K' q0 ∈ velOnlySubspace Q k :=
                ih_vel _ (hfac.2 q0 (Submodule.starProjection_apply_mem _ ca₂))
              rw [h1', hT_eq, ← inner_conj_symm, h1 _ hT_in_Vk, map_zero]
            change ⟪t_a, K' - (V_prod.starProjection K' : Lp ℂ 2 _)⟫_ℂ = 0
            rw [inner_sub_right, hK'0, hproj0, sub_self]
        -- Combine `f₁ = u₁ + w₁` and `f₂ = conj u₂ + conj w₂`!
        have hu₂_c_lp : MemLp (fun y => conj (u₂ y)) 2 (billiardMeasure Q) :=
          (Lp.memLp u₂).norm.mono'
            (Complex.conjCLE.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u₂))
            (Eventually.of_forall fun y => by simp)
        have hw₂_c_lp : MemLp (fun y => conj (w₂ y)) 2 (billiardMeasure Q) :=
          (Lp.memLp w₂).norm.mono'
            (Complex.conjCLE.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable w₂))
            (Eventually.of_forall fun y => by simp)
        have hf₂_split : f₂ = hu₂_c_lp.toLp _ + hw₂_c_lp.toLp _ := by
          apply Lp.ext
          filter_upwards [Lp.coeFn_add (hu₂_c_lp.toLp _) (hw₂_c_lp.toLp _),
            hu₂_c_lp.coeFn_toLp, hw₂_c_lp.coeFn_toLp,
            Lp.coeFn_sub cf₂ u₂, hcf₂_lp.coeFn_toLp] with y ha h1 h2 hs hc
          rw [ha, Pi.add_apply, h1, h2]
          have : w₂ y = cf₂ y - u₂ y := hs
          rw [this, hc, map_sub, starRingEnd_self_apply]
          ring
        have hf₁_split : f₁ = u₁ + w₁ := by simp [w₁]
        rw [hf₁_split, hf₂_split, map_add, inner_add_left, inner_add_right, inner_add_right]
        rw [hpair u₁ u₂ hu₂_c_lp (Or.inl (Submodule.starProjection_apply_mem _ f₁)) (Or.inl (Submodule.starProjection_apply_mem _ cf₂)),
          hpair u₁ w₂ hw₂_c_lp (Or.inl (Submodule.starProjection_apply_mem _ f₁)) (Or.inr (Submodule.sub_starProjection_mem_orthogonal cf₂)),
          hpair w₁ u₂ hu₂_c_lp (Or.inr (Submodule.sub_starProjection_mem_orthogonal f₁)) (Or.inl (Submodule.starProjection_apply_mem _ cf₂)),
          hpair w₁ w₂ hw₂_c_lp (Or.inr (Submodule.sub_starProjection_mem_orthogonal f₁)) (Or.inr (Submodule.sub_starProjection_mem_orthogonal cf₂))]
        simp
      have hR_zero : R = 0 := eq_zero_of_hsOp2_eq_zero hR0
      have hK'_in : K' ∈ V_prod := by
        have : K' = (V_prod.starProjection K' : Lp ℂ 2 _) := sub_eq_zero.mp hR_zero
        exact this ▸ Submodule.starProjection_apply_mem V_prod K'
      obtain ⟨K₀, hK₀_mem, hK₀_eq⟩ := hK'_in
      have hK_eq : K = K₀ := (MeasurePreservingFlow.lpPullback e.symm hmp_inv).injective hK₀_eq.symm
      exact hK_eq ▸ hK₀_mem

/-- **Corollary 5.5 (Several noninteracting particles).**
    For every bounded polytope `Q ⊂ ℝ^d` (`d ≥ 2`) with connected interior and every `k ≥ 1`,
    for almost every choice of `k` initial states `(z₁, ..., z_k)`, every particle follows a
    complete specular billiard trajectory and the joint positions `(x₁(t), ..., x_k(t))` are
    uniformly distributed in `Q^k` for every continuous function `φ` on `Q^k` simultaneously. -/
theorem corollary_5_5_several_particles (Q : BoundedPolytope d hd) (k : ℕ) (hk : 1 ≤ k) :
    letI : IsProbabilityMeasure (billiardMeasure Q) := billiardMeasure_isProbabilityMeasure Q
    ∀ᵐ z ∂(Measure.pi fun _ : Fin k => billiardMeasure Q),
      (∀ i : Fin k, Nonempty (BilliardFlightChain Q (z i))) ∧
      ∀ (φ : (Fin k → EuclideanVec d) → ℝ),
        ContinuousOn φ (Set.pi Set.univ fun _ : Fin k => Q.carrier) →
        Tendsto
          (fun T : ℝ =>
            T⁻¹ * ∫ t in (0 : ℝ)..T, φ (fun i => (billiardFlowMap Q t (z i)).1))
          atTop
          (𝓝 (((volume Q.carrier).toReal ^ k)⁻¹ *
            ∫ y in Set.pi Set.univ (fun _ : Fin k => Q.carrier), φ y)) := by
  letI : IsProbabilityMeasure (billiardMeasure Q) := billiardMeasure_isProbabilityMeasure Q
  letI : IsProbabilityMeasure (polytopeProbMeasure Q) := isProbabilityMeasure_polytopeProbMeasure Q
  letI : IsProbabilityMeasure (sphereProbMeasure d) := isProbabilityMeasure_sphereProbMeasure (by omega)
  letI : CompactSpace Q.carrier := isCompact_iff_compactSpace.mp (isCompact_carrier_polytope Q)
  obtain ⟨Φ_Q, hstrong, hagree, hno_nz, hE0⟩ := exists_strong_billiard_flow Q
  have hE0_vel : ∀ g : Lp ℂ 2 (billiardMeasure Q), g ∈ Φ_Q.eigenspace 0 →
      ∃ c : Lp ℂ 2 (sphereProbMeasure d), g =ᵐ[billiardMeasure Q] fun p => c p.2 := fun g hg => by
    obtain ⟨c, _, hgc⟩ := (hE0 g).mp hg; exact ⟨c, hgc⟩
  obtain ⟨hk_nz, hk_vel⟩ := prodPi_billiard_spectral_rigidity Q Φ_Q hstrong hno_nz hE0_vel k
  have hk_strong : (Φ_Q.prodPi k).StronglyContinuousKoopman := StronglyContinuousKoopman.prodPi hstrong k
  -- Helper: normalized spatial measure `μ_Qk := Measure.pi fun _ : Fin k => polytopeProbMeasure Q`!
  let μ_Qk : Measure (Fin k → EuclideanVec d) := Measure.pi fun _ : Fin k => polytopeProbMeasure Q
  let μ_phase : Measure (Fin k → BilliardPhase d) := Measure.pi fun _ : Fin k => billiardMeasure Q
  let Qk : Set (Fin k → EuclideanVec d) := Set.pi Set.univ fun _ : Fin k => Q.carrier
  have hQk_compact : IsCompact Qk := isCompact_univ_pi fun _ => isCompact_carrier_polytope Q
  have hμQk_eq : μ_Qk = ((volume Q.carrier) ^ k)⁻¹ • ((volume : Measure (Fin k → EuclideanVec d)).restrict Qk) := by
    have hvol_pi : (volume : Measure (Fin k → EuclideanVec d)) = Measure.pi fun _ : Fin k => (volume : Measure (EuclideanVec d)) := rfl
    have hrest : (volume : Measure (Fin k → EuclideanVec d)).restrict Qk =
        Measure.pi fun _ : Fin k => (volume : Measure (EuclideanVec d)).restrict Q.carrier := by
      refine (Measure.pi_eq fun t ht => ?_).symm
      rw [Measure.restrict_apply (MeasurableSet.univ_pi ht)]
      have hinter : Set.univ.pi t ∩ Qk = Set.univ.pi (fun i : Fin k => t i ∩ Q.carrier) := by
        ext x; simp [Qk, Set.mem_univ_pi, forall_and]
      rw [hinter, hvol_pi, Measure.pi_pi]
      refine Finset.prod_congr rfl fun i _ => (Measure.restrict_apply (ht i)).symm
    have hprob_Q : polytopeProbMeasure Q = (volume Q.carrier)⁻¹ • (volume : Measure (EuclideanVec d)).restrict Q.carrier := by
      simp only [polytopeProbMeasure, ← volume_carrier_eq_interior Q, ← restrict_carrier_eq_interior Q]
    have hpi : μ_Qk =
        ((volume Q.carrier) ^ k)⁻¹ • Measure.pi (fun _ : Fin k => (volume : Measure (EuclideanVec d)).restrict Q.carrier) := by
      refine Measure.pi_eq fun t ht => ?_
      simp only [smul_apply, smul_eq_mul, Measure.pi_pi, hprob_Q, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.inv_pow]
    rw [hpi, ← hrest]
  have hint_μQk : ∀ φ : (Fin k → EuclideanVec d) → ℝ,
      ∫ y, φ y ∂μ_Qk = ((volume Q.carrier).toReal ^ k)⁻¹ * ∫ y in Qk, φ y := fun φ => by
    rw [hμQk_eq, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_pow, smul_eq_mul]
  -- Measure-preserving equivalence `splitPosVel : (Fin k → BilliardPhase d) ≃ᵐ (Fin k → EuclideanVec d) × (Fin k → S^{d-1})`!
  let splitPosVel : (Fin k → BilliardPhase d) ≃ᵐ
      (Fin k → EuclideanVec d) × (Fin k → Metric.sphere (0 : EuclideanVec d) 1) :=
    MeasurableEquiv.arrowProdEquivProdArrow (EuclideanVec d) (Metric.sphere (0 : EuclideanVec d) 1) (Fin k)
  have hmp_split : MeasurePreserving splitPosVel μ_phase
      (μ_Qk.prod (Measure.pi fun _ : Fin k => sphereProbMeasure d)) := by
    -- Prove the inverse map `splitPosVel.symm` is measure-preserving via `Measure.pi_eq` and Tonelli.
    have hinv_mp : MeasurePreserving splitPosVel.symm
        (μ_Qk.prod (Measure.pi fun _ : Fin k => sphereProbMeasure d)) μ_phase := by
      refine ⟨splitPosVel.symm.measurable, ?_⟩
      refine (Measure.pi_eq fun t ht => ?_).symm
      rw [Measure.map_apply splitPosVel.symm.measurable (MeasurableSet.univ_pi ht),
        Measure.prod_apply ((MeasurableSet.univ_pi ht).preimage splitPosVel.symm.measurable)]
      have hslice : ∀ x : Fin k → EuclideanVec d,
          (Measure.pi fun _ : Fin k => sphereProbMeasure d)
            (Prod.mk x ⁻¹' (splitPosVel.symm ⁻¹' Set.univ.pi t)) =
          ∏ i : Fin k, sphereProbMeasure d (Prod.mk (x i) ⁻¹' t i) := fun x => by
        have hpre : Prod.mk x ⁻¹' (splitPosVel.symm ⁻¹' Set.univ.pi t) =
            Set.univ.pi (fun i : Fin k => Prod.mk (x i) ⁻¹' t i) := by
          ext v; exact Iff.rfl
        rw [hpre, Measure.pi_pi]
      simp_rw [hslice]
      -- Prove `∫⁻ x, ∏ i, f i (x i) ∂(Measure.pi fun _ => ν) = ∏ i, ∫⁻ y, f i y ∂ν` by induction on `k`!
      have hprod_lint : ∀ (m : ℕ) (f : Fin m → EuclideanVec d → ℝ≥0∞),
          (∀ i, Measurable (f i)) →
          ∫⁻ x, (∏ i : Fin m, f i (x i)) ∂(Measure.pi fun _ : Fin m => polytopeProbMeasure Q) =
          ∏ i : Fin m, ∫⁻ y, f i y ∂(polytopeProbMeasure Q) := by
        intro m
        induction m with
        | zero => intro f _; simp
        | succ m ihm =>
          intro f hf
          let e' := piSplitLastEquiv (EuclideanVec d) m
          have hmp' := measurePreserving_piSplitLast (polytopeProbMeasure Q) m
          have hprod_meas : Measurable (fun p : (Fin m → EuclideanVec d) × EuclideanVec d =>
              (∏ i : Fin m, f i.castSucc (p.1 i)) * f (Fin.last m) p.2) :=
            (Finset.measurable_prod _ fun i _ => (hf i.castSucc).comp ((measurable_pi_apply i).comp measurable_fst)).mul
              ((hf (Fin.last m)).comp measurable_snd)
          have hmap := lintegral_map (μ := Measure.pi fun _ : Fin (m + 1) => polytopeProbMeasure Q) hprod_meas e'.measurable
          rw [hmp'.map_eq] at hmap
          have hrew : (∫⁻ x : Fin (m + 1) → EuclideanVec d, ∏ i : Fin (m + 1), f i (x i) ∂(Measure.pi fun _ : Fin (m + 1) => polytopeProbMeasure Q)) =
              ∫⁻ a : Fin (m + 1) → EuclideanVec d, (∏ i : Fin m, f i.castSucc ((e' a).1 i)) * f (Fin.last m) (e' a).2
                ∂(Measure.pi fun _ : Fin (m + 1) => polytopeProbMeasure Q) := by
            refine lintegral_congr fun x => ?_
            rw [Fin.prod_univ_castSucc]
            congr 1
            refine Finset.prod_congr rfl fun i _ => ?_
            have hi : (e' x).1 i = x i.castSucc := by
              change ((Fin.insertNthEquiv (fun _ => EuclideanVec d) (Fin.last m)).symm x).2 i = x i.castSucc
              simp
              rfl
            rw [hi]
          rw [hrew, ← hmap, lintegral_prod _ hprod_meas.aemeasurable]
          simp_rw [lintegral_const_mul _ (hf (Fin.last m))]
          rw [lintegral_mul_const _ (Finset.measurable_prod _ fun i _ => (hf i.castSucc).comp (measurable_pi_apply i)),
            ihm (fun i => f i.castSucc) (fun i => hf i.castSucc), Fin.prod_univ_castSucc]
      rw [hprod_lint k (fun i y => sphereProbMeasure d (Prod.mk y ⁻¹' t i))
            (fun i => measurable_measure_prodMk_left (ht i))]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [billiardMeasure_eq_prod, Measure.prod_apply (ht i)]
    exact hinv_mp.symm splitPosVel.symm
  -- Countable dense set `D ⊆ C(Fin k → Q.carrier, ℝ)`!
  let QkSub := Fin k → Q.carrier
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense C(QkSub, ℝ)
  have hshift_all : ∀ᵐ z ∂μ_phase,
      (∀ i : Fin k, Nonempty (BilliardFlightChain Q (z i))) ∧
      (∀ (n : ℕ) (s : ℝ) (i : Fin k),
        billiardFlowMap Q ((n : ℝ) + s) (z i) = billiardFlowMap Q s (((Φ_Q.prodPi k).flow 1)^[n] z i)) := by
    have hcoord : ∀ i : Fin k,
        ∀ᵐ z ∂μ_phase, Nonempty (BilliardFlightChain Q (z i)) ∧
          ∀ (n : ℕ) (s : ℝ), billiardFlowMap Q ((n : ℝ) + s) (z i) =
            billiardFlowMap Q s ((Φ_Q.flow 1)^[n] (z i)) := fun i => by
      have h1 : ∀ᵐ w ∂(billiardMeasure Q), Nonempty (BilliardFlightChain Q w) ∧
          ∀ (n : ℕ) (s : ℝ), billiardFlowMap Q ((n : ℝ) + s) w =
            billiardFlowMap Q s ((Φ_Q.flow 1)^[n] w) := by
        filter_upwards [billiardFlowMap_ae_shift_nat Q Φ_Q hagree] with w hw
        exact ⟨hw.1, hw.2.2⟩
      exact (MeasureTheory.measurePreserving_eval (fun _ : Fin k => billiardMeasure Q) i).quasiMeasurePreserving.ae h1
    have hiter : ∀ (n : ℕ) (w : Fin k → BilliardPhase d) (i : Fin k),
        (((Φ_Q.prodPi k).flow 1)^[n] w) i = (Φ_Q.flow 1)^[n] (w i) := by
      intro n
      induction n with
      | zero => intro w i; rfl
      | succ n ih =>
        intro w i
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
        rfl
    filter_upwards [ae_all_iff.mpr hcoord] with z hz
    refine ⟨fun i => (hz i).1, fun n s i => ?_⟩
    rw [hiter n z i]
    exact (hz i).2 n s
  have hsingle : ∀ ψ : C(QkSub, ℝ),
      ∀ᵐ z ∂μ_phase,
        Tendsto (fun T : ℝ =>
            T⁻¹ * ∫ t in (0 : ℝ)..T,
              (if h : ∀ i, (billiardFlowMap Q t (z i)).1 ∈ Q.carrier then
                ψ (fun i => ⟨(billiardFlowMap Q t (z i)).1, h i⟩) else 0))
          atTop
          (𝓝 (((volume Q.carrier).toReal ^ k)⁻¹ *
            ∫ y in Qk, (if h : ∀ i, y i ∈ Q.carrier then ψ (fun i => ⟨y i, h i⟩) else 0))) := by
    intro ψ
    let φ : (Fin k → EuclideanVec d) → ℝ := fun y => if h : ∀ i, y i ∈ Q.carrier then ψ (fun i => ⟨y i, h i⟩) else 0
    have hφ_contOn : ContinuousOn φ Qk := by
      rw [continuousOn_iff_continuous_domRestrict]
      let toSub : Qk → QkSub := fun y i => ⟨y.1 i, y.2 i (Set.mem_univ i)⟩
      have htoSub_cont : Continuous toSub :=
        continuous_pi fun i => ((continuous_apply i).comp continuous_subtypeVal).subtype_mk _
      have heq : Qk.domRestrict φ = ψ ∘ toSub := by
        ext ⟨y, hy⟩; have hy' : ∀ i, y i ∈ Q.carrier := fun i => hy i (Set.mem_univ i)
        simp [φ, hy', toSub]
      rw [heq]; exact ψ.continuous.comp htoSub_cont
    have hφ_meas : Measurable φ := by
      have hcl : IsClosed Qk := hQk_compact.isClosed
      refine measurable_of_isOpen fun U hU => ?_
      let toSub : Qk → QkSub := fun y i => ⟨y.1 i, y.2 i (Set.mem_univ i)⟩
      have htoSub_cont : Continuous toSub :=
        continuous_pi fun i => ((continuous_apply i).comp continuous_subtypeVal).subtype_mk _
      have hsplit : φ ⁻¹' U = (Subtype.val '' ((ψ ∘ toSub) ⁻¹' U)) ∪ (Qkᶜ ∩ if (0 : ℝ) ∈ U then Set.univ else ∅) := by
        ext y
        by_cases hy : y ∈ Qk
        · have hy' : ∀ i, y i ∈ Q.carrier := fun i => hy i (Set.mem_univ i)
          simp only [Set.mem_preimage, φ, dif_pos hy', Set.mem_union, Set.mem_image,
            Set.mem_inter_iff, Set.mem_compl_iff, hy, not_true_eq_false, false_and, or_false]
          exact ⟨fun h => ⟨⟨y, hy⟩, h, rfl⟩, fun ⟨⟨y', _⟩, h, heq⟩ => heq ▸ h⟩
        · have hy' : ¬ ∀ i, y i ∈ Q.carrier := fun h => hy fun i _ => h i
          simp only [Set.mem_preimage, φ, dif_neg hy', Set.mem_union, Set.mem_image,
            Set.mem_inter_iff, Set.mem_compl_iff, hy, not_false_eq_true, true_and]
          constructor
          · intro h; right; simp [h]
          · rintro (⟨⟨y', hy''⟩, _, rfl⟩ | h)
            · exact absurd hy'' hy
            · split_ifs at h with h0; exact h0; exact absurd h (Set.notMem_empty _)
      rw [hsplit]
      refine MeasurableSet.union ?_ (hcl.measurableSet.compl.inter (by split_ifs <;> simp))
      exact (MeasurableEmbedding.subtypeVal hcl.measurableSet).measurableSet_image.mpr
        (hU.preimage (ψ.continuous.comp htoSub_cont)).measurableSet
    have hφ_bdd : ∀ y, |φ y| ≤ ‖ψ‖ := fun y => by
      dsimp only [φ]; split_ifs with h
      · simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm ψ (fun i => ⟨y i, h i⟩)
      · simpa using norm_nonneg ψ
    set mean : ℝ := ∫ y, φ y ∂μ_Qk
    rw [← hint_μQk φ]
    let F : (Fin k → BilliardPhase d) → ℝ := fun z => φ (fun i => (z i).1)
    let g : (Fin k → BilliardPhase d) → ℝ := fun _ => mean
    let γ : ℝ → (Fin k → BilliardPhase d) → ℝ := fun t z => φ (fun i => (billiardFlowMap Q t (z i)).1)
    have horth : ∀ h : Lp ℂ 2 μ_phase, h ∈ (Φ_Q.prodPi k).eigenspace 0 →
        ∫ z, ((F z - g z : ℝ) : ℂ) * conj (h z) ∂μ_phase = 0 := by
      intro h hh
      obtain ⟨c, hc⟩ := hk_vel h hh
      -- Push forward along `splitPosVel` and apply Fubini!
      let projVel : (Fin k → BilliardPhase d) → (Fin k → Metric.sphere (0 : EuclideanVec d) 1) :=
        fun z i => (z i).2
      have hmpV : MeasurePreserving projVel μ_phase (Measure.pi fun _ : Fin k => sphereProbMeasure d) := by
        refine ⟨measurable_pi_iff.mpr fun i => measurable_snd.comp (measurable_pi_apply i), ?_⟩
        rw [Measure.pi_map_pi (fun _ => measurable_snd.aemeasurable)]
        congr 1; funext i
        rw [billiardMeasure_eq_prod]; exact MeasureTheory.measurePreserving_snd.map_eq
      have hcongr : ∫ z, ((F z - g z : ℝ) : ℂ) * conj (h z) ∂μ_phase =
          ∫ z, ((φ (splitPosVel z).1 - mean : ℝ) : ℂ) * conj (c (splitPosVel z).2) ∂μ_phase := by
        refine integral_congr_ae ?_
        filter_upwards [Lp.ext_iff.mp hc, Lp.coeFn_compMeasurePreserving c hmpV] with z h1 h2
        have h1' : (Lp.compMeasurePreserving projVel hmpV c : (Fin k → BilliardPhase d) → ℂ) z = h z := h1
        rw [← h1', h2]; rfl
      rw [hcongr]
      have hm_prod : AEStronglyMeasurable
          (fun p : (Fin k → EuclideanVec d) × (Fin k → Metric.sphere (0 : EuclideanVec d) 1) =>
            ((φ p.1 - mean : ℝ) : ℂ) * conj (c p.2))
          (μ_Qk.prod (Measure.pi fun _ : Fin k => sphereProbMeasure d)) :=
        ((Complex.continuous_ofReal.measurable.comp ((hφ_meas.sub measurable_const).comp measurable_fst)).aestronglyMeasurable).mul
          ((Complex.conjCLE.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable c)).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
      have hch := integral_map splitPosVel.measurable.aemeasurable
        (f := fun p : (Fin k → EuclideanVec d) × (Fin k → Metric.sphere (0 : EuclideanVec d) 1) =>
          ((φ p.1 - mean : ℝ) : ℂ) * conj (c p.2))
        (by rw [hmp_split.map_eq]; exact hm_prod)
      rw [hmp_split.map_eq] at hch
      rw [← hch, integral_prod_mul (f := fun y => ((φ y - mean : ℝ) : ℂ)) (g := fun v => conj (c v))]
      have h0 : ∫ y, ((φ y - mean : ℝ) : ℂ) ∂μ_Qk = 0 := by
        have hint_φ : Integrable φ μ_Qk :=
          Integrable.of_bound hφ_meas.aestronglyMeasurable ‖ψ‖
            (Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using hφ_bdd y)
        exact (integral_ofReal (f := fun y => φ y - mean)).trans (by
          simp [integral_sub hint_φ (integrable_const mean), integral_const, probReal_univ, one_smul, mean])
      rw [h0, zero_mul]
    have hγ_rc : ∀ᵐ z ∂μ_phase, ∀ s ≥ (0 : ℝ), Tendsto (fun u => γ u z) (𝓝[≥] s) (𝓝 (γ s z)) := by
      filter_upwards [hshift_all] with z ⟨hch, _⟩ s _
      have hcont : Continuous (fun u : ℝ => γ u z) := by
        have hpos_cont : Continuous (fun u : ℝ => fun i : Fin k => (billiardFlowMap Q u (z i)).1) :=
          continuous_pi fun i => by
            obtain ⟨c⟩ := hch i
            have : (fun u => (billiardFlowMap Q u (z i)).1) = fun u => (c.eval Q u).1 := by
              ext u; simp [billiardFlowMap_eq_eval Q c u]
            rw [this]; exact c.continuous_pos Q
        have hpos_mem : ∀ u, (fun i : Fin k => (billiardFlowMap Q u (z i)).1) ∈ Qk := fun u i _ => by
          dsimp only; obtain ⟨c⟩ := hch i; rw [billiardFlowMap_eq_eval Q c u]; exact c.eval_mem_carrier Q u
        exact hφ_contOn.comp_continuous hpos_cont hpos_mem
      exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hγ_int : ∀ᵐ z ∂μ_phase, ∀ T ≥ (0 : ℝ), IntervalIntegrable (fun t => γ t z) volume 0 T := by
      filter_upwards [hshift_all] with z ⟨hch, _⟩ T _
      have hpos_cont : Continuous (fun u : ℝ => fun i : Fin k => (billiardFlowMap Q u (z i)).1) :=
        continuous_pi fun i => by
          obtain ⟨c⟩ := hch i
          have : (fun u => (billiardFlowMap Q u (z i)).1) = fun u => (c.eval Q u).1 := by
            ext u; simp [billiardFlowMap_eq_eval Q c u]
          rw [this]; exact c.continuous_pos Q
      have hpos_mem : ∀ u, (fun i : Fin k => (billiardFlowMap Q u (z i)).1) ∈ Qk := fun u i _ => by
        dsimp only; obtain ⟨c⟩ := hch i; rw [billiardFlowMap_eq_eval Q c u]; exact c.eval_mem_carrier Q u
      exact (hφ_contOn.comp_continuous hpos_cont hpos_mem).intervalIntegrable 0 T
    have hγ_ae : ∀ t : ℝ, (fun z => γ t z) =ᵐ[μ_phase] (fun z => F ((Φ_Q.prodPi k).flow t z)) := fun t => by
      have hcoord : ∀ i : Fin k, (fun z : Fin k → BilliardPhase d => (Φ_Q.flow t (z i))) =ᵐ[μ_phase]
          (fun z => billiardFlowMap Q t (z i)) := fun i =>
        (MeasureTheory.measurePreserving_eval (fun _ : Fin k => billiardMeasure Q) i).quasiMeasurePreserving.ae (hagree t)
      filter_upwards [ae_all_iff.mpr hcoord] with z hz
      simp only [γ, F, MeasurePreservingFlow.prodPi]
      congr 1; ext i; rw [hz i]
    have hγ_shift : ∀ᵐ z ∂μ_phase, ∀ (n : ℕ) (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
        γ ((n : ℝ) + s) z = γ s (((Φ_Q.prodPi k).flow 1)^[n] z) := by
      filter_upwards [hshift_all] with z ⟨_, hsh⟩ n s _
      simp only [γ]; congr 1; ext i; rw [hsh n s i]
    exact tendsto_timeAvg_of_no_nonzero_eig (Φ_Q.prodPi k) hk_strong hk_nz F g γ ‖ψ‖ (norm_nonneg ψ)
      ((hφ_meas.comp (measurable_pi_iff.mpr fun i => measurable_fst.comp (measurable_pi_apply i))).aestronglyMeasurable)
      (Eventually.of_forall fun z => hφ_bdd _) (memLp_const mean) (fun _ => EventuallyEq.rfl) horth
      (Eventually.of_forall fun z t _ => hφ_bdd _) hγ_rc hγ_int hγ_ae hγ_shift
  have hall_D : ∀ᵐ z ∂μ_phase, ∀ ψ ∈ D,
      Tendsto (fun T : ℝ =>
          T⁻¹ * ∫ t in (0 : ℝ)..T,
            (if h : ∀ i, (billiardFlowMap Q t (z i)).1 ∈ Q.carrier then
              ψ (fun i => ⟨(billiardFlowMap Q t (z i)).1, h i⟩) else 0))
        atTop
        (𝓝 (((volume Q.carrier).toReal ^ k)⁻¹ *
          ∫ y in Qk, (if h : ∀ i, y i ∈ Q.carrier then ψ (fun i => ⟨y i, h i⟩) else 0))) :=
    (ae_ball_iff hD_count).mpr fun ψ _ => hsingle ψ
  filter_upwards [hshift_all, hall_D] with z ⟨hch, _⟩ hzD
  refine ⟨hch, fun φ hφ => ?_⟩
  let toSub : Qk → QkSub := fun y i => ⟨y.1 i, y.2 i (Set.mem_univ i)⟩
  let fromSub : QkSub → Fin k → EuclideanVec d := fun y i => (y i).1
  let fC : C(QkSub, ℝ) := ⟨fun y => φ (fromSub y),
    hφ.comp_continuous (continuous_pi fun i => continuous_subtypeVal.comp (continuous_apply i))
      fun y i _ => (y i).2⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨ψ, hψD, hψ_dist⟩ := Metric.mem_closure_iff.mp (hD_dense fC) (ε / 3) (by positivity)
  let ψext : (Fin k → EuclideanVec d) → ℝ := fun y =>
    if h : ∀ i, y i ∈ Q.carrier then ψ (fun i => ⟨y i, h i⟩) else 0
  have hdiff_pt : ∀ y ∈ Qk, |φ y - ψext y| < ε / 3 := fun y hy => by
    have hy' : ∀ i, y i ∈ Q.carrier := fun i => hy i (Set.mem_univ i)
    have h1 : dist (fC (fun i => ⟨y i, hy' i⟩)) (ψ (fun i => ⟨y i, hy' i⟩)) ≤ dist fC ψ :=
      ContinuousMap.dist_apply_le_dist _
    simpa [fC, fromSub, ψext, hy', Real.dist_eq] using lt_of_le_of_lt h1 hψ_dist
  have hmean_diff : |(((volume Q.carrier).toReal ^ k)⁻¹ * ∫ y in Qk, φ y) -
      (((volume Q.carrier).toReal ^ k)⁻¹ * ∫ y in Qk, ψext y)| ≤ ε / 3 := by
    rw [← hint_μQk φ, ← hint_μQk ψext]
    have hψext_contOn : ContinuousOn ψext Qk := by
      rw [continuousOn_iff_continuous_domRestrict]
      have htoSub_cont : Continuous toSub :=
        continuous_pi fun i => ((continuous_apply i).comp continuous_subtypeVal).subtype_mk _
      have heq : Qk.domRestrict ψext = ψ ∘ toSub := by
        ext ⟨y, hy⟩; have hy' : ∀ i, y i ∈ Q.carrier := fun i => hy i (Set.mem_univ i)
        simp [ψext, hy', toSub]
      rw [heq]; exact ψ.continuous.comp htoSub_cont
    have hne0 : (volume Q.carrier) ^ k ≠ 0 :=
      pow_ne_zero k (by rw [volume_carrier_eq_interior Q]; exact isOpen_interior.measure_ne_zero volume Q.nonempty_interior)
    have hint1 : Integrable φ μ_Qk := by
      rw [hμQk_eq]
      exact (hφ.integrableOn_compact hQk_compact).smul_measure (ENNReal.inv_ne_top.mpr hne0)
    have hint2 : Integrable ψext μ_Qk := by
      rw [hμQk_eq]
      exact (hψext_contOn.integrableOn_compact hQk_compact).smul_measure (ENNReal.inv_ne_top.mpr hne0)
    rw [← integral_sub hint1 hint2]
    have hmem_Qk : ∀ᵐ y ∂μ_Qk, y ∈ Qk := by
      rw [hμQk_eq]
      exact Measure.ae_smul_measure (ae_restrict_mem hQk_compact.isClosed.measurableSet) _
    have hle := norm_integral_le_of_norm_le_const (μ := μ_Qk) (f := fun y => φ y - ψext y) (C := ε / 3)
      (hmem_Qk.mono fun y hy => by simpa [Real.norm_eq_abs] using (hdiff_pt y hy).le)
    simpa [Real.norm_eq_abs] using hle
  filter_upwards [Metric.tendsto_nhds.mp (hzD ψ hψD) (ε / 3) (by positivity),
    eventually_gt_atTop (0 : ℝ)] with T hTψ hT_pos
  have hpos_cont : Continuous (fun t : ℝ => fun i : Fin k => (billiardFlowMap Q t (z i)).1) :=
    continuous_pi fun i => by
      obtain ⟨c⟩ := hch i
      have : (fun t => (billiardFlowMap Q t (z i)).1) = fun t => (c.eval Q t).1 := by
        ext t; simp [billiardFlowMap_eq_eval Q c t]
      rw [this]; exact c.continuous_pos Q
  have hpos_mem : ∀ t, (fun i : Fin k => (billiardFlowMap Q t (z i)).1) ∈ Qk := fun t i _ => by
    dsimp only; obtain ⟨c⟩ := hch i; rw [billiardFlowMap_eq_eval Q c t]; exact c.eval_mem_carrier Q t
  have hcont_φ : Continuous (fun t : ℝ => φ (fun i => (billiardFlowMap Q t (z i)).1)) :=
    hφ.comp_continuous hpos_cont hpos_mem
  have hcont_ψ : Continuous (fun t : ℝ => ψext (fun i => (billiardFlowMap Q t (z i)).1)) := by
    have hψ_contOn : ContinuousOn ψext Qk := by
      rw [continuousOn_iff_continuous_domRestrict]
      have htoSub_cont : Continuous toSub :=
        continuous_pi fun i => ((continuous_apply i).comp continuous_subtypeVal).subtype_mk _
      have heq : Qk.domRestrict ψext = ψ ∘ toSub := by
        ext ⟨y, hy⟩; have hy' : ∀ i, y i ∈ Q.carrier := fun i => hy i (Set.mem_univ i)
        simp [ψext, hy', toSub]
      rw [heq]; exact ψ.continuous.comp htoSub_cont
    exact hψ_contOn.comp_continuous hpos_cont hpos_mem
  have havg_diff : |(T⁻¹ * ∫ t in (0 : ℝ)..T, φ (fun i => (billiardFlowMap Q t (z i)).1)) -
      (T⁻¹ * ∫ t in (0 : ℝ)..T, ψext (fun i => (billiardFlowMap Q t (z i)).1))| ≤ ε / 3 := by
    rw [← mul_sub, ← intervalIntegral.integral_sub (hcont_φ.intervalIntegrable 0 T)
      (hcont_ψ.intervalIntegrable 0 T), abs_mul, abs_of_pos (inv_pos.mpr hT_pos)]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := T)
      (f := fun t => φ (fun i => (billiardFlowMap Q t (z i)).1) - ψext (fun i => (billiardFlowMap Q t (z i)).1))
      (C := ε / 3) fun t _ => by
        simpa [Real.norm_eq_abs] using (hdiff_pt _ (hpos_mem t)).le
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hT_pos] at hle
    calc T⁻¹ * |∫ t in (0 : ℝ)..T, (φ (fun i => (billiardFlowMap Q t (z i)).1) - ψext (fun i => (billiardFlowMap Q t (z i)).1))|
        ≤ T⁻¹ * (ε / 3 * T) := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hT_pos.le)
      _ = ε / 3 := by field_simp [hT_pos.ne']
  rw [Real.dist_eq] at hTψ ⊢
  set a₁ := T⁻¹ * ∫ t in (0 : ℝ)..T, φ (fun i => (billiardFlowMap Q t (z i)).1)
  set a₂ := T⁻¹ * ∫ t in (0 : ℝ)..T, ψext (fun i => (billiardFlowMap Q t (z i)).1)
  set b₁ := ((volume Q.carrier).toReal ^ k)⁻¹ * ∫ y in Qk, φ y
  set b₂ := ((volume Q.carrier).toReal ^ k)⁻¹ * ∫ y in Qk, ψext y
  have hsplit_eq : a₁ - b₁ = (a₁ - a₂) + (a₂ - b₂) + (b₂ - b₁) := by ring
  calc |a₁ - b₁|
      = |(a₁ - a₂) + (a₂ - b₂) + (b₂ - b₁)| := by rw [hsplit_eq]
    _ ≤ |a₁ - a₂| + |a₂ - b₂| + |b₂ - b₁| :=
      le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl)
    _ < ε / 3 + ε / 3 + ε / 3 := by
      rw [abs_sub_comm b₂ b₁]
      linarith
    _ = ε := by ring

end Corollary55

end PolyhedralBilliards
end

