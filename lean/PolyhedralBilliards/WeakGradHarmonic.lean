-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.SmoothPestovD2

/-!
# Density of `C_c^∞(SM°)`, Vector Harmonic Projection `projHarmonicVec`, and Geodesic Flow IBP (§3–§4)

The following four results connect the smooth identities of Section 3 with Section 4.
1. `smoothScalarSubmodule_topologicalClosure_eq_top` proves density in `Lp ℂ 2 ν`.
2. `projHarmonicVec M j`: coordinatewise fiberwise harmonic projection on `Lp (EuclideanSpace ℂ (Fin d)) 2 ν`,
   with `projHarmonicVec_parseval` and `hasWeakGrad_projHarmonic`.
3. `weakGrad_ibp_geodesicX`: if `HasWeakGrad M u G`, then `⟪φ.1, vecGeodesicX M G⟫_ℂ = -⟪(smX φ).1, u⟫_ℂ`
   for all `φ : SmoothScalarSubmodule M ν`.
4. `koopman_diff_quot_smooth`: for `φ : SmoothScalarSubmodule M ν` and a geodesic flow `Φ` with
   straight-line trajectories on full-measure invariant `ℛ`,
   `h⁻¹ • (e^{iλh} Φ.koopmanOp (-h) φ.1 - φ.1) → (I * lam) • φ.1 - (smX φ).1` in `Lp ℂ 2 ν` as `h → 0`!
-/

@[expose] public section

namespace PolyhedralBilliards

open scoped BigOperators InnerProductSpace ENNReal Topology ComplexConjugate Classical
open MeasureTheory Set Metric Filter PolyhedralBilliards.PestovCore

section WeakGradHarmonic

variable {d : ℕ} {hd : 2 ≤ d} (M : FlatConeMfd d hd)
variable {ν : Measure (UnitTangent M)} [IsProbabilityMeasure ν]
variable (hne : FlatBounds M)
variable (hν_chart : ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
  (A : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1)),
  MeasurableSet A → A ⊆ c.target ×ˢ Set.univ →
  ν { z | ∃ (hz : (utProj M z).1 ∈ c.source),
        (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } =
    (M.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure d)) A))

/-! ### Part 1: Density of `SmoothScalarSubmodule M ν` in `Lp ℂ 2 ν` -/

include hne hν_chart in
/-- `SmoothScalarSubmodule M ν` is dense in `Lp ℂ 2 ν` (its topological closure is `⊤`). -/
theorem smoothScalarSubmodule_topologicalClosure_eq_top :
    (SmoothScalarSubmodule M ν).topologicalClosure = ⊤ := by
  have hle : (⨆ j : ℕ, chartHarmSpan (ν := ν) M j) ≤ SmoothScalarSubmodule M ν := by
    refine iSup_le fun j => ?_
    unfold chartHarmSpan
    rw [Submodule.span_le]
    rintro _ ⟨c, hc, φ, hφ_cd, hφ_supp, hφ_sub, p, _, rfl⟩
    exact chartTensorLp_mem_smoothScalarSubmodule M hne c hc hφ_cd hφ_supp hφ_sub p
  have hcl := Submodule.topologicalClosure_mono hle
  rw [dense_chartHarmTensorSpan M hne hν_chart] at hcl
  exact top_unique hcl

include hne hν_chart in
/-- Density criterion: if `u, v : Lp ℂ 2 ν` have the same inner product against every
    `φ : SmoothScalarSubmodule M ν`, then `u = v`! -/
theorem eq_of_inner_smoothScalarSubmodule {u v : Lp ℂ 2 ν}
    (h : ∀ φ : SmoothScalarSubmodule M ν, ⟪φ.1, u⟫_ℂ = ⟪φ.1, v⟫_ℂ) :
    u = v := by
  have hsub : ∀ φ : SmoothScalarSubmodule M ν, ⟪φ.1, u - v⟫_ℂ = 0 := fun φ => by
    rw [inner_sub_right, h φ, sub_self]
  have hcl : u - v ∈ (SmoothScalarSubmodule M ν).topologicalClosure := by
    rw [smoothScalarSubmodule_topologicalClosure_eq_top M hne hν_chart]; trivial
  have hker : ∀ w ∈ (SmoothScalarSubmodule M ν).topologicalClosure, ⟪w, u - v⟫_ℂ = 0 := by
    intro w hw
    have hclosed : IsClosed { x : Lp ℂ 2 ν | ⟪x, u - v⟫_ℂ = 0 } :=
      isClosed_eq (Continuous.inner continuous_id continuous_const) continuous_const
    have hsub_set : (SmoothScalarSubmodule M ν : Set (Lp ℂ 2 ν)) ⊆ { x : Lp ℂ 2 ν | ⟪x, u - v⟫_ℂ = 0 } :=
      fun x hx => hsub ⟨x, hx⟩
    exact closure_minimal hsub_set hclosed hw
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (hker (u - v) hcl))

/-! ### Part 2: Coordinatewise Vector Harmonic Projection `projHarmonicVec` -/

lemma vecCoordLp_memLp (a : Fin d) (G : Lp (EuclideanSpace ℂ (Fin d)) 2 ν) :
    MemLp (fun z => (G z).ofLp a) 2 ν :=
  (Lp.memLp G).of_le
    ((EuclideanSpace.proj (𝕜 := ℂ) a).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable G))
    (Eventually.of_forall fun z => PiLp.norm_apply_le (G z) a)

/-- Bounded projection onto the `a`-th coordinate of `Lp (EuclideanSpace ℂ (Fin d)) 2 ν`. -/
noncomputable def vecCoordLp (a : Fin d) :
    Lp (EuclideanSpace ℂ (Fin d)) 2 ν →L[ℂ] Lp ℂ 2 ν :=
  LinearMap.mkContinuous
    { toFun := fun G => (vecCoordLp_memLp M a G).toLp (fun z => (G z).ofLp a)
      map_add' := fun G₁ G₂ => by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (vecCoordLp_memLp M a (G₁ + G₂)),
          MemLp.coeFn_toLp (vecCoordLp_memLp M a G₁),
          MemLp.coeFn_toLp (vecCoordLp_memLp M a G₂), Lp.coeFn_add G₁ G₂,
          Lp.coeFn_add ((vecCoordLp_memLp M a G₁).toLp _) ((vecCoordLp_memLp M a G₂).toLp _)] with z h1 h2 h3 h4 h5
        rw [h1, h4, h5, Pi.add_apply, Pi.add_apply, PiLp.add_apply, h2, h3]
      map_smul' := fun α G => by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (vecCoordLp_memLp M a (α • G)),
          MemLp.coeFn_toLp (vecCoordLp_memLp M a G),
          Lp.coeFn_smul α G, Lp.coeFn_smul α ((vecCoordLp_memLp M a G).toLp _)] with z h1 h2 h3 h4
        simp only [RingHom.id_apply]
        rw [h1, h3, h4, Pi.smul_apply, Pi.smul_apply, PiLp.smul_apply, h2] }
    1
    (fun G => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp (vecCoordLp_memLp M a G))]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top G)
        (eLpNorm_mono_ae ((EuclideanSpace.proj (𝕜 := ℂ) a).continuous.comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable G)) (Eventually.of_forall fun z => PiLp.norm_apply_le (G z) a)))

lemma vecCoordLp_coeFn (a : Fin d) (G : Lp (EuclideanSpace ℂ (Fin d)) 2 ν) :
    (vecCoordLp M a G : UnitTangent M → ℂ) =ᵐ[ν] fun z => (G z).ofLp a :=
  MemLp.coeFn_toLp (vecCoordLp_memLp M a G)

lemma projHarmonicVec_memLp (j : ℕ) (G : Lp (EuclideanSpace ℂ (Fin d)) 2 ν) :
    MemLp (fun z => WithLp.toLp 2 (fun a : Fin d => (projHarmonic M j (vecCoordLp M a G)) z)) 2 ν := by
  have heq : (fun z => WithLp.toLp 2 (fun a : Fin d => (projHarmonic M j (vecCoordLp M a G)) z)) =
      fun z => ∑ a : Fin d, (projHarmonic M j (vecCoordLp M a G) z) •
        (WithLp.toLp 2 (Pi.single a (1 : ℂ)) : EuclideanSpace ℂ (Fin d)) := by
    ext z i
    have hproj : (∑ a : Fin d, (projHarmonic M j (vecCoordLp M a G) z) •
        (WithLp.toLp 2 (Pi.single a (1 : ℂ)) : EuclideanSpace ℂ (Fin d))).ofLp i =
        ∑ a : Fin d, ((projHarmonic M j (vecCoordLp M a G) z) •
          (WithLp.toLp 2 (Pi.single a (1 : ℂ)) : EuclideanSpace ℂ (Fin d))).ofLp i :=
      map_sum (EuclideanSpace.proj (𝕜 := ℂ) i) _ Finset.univ
    rw [PiLp.toLp_apply, hproj]
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hbi; simp [Pi.single_eq_of_ne (Ne.symm hbi)]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [heq]
  have hsum_mem : ∀ (s : Finset (Fin d)),
      MemLp (fun z => ∑ a ∈ s, (projHarmonic M j (vecCoordLp M a G) z) •
        (WithLp.toLp 2 (Pi.single a (1 : ℂ)) : EuclideanSpace ℂ (Fin d))) 2 ν := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using (memLp_const (0 : EuclideanSpace ℂ (Fin d)) : MemLp (fun _ : UnitTangent M => (0 : EuclideanSpace ℂ (Fin d))) 2 ν)
    | insert a s ha ih =>
      set v_a : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 (Pi.single a (1 : ℂ))
      have hterm : MemLp (fun z => (projHarmonic M j (vecCoordLp M a G) z) • v_a) 2 ν :=
        ((Lp.memLp (projHarmonic M j (vecCoordLp M a G))).const_smul ‖v_a‖).of_le
          ((Lp.aestronglyMeasurable (projHarmonic M j (vecCoordLp M a G))).smul
            (aestronglyMeasurable_const (b := v_a)))
          (Eventually.of_forall fun z => by
            rw [Pi.smul_apply, norm_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg _), mul_comm])
      have heq' : (fun z => ∑ b ∈ insert a s, (projHarmonic M j (vecCoordLp M b G) z) •
            (WithLp.toLp 2 (Pi.single b (1 : ℂ)) : EuclideanSpace ℂ (Fin d))) =
          (fun z => (projHarmonic M j (vecCoordLp M a G) z) • v_a) +
          (fun z => ∑ b ∈ s, (projHarmonic M j (vecCoordLp M b G) z) •
            (WithLp.toLp 2 (Pi.single b (1 : ℂ)) : EuclideanSpace ℂ (Fin d))) := by
        funext z; exact Finset.sum_insert ha
      rw [heq']; exact hterm.add ih
  exact hsum_mem Finset.univ

/-- Coordinatewise harmonic projection `P_j` on `Lp (EuclideanSpace ℂ (Fin d)) 2 ν`! -/
noncomputable def projHarmonicVec (j : ℕ) :
    Lp (EuclideanSpace ℂ (Fin d)) 2 ν →L[ℂ] Lp (EuclideanSpace ℂ (Fin d)) 2 ν :=
  have hnorm_sq : ∀ G : Lp (EuclideanSpace ℂ (Fin d)) 2 ν,
      ‖(projHarmonicVec_memLp M j G).toLp _‖ ^ 2 = ∑ a : Fin d, ‖projHarmonic M j (vecCoordLp M a G)‖ ^ 2 := fun G => by
    have hL : (‖(projHarmonicVec_memLp M j G).toLp _‖ ^ 2 : ℂ) = ∫ z, ∑ a : Fin d,
        (projHarmonic M j (vecCoordLp M a G) z) * conj (projHarmonic M j (vecCoordLp M a G) z) ∂ν := by
      rw [← ip_self_eq_norm_sq ((projHarmonicVec_memLp M j G).toLp _)]; change ⟪_, _⟫_ℂ = _; rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp (projHarmonicVec_memLp M j G)] with z hz
      rw [hz, PiLp.inner_apply]; exact Finset.sum_congr rfl fun a _ => by rw [RCLike.inner_apply]
    have hR : (∑ a : Fin d, (‖projHarmonic M j (vecCoordLp M a G)‖ ^ 2 : ℂ)) =
        ∫ z, ∑ a : Fin d, (projHarmonic M j (vecCoordLp M a G) z) *
          conj (projHarmonic M j (vecCoordLp M a G) z) ∂ν := by
      have hi : ∀ a ∈ (Finset.univ : Finset (Fin d)),
          Integrable (fun z => (projHarmonic M j (vecCoordLp M a G) z) *
            conj (projHarmonic M j (vecCoordLp M a G) z)) ν := fun a _ =>
        (L2.integrable_inner (𝕜 := ℂ) (projHarmonic M j (vecCoordLp M a G))
          (projHarmonic M j (vecCoordLp M a G))).congr
          (Eventually.of_forall fun z => by dsimp only; rw [RCLike.inner_apply])
      rw [integral_sum_finset _ _ hi]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← ip_self_eq_norm_sq]; change ⟪_, _⟫_ℂ = _; rw [L2.inner_def]
      exact integral_congr_ae (Eventually.of_forall fun z => by dsimp only; rw [RCLike.inner_apply])
    have hre := congrArg Complex.re (hL.trans hR.symm)
    simpa [← Complex.ofReal_pow, ← Complex.ofReal_sum] using hre
  have hG_norm_sq : ∀ G : Lp (EuclideanSpace ℂ (Fin d)) 2 ν,
      ‖G‖ ^ 2 = ∑ a : Fin d, ‖vecCoordLp M a G‖ ^ 2 := fun G => by
    have hL : (‖G‖ ^ 2 : ℂ) = ∫ z, ∑ a : Fin d, (G z).ofLp a * conj ((G z).ofLp a) ∂ν := by
      rw [← ip_self_eq_norm_sq G]; change ⟪G, G⟫_ℂ = _; rw [L2.inner_def]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only; rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun a _ => by rw [RCLike.inner_apply]
    have hR : (∑ a : Fin d, (‖vecCoordLp M a G‖ ^ 2 : ℂ)) =
        ∫ z, ∑ a : Fin d, (G z).ofLp a * conj ((G z).ofLp a) ∂ν := by
      have hi : ∀ a ∈ (Finset.univ : Finset (Fin d)),
          Integrable (fun z => (G z).ofLp a * conj ((G z).ofLp a)) ν := fun a _ =>
        (L2.integrable_inner (𝕜 := ℂ) (vecCoordLp M a G) (vecCoordLp M a G)).congr
          (by filter_upwards [vecCoordLp_coeFn M a G] with z hz; rw [RCLike.inner_apply, hz])
      rw [integral_sum_finset _ _ hi]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← ip_self_eq_norm_sq]; change ⟪_, _⟫_ℂ = _; rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [vecCoordLp_coeFn M a G] with z hz
      rw [RCLike.inner_apply, hz]
    have hre := congrArg Complex.re (hL.trans hR.symm)
    simpa [← Complex.ofReal_pow, ← Complex.ofReal_sum] using hre
  LinearMap.mkContinuous
    { toFun := fun G => (projHarmonicVec_memLp M j G).toLp _
      map_add' := fun G₁ G₂ => by
        apply Lp.ext
        have hall : ∀ᵐ z ∂ν, ∀ a : Fin d,
            (projHarmonic M j (vecCoordLp M a (G₁ + G₂))) z =
            (projHarmonic M j (vecCoordLp M a G₁)) z + (projHarmonic M j (vecCoordLp M a G₂)) z :=
          ae_all_iff.mpr fun a => by
            rw [map_add, map_add]; exact Lp.coeFn_add _ _
        filter_upwards [MemLp.coeFn_toLp (projHarmonicVec_memLp M j (G₁ + G₂)),
          MemLp.coeFn_toLp (projHarmonicVec_memLp M j G₁),
          MemLp.coeFn_toLp (projHarmonicVec_memLp M j G₂),
          Lp.coeFn_add ((projHarmonicVec_memLp M j G₁).toLp _) ((projHarmonicVec_memLp M j G₂).toLp _), hall] with z h1 h2 h3 h4 h5
        rw [h1, h4, Pi.add_apply, h2, h3]
        ext a; simp only [PiLp.add_apply, PiLp.toLp_apply, h5 a]
      map_smul' := fun α G => by
        apply Lp.ext
        have hall : ∀ᵐ z ∂ν, ∀ a : Fin d,
            (projHarmonic M j (vecCoordLp M a (α • G))) z =
            α * (projHarmonic M j (vecCoordLp M a G)) z :=
          ae_all_iff.mpr fun a => by
            rw [map_smul, map_smul]; filter_upwards [Lp.coeFn_smul α (projHarmonic M j (vecCoordLp M a G))] with z hz
            simpa [Pi.smul_apply, smul_eq_mul] using hz
        filter_upwards [MemLp.coeFn_toLp (projHarmonicVec_memLp M j (α • G)),
          MemLp.coeFn_toLp (projHarmonicVec_memLp M j G),
          Lp.coeFn_smul α ((projHarmonicVec_memLp M j G).toLp _), hall] with z h1 h2 h3 h4
        simp only [RingHom.id_apply]
        rw [h1, h3, Pi.smul_apply, h2]
        ext a; simp only [PiLp.smul_apply, PiLp.toLp_apply, smul_eq_mul, h4 a] }
    1
    (fun G => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul]
      have hsq : ‖(projHarmonicVec_memLp M j G).toLp _‖ ^ 2 ≤ ‖G‖ ^ 2 := by
        rw [hnorm_sq G, hG_norm_sq G]
        refine Finset.sum_le_sum fun a _ => ?_
        exact pow_le_pow_left₀ (norm_nonneg _) (projHarmonic_norm_le M j _) 2
      nlinarith [norm_nonneg ((projHarmonicVec_memLp M j G).toLp _), norm_nonneg G])

lemma projHarmonicVec_coeFn (j : ℕ) (G : Lp (EuclideanSpace ℂ (Fin d)) 2 ν) :
    (projHarmonicVec M j G : UnitTangent M → EuclideanSpace ℂ (Fin d)) =ᵐ[ν]
      fun z => WithLp.toLp 2 (fun a : Fin d => (projHarmonic M j (vecCoordLp M a G)) z) :=
  MemLp.coeFn_toLp (projHarmonicVec_memLp M j G)

lemma vecCoordLp_projHarmonicVec (j : ℕ) (a : Fin d) (G : Lp (EuclideanSpace ℂ (Fin d)) 2 ν) :
    vecCoordLp M a (projHarmonicVec M j G) = projHarmonic M j (vecCoordLp M a G) := by
  apply Lp.ext
  filter_upwards [vecCoordLp_coeFn M a (projHarmonicVec M j G), projHarmonicVec_coeFn M j G] with z h1 h2
  rw [h1, h2]

lemma norm_sq_projHarmonicVec (j : ℕ) (G : Lp (EuclideanSpace ℂ (Fin d)) 2 ν) :
    ‖projHarmonicVec M j G‖ ^ 2 = ∑ a : Fin d, ‖projHarmonic M j (vecCoordLp M a G)‖ ^ 2 := by
  have hL : (‖projHarmonicVec M j G‖ ^ 2 : ℂ) = ∫ z, ∑ a : Fin d,
      (projHarmonic M j (vecCoordLp M a G) z) * conj (projHarmonic M j (vecCoordLp M a G) z) ∂ν := by
    rw [← ip_self_eq_norm_sq]; change ⟪_, _⟫_ℂ = _; rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [projHarmonicVec_coeFn M j G] with z hz
    rw [hz, PiLp.inner_apply]; exact Finset.sum_congr rfl fun a _ => by rw [RCLike.inner_apply]
  have hR : (∑ a : Fin d, (‖projHarmonic M j (vecCoordLp M a G)‖ ^ 2 : ℂ)) =
      ∫ z, ∑ a : Fin d, (projHarmonic M j (vecCoordLp M a G) z) *
        conj (projHarmonic M j (vecCoordLp M a G) z) ∂ν := by
    have hi : ∀ a ∈ (Finset.univ : Finset (Fin d)),
        Integrable (fun z => (projHarmonic M j (vecCoordLp M a G) z) *
          conj (projHarmonic M j (vecCoordLp M a G) z)) ν := fun a _ =>
      (L2.integrable_inner (𝕜 := ℂ) (projHarmonic M j (vecCoordLp M a G))
        (projHarmonic M j (vecCoordLp M a G))).congr
        (Eventually.of_forall fun z => by dsimp only; rw [RCLike.inner_apply])
    rw [integral_sum_finset _ _ hi]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← ip_self_eq_norm_sq]; change ⟪_, _⟫_ℂ = _; rw [L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun z => by dsimp only; rw [RCLike.inner_apply])
  have hre := congrArg Complex.re (hL.trans hR.symm)
  simpa [← Complex.ofReal_pow, ← Complex.ofReal_sum] using hre

include hne hν_chart in
/-- Parseval identity for `projHarmonicVec`: `∑' j, ‖projHarmonicVec M j G‖² = ‖G‖²`! -/
theorem projHarmonicVec_parseval (G : Lp (EuclideanSpace ℂ (Fin d)) 2 ν) :
    Summable (fun j => ‖projHarmonicVec M j G‖ ^ 2) ∧
    ∑' j : ℕ, ‖projHarmonicVec M j G‖ ^ 2 = ‖G‖ ^ 2 := by
  have hsum_a : ∀ a : Fin d, Summable (fun j => ‖projHarmonic M j (vecCoordLp M a G)‖ ^ 2) ∧
      ∑' j : ℕ, ‖projHarmonic M j (vecCoordLp M a G)‖ ^ 2 = ‖vecCoordLp M a G‖ ^ 2 :=
    fun a => ⟨(projHarmonic_parseval M hne hν_chart (vecCoordLp M a G)).1,
      (projHarmonic_parseval M hne hν_chart (vecCoordLp M a G)).2.1⟩
  have hsum : Summable (fun j => ‖projHarmonicVec M j G‖ ^ 2) := by
    simp_rw [norm_sq_projHarmonicVec]
    exact summable_sum fun a _ => (hsum_a a).1
  refine ⟨hsum, ?_⟩
  have hts : ∑' j : ℕ, ‖projHarmonicVec M j G‖ ^ 2 = ∑ a : Fin d, ‖vecCoordLp M a G‖ ^ 2 := by
    simp_rw [norm_sq_projHarmonicVec]
    rw [Summable.tsum_finsetSum fun a _ => (hsum_a a).1]
    exact Finset.sum_congr rfl fun a _ => (hsum_a a).2
  rw [hts]
  have hL : (‖G‖ ^ 2 : ℂ) = ∫ z, ∑ a : Fin d, (G z).ofLp a * conj ((G z).ofLp a) ∂ν := by
    rw [← ip_self_eq_norm_sq G]; change ⟪G, G⟫_ℂ = _; rw [L2.inner_def]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only; rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun a _ => by rw [RCLike.inner_apply]
  have hR : (∑ a : Fin d, (‖vecCoordLp M a G‖ ^ 2 : ℂ)) =
      ∫ z, ∑ a : Fin d, (G z).ofLp a * conj ((G z).ofLp a) ∂ν := by
    have hi : ∀ a ∈ (Finset.univ : Finset (Fin d)),
        Integrable (fun z => (G z).ofLp a * conj ((G z).ofLp a)) ν := fun a _ =>
      (L2.integrable_inner (𝕜 := ℂ) (vecCoordLp M a G) (vecCoordLp M a G)).congr
        (by filter_upwards [vecCoordLp_coeFn M a G] with z hz; rw [RCLike.inner_apply, hz])
    rw [integral_sum_finset _ _ hi]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← ip_self_eq_norm_sq]; change ⟪_, _⟫_ℂ = _; rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [vecCoordLp_coeFn M a G] with z hz
    rw [RCLike.inner_apply, hz]
  have hre := congrArg Complex.re (hL.trans hR.symm)
  simpa [← Complex.ofReal_pow, ← Complex.ofReal_sum] using hre.symm

include hne hν_chart in
/-- Chartwise formula for `vecChartPullback M c hc (projHarmonicVec M j G)`! -/
lemma vecChartPullback_projHarmonicVec
    (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
    (j : ℕ) (G : Lp (EuclideanSpace ℂ (Fin d)) 2 ν) (a : Fin d) :
    (fun q => (vecChartPullback M c hc (projHarmonicVec M j G) q).ofLp a) =ᵐ[(volume.restrict c.target).prod (sphereProbMeasure d)]
      fun q => ∑ α : Fin (harmDim d j),
        (∫ w : Metric.sphere (0 : EuclideanVec d) 1,
          conj (evalPolyVec (harmBasisPoly d j α) w.1) * (vecChartPullback M c hc G (q.1, w)).ofLp a
          ∂(sphereProbMeasure d)) * evalPolyVec (harmBasisPoly d j α) q.2.1 := by
  haveI : NeZero d := neZero_of_two_le hd
  set μc := (volume.restrict c.target).prod (sphereProbMeasure d)
  have hform_b : ∀ b : Fin d,
      chartPullbackFn M c hc (projHarmonic M j (vecCoordLp M b G)) =ᵐ[μc]
        fun q => ∑ α : Fin (harmDim d j),
          (∫ w : Metric.sphere (0 : EuclideanVec d) 1,
            conj (evalPolyVec (harmBasisPoly d j α) w.1) * chartPullbackFn M c hc (vecCoordLp M b G) (q.1, w)
            ∂(sphereProbMeasure d)) * evalPolyVec (harmBasisPoly d j α) q.2.1 :=
    fun b => projHarmonic_chart_formula M hne hν_chart c hc j (vecCoordLp M b G)
  have hall_form := ae_all_iff.mpr hform_b
  have hall_coord := ae_all_iff.mpr fun b : Fin d =>
    Measure.quasiMeasurePreserving_fst (μ := volume.restrict c.target) (ν := sphereProbMeasure d) |>.ae
      (Measure.ae_ae_of_ae_prod (chartPullbackFn_ae_eq M hne hν_chart c hc (vecCoordLp_coeFn M b G)))
  have hpb_proj := vecChartPullback_ae_eq M hne hν_chart c hc (projHarmonicVec_coeFn M j G)
  have hfst_t := (Measure.quasiMeasurePreserving_fst (μ := volume.restrict c.target) (ν := sphereProbMeasure d)).ae
    (ae_restrict_mem c.isOpen_target.measurableSet)
  -- Also integrability of a.e. `y`-slice of `G` so we can pull the `x`-dependent `frameToChartRot` matrix outside `∫ w`!
  have hmem_G : ∀ b : Fin d, MemLp (chartPullbackFn M c hc (vecCoordLp M b G)) 2 μc := fun b =>
    chartPullbackFn_memLp M hne hν_chart c hc (vecCoordLp M b G)
  have hsl_int : ∀ b : Fin d, ∀ᵐ q ∂μc,
      Integrable (fun w : Metric.sphere (0 : EuclideanVec d) 1 =>
        chartPullbackFn M c hc (vecCoordLp M b G) (q.1, w)) (sphereProbMeasure d) := fun b => by
    haveI : IsFiniteMeasure (sphereProbMeasure d) := isFiniteMeasure_sphereProbMeasure d
    set u₀ := (Lp.aestronglyMeasurable (vecCoordLp M b G)).mk (vecCoordLp M b G)
    have hu₀_m : Measurable u₀ := (Lp.aestronglyMeasurable (vecCoordLp M b G)).stronglyMeasurable_mk.measurable
    have hu₀_ae := chartPullbackFn_ae_eq M hne hν_chart c hc (Lp.aestronglyMeasurable (vecCoordLp M b G)).ae_eq_mk
    have hu₀_mem : MemLp (chartPullbackFn M c hc u₀) 2 μc := (hmem_G b).ae_eq hu₀_ae
    have h1 := (hu₀_mem.integrable_norm_pow (by norm_num)).prod_right_ae
    have h2 := Measure.ae_ae_of_ae_prod hu₀_ae
    have hy_all : ∀ᵐ y ∂(volume.restrict c.target),
        Integrable (fun w : Metric.sphere (0 : EuclideanVec d) 1 =>
          chartPullbackFn M c hc (vecCoordLp M b G) (y, w)) (sphereProbMeasure d) := by
      filter_upwards [h1, h2] with y hy1 hy2
      have hm : Measurable (fun w => chartPullbackFn M c hc u₀ (y, w)) :=
        (measurable_chartPullbackFn M c hc hu₀_m).comp ((measurable_const (a := y)).prodMk measurable_id)
      have hmem_y : MemLp (fun w => chartPullbackFn M c hc u₀ (y, w)) 2 (sphereProbMeasure d) := by
        rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num),
          eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hm.aestronglyMeasurable]
        simp only [ENNReal.toReal_ofNat]
        refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_of_lt (lt_of_le_of_lt ?_ hy1.2))
        refine lintegral_mono fun w => ?_
        rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.eNorm_eq_ofReal (sq_nonneg _)]
      exact (hmem_y.integrable one_le_two).congr (by filter_upwards [hy2] with w hw; exact hw.symm)
    exact (Measure.quasiMeasurePreserving_fst (μ := volume.restrict c.target) (ν := sphereProbMeasure d)).ae hy_all
  have hall_int := ae_all_iff.mpr hsl_int
  filter_upwards [hall_form, hall_coord, hpb_proj, hfst_t, hall_int] with q hq_form hq_coord hq_proj hqt hq_int
  have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin d) => v.ofLp a) hq_proj
  rw [h1]
  set z := utChartInv M c hc q.1 hqt q.2
  set R := frameToChartRot M c z
  simp only [vecChartPullback, hqt, ↓reduceDIte]
  rw [orthApplyC_apply]
  change ∑ b : Fin d, ((orthApply R (eVec d b) a : ℝ) : ℂ) *
      (projHarmonic M j (vecCoordLp M b G)) z = _
  have hterm : ∀ b : Fin d, (projHarmonic M j (vecCoordLp M b G)) z =
      ∑ α : Fin (harmDim d j),
        (∫ w : Metric.sphere (0 : EuclideanVec d) 1,
          conj (evalPolyVec (harmBasisPoly d j α) w.1) * chartPullbackFn M c hc (vecCoordLp M b G) (q.1, w)
          ∂(sphereProbMeasure d)) * evalPolyVec (harmBasisPoly d j α) q.2.1 := fun b => by
    have hb := hq_form b
    conv_lhs at hb => dsimp only [chartPullbackFn]; rw [dif_pos hqt]
    exact hb
  simp_rw [hterm, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul]
  congr 1
  have hint_b : ∀ b ∈ (Finset.univ : Finset (Fin d)),
      Integrable (fun w : Metric.sphere (0 : EuclideanVec d) 1 =>
        ((orthApply R (eVec d b) a : ℝ) : ℂ) * (conj (evalPolyVec (harmBasisPoly d j α) w.1) *
          chartPullbackFn M c hc (vecCoordLp M b G) (q.1, w))) (sphereProbMeasure d) := fun b _ => by
    obtain ⟨Cp, _, hCp⟩ := exists_bound_evalPolyVec_sphere d (harmBasisPoly d j α)
    have hmul : Integrable (fun w : Metric.sphere (0 : EuclideanVec d) 1 =>
        conj (evalPolyVec (harmBasisPoly d j α) w.1) * chartPullbackFn M c hc (vecCoordLp M b G) (q.1, w))
        (sphereProbMeasure d) :=
      ((hq_int b).norm.const_mul Cp).mono'
        ((Complex.continuous_conj.comp (polyToSphereC _).continuous).aestronglyMeasurable.mul
          (hq_int b).aestronglyMeasurable)
        (Eventually.of_forall fun w => by
          rw [norm_mul, Complex.norm_conj]; exact mul_le_mul_of_nonneg_right (hCp w) (norm_nonneg _))
    exact hmul.const_mul _
  calc ∑ b : Fin d, ((orthApply R (eVec d b) a : ℝ) : ℂ) *
        ∫ w : Metric.sphere (0 : EuclideanVec d) 1,
          conj (evalPolyVec (harmBasisPoly d j α) w.1) * chartPullbackFn M c hc (vecCoordLp M b G) (q.1, w)
          ∂(sphereProbMeasure d)
      = ∑ b : Fin d, ∫ w : Metric.sphere (0 : EuclideanVec d) 1,
          ((orthApply R (eVec d b) a : ℝ) : ℂ) * (conj (evalPolyVec (harmBasisPoly d j α) w.1) *
            chartPullbackFn M c hc (vecCoordLp M b G) (q.1, w)) ∂(sphereProbMeasure d) :=
        Finset.sum_congr rfl fun b _ => (integral_const_mul _ _).symm
    _ = ∫ w : Metric.sphere (0 : EuclideanVec d) 1, ∑ b : Fin d,
          ((orthApply R (eVec d b) a : ℝ) : ℂ) * (conj (evalPolyVec (harmBasisPoly d j α) w.1) *
            chartPullbackFn M c hc (vecCoordLp M b G) (q.1, w)) ∂(sphereProbMeasure d) :=
        (integral_sum_finset _ _ hint_b).symm
    _ = ∫ w : Metric.sphere (0 : EuclideanVec d) 1,
          conj (evalPolyVec (harmBasisPoly d j α) w.1) *
            (orthApplyC R (G (utChartInv M c hc q.1 hqt w))).ofLp a ∂(sphereProbMeasure d) := by
        refine integral_congr_ae ?_
        filter_upwards [ae_all_iff.mpr hq_coord] with w hw
        rw [orthApplyC_apply]
        change ∑ b : Fin d, _ = conj (evalPolyVec (harmBasisPoly d j α) w.1) *
          ∑ b : Fin d, ((orthApply R (eVec d b) a : ℝ) : ℂ) * (G (utChartInv M c hc q.1 hqt w)).ofLp b
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hwb := hw b
        simp only [chartPullbackFn, hqt, ↓reduceDIte] at hwb ⊢
        rw [hwb]; ring

include hne hν_chart in
/-- **`HasWeakGrad` commutes with `projHarmonic`:**
    if `HasWeakGrad M u G`, then `HasWeakGrad M (projHarmonic M j u) (projHarmonicVec M j G)`! -/
theorem hasWeakGrad_projHarmonic {u : Lp ℂ 2 ν} {G : Lp (EuclideanSpace ℂ (Fin d)) 2 ν}
    (h : HasWeakGrad M u G) (j : ℕ) :
    HasWeakGrad M (projHarmonic M j u) (projHarmonicVec M j G) := by
  haveI : NeZero d := neZero_of_two_le hd
  haveI : IsFiniteMeasure (sphereProbMeasure d) := isFiniteMeasure_sphereProbMeasure d
  intro c hc φ hφ_cd hφ_supp hφ_sub g hg a
  set μc := (volume.restrict c.target).prod (sphereProbMeasure d)
  -- Projected test function `g_j(w) := ∑ α, (∫ v, conj(p_α v) * g v ∂σ) * p_α w`!
  let g_j : Metric.sphere (0 : EuclideanVec d) 1 → ℂ := fun w =>
    ∑ α : Fin (harmDim d j),
      (∫ v : Metric.sphere (0 : EuclideanVec d) 1, conj (evalPolyVec (harmBasisPoly d j α) v.1) * g v ∂(sphereProbMeasure d)) *
      evalPolyVec (harmBasisPoly d j α) w.1
  have hg_j_cont : Continuous g_j :=
    continuous_sum_finset _ _ fun α _ => continuous_const.mul (polyToSphereC (harmBasisPoly d j α)).continuous
  have hg_j_mem : MemLp g_j 2 (sphereProbMeasure d) :=
    hg_j_cont.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  -- Helper: for any `F : ℝ^d × S^{d-1} → ℂ` in `L²(μc)` and `ψ ∈ C_c(ℝ^d)`:
  -- `∫ (∑ α, (∫ w, conj(p_α w) * F(y, w)) * p_α v) * ψ y * conj (g v) dμc = ∫ F(y, w) * ψ y * conj (g_j w) dμc`!
  have hswap : ∀ (F : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 → ℂ)
      (hF : MemLp F 2 μc) (ψ : EuclideanVec d → ℂ) (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ),
      ∫ q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1,
        (∑ α : Fin (harmDim d j),
          (∫ w : Metric.sphere (0 : EuclideanVec d) 1,
            conj (evalPolyVec (harmBasisPoly d j α) w.1) * F (q.1, w) ∂(sphereProbMeasure d)) *
          evalPolyVec (harmBasisPoly d j α) q.2.1) * ψ q.1 * conj (g q.2) ∂μc =
      ∫ q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1,
        F q * ψ q.1 * conj (g_j q.2) ∂μc := by
    intro F hF ψ hψ_cont hψ_supp
    -- Expand `∑ α` on both sides and compare term-by-term via `integral_prod`!
    have hL_term : ∀ α : Fin (harmDim d j),
        Integrable (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
          ((∫ w : Metric.sphere (0 : EuclideanVec d) 1,
            conj (evalPolyVec (harmBasisPoly d j α) w.1) * F (q.1, w) ∂(sphereProbMeasure d)) *
          evalPolyVec (harmBasisPoly d j α) q.2.1) * ψ q.1 * conj (g q.2)) μc := fun α => by
      -- Factor as `(y-integrable) * (v-integrable)` via `Integrable.prod_mul`!
      have hy_int : Integrable (fun y : EuclideanVec d =>
          (∫ w : Metric.sphere (0 : EuclideanVec d) 1,
            conj (evalPolyVec (harmBasisPoly d j α) w.1) * F (y, w) ∂(sphereProbMeasure d)) * ψ y)
          (volume.restrict c.target) := by
        have hF_p := integrable_mul_compact_mul_conj M hF hψ_cont hψ_supp
          ((polyToSphereC (harmBasisPoly d j α)).continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        have h1 := hF_p.integral_prod_left
        refine h1.congr (Eventually.of_forall fun y => ?_)
        change ∫ w : Metric.sphere (0 : EuclideanVec d) 1,
            F (y, w) * ψ y * conj (evalPolyVec (harmBasisPoly d j α) w.1) ∂(sphereProbMeasure d) = _
        have h2 : (fun w : Metric.sphere (0 : EuclideanVec d) 1 =>
            F (y, w) * ψ y * conj (evalPolyVec (harmBasisPoly d j α) w.1)) =
            fun w => (conj (evalPolyVec (harmBasisPoly d j α) w.1) * F (y, w)) * ψ y := by ext w; ring
        rw [h2, integral_mul_const]
      have hv_int : Integrable (fun v : Metric.sphere (0 : EuclideanVec d) 1 =>
          evalPolyVec (harmBasisPoly d j α) v.1 * conj (g v)) (sphereProbMeasure d) := by
        have hp_mem : MemLp (fun v : Metric.sphere (0 : EuclideanVec d) 1 => evalPolyVec (harmBasisPoly d j α) v.1) 2 (sphereProbMeasure d) :=
          (polyToSphereC _).continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        exact (hp_mem.integrable_mul (hg.of_le (Complex.conjCLE.continuous.comp_aestronglyMeasurable hg.aestronglyMeasurable)
          (Eventually.of_forall fun _ => by simp))).congr (Eventually.of_forall fun _ => rfl)
      exact (hy_int.mul_prod hv_int).congr (Eventually.of_forall fun q => by ring)
    have hR_term : ∀ α : Fin (harmDim d j),
        Integrable (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
          F q * ψ q.1 * conj ((∫ v : Metric.sphere (0 : EuclideanVec d) 1,
            conj (evalPolyVec (harmBasisPoly d j α) v.1) * g v ∂(sphereProbMeasure d)) *
            evalPolyVec (harmBasisPoly d j α) q.2.1)) μc := fun α => by
      have hp_mem : MemLp (fun w : Metric.sphere (0 : EuclideanVec d) 1 =>
          (∫ v : Metric.sphere (0 : EuclideanVec d) 1,
            conj (evalPolyVec (harmBasisPoly d j α) v.1) * g v ∂(sphereProbMeasure d)) *
            evalPolyVec (harmBasisPoly d j α) w.1) 2 (sphereProbMeasure d) :=
        (continuous_const.mul (polyToSphereC _).continuous).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      exact integrable_mul_compact_mul_conj M hF hψ_cont hψ_supp hp_mem
    have hL_eq : (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
        (∑ α : Fin (harmDim d j),
          (∫ w : Metric.sphere (0 : EuclideanVec d) 1,
            conj (evalPolyVec (harmBasisPoly d j α) w.1) * F (q.1, w) ∂(sphereProbMeasure d)) *
          evalPolyVec (harmBasisPoly d j α) q.2.1) * ψ q.1 * conj (g q.2)) =
        fun q => ∑ α : Fin (harmDim d j),
          ((∫ w : Metric.sphere (0 : EuclideanVec d) 1,
            conj (evalPolyVec (harmBasisPoly d j α) w.1) * F (q.1, w) ∂(sphereProbMeasure d)) *
          evalPolyVec (harmBasisPoly d j α) q.2.1) * ψ q.1 * conj (g q.2) := by
      ext q; simp only [Finset.sum_mul]
    have hR_eq : (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 => F q * ψ q.1 * conj (g_j q.2)) =
        fun q => ∑ α : Fin (harmDim d j), F q * ψ q.1 *
          conj ((∫ v : Metric.sphere (0 : EuclideanVec d) 1,
            conj (evalPolyVec (harmBasisPoly d j α) v.1) * g v ∂(sphereProbMeasure d)) *
            evalPolyVec (harmBasisPoly d j α) q.2.1) := by
      ext q; simp only [g_j, map_sum, Finset.mul_sum]
    rw [hL_eq, hR_eq, integral_sum_finset _ _ (fun α _ => hL_term α), integral_sum_finset _ _ (fun α _ => hR_term α)]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [integral_prod _ (hL_term α), integral_prod _ (hR_term α)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have hL_y : ∫ v : Metric.sphere (0 : EuclideanVec d) 1,
          ((∫ w : Metric.sphere (0 : EuclideanVec d) 1,
            conj (evalPolyVec (harmBasisPoly d j α) w.1) * F (y, w) ∂(sphereProbMeasure d)) *
          evalPolyVec (harmBasisPoly d j α) v.1) * ψ y * conj (g v) ∂(sphereProbMeasure d) =
        ((∫ w : Metric.sphere (0 : EuclideanVec d) 1,
            conj (evalPolyVec (harmBasisPoly d j α) w.1) * F (y, w) ∂(sphereProbMeasure d)) * ψ y) *
          (∫ v : Metric.sphere (0 : EuclideanVec d) 1,
            evalPolyVec (harmBasisPoly d j α) v.1 * conj (g v) ∂(sphereProbMeasure d)) := by
      have hrew : (fun v : Metric.sphere (0 : EuclideanVec d) 1 =>
          ((∫ w : Metric.sphere (0 : EuclideanVec d) 1,
            conj (evalPolyVec (harmBasisPoly d j α) w.1) * F (y, w) ∂(sphereProbMeasure d)) *
          evalPolyVec (harmBasisPoly d j α) v.1) * ψ y * conj (g v)) =
          fun v => ((∫ w : Metric.sphere (0 : EuclideanVec d) 1,
            conj (evalPolyVec (harmBasisPoly d j α) w.1) * F (y, w) ∂(sphereProbMeasure d)) * ψ y) *
            (evalPolyVec (harmBasisPoly d j α) v.1 * conj (g v)) := by ext v; ring
      rw [hrew, integral_const_mul]
    have hR_y : ∫ w : Metric.sphere (0 : EuclideanVec d) 1,
          F (y, w) * ψ y * conj ((∫ v : Metric.sphere (0 : EuclideanVec d) 1,
            conj (evalPolyVec (harmBasisPoly d j α) v.1) * g v ∂(sphereProbMeasure d)) *
            evalPolyVec (harmBasisPoly d j α) w.1) ∂(sphereProbMeasure d) =
        ((∫ w : Metric.sphere (0 : EuclideanVec d) 1,
            conj (evalPolyVec (harmBasisPoly d j α) w.1) * F (y, w) ∂(sphereProbMeasure d)) * ψ y) *
          (∫ v : Metric.sphere (0 : EuclideanVec d) 1,
            evalPolyVec (harmBasisPoly d j α) v.1 * conj (g v) ∂(sphereProbMeasure d)) := by
      have hconj_int : conj (∫ v : Metric.sphere (0 : EuclideanVec d) 1,
            conj (evalPolyVec (harmBasisPoly d j α) v.1) * g v ∂(sphereProbMeasure d)) =
          ∫ v : Metric.sphere (0 : EuclideanVec d) 1,
            evalPolyVec (harmBasisPoly d j α) v.1 * conj (g v) ∂(sphereProbMeasure d) := by
        rw [← integral_conj]
        refine integral_congr_ae (Eventually.of_forall fun v => by simp)
      have hrew : (fun w : Metric.sphere (0 : EuclideanVec d) 1 =>
          F (y, w) * ψ y * conj ((∫ v : Metric.sphere (0 : EuclideanVec d) 1,
            conj (evalPolyVec (harmBasisPoly d j α) v.1) * g v ∂(sphereProbMeasure d)) *
            evalPolyVec (harmBasisPoly d j α) w.1)) =
          fun w => (conj (evalPolyVec (harmBasisPoly d j α) w.1) * F (y, w)) *
            (ψ y * conj (∫ v : Metric.sphere (0 : EuclideanVec d) 1,
              conj (evalPolyVec (harmBasisPoly d j α) v.1) * g v ∂(sphereProbMeasure d))) := by
        ext w; rw [map_mul]; ring
      rw [hrew, integral_mul_const, hconj_int]; ring
    dsimp only; rw [hL_y, hR_y]
  have hfd_cont : Continuous (fun y : EuclideanVec d => fderiv ℝ φ y (eVec d a)) :=
    (ContinuousLinearMap.apply ℝ ℂ (eVec d a)).continuous.comp
      ((hφ_cd.of_le (WithTop.coe_le_coe.mpr le_top)).continuous_fderiv one_ne_zero)
  have hfd_supp : HasCompactSupport (fun y : EuclideanVec d => fderiv ℝ φ y (eVec d a)) :=
    (hφ_supp.fderiv ℝ).comp_left (g := fun L : EuclideanVec d →L[ℝ] ℂ => L (eVec d a)) rfl
  have hL_ae : ∫ q, chartPullbackFn M c hc (projHarmonic M j u) q * fderiv ℝ φ q.1 (eVec d a) * conj (g q.2) ∂μc =
      ∫ q, chartPullbackFn M c hc u q * fderiv ℝ φ q.1 (eVec d a) * conj (g_j q.2) ∂μc := by
    rw [integral_congr_ae (by filter_upwards [projHarmonic_chart_formula M hne hν_chart c hc j u] with q hq; rw [hq])]
    exact hswap _ (chartPullbackFn_memLp M hne hν_chart c hc u) _ hfd_cont hfd_supp
  have hmem_Ga : MemLp (fun q => (vecChartPullback M c hc G q).ofLp a) 2 μc :=
    (vecChartPullback_memLp M hne hν_chart c hc G).of_le
      ((EuclideanSpace.proj (𝕜 := ℂ) a).continuous.comp_aestronglyMeasurable
        (vecChartPullback_memLp M hne hν_chart c hc G).aestronglyMeasurable)
      (Eventually.of_forall fun q => PiLp.norm_apply_le _ a)
  have hR_ae : ∫ q, (vecChartPullback M c hc (projHarmonicVec M j G) q).ofLp a * φ q.1 * conj (g q.2) ∂μc =
      ∫ q, (vecChartPullback M c hc G q).ofLp a * φ q.1 * conj (g_j q.2) ∂μc := by
    rw [integral_congr_ae (by filter_upwards [vecChartPullback_projHarmonicVec M hne hν_chart c hc j G a] with q hq; rw [hq])]
    exact hswap _ hmem_Ga φ hφ_cd.continuous hφ_supp
  rw [hL_ae, hR_ae]
  exact h c hc φ hφ_cd hφ_supp hφ_sub g_j hg_j_mem a

/-! ### Part 3: Integration by Parts for `HasWeakGrad` against `smX` and Geodesic Flow -/

include hne hν_chart in
/-- If `HasWeakGrad M u G`, then `⟪φ.1, vecGeodesicX M G⟫_ℂ = -⟪(smX φ).1, u⟫_ℂ` for every
    `φ : SmoothScalarSubmodule M ν`! -/
theorem weakGrad_ibp_geodesicX {u : Lp ℂ 2 ν} {G : Lp (EuclideanSpace ℂ (Fin d)) 2 ν}
    (h : HasWeakGrad M u G) (φ : SmoothScalarSubmodule M ν) :
    ⟪φ.1, vecGeodesicX M G⟫_ℂ = -⟪(smX M hne hν_chart φ).1, u⟫_ℂ := by
  haveI : NeZero d := neZero_of_two_le hd
  -- Partition of unity `∑ i, χ_i = 1` on `supp φ` reduces to a single chart `c i`!
  set φ_rep := smRep M φ
  have hφ_sm := smRep_smooth M φ
  obtain ⟨δ, hδ, hsupp⟩ := hφ_sm.1
  set K : Set M.core.Carrier := { x : M.core.Carrier | δ / 2 ≤ regularScale x M.core.Sigma }
  have hK_comp : IsCompact K := isCompact_infDist_ge M (δ / 2)
  have hK_reg : K ⊆ M.core.Sigmaᶜ := fun x hx hmem => by
    have hx' : δ / 2 ≤ regularScale x M.core.Sigma := hx
    rw [regularScale_zero_of_mem hmem] at hx'; linarith
  obtain ⟨N, c, hc, y, r, hr, hball, χ, hχ_sm, hχ_bd, hχ_supp, hχ_sum⟩ :=
    exists_finite_smooth_partition_of_unity M hne K hK_comp hK_reg
  -- First prove the identity for ANY `ψ : SmoothScalarSubmodule M ν` whose support lies in a single chart ball `ball y₀ r₀ ⊂ closedBall y₀ r₀ ⊆ c₀.target`!
  have hsingle : ∀ (c₀ : FlatChart M.core.Carrier M.core.Sigma d) (hc₀ : c₀ ∈ M.charts)
      (y₀ : EuclideanVec d) (r₀ : ℝ), 0 < r₀ → Metric.closedBall y₀ r₀ ⊆ c₀.target →
      ∀ (ψ : SmoothScalarSubmodule M ν),
        (∀ z : UnitTangent M, (utProj M z).1 ∉ c₀.invFun '' Metric.ball y₀ r₀ → smRep M ψ z = 0) →
        ⟪ψ.1, vecGeodesicX M G⟫_ℂ = -⟪(smX M hne hν_chart ψ).1, u⟫_ℂ := by
    intro c₀ hc₀ y₀ r₀ hr₀ hcb ψ hψ_supp
    set ψ_rep := smRep M ψ; have hψ_sm := smRep_smooth M ψ
    -- In chart `c₀`, decompose `ψ_rep` into harmonic modes? NO — even simpler:
    -- `⟪ψ.1, vecGeodesicX M G⟫` is a chart integral on `c₀`, and `HasWeakGrad M u G` holds for
    -- ANY `φ(y) * conj (g v)`! Wait: `ψ_rep(y, v)` is a general smooth function of `(y, v)`, NOT a single product `φ(y) g(v)`!
    -- How do we approximate `ψ_rep(y, v)` by finite sums of `φ_k(y) g_k(v)` in `H^{1,0}`?
    -- BY ITS HARMONIC PROJECTIONS `∑_{j < J} smProjHarmonic j ψ`!!
    -- WAIT A SECOND!! For EACH `j : ℕ`, `smProjHarmonic j ψ` IS A FINITE SUM `∑_{α : Fin (harmDim d j)} coeff_α(y) * p_α(v)`!!
    -- AND for a single product `coeff_α(y) * p_α(v)`, `HasWeakGrad M u G` IMMEDIATELY gives `⟪·, vecGeodesicX M G⟫ = -⟪smX ·, u⟫`!!
    -- Wait: let's check if `∑_{j < J} smProjHarmonic j ψ → ψ` and `∑_{j < J} smX (smProjHarmonic j ψ) → smX ψ` in `L²`!
    -- YES!! `projHarmonic_parseval` says `∑_{j < J} P_j ψ → ψ` in `L²` AND `∑_{j < J} P_j (smX ψ) → smX ψ` in `L²`!
    -- Wait: `smX (P_j ψ)` is NOT `P_j (smX ψ)`, it's `X_+ (P_j ψ) + X_- (P_j ψ)`, which equals `vecGeodesicX (projHarmonicVec j (smGradX ψ))`!
    -- AND `∑_{j < J} projHarmonicVec j (smGradX ψ) → smGradX ψ` in `L²` by `projHarmonicVec_parseval`!!
    -- Since `vecGeodesicX` is a BOUNDED linear operator, `∑_{j < J} smX (P_j ψ) = vecGeodesicX (∑_{j < J} P_j (smGradX ψ)) → vecGeodesicX (smGradX ψ) = smX ψ` IN `L²`!!
    -- OH!! THAT DOESN'T EVEN NEED PARTITION OF UNITY FOR `ψ` — ONLY FOR EACH FINITE SUM `coeff_α(y) * p_α(v)` ON `c₀`!!
    have hmode_ibp : ∀ j : ℕ,
        ⟪(smProjHarmonic M hne hν_chart j ψ).1, vecGeodesicX M G⟫_ℂ =
          -⟪(smX M hne hν_chart (smProjHarmonic M hne hν_chart j ψ)).1, u⟫_ℂ := by
      intro j
      set ψj := smProjHarmonic M hne hν_chart j ψ
      have hrep_j := smRep_smProjHarmonic M hne hν_chart j ψ
      -- For each `α : Fin (harmDim d j)`, define `c_α : EuclideanVec d → ℂ` smooth compactly supported in `closedBall y₀ r₀ ⊆ c₀.target`!
      let c_α : Fin (harmDim d j) → EuclideanVec d → ℂ := fun α y' =>
        if hy' : y' ∈ c₀.target then
          ∫ v : Metric.sphere (0 : EuclideanVec d) 1,
            conj (evalPolyVec (harmBasisPoly d j α) v.1) * chartExtScalar M c₀ hc₀ ψ_rep y' v.1 ∂(sphereProbMeasure d)
        else 0
      have hcα_supp_cb : ∀ α y', y' ∉ Metric.closedBall y₀ r₀ → c_α α y' = 0 := fun α y' hy' => by
        by_cases hyt : y' ∈ c₀.target
        · simp only [c_α, hyt, ↓reduceDIte]
          refine integral_eq_zero_of_ae (Eventually.of_forall fun v => ?_)
          dsimp only [Pi.zero_apply]
          rw [chartExtScalar_unit M c₀ hc₀ ψ_rep hyt v]
          have hnot_b : (utProj M (utChartInv M c₀ hc₀ y' hyt v)).1 ∉ c₀.invFun '' Metric.ball y₀ r₀ := by
            rintro ⟨y'', hy'', heq⟩
            have hpt : (utProj M (utChartInv M c₀ hc₀ y' hyt v)).1 = c₀.invFun y' := rfl
            rw [hpt] at heq
            have : y'' = y' := by rw [← c₀.right_inv y'' (hcb (Metric.ball_subset_closedBall hy'')), heq, c₀.right_inv y' hyt]
            exact hy' (this ▸ Metric.ball_subset_closedBall hy'')
          rw [hψ_supp _ hnot_b, mul_zero]
        · simp [c_α, hyt]
      have hcα_cd : ∀ α, ContDiff ℝ (⊤ : ℕ∞) (c_α α) := fun α => by
        rw [contDiff_iff_contDiffAt]; intro y'
        by_cases hyt : y' ∈ c₀.target
        · have hF_cd : ContDiffOn ℝ (⊤ : ℕ∞)
              (Function.uncurry fun y1 w1 => conj (evalPolyVec (harmBasisPoly d j α) w1) * chartExtScalar M c₀ hc₀ ψ_rep y1 w1)
              (c₀.target ×ˢ ({0}ᶜ : Set (EuclideanVec d))) :=
            (Complex.conjCLE.contDiff.contDiffOn.comp
              ((contDiff_evalPolyVec _).contDiffOn.comp (contDiffOn_snd (s := c₀.target ×ˢ ({0}ᶜ : Set (EuclideanVec d)))) (Set.mapsTo_univ _ _))
              (Set.mapsTo_univ _ _)).mul (hψ_sm.2 c₀ hc₀)
          exact ((contDiffOn_integral_sphere c₀.isOpen_target hF_cd).contDiffAt (c₀.isOpen_target.mem_nhds hyt)).congr_of_eventuallyEq
            (by filter_upwards [c₀.isOpen_target.mem_nhds hyt] with z hz; simp [c_α, hz])
        · have hnot : y' ∉ Metric.closedBall y₀ r₀ := fun hm => hyt (hcb hm)
          exact contDiffAt_const.congr_of_eventuallyEq
            (by filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hnot] with z hz; exact hcα_supp_cb α z hz)
      have hcα_supp : ∀ α, HasCompactSupport (c_α α) := fun α =>
        (isCompact_closedBall y₀ r₀).of_isClosed_subset isClosed_closure
          (closure_minimal (fun y' hy' => by by_contra hn; exact hy' (hcα_supp_cb α y' hn)) Metric.isClosed_closedBall)
      have hcα_sub : ∀ α, tsupport (c_α α) ⊆ c₀.target := fun α =>
        (closure_minimal (fun y' hy' => by by_contra hn; exact hy' (hcα_supp_cb α y' hn)) Metric.isClosed_closedBall).trans hcb
      -- `ψj.1 = ∑ α, chartTensorLp c₀ (c_α α) (harmBasisPoly d j α)`!
      have hψj_eq : ψj.1 = ∑ α : Fin (harmDim d j),
          chartTensorLp (ν := ν) M c₀ hc₀ (hcα_cd α).continuous (hcα_supp α) (hcα_sub α) (harmBasisPoly d j α) := by
        apply Lp.ext
        have hsum_ae := lp_coeFn_sum (Finset.univ : Finset (Fin (harmDim d j)))
          (fun α => chartTensorLp (ν := ν) M c₀ hc₀ (hcα_cd α).continuous (hcα_supp α) (hcα_sub α) (harmBasisPoly d j α))
        have hall := ae_all_iff.mpr fun α : Fin (harmDim d j) =>
          (MemLp.coeFn_toLp (chartTensorFn_memLp (ν := ν) M c₀ hc₀ (hcα_cd α).continuous (hcα_supp α) (hcα_sub α) (harmBasisPoly d j α)) :
            (chartTensorLp (ν := ν) M c₀ hc₀ (hcα_cd α).continuous (hcα_supp α) (hcα_sub α) (harmBasisPoly d j α) : UnitTangent M → ℂ) =ᵐ[ν]
              chartTensorFn M c₀ hc₀ (c_α α) (harmBasisPoly d j α))
        filter_upwards [smRep_ae_eq M ψj, hsum_ae, hall] with z hz1 hz2 hz3
        rw [hz1, hz2, hrep_j]
        by_cases hzs : (utProj M z).1 ∈ c₀.source
        · have hyt := c₀.mapsTo hzs
          set v := (utChartEquiv M c₀ hc₀ ⟨z, hzs⟩).2
          have hv1 : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
          have hv0 : v.1 ≠ 0 := fun h0 => by rw [h0, norm_zero] at hv1; norm_num at hv1
          have hz_inv : utChartInv M c₀ hc₀ (c₀.toFun (utProj M z).1) hyt v = z :=
            utChartInv_utChartFwd M c₀ hc₀ z hzs
          have h1 := chartExtScalar_rawProjHarmonic M (j := j) hψ_sm hc₀ hyt hv0
          rw [chartExtScalar_unit M c₀ hc₀ _ hyt v, hz_inv] at h1
          rw [h1]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [show (chartTensorLp (ν := ν) M c₀ hc₀ (hcα_cd α).continuous (hcα_supp α) (hcα_sub α) (harmBasisPoly d j α) : UnitTangent M → ℂ) z =
              chartTensorFn M c₀ hc₀ (c_α α) (harmBasisPoly d j α) z from hz3 α]
          simp only [chartTensorFn, hzs, ↓reduceDIte, c_α, hyt, homogZeroExt, hv1, one_pow, inv_one, one_smul]
          rfl
        · -- Outside `c₀.source`, both sides are `0`!
          have h0_l : rawProjHarmonic M j ψ_rep z = 0 := by
            unfold rawProjHarmonic
            refine Finset.sum_eq_zero fun α _ => ?_
            have hi0 : ∫ w : Metric.sphere (0 : EuclideanVec d) 1,
                conj (evalPolyVec (harmBasisPoly d j α) w.1) *
                  chartExtScalar M (frameChart M (utProj M z)) (frameChart_mem M (utProj M z)) ψ_rep
                    ((frameChart M (utProj M z)).toFun (utProj M z).1) w.1 ∂(sphereProbMeasure d) = 0 := by
              refine integral_eq_zero_of_ae (Eventually.of_forall fun w => ?_)
              dsimp only [Pi.zero_apply]
              have hx := mem_frameChart_source M (utProj M z)
              rw [chartExtScalar_unit M _ _ ψ_rep ((frameChart M (utProj M z)).mapsTo hx) w]
              have hnot_b : (utProj M (utChartInv M (frameChart M (utProj M z)) (frameChart_mem M (utProj M z))
                  ((frameChart M (utProj M z)).toFun (utProj M z).1) ((frameChart M (utProj M z)).mapsTo hx) w)).1 ∉
                  c₀.invFun '' Metric.ball y₀ r₀ := by
                have hpt_eq : (utProj M (utChartInv M (frameChart M (utProj M z)) (frameChart_mem M (utProj M z))
                    ((frameChart M (utProj M z)).toFun (utProj M z).1) ((frameChart M (utProj M z)).mapsTo hx) w)).1 =
                    (utProj M z).1 := (frameChart M (utProj M z)).left_inv _ hx
                rw [hpt_eq]; rintro ⟨y'', hy'', heq⟩
                exact hzs (heq ▸ c₀.invMapsTo (hcb (Metric.ball_subset_closedBall hy'')))
              rw [hψ_supp _ hnot_b, mul_zero]
            rw [hi0, zero_mul]
          rw [h0_l]
          exact (Finset.sum_eq_zero fun α _ => by
            rw [show (chartTensorLp (ν := ν) M c₀ hc₀ (hcα_cd α).continuous (hcα_supp α) (hcα_sub α) (harmBasisPoly d j α) : UnitTangent M → ℂ) z =
                chartTensorFn M c₀ hc₀ (c_α α) (harmBasisPoly d j α) z from hz3 α]
            simp [chartTensorFn, hzs]).symm
      -- Test `HasWeakGrad M u G` on each `α` and `a : Fin d`!
      set μ₀ := (volume.restrict c₀.target).prod (sphereProbMeasure d)
      have hα_ibp : ∀ α : Fin (harmDim d j),
          ⟪chartTensorLp M c₀ hc₀ (hcα_cd α).continuous (hcα_supp α) (hcα_sub α) (harmBasisPoly d j α),
            vecGeodesicX M G⟫_ℂ =
          -⟪(smX M hne hν_chart ⟨chartTensorLp M c₀ hc₀ (hcα_cd α).continuous (hcα_supp α) (hcα_sub α) (harmBasisPoly d j α),
              chartTensorLp_mem_smoothScalarSubmodule M hne c₀ hc₀ (hcα_cd α) (hcα_supp α) (hcα_sub α) (harmBasisPoly d j α)⟩).1,
            u⟫_ℂ := by
        intro α
        let τ : SmoothScalarSubmodule M ν :=
          ⟨chartTensorLp M c₀ hc₀ (hcα_cd α).continuous (hcα_supp α) (hcα_sub α) (harmBasisPoly d j α),
           chartTensorLp_mem_smoothScalarSubmodule M hne c₀ hc₀ (hcα_cd α) (hcα_supp α) (hcα_sub α) (harmBasisPoly d j α)⟩
        have hτ_rep : smRep M τ = chartTensorFn M c₀ hc₀ (c_α α) (harmBasisPoly d j α) :=
          eq_of_isSmoothCompactScalar_ae_eq M hne hν_chart (smRep_smooth M τ)
            (isSmoothCompactScalar_chartTensorFn M hne c₀ hc₀ (hcα_cd α) (hcα_supp α) (hcα_sub α) (harmBasisPoly d j α))
            ((smRep_ae_eq M τ).symm.trans (MemLp.coeFn_toLp
              (chartTensorFn_memLp (ν := ν) M c₀ hc₀ (hcα_cd α).continuous (hcα_supp α) (hcα_sub α) (harmBasisPoly d j α))))
        -- Write LHS as `(Vol M)⁻¹ * ∑ a, ∫ (G_c a) * (conj (c_α α)) * conj (v_a * p_α)` — wait: `c_α α` is in the FIRST slot of `⟪τ, vecGeodesicX G⟫`, so `conj (c_α α)`!
        -- Apply `HasWeakGrad M u G` with `φ := fun y => conj (c_α α y)` and `g := fun v => (v.1 a : ℂ) * evalPolyVec (harmBasisPoly d j α) v.1`!
        let φ_conj : EuclideanVec d → ℂ := fun y' => conj (c_α α y')
        have hφc_cd : ContDiff ℝ (⊤ : ℕ∞) φ_conj := Complex.conjCLE.contDiff.comp (hcα_cd α)
        have hφc_supp : HasCompactSupport φ_conj := (hcα_supp α).comp_left (map_zero _)
        have hφc_sub : tsupport φ_conj ⊆ c₀.target :=
          (tsupport_comp_subset (map_zero _) (c_α α)).trans (hcα_sub α)
        have hterm_a : ∀ a : Fin d,
            - ∫ q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1,
                chartPullbackFn M c₀ hc₀ u q * fderiv ℝ φ_conj q.1 (eVec d a) *
                  conj (((q.2.1 a : ℝ) : ℂ) * evalPolyVec (harmBasisPoly d j α) q.2.1) ∂μ₀ =
              ∫ q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1,
                (vecChartPullback M c₀ hc₀ G q).ofLp a * φ_conj q.1 *
                  conj (((q.2.1 a : ℝ) : ℂ) * evalPolyVec (harmBasisPoly d j α) q.2.1) ∂μ₀ := fun a =>
          h c₀ hc₀ φ_conj hφc_cd hφc_supp hφc_sub
            (fun v => ((v.1 a : ℝ) : ℂ) * evalPolyVec (harmBasisPoly d j α) v.1)
            (((Complex.continuous_ofReal.comp ((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp continuous_subtypeVal)).mul
              (polyToSphereC _).continuous).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) a
        -- Express `⟪τ.1, vecGeodesicX M G⟫` and `⟪(smX τ).1, u⟫` via `integral_chart_domain` on `c₀`!
        have hL_chart : ⟪τ.1, vecGeodesicX M G⟫_ℂ =
            ((M.core.vol Set.univ).toReal⁻¹ : ℂ) *
              ∑ a : Fin d, ∫ q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1,
                (vecChartPullback M c₀ hc₀ G q).ofLp a * φ_conj q.1 *
                  conj (((q.2.1 a : ℝ) : ℂ) * evalPolyVec (harmBasisPoly d j α) q.2.1) ∂μ₀ := by
          rw [L2.inner_def]
          have hsupp_L : ∀ z : UnitTangent M, (utProj M z).1 ∉ c₀.source →
              (vecGeodesicX M G : UnitTangent M → ℂ) z * conj (chartTensorFn M c₀ hc₀ (c_α α) (harmBasisPoly d j α) z) = 0 :=
            fun z hz => by simp [chartTensorFn, hz]
          have hae_L : (fun z => ⟪(τ.1 : UnitTangent M → ℂ) z, (vecGeodesicX M G : UnitTangent M → ℂ) z⟫_ℂ) =ᵐ[ν]
              fun z => (vecGeodesicX M G : UnitTangent M → ℂ) z *
                conj (chartTensorFn M c₀ hc₀ (c_α α) (harmBasisPoly d j α) z) := by
            filter_upwards [MemLp.coeFn_toLp (chartTensorFn_memLp M c₀ hc₀ (hcα_cd α).continuous (hcα_supp α) (hcα_sub α) (harmBasisPoly d j α))] with z hz
            rw [RCLike.inner_apply]; exact congrArg (fun w => _ * conj w) hz
          rw [integral_congr_ae hae_L, integral_chart_domain M hne hν_chart c₀ hc₀ _ hsupp_L,
            Complex.real_smul, Complex.ofReal_inv]
          congr 1
          have hi_a : ∀ a ∈ (Finset.univ : Finset (Fin d)),
              Integrable (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
                (vecChartPullback M c₀ hc₀ G q).ofLp a * φ_conj q.1 *
                  conj (((q.2.1 a : ℝ) : ℂ) * evalPolyVec (harmBasisPoly d j α) q.2.1)) μ₀ := fun a _ =>
            integrable_mul_compact_mul_conj M
              ((vecChartPullback_memLp M hne hν_chart c₀ hc₀ G).of_le
                ((EuclideanSpace.proj (𝕜 := ℂ) a).continuous.comp_aestronglyMeasurable
                  (vecChartPullback_memLp M hne hν_chart c₀ hc₀ G).aestronglyMeasurable)
                (Eventually.of_forall fun q => PiLp.norm_apply_le _ a))
              hφc_cd.continuous hφc_supp
              (((Complex.continuous_ofReal.comp ((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp continuous_subtypeVal)).mul
                (polyToSphereC _).continuous).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          rw [← integral_sum_finset _ _ hi_a]
          refine integral_congr_ae ?_
          filter_upwards [chartPullbackFn_ae_eq M hne hν_chart c₀ hc₀ (vecGeodesicX_coeFn M G),
            (Measure.quasiMeasurePreserving_fst (μ := volume.restrict c₀.target) (ν := sphereProbMeasure d)).ae
              (ae_restrict_mem c₀.isOpen_target.measurableSet)] with q hq hqt
          simp only [chartPullbackFn, hqt, ↓reduceDIte] at hq
          simp only [hqt, ↓reduceDIte, hq]
          set z := utChartInv M c₀ hc₀ q.1 hqt q.2
          have hsrc : (utProj M z).1 ∈ c₀.source := c₀.invMapsTo hqt
          have hto : c₀.toFun (utProj M z).1 = q.1 := c₀.right_inv q.1 hqt
          have hvel : (utChartEquiv M c₀ hc₀ ⟨z, hsrc⟩).2 = q.2 := congrArg Prod.snd (utChartFwd_utChartInv M c₀ hc₀ q.1 hqt q.2)
          have hrot_v : orthApply (frameToChartRot M c₀ z) (frameVel M z).1 = q.2.1 := by
            have htr := utChartEquiv_transition M (frameChart M (utProj M z)) c₀ (frameChart_mem M (utProj M z)) hc₀ z
              (mem_frameChart_source M (utProj M z)) hsrc
            have h1 := congrArg Subtype.val (htr.symm.trans hvel)
            exact h1
          have hsum_v : ∑ a : Fin d, ((frameVel M z).1 a : ℂ) * (G z).ofLp a =
              ∑ a : Fin d, (q.2.1 a : ℂ) * (vecChartPullback M c₀ hc₀ G q).ofLp a := by
            simp only [vecChartPullback, hqt, ↓reduceDIte]
            rw [← hrot_v, sum_orthSphere_orthApplyC]
          rw [hsum_v]
          simp only [chartTensorFn, hsrc, ↓reduceDIte, hto, hvel, map_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [φ_conj, Complex.conj_ofReal]; ring
        have hR_chart : ⟪(smX M hne hν_chart τ).1, u⟫_ℂ =
            ((M.core.vol Set.univ).toReal⁻¹ : ℂ) *
              ∑ a : Fin d, ∫ q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1,
                chartPullbackFn M c₀ hc₀ u q * fderiv ℝ φ_conj q.1 (eVec d a) *
                  conj (((q.2.1 a : ℝ) : ℂ) * evalPolyVec (harmBasisPoly d j α) q.2.1) ∂μ₀ := by
          rw [L2.inner_def]
          have hX_rep : smRep M (smX M hne hν_chart τ) = rawX M (chartTensorFn M c₀ hc₀ (c_α α) (harmBasisPoly d j α)) := by
            rw [← hτ_rep]; exact smRep_mkSmoothScalar M hne hν_chart (rawX M (smRep M τ)) (isSmoothCompactScalar_rawX M (smRep_smooth M τ))
          have hsupp_R : ∀ z : UnitTangent M, (utProj M z).1 ∉ c₀.source →
              (u : UnitTangent M → ℂ) z * conj (rawX M (chartTensorFn M c₀ hc₀ (c_α α) (harmBasisPoly d j α)) z) = 0 := by
            intro z hz
            have h0 : rawX M (chartTensorFn M c₀ hc₀ (c_α α) (harmBasisPoly d j α)) z = 0 := by
              set c₁ := frameChart M (utProj M z); have hc₁ := frameChart_mem M (utProj M z); have hx₁ := mem_frameChart_source M (utProj M z)
              have hv0 : (frameVel M z).1 ≠ 0 := fun h0 => by have := mem_sphere_zero_iff_norm.mp (frameVel M z).2; rw [h0, norm_zero] at this; norm_num at this
              have hKi : IsCompact (c₀.invFun '' Metric.closedBall y₀ r₀) :=
                (isCompact_closedBall y₀ r₀).image_of_continuousOn (c₀.continuousOn_invFun.mono hcb)
              have hnot_Ki : (utProj M z).1 ∉ c₀.invFun '' Metric.closedBall y₀ r₀ := by
                rintro ⟨y', hy', heq⟩; exact hz (heq ▸ c₀.invMapsTo (hcb hy'))
              have hop : IsOpen (c₁.target ∩ c₁.invFun ⁻¹' (c₀.invFun '' Metric.closedBall y₀ r₀)ᶜ) :=
                c₁.continuousOn_invFun.isOpen_inter_preimage c₁.isOpen_target hKi.isClosed.isOpen_compl
              have hmem : c₁.toFun (utProj M z).1 ∈ c₁.target ∩ c₁.invFun ⁻¹' (c₀.invFun '' Metric.closedBall y₀ r₀)ᶜ := by
                refine ⟨c₁.mapsTo hx₁, ?_⟩; rw [Set.mem_preimage, Set.mem_compl_iff, c₁.left_inv _ hx₁]; exact hnot_Ki
              have hev0 : (fun y' => chartExtScalar M c₁ hc₁ (chartTensorFn M c₀ hc₀ (c_α α) (harmBasisPoly d j α)) y' (frameVel M z).1) =ᶠ[𝓝 (c₁.toFun (utProj M z).1)] fun _ => 0 := by
                filter_upwards [hop.mem_nhds hmem] with y' ⟨hyt', hynot⟩
                simp only [chartExtScalar, hyt', hv0, and_self, ne_eq, not_false_eq_true, ↓reduceDIte, chartTensorFn]
                split_ifs with hsrc0
                · have hnot_cb : c₀.toFun (c₁.invFun y') ∉ Metric.closedBall y₀ r₀ := fun hm =>
                    hynot ⟨c₀.toFun (c₁.invFun y'), hm, c₀.left_inv _ hsrc0⟩
                  change c_α α (c₀.toFun (c₁.invFun y')) * _ = 0
                  rw [hcα_supp_cb α _ hnot_cb, zero_mul]
                · rfl
              change ∑ a : Fin d, (unitCoord (frameVel M z).1 a : ℂ) *
                fderiv ℝ (fun y' => chartExtScalar M c₁ hc₁ (chartTensorFn M c₀ hc₀ (c_α α) (harmBasisPoly d j α)) y' (frameVel M z).1)
                  (c₁.toFun (utProj M z).1) (eVec d a) = 0
              exact Finset.sum_eq_zero fun a _ => by rw [hev0.fderiv_eq]; simp
            rw [h0, map_zero, mul_zero]
          have hae_R : (fun z => ⟪((smX M hne hν_chart τ).1 : UnitTangent M → ℂ) z, (u : UnitTangent M → ℂ) z⟫_ℂ) =ᵐ[ν]
              fun z => (u : UnitTangent M → ℂ) z *
                conj (rawX M (chartTensorFn M c₀ hc₀ (c_α α) (harmBasisPoly d j α)) z) := by
            filter_upwards [smRep_ae_eq M (smX M hne hν_chart τ)] with z hz
            rw [RCLike.inner_apply, hz, hX_rep]
          rw [integral_congr_ae hae_R, integral_chart_domain M hne hν_chart c₀ hc₀ _ hsupp_R,
            Complex.real_smul, Complex.ofReal_inv]
          congr 1
          have hi_a : ∀ a ∈ (Finset.univ : Finset (Fin d)),
              Integrable (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
                chartPullbackFn M c₀ hc₀ u q * fderiv ℝ φ_conj q.1 (eVec d a) *
                  conj (((q.2.1 a : ℝ) : ℂ) * evalPolyVec (harmBasisPoly d j α) q.2.1)) μ₀ := fun a _ =>
            integrable_mul_compact_mul_conj M (chartPullbackFn_memLp M hne hν_chart c₀ hc₀ u)
              ((ContinuousLinearMap.apply ℝ ℂ (eVec d a)).continuous.comp
                ((hφc_cd.of_le (WithTop.coe_le_coe.mpr le_top)).continuous_fderiv one_ne_zero))
              ((hφc_supp.fderiv ℝ).comp_left (g := fun L : EuclideanVec d →L[ℝ] ℂ => L (eVec d a)) rfl)
              (((Complex.continuous_ofReal.comp ((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp continuous_subtypeVal)).mul
                (polyToSphereC _).continuous).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          rw [← integral_sum_finset _ _ hi_a]
          refine integral_congr_ae ?_
          filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := volume.restrict c₀.target) (ν := sphereProbMeasure d)).ae
              (ae_restrict_mem c₀.isOpen_target.measurableSet)] with q hqt
          have hv1 : ‖q.2.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2.2
          have hv0 : q.2.1 ≠ 0 := fun h0 => by rw [h0, norm_zero] at hv1; norm_num at hv1
          simp only [hqt, ↓reduceDIte, chartPullbackFn]
          have hraw := chartExtScalar_rawX M (isSmoothCompactScalar_chartTensorFn M hne c₀ hc₀ (hcα_cd α) (hcα_supp α) (hcα_sub α) (harmBasisPoly d j α)) hc₀ hqt hv0
          rw [chartExtScalar_unit M c₀ hc₀ _ hqt q.2, geodesicX_of_norm_eq_one _ hv1] at hraw
          rw [hraw, map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          have hev_y : (fun y' => chartExtScalar M c₀ hc₀ (chartTensorFn M c₀ hc₀ (c_α α) (harmBasisPoly d j α)) y' q.2.1) =ᶠ[𝓝 q.1]
              fun y' => c_α α y' * evalPolyVec (harmBasisPoly d j α) q.2.1 := by
            filter_upwards [c₀.isOpen_target.mem_nhds hqt] with y' hy'
            rw [chartExtScalar_unit M c₀ hc₀ _ hy' q.2]
            have hsrc' : (utProj M (utChartInv M c₀ hc₀ y' hy' q.2)).1 ∈ c₀.source := c₀.invMapsTo hy'
            change (if hz : (utProj M (utChartInv M c₀ hc₀ y' hy' q.2)).1 ∈ c₀.source then
                c_α α (c₀.toFun (utProj M (utChartInv M c₀ hc₀ y' hy' q.2)).1) *
                  evalPolyVec (harmBasisPoly d j α) ((utChartEquiv M c₀ hc₀ ⟨utChartInv M c₀ hc₀ y' hy' q.2, hz⟩).2).1
              else 0) = c_α α y' * evalPolyVec (harmBasisPoly d j α) q.2.1
            rw [dite_eq_left hsrc']
            have hto' : c₀.toFun (utProj M (utChartInv M c₀ hc₀ y' hy' q.2)).1 = y' := c₀.right_inv y' hy'
            have hvel' : (utChartEquiv M c₀ hc₀ ⟨utChartInv M c₀ hc₀ y' hy' q.2, hsrc'⟩).2 = q.2 :=
              congrArg Prod.snd (utChartFwd_utChartInv M c₀ hc₀ y' hy' q.2)
            rw [hto', hvel']
          have hda : fderiv ℝ (fun y' => chartExtScalar M c₀ hc₀ (chartTensorFn M c₀ hc₀ (c_α α) (harmBasisPoly d j α)) y' q.2.1) q.1 (eVec d a) =
              fderiv ℝ (c_α α) q.1 (eVec d a) * evalPolyVec (harmBasisPoly d j α) q.2.1 := by
            rw [hev_y.fderiv_eq, fderiv_mul_const ((hcα_cd α).contDiffAt.differentiableAt (by simp))]
            change evalPolyVec (harmBasisPoly d j α) q.2.1 * fderiv ℝ (c_α α) q.1 (eVec d a) = _
            ring
          have hconj_fd : conj (fderiv ℝ (c_α α) q.1 (eVec d a)) = fderiv ℝ φ_conj q.1 (eVec d a) := by
            have h1 := (Complex.conjCLE.hasFDerivAt.comp q.1 ((hcα_cd α).contDiffAt.differentiableAt (by simp)).hasFDerivAt).fderiv
            exact (congrArg (fun L : EuclideanVec d →L[ℝ] ℂ => L (eVec d a)) h1).symm
          change (u : UnitTangent M → ℂ) _ * conj ((q.2.1 a : ℂ) * fderiv ℝ _ q.1 (eVec d a)) = _
          rw [hda, map_mul, map_mul, hconj_fd]
          simp only [map_mul, Complex.conj_ofReal]; ring
        rw [hL_chart, hR_chart, ← mul_neg, ← Finset.sum_neg_distrib]
        congr 1; exact Finset.sum_congr rfl fun a _ => (hterm_a a).symm
      -- Sum `hα_ibp` over `α : Fin (harmDim d j)`!
      let τ_fn : Fin (harmDim d j) → SmoothScalarSubmodule M ν := fun α =>
        ⟨chartTensorLp M c₀ hc₀ (hcα_cd α).continuous (hcα_supp α) (hcα_sub α) (harmBasisPoly d j α),
         chartTensorLp_mem_smoothScalarSubmodule M hne c₀ hc₀ (hcα_cd α) (hcα_supp α) (hcα_sub α) (harmBasisPoly d j α)⟩
      have hψj_sub : ψj = ∑ α : Fin (harmDim d j), τ_fn α := by
        apply Subtype.ext; rw [Submodule.coe_sum]; exact hψj_eq
      rw [hψj_sub, map_sum, Submodule.coe_sum, Submodule.coe_sum, sum_inner, sum_inner, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun α _ => hα_ibp α
    -- Pass `J → ∞` using `projHarmonic_parseval` + `projHarmonicVec_parseval`!
    have hψ_tendsto : Tendsto (fun J : ℕ => ∑ j ∈ Finset.range J, (smProjHarmonic M hne hν_chart j ψ).1) atTop (𝓝 ψ.1) :=
      (projHarmonic_parseval M hne hν_chart ψ.1).2.2.tendsto_sum_nat
    have hXψ_tendsto : Tendsto (fun J : ℕ => ∑ j ∈ Finset.range J, (smX M hne hν_chart (smProjHarmonic M hne hν_chart j ψ)).1)
        atTop (𝓝 (smX M hne hν_chart ψ).1) := by
      have hG_tendsto : Tendsto (fun J : ℕ => ∑ j ∈ Finset.range J, projHarmonicVec M j (smGradX M ψ))
          atTop (𝓝 (smGradX M ψ)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        have hsq : ∀ J : ℕ, ‖(∑ j ∈ Finset.range J, projHarmonicVec M j (smGradX M ψ)) - smGradX M ψ‖ ^ 2 =
            ‖smGradX M ψ‖ ^ 2 - ∑ j ∈ Finset.range J, ‖projHarmonicVec M j (smGradX M ψ)‖ ^ 2 := by
          intro J
          have horth : ∀ j k : ℕ, j ≠ k → ⟪projHarmonicVec M j (smGradX M ψ), projHarmonicVec M k (smGradX M ψ)⟫_ℂ = 0 := by
            intro j k hjk
            rw [L2.inner_def]
            have heq : (fun z => ⟪(projHarmonicVec M j (smGradX M ψ) : UnitTangent M → EuclideanSpace ℂ (Fin d)) z,
                (projHarmonicVec M k (smGradX M ψ) : UnitTangent M → EuclideanSpace ℂ (Fin d)) z⟫_ℂ) =ᵐ[ν]
                fun z => ∑ a : Fin d, ⟪(projHarmonic M j (vecCoordLp M a (smGradX M ψ)) : UnitTangent M → ℂ) z,
                  (projHarmonic M k (vecCoordLp M a (smGradX M ψ)) : UnitTangent M → ℂ) z⟫_ℂ := by
              filter_upwards [projHarmonicVec_coeFn M j (smGradX M ψ), projHarmonicVec_coeFn M k (smGradX M ψ)] with z hj hk
              rw [hj, hk, PiLp.inner_apply]
            rw [integral_congr_ae heq, integral_sum_finset _ _ fun a _ => L2.integrable_inner (𝕜 := ℂ) _ _]
            refine Finset.sum_eq_zero fun a _ => ?_
            rw [← L2.inner_def]
            exact harmSubspace_orthogonal M hne hν_chart hjk (projHarmonic_mem M j _) (projHarmonic_mem M k _)
          have hip_self : ∀ j : ℕ, ⟪projHarmonicVec M j (smGradX M ψ), smGradX M ψ⟫_ℂ =
              ((‖projHarmonicVec M j (smGradX M ψ)‖ ^ 2 : ℝ) : ℂ) := by
            intro j
            rw [L2.inner_def]
            have heq : (fun z => ⟪(projHarmonicVec M j (smGradX M ψ) : UnitTangent M → EuclideanSpace ℂ (Fin d)) z,
                (smGradX M ψ : UnitTangent M → EuclideanSpace ℂ (Fin d)) z⟫_ℂ) =ᵐ[ν]
                fun z => ∑ a : Fin d, ⟪(projHarmonic M j (vecCoordLp M a (smGradX M ψ)) : UnitTangent M → ℂ) z,
                  (vecCoordLp M a (smGradX M ψ) : UnitTangent M → ℂ) z⟫_ℂ := by
              filter_upwards [projHarmonicVec_coeFn M j (smGradX M ψ), ae_all_iff.mpr fun a => vecCoordLp_coeFn M a (smGradX M ψ)] with z hj ha
              rw [hj, PiLp.inner_apply]
              refine Finset.sum_congr rfl fun a _ => by rw [ha a]
            rw [integral_congr_ae heq, integral_sum_finset _ _ fun a _ => L2.integrable_inner (𝕜 := ℂ) _ _,
              norm_sq_projHarmonicVec, Complex.ofReal_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← L2.inner_def]
            have hself : ⟪projHarmonic M j (vecCoordLp M a (smGradX M ψ)), vecCoordLp M a (smGradX M ψ)⟫_ℂ =
                ⟪projHarmonic M j (vecCoordLp M a (smGradX M ψ)), projHarmonic M j (vecCoordLp M a (smGradX M ψ))⟫_ℂ := by
              calc ⟪projHarmonic M j (vecCoordLp M a (smGradX M ψ)), vecCoordLp M a (smGradX M ψ)⟫_ℂ
                  = ⟪projHarmonic M j (projHarmonic M j (vecCoordLp M a (smGradX M ψ))), vecCoordLp M a (smGradX M ψ)⟫_ℂ := by
                      rw [projHarmonic_idempotent]
                _ = ⟪projHarmonic M j (vecCoordLp M a (smGradX M ψ)), projHarmonic M j (vecCoordLp M a (smGradX M ψ))⟫_ℂ :=
                      projHarmonic_self_adjoint M j _ _
            rw [hself]
            exact (ip_self_eq_norm_sq _).trans (by rw [Complex.ofReal_pow])
          have hsum_sq : ((‖∑ j ∈ Finset.range J, projHarmonicVec M j (smGradX M ψ)‖ ^ 2 : ℝ) : ℂ) =
              ∑ j ∈ Finset.range J, ((‖projHarmonicVec M j (smGradX M ψ)‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.ofReal_pow, ← ip_self_eq_norm_sq]; change ⟪_, _⟫_ℂ = _; rw [sum_inner]
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [inner_sum, Finset.sum_eq_single j (fun k _ hkj => horth j k hkj.symm) (fun h => absurd hj h)]
            exact (ip_self_eq_norm_sq _).trans (by rw [Complex.ofReal_pow])
          have hinner : ⟪∑ j ∈ Finset.range J, projHarmonicVec M j (smGradX M ψ), smGradX M ψ⟫_ℂ =
              ∑ j ∈ Finset.range J, ((‖projHarmonicVec M j (smGradX M ψ)‖ ^ 2 : ℝ) : ℂ) := by
            rw [sum_inner]; exact Finset.sum_congr rfl fun j _ => hip_self j
          have hexp : ((‖(∑ j ∈ Finset.range J, projHarmonicVec M j (smGradX M ψ)) - smGradX M ψ‖ ^ 2 : ℝ) : ℂ) =
              ((‖smGradX M ψ‖ ^ 2 : ℝ) : ℂ) - ∑ j ∈ Finset.range J, ((‖projHarmonicVec M j (smGradX M ψ)‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.ofReal_pow, ← ip_self_eq_norm_sq]; change ⟪_, _⟫_ℂ = _
            rw [inner_sub_left, inner_sub_right, inner_sub_right]
            have hs1 : ⟪∑ j ∈ Finset.range J, projHarmonicVec M j (smGradX M ψ),
                ∑ j ∈ Finset.range J, projHarmonicVec M j (smGradX M ψ)⟫_ℂ =
                ∑ j ∈ Finset.range J, ((‖projHarmonicVec M j (smGradX M ψ)‖ ^ 2 : ℝ) : ℂ) := by
              rw [← hsum_sq, Complex.ofReal_pow]; exact ip_self_eq_norm_sq _
            have hs2 : ⟪smGradX M ψ, smGradX M ψ⟫_ℂ = ((‖smGradX M ψ‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.ofReal_pow]; exact ip_self_eq_norm_sq _
            have hconj : ⟪smGradX M ψ, ∑ j ∈ Finset.range J, projHarmonicVec M j (smGradX M ψ)⟫_ℂ =
                ∑ j ∈ Finset.range J, ((‖projHarmonicVec M j (smGradX M ψ)‖ ^ 2 : ℝ) : ℂ) := by
              rw [← inner_conj_symm, hinner, map_sum]; exact Finset.sum_congr rfl fun j _ => by simp
            rw [hs1, hs2, hinner, hconj]; ring
          have hre := congrArg Complex.re hexp
          simp only [Complex.sub_re, Complex.ofReal_re, Complex.re_sum] at hre
          exact hre
        have hpar := projHarmonicVec_parseval M hne hν_chart (smGradX M ψ)
        have h0 : Tendsto (fun J : ℕ => ‖(∑ j ∈ Finset.range J, projHarmonicVec M j (smGradX M ψ)) - smGradX M ψ‖ ^ 2) atTop (𝓝 0) := by
          simp_rw [hsq]
          have h1 := tendsto_const_nhds (x := ‖smGradX M ψ‖ ^ 2) |>.sub hpar.1.hasSum.tendsto_sum_nat
          rwa [hpar.2, sub_self] at h1
        have hrt := (Real.continuous_sqrt.tendsto 0).comp h0
        simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hrt
      have hterm_X : ∀ j : ℕ, (smX M hne hν_chart (smProjHarmonic M hne hν_chart j ψ)).1 =
          vecGeodesicX M (projHarmonicVec M j (smGradX M ψ)) := fun j => by
        rw [← vecGeodesicX_smGradX M hne hν_chart (smProjHarmonic M hne hν_chart j ψ)]
        congr 1
        exact hasWeakGrad_unique M hne hν_chart (hasWeakGrad_smoothScalar M hne hν_chart _)
          (hasWeakGrad_projHarmonic M hne hν_chart (hasWeakGrad_smoothScalar M hne hν_chart ψ) j)
      have h1 := ((vecGeodesicX M).continuous.tendsto (smGradX M ψ)).comp hG_tendsto
      rw [vecGeodesicX_smGradX M hne hν_chart ψ] at h1
      refine h1.congr fun J => ?_
      simp only [Function.comp_apply, map_sum, hterm_X]
    have hL_lim : Tendsto (fun J : ℕ => ⟪∑ j ∈ Finset.range J, (smProjHarmonic M hne hν_chart j ψ).1, vecGeodesicX M G⟫_ℂ)
        atTop (𝓝 ⟪ψ.1, vecGeodesicX M G⟫_ℂ) :=
      ((Continuous.inner continuous_id continuous_const).tendsto ψ.1).comp hψ_tendsto
    have hR_lim : Tendsto (fun J : ℕ => -⟪∑ j ∈ Finset.range J, (smX M hne hν_chart (smProjHarmonic M hne hν_chart j ψ)).1, u⟫_ℂ)
        atTop (𝓝 (-⟪(smX M hne hν_chart ψ).1, u⟫_ℂ)) :=
      (((Continuous.inner continuous_id continuous_const).neg).tendsto (smX M hne hν_chart ψ).1).comp hXψ_tendsto
    refine tendsto_nhds_unique (hL_lim.congr fun J => ?_) hR_lim
    rw [sum_inner, sum_inner, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => hmode_ibp j
  -- Apply `hsingle` to each partition piece `χ_i * φ` and sum over `i : Fin N`!
  let φi : Fin N → SmoothScalarSubmodule M ν := fun i =>
    mkSmoothScalar M (fun z => (χ i (utProj M z) : ℂ) * φ_rep z) (by
      refine ⟨⟨δ, hδ, fun z hz => by dsimp only [φ_rep]; rw [hsupp z hz, mul_zero]⟩, fun c' hc' => ?_⟩
      have heq : Function.uncurry (chartExtScalar M c' hc' (fun z => (χ i (utProj M z) : ℂ) * φ_rep z)) =
          fun p => (chartScalarR M c' (χ i) p.1 : ℂ) * Function.uncurry (chartExtScalar M c' hc' φ_rep) p := by
        ext ⟨y', w'⟩; by_cases h' : y' ∈ c'.target ∧ w' ≠ 0
        · simp only [Function.uncurry, chartExtScalar, chartScalarR, h'.1, h'.2, and_self, ne_eq, not_false_eq_true, ↓reduceDIte]; rfl
        · simp [Function.uncurry, chartExtScalar, h']
      rw [heq]
      exact (Complex.ofRealCLM.contDiff.contDiffOn.comp ((hχ_sm i).2 c' hc') (Set.mapsTo_univ _ _)).comp
        (contDiffOn_fst (s := c'.target ×ˢ ({0}ᶜ : Set (EuclideanVec d)))) (fun _ hp => hp.1) |>.mul (hφ_sm.2 c' hc'))
  have hφ_eq_sum : φ = ∑ i : Fin N, φi i := by
    apply smoothScalar_ext M
    have hrep_sum : smRep M (∑ i : Fin N, φi i) = fun z => ∑ i : Fin N, (χ i (utProj M z) : ℂ) * φ_rep z := by
      refine eq_of_isSmoothCompactScalar_ae_eq M hne hν_chart (smRep_smooth M _) ?_ ?_
      · refine ⟨⟨δ, hδ, fun z hz => Finset.sum_eq_zero fun i _ => by dsimp only [φ_rep]; rw [hsupp z hz, mul_zero]⟩, fun c' hc' => ?_⟩
        have heq : Function.uncurry (chartExtScalar M c' hc' (fun z => ∑ i : Fin N, (χ i (utProj M z) : ℂ) * φ_rep z)) =
            fun p => ∑ i : Fin N, (chartScalarR M c' (χ i) p.1 : ℂ) * Function.uncurry (chartExtScalar M c' hc' φ_rep) p := by
          ext ⟨y', w'⟩; by_cases h' : y' ∈ c'.target ∧ w' ≠ 0
          · simp only [Function.uncurry, chartExtScalar, chartScalarR, h'.1, h'.2, and_self, ne_eq, not_false_eq_true, ↓reduceDIte]; rfl
          · simp [Function.uncurry, chartExtScalar, h']
        rw [heq]
        exact ContDiffOn.sum fun i _ =>
          (Complex.ofRealCLM.contDiff.contDiffOn.comp ((hχ_sm i).2 c' hc') (Set.mapsTo_univ _ _)).comp
            (contDiffOn_fst (s := c'.target ×ˢ ({0}ᶜ : Set (EuclideanVec d)))) (fun _ hp => hp.1) |>.mul (hφ_sm.2 c' hc')
      · have hsum_ae := lp_coeFn_sum (Finset.univ : Finset (Fin N)) (fun i => (φi i).1)
        have hall := ae_all_iff.mpr fun i : Fin N =>
          (smRep_ae_eq M (φi i)).trans (Eventually.of_forall fun z => congrFun (smRep_mkSmoothScalar M hne hν_chart _ _) z)
        filter_upwards [smRep_ae_eq M (∑ i : Fin N, φi i), hsum_ae, hall] with z h1 h2 h3
        rw [← h1, Submodule.coe_sum, h2]; exact Finset.sum_congr rfl fun i _ => h3 i
    rw [hrep_sum]; ext z
    by_cases hz : distToSigma M (utProj M z) < δ
    · rw [show smRep M φ z = 0 from hsupp z hz]; exact (Finset.sum_eq_zero fun i _ => by simp [φ_rep, hsupp z hz]).symm
    · have hmemK : (utProj M z).1 ∈ K := by
        unfold distToSigma at hz; show δ / 2 ≤ regularScale (utProj M z).1 M.core.Sigma; linarith [not_lt.mp hz]
      conv_rhs => rw [← Finset.sum_mul, ← Complex.ofReal_sum, hχ_sum (utProj M z) hmemK, Complex.ofReal_one, one_mul]
  rw [hφ_eq_sum, map_sum, Submodule.coe_sum, Submodule.coe_sum, sum_inner, sum_inner, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => hsingle (c i) (hc i) (y i) (r i) (hr i) (hball i) (φi i) fun z hz => ?_
  have hrep_i : smRep M (φi i) z = (χ i (utProj M z) : ℂ) * φ_rep z :=
    congrFun (smRep_mkSmoothScalar M hne hν_chart _ _) z
  rw [hrep_i, hχ_supp i (utProj M z) hz]; simp

include hne hν_chart in
/-- **Smooth geodesic flow difference-quotient limit:**
    For any `φ : SmoothScalarSubmodule M ν`, along a geodesic flow `Φ` with straight-line
    trajectories on full-measure invariant `ℛ`,
    `h⁻¹ • (e^{iλh} Φ.koopmanOp (-h) φ.1 - φ.1) → (I * lam) • φ.1 - (smX φ).1` in `Lp ℂ 2 ν`! -/
theorem koopman_diff_quot_smooth
    (Φ : MeasurePreservingFlow (UnitTangent M) ν)
    (hflow_reg : ∃ ℛ : Set (UnitTangent M),
      MeasurableSet ℛ ∧ ν ℛᶜ = 0 ∧ (∀ t : ℝ, Φ.flow t ⁻¹' ℛ = ℛ) ∧
      (∀ z ∈ ℛ, ∀ t₀ : ℝ, ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
        (h₀ : (utProj M (Φ.flow t₀ z)).1 ∈ c.source),
        ∃ δ > 0, ∀ t : ℝ, |t - t₀| < δ →
          ∃ (ht : (utProj M (Φ.flow t z)).1 ∈ c.source),
            let v₀ := (utChartEquiv M c hc ⟨Φ.flow t₀ z, h₀⟩).2
            c.toFun (utProj M (Φ.flow t z)).1 =
              c.toFun (utProj M (Φ.flow t₀ z)).1 + (t - t₀) • v₀.1 ∧
            (utChartEquiv M c hc ⟨Φ.flow t z, ht⟩).2 = v₀))
    (lam : ℝ) (φ : SmoothScalarSubmodule M ν) :
    Tendsto (fun h : ℝ => ((h⁻¹ : ℝ) : ℂ) •
        (Complex.exp (Complex.I * (lam : ℂ) * (h : ℂ)) • Φ.koopmanOp (-h) φ.1 - φ.1))
      (𝓝[≠] 0)
      (𝓝 ((Complex.I * (lam : ℂ)) • φ.1 - (smX M hne hν_chart φ).1)) := by
  obtain ⟨ℛ, hℛ_meas, hℛ_null, hℛ_inv, hℛ_line⟩ := hflow_reg
  set φ_rep := smRep M φ
  have hφ_sm := smRep_smooth M φ
  -- Step 1: Uniform Lipschitz bound along the geodesic flow: `‖φ_rep (Φ.flow t z) - φ_rep z‖ ≤ C * |t|` for all `z ∈ ℛ`!
  -- Actually: `t ↦ φ_rep (Φ.flow t z)` is `C¹` on ALL of `ℝ` with derivative `rawX M φ_rep (Φ.flow t z)`!
  have hderiv_flow : ∀ z ∈ ℛ, ∀ t₀ : ℝ,
      HasDerivAt (fun t : ℝ => φ_rep (Φ.flow t z)) (rawX M φ_rep (Φ.flow t₀ z)) t₀ := by
    intro z hz t₀
    set z₀ := Φ.flow t₀ z
    set c := frameChart M (utProj M z₀); have hc := frameChart_mem M (utProj M z₀); have hx₀ := mem_frameChart_source M (utProj M z₀)
    obtain ⟨δ, hδ, hline⟩ := hℛ_line z hz t₀ c hc hx₀
    have hv1 : ‖(frameVel M z₀).1‖ = 1 := mem_sphere_zero_iff_norm.mp (frameVel M z₀).2
    have hv0 : (frameVel M z₀).1 ≠ 0 := fun h0 => by rw [h0, norm_zero] at hv1; norm_num at hv1
    have hev : (fun t : ℝ => φ_rep (Φ.flow t z)) =ᶠ[𝓝 t₀]
        fun t : ℝ => chartExtScalar M c hc φ_rep (c.toFun (utProj M z₀).1 + (t - t₀) • (frameVel M z₀).1) (frameVel M z₀).1 := by
      filter_upwards [Metric.ball_mem_nhds t₀ hδ] with t ht
      rw [Metric.mem_ball, Real.dist_eq] at ht
      obtain ⟨ht_src, hpos, hvel⟩ := hline t ht
      have hpos' : c.toFun (utProj M (Φ.flow t z)).1 = c.toFun (utProj M z₀).1 + (t - t₀) • (frameVel M z₀).1 := hpos
      have hvel' : (utChartEquiv M c hc ⟨Φ.flow t z, ht_src⟩).2 = frameVel M z₀ := hvel
      have hyt : c.toFun (utProj M z₀).1 + (t - t₀) • (frameVel M z₀).1 ∈ c.target := by
        rw [← hpos']; exact c.mapsTo ht_src
      rw [chartExtScalar_unit M c hc φ_rep hyt (frameVel M z₀)]
      congr 1
      have hinv := utChartInv_utChartFwd M c hc (Φ.flow t z) ht_src
      have hcongr : ∀ (y₁ y₂ : EuclideanVec d) (h₁ : y₁ ∈ c.target) (h₂ : y₂ ∈ c.target)
          (v₁ v₂ : Metric.sphere (0 : EuclideanVec d) 1), y₁ = y₂ → v₁ = v₂ →
          utChartInv M c hc y₁ h₁ v₁ = utChartInv M c hc y₂ h₂ v₂ := by rintro y₁ _ h₁ h₂ v₁ _ rfl rfl; rfl
      exact ((hcongr _ _ _ _ _ _ hpos'.symm hvel'.symm).trans hinv).symm
    have hopen : IsOpen (c.target ×ˢ ({0}ᶜ : Set (EuclideanVec d))) := c.isOpen_target.prod isOpen_compl_singleton
    have hdiff_y : DifferentiableAt ℝ (fun y => chartExtScalar M c hc φ_rep y (frameVel M z₀).1) (c.toFun (utProj M z₀).1) :=
      differentiableAt_first _ ((hφ_sm.2 c hc).contDiffAt (hopen.mem_nhds (Set.mk_mem_prod (c.mapsTo hx₀) hv0)) |>.differentiableAt (by simp))
    have hcurve : HasDerivAt (fun t : ℝ => c.toFun (utProj M z₀).1 + (t - t₀) • (frameVel M z₀).1) (frameVel M z₀).1 t₀ := by
      have h1 : HasDerivAt (fun t : ℝ => t - t₀) 1 t₀ := (hasDerivAt_id t₀).sub_const t₀
      have h2 := h1.smul_const (frameVel M z₀).1
      simpa using h2.const_add (c.toFun (utProj M z₀).1)
    have hdiff_y' : HasFDerivAt (fun y => chartExtScalar M c hc φ_rep y (frameVel M z₀).1)
        (fderiv ℝ (fun y => chartExtScalar M c hc φ_rep y (frameVel M z₀).1) (c.toFun (utProj M z₀).1))
        (c.toFun (utProj M z₀).1 + (t₀ - t₀) • (frameVel M z₀).1) := by
      simpa using hdiff_y.hasFDerivAt
    have hcomp := hdiff_y'.comp_hasDerivAt t₀ hcurve
    have hval : fderiv ℝ (fun y => chartExtScalar M c hc φ_rep y (frameVel M z₀).1) (c.toFun (utProj M z₀).1) (frameVel M z₀).1 =
        rawX M φ_rep z₀ := by
      have hsum : (frameVel M z₀).1 = ∑ a : Fin d, ((frameVel M z₀).1 a) • eVec d a := (sum_coord_smul_eVec _).symm
      conv_lhs => arg 2; rw [hsum]
      rw [map_sum]
      unfold rawX geodesicX gradX dX
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_smul, Complex.real_smul, unitCoord_of_norm_eq_one hv1]
    rw [hval] at hcomp
    exact hcomp.congr_of_eventuallyEq hev
  -- Uniform bound `C_X` on `‖rawX M φ_rep z‖` and `C_φ` on `‖φ_rep z‖`!
  have hsm_bdd : ∀ {f : UnitTangent M → ℂ}, IsSmoothCompactScalar M f →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ z : UnitTangent M, ‖f z‖ ≤ C := fun {f} hf => by
    obtain ⟨δ, hδ, hsupp⟩ := hf.1
    have hK_M : IsCompact { x : M.core.Carrier | δ ≤ regularScale x M.core.Sigma } := isCompact_infDist_ge M δ
    have hK_reg : { x : M.core.Carrier | δ ≤ regularScale x M.core.Sigma } ⊆ M.core.Sigmaᶜ := fun x hx hm => by
      have hx' : δ ≤ regularScale x M.core.Sigma := hx; rw [regularScale_zero_of_mem hm] at hx'; linarith
    obtain ⟨N, c, hc, y, r, _, hball, χ, _, _, hχ_supp, hsum⟩ :=
      exists_finite_smooth_partition_of_unity M hne _ hK_M hK_reg
    have hbd_i : ∀ i : Fin N, ∃ B_i : ℝ, 0 ≤ B_i ∧
        ∀ y' (hy' : y' ∈ Metric.closedBall (y i) (r i)) (v : Metric.sphere (0 : EuclideanVec d) 1),
          ‖f (utChartInv M (c i) (hc i) y' (hball i hy') v)‖ ≤ B_i := fun i => by
      have hK_i : IsCompact (Metric.closedBall (y i) (r i) ×ˢ Metric.sphere (0 : EuclideanVec d) 1) :=
        (isCompact_closedBall (y i) (r i)).prod (isCompact_sphere 0 1)
      have hK_sub : Metric.closedBall (y i) (r i) ×ˢ Metric.sphere (0 : EuclideanVec d) 1 ⊆
          (c i).target ×ˢ ({0}ᶜ : Set (EuclideanVec d)) :=
        Set.prod_mono (hball i) (fun v hv h0 => by rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hv; norm_num at hv)
      obtain ⟨M_i, hM_i⟩ := hK_i.exists_bound_of_continuousOn ((hf.2 (c i) (hc i)).continuousOn.mono hK_sub).norm
      refine ⟨max M_i 0, le_max_right _ _, fun y' hy' v => ?_⟩
      have h1 := hM_i (y', v.1) ⟨hy', v.2⟩
      have h2 : chartExtScalar M (c i) (hc i) f y' v.1 =
          f (utChartInv M (c i) (hc i) y' (hball i hy') v) := chartExtScalar_unit M (c i) (hc i) _ (hball i hy') v
      rw [← h2]; simpa [Function.uncurry] using h1.trans (le_max_left M_i 0)
    choose B_i hB_nn hB_le using hbd_i
    refine ⟨∑ i : Fin N, B_i i, Finset.sum_nonneg fun i _ => hB_nn i, fun z => ?_⟩
    by_cases hz : distToSigma M (utProj M z) < δ
    · rw [hsupp z hz, norm_zero]; exact Finset.sum_nonneg fun i _ => hB_nn i
    · have hmemK : (utProj M z).1 ∈ { x : M.core.Carrier | δ ≤ regularScale x M.core.Sigma } := by
        unfold distToSigma at hz; exact not_lt.mp hz
      have hex : ∃ i : Fin N, (utProj M z).1 ∈ (c i).invFun '' Metric.ball (y i) (r i) := by
        by_contra hall; push_neg at hall
        have hsum1 := hsum (utProj M z) hmemK
        have hsum0 : ∑ i : Fin N, χ i (utProj M z) = 0 := Finset.sum_eq_zero fun i _ => hχ_supp i _ (hall i)
        linarith
      obtain ⟨i, y', hy', heq⟩ := hex
      have hsrc : (utProj M z).1 ∈ (c i).source := heq ▸ (c i).invMapsTo (hball i (Metric.ball_subset_closedBall hy'))
      have hto : (c i).toFun (utProj M z).1 = y' := by
        rw [← heq, (c i).right_inv y' (hball i (Metric.ball_subset_closedBall hy'))]
      set v := (utChartEquiv M (c i) (hc i) ⟨z, hsrc⟩).2
      have hz_inv : utChartInv M (c i) (hc i) y' (hball i (Metric.ball_subset_closedBall hy')) v = z := by
        have hcongr : ∀ (a₁ a₂ : EuclideanVec d) (h₁ : a₁ ∈ (c i).target) (h₂ : a₂ ∈ (c i).target), a₁ = a₂ →
            utChartInv M (c i) (hc i) a₁ h₁ v = utChartInv M (c i) (hc i) a₂ h₂ v := by rintro a₁ _ h₁ h₂ rfl; rfl
        exact (hcongr _ _ _ ((c i).mapsTo hsrc) hto.symm).trans (utChartInv_utChartFwd M (c i) (hc i) z hsrc)
      rw [← hz_inv]
      exact (hB_le i y' (Metric.ball_subset_closedBall hy') v).trans
        (Finset.single_le_sum (fun j _ => hB_nn j) (Finset.mem_univ i))
  obtain ⟨C_φ, hCφ_nn, hCφ_le⟩ := hsm_bdd hφ_sm
  obtain ⟨C_X, hCX_nn, hCX_le⟩ := hsm_bdd (isSmoothCompactScalar_rawX M hφ_sm)
  -- Step 2: Uniform bound and pointwise a.e. convergence of the difference quotient on `ℛ`!
  -- For `z ∈ ℛ`, `h ↦ exp(i λ h) * φ_rep (Φ.flow (-h) z)` has derivative
  -- `exp(i λ h) * ((i λ) * φ_rep (Φ.flow (-h) z) - rawX φ_rep (Φ.flow (-h) z))` everywhere on `ℝ`!
  have hderiv_all : ∀ z ∈ ℛ, ∀ t : ℝ,
      HasDerivAt (fun h : ℝ => Complex.exp (Complex.I * (lam : ℂ) * (h : ℂ)) * φ_rep (Φ.flow (-h) z))
        (Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)) *
          ((Complex.I * (lam : ℂ)) * φ_rep (Φ.flow (-t) z) - rawX M φ_rep (Φ.flow (-t) z))) t := by
    intro z hz t
    have h1 : HasDerivAt (fun h : ℝ => Complex.exp (Complex.I * (lam : ℂ) * (h : ℂ)))
        (Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)) * (Complex.I * (lam : ℂ))) t := by
      have ha : HasDerivAt (fun h : ℝ => Complex.I * (lam : ℂ) * (h : ℂ)) (Complex.I * (lam : ℂ)) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (Complex.I * (lam : ℂ))
      exact ha.cexp
    have h2 : HasDerivAt (fun h : ℝ => φ_rep (Φ.flow (-h) z)) (-(rawX M φ_rep (Φ.flow (-t) z))) t := by
      have hcomp := (hderiv_flow z hz (-t)).scomp t (hasDerivAt_neg t)
      rw [neg_smul, one_smul] at hcomp
      exact hcomp
    have hmul := h1.mul h2
    convert hmul using 1; ring
  have hM_bound : ∀ z ∈ ℛ, ∀ h : ℝ, h ≠ 0 →
      ‖((h⁻¹ : ℝ) : ℂ) * (Complex.exp (Complex.I * (lam : ℂ) * (h : ℂ)) * φ_rep (Φ.flow (-h) z) - φ_rep z)‖ ≤
        |lam| * C_φ + C_X := by
    intro z hz h hh
    let γ : ℝ → ℂ := fun t => Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)) * φ_rep (Φ.flow (-t) z)
    have hγ0 : γ 0 = φ_rep z := by
      simp [γ, Φ.flow_zero z]
    have hlip : ∀ t : ℝ, ‖deriv γ t‖ ≤ |lam| * C_φ + C_X := fun t => by
      rw [(hderiv_all z hz t).deriv, norm_mul]
      have hexp1 : ‖Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ))‖ = 1 := by
        have : Complex.I * (lam : ℂ) * (t : ℂ) = ((lam * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [hexp1, one_mul]
      calc ‖(Complex.I * (lam : ℂ)) * φ_rep (Φ.flow (-t) z) - rawX M φ_rep (Φ.flow (-t) z)‖
          ≤ ‖(Complex.I * (lam : ℂ)) * φ_rep (Φ.flow (-t) z)‖ + ‖rawX M φ_rep (Φ.flow (-t) z)‖ := norm_sub_le _ _
        _ ≤ |lam| * C_φ + C_X := by
            rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
            exact add_le_add (mul_le_mul_of_nonneg_left (hCφ_le _) (abs_nonneg _)) (hCX_le _)
    have hmvt : ‖γ h - γ 0‖ ≤ (|lam| * C_φ + C_X) * ‖h - 0‖ :=
      Convex.norm_image_sub_le_of_norm_deriv_le (fun t _ => (hderiv_all z hz t).differentiableAt)
        (fun t _ => hlip t) convex_univ (Set.mem_univ 0) (Set.mem_univ h)
    rw [hγ0, sub_zero, Real.norm_eq_abs] at hmvt
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv]
    calc |h|⁻¹ * ‖γ h - φ_rep z‖ ≤ |h|⁻¹ * ((|lam| * C_φ + C_X) * |h|) :=
          mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr (abs_nonneg h))
      _ = |lam| * C_φ + C_X := by field_simp [abs_ne_zero.mpr hh]
  -- Step 3: Dominated convergence in `L²(ν)` along `𝓝[≠] 0`!
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set target : Lp ℂ 2 ν := (Complex.I * (lam : ℂ)) • φ.1 - (smX M hne hν_chart φ).1
  set dq : ℝ → Lp ℂ 2 ν := fun h => ((h⁻¹ : ℝ) : ℂ) •
    (Complex.exp (Complex.I * (lam : ℂ) * (h : ℂ)) • Φ.koopmanOp (-h) φ.1 - φ.1)
  have hnorm_sq : ∀ h : ℝ, h ≠ 0 →
      ‖dq h - target‖ ^ 2 = ∫ z : UnitTangent M,
        ‖((h⁻¹ : ℝ) : ℂ) * (Complex.exp (Complex.I * (lam : ℂ) * (h : ℂ)) * φ_rep (Φ.flow (-h) z) - φ_rep z) -
          ((Complex.I * (lam : ℂ)) * φ_rep z - rawX M φ_rep z)‖ ^ 2 ∂ν := by
    intro h _
    have hL : ‖dq h - target‖ ^ 2 = ∫ z, ‖(dq h - target : Lp ℂ 2 ν) z‖ ^ 2 ∂ν := by
      rw [← Complex.ofReal_inj]
      have hi := L2.inner_def (𝕜 := ℂ) (dq h - target) (dq h - target)
      have hs : ⟪dq h - target, dq h - target⟫_ℂ = ((‖dq h - target‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
      rw [← hs, hi]
      have h3 : (fun z => ⟪(dq h - target : Lp ℂ 2 ν) z, (dq h - target : Lp ℂ 2 ν) z⟫_ℂ) =
          fun z => ((‖(dq h - target : Lp ℂ 2 ν) z‖ ^ 2 : ℝ) : ℂ) := by
        ext z; rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
      rw [h3]
      exact Complex.ofRealCLM.integral_comp_comm ((Lp.memLp (dq h - target)).integrable_norm_pow (by norm_num))
    rw [hL]
    refine integral_congr_ae ?_
    have hX_ae : ((smX M hne hν_chart φ).1 : UnitTangent M → ℂ) =ᵐ[ν] rawX M φ_rep :=
      (smRep_ae_eq M (smX M hne hν_chart φ)).trans
        (Eventually.of_forall fun z => congrFun (smRep_mkSmoothScalar M hne hν_chart (rawX M φ_rep) (isSmoothCompactScalar_rawX M hφ_sm)) z)
    filter_upwards [Lp.coeFn_sub (dq h) target,
      Lp.coeFn_smul ((h⁻¹ : ℝ) : ℂ) (Complex.exp (Complex.I * (lam : ℂ) * (h : ℂ)) • Φ.koopmanOp (-h) φ.1 - φ.1),
      Lp.coeFn_sub (Complex.exp (Complex.I * (lam : ℂ) * (h : ℂ)) • Φ.koopmanOp (-h) φ.1) φ.1,
      Lp.coeFn_smul (Complex.exp (Complex.I * (lam : ℂ) * (h : ℂ))) (Φ.koopmanOp (-h) φ.1),
      Lp.coeFn_compMeasurePreserving φ.1 (Φ.measurePreserving (-h)),
      (Φ.measurePreserving (-h)).quasiMeasurePreserving.ae (smRep_ae_eq M φ),
      smRep_ae_eq M φ,
      Lp.coeFn_sub ((Complex.I * (lam : ℂ)) • φ.1) (smX M hne hν_chart φ).1,
      Lp.coeFn_smul (Complex.I * (lam : ℂ)) φ.1, hX_ae] with z h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    rw [h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul, h3, Pi.sub_apply, h4, Pi.smul_apply, smul_eq_mul]
    change ‖((h⁻¹ : ℝ) : ℂ) * (Complex.exp (Complex.I * (lam : ℂ) * (h : ℂ)) *
        (Lp.compMeasurePreserving (Φ.flow (-h)) (Φ.measurePreserving (-h)) φ.1) z - φ.1 z) - target z‖ ^ 2 = _
    rw [h5, Function.comp_apply, h6, h7, h8, Pi.sub_apply, h9, Pi.smul_apply, smul_eq_mul, h7, h10]
  -- Apply `tendsto_integral_filter_of_dominated_convergence` on `𝓝[≠] 0`!
  set B : ℝ := (2 * (|lam| * C_φ + C_X)) ^ 2
  have hF_meas : ∀ᶠ h : ℝ in 𝓝[≠] 0, AEStronglyMeasurable (fun z : UnitTangent M =>
      ‖((h⁻¹ : ℝ) : ℂ) * (Complex.exp (Complex.I * (lam : ℂ) * (h : ℂ)) * φ_rep (Φ.flow (-h) z) - φ_rep z) -
        ((Complex.I * (lam : ℂ)) * φ_rep z - rawX M φ_rep z)‖ ^ 2) ν := by
    filter_upwards [self_mem_nhdsWithin] with h _
    have hX_ae : ((smX M hne hν_chart φ).1 : UnitTangent M → ℂ) =ᵐ[ν] rawX M φ_rep :=
      (smRep_ae_eq M (smX M hne hν_chart φ)).trans
        (Eventually.of_forall fun z => congrFun (smRep_mkSmoothScalar M hne hν_chart (rawX M φ_rep) (isSmoothCompactScalar_rawX M hφ_sm)) z)
    refine ((Lp.aestronglyMeasurable (dq h - target)).norm.pow 2).congr ?_
    filter_upwards [Lp.coeFn_sub (dq h) target,
      Lp.coeFn_smul ((h⁻¹ : ℝ) : ℂ) (Complex.exp (Complex.I * (lam : ℂ) * (h : ℂ)) • Φ.koopmanOp (-h) φ.1 - φ.1),
      Lp.coeFn_sub (Complex.exp (Complex.I * (lam : ℂ) * (h : ℂ)) • Φ.koopmanOp (-h) φ.1) φ.1,
      Lp.coeFn_smul (Complex.exp (Complex.I * (lam : ℂ) * (h : ℂ))) (Φ.koopmanOp (-h) φ.1),
      Lp.coeFn_compMeasurePreserving φ.1 (Φ.measurePreserving (-h)),
      (Φ.measurePreserving (-h)).quasiMeasurePreserving.ae (smRep_ae_eq M φ),
      smRep_ae_eq M φ,
      Lp.coeFn_sub ((Complex.I * (lam : ℂ)) • φ.1) (smX M hne hν_chart φ).1,
      Lp.coeFn_smul (Complex.I * (lam : ℂ)) φ.1, hX_ae] with z h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    simp only [Pi.pow_apply]
    rw [h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul, h3, Pi.sub_apply, h4, Pi.smul_apply, smul_eq_mul]
    change ‖((h⁻¹ : ℝ) : ℂ) * (Complex.exp (Complex.I * (lam : ℂ) * (h : ℂ)) *
        (Lp.compMeasurePreserving (Φ.flow (-h)) (Φ.measurePreserving (-h)) φ.1) z - φ.1 z) - target z‖ ^ 2 = _
    rw [h5, Function.comp_apply, h6, h7, h8, Pi.sub_apply, h9, Pi.smul_apply, smul_eq_mul, h7, h10]
  have hF_bd : ∀ᶠ h : ℝ in 𝓝[≠] 0, ∀ᵐ z ∂ν,
      ‖‖((h⁻¹ : ℝ) : ℂ) * (Complex.exp (Complex.I * (lam : ℂ) * (h : ℂ)) * φ_rep (Φ.flow (-h) z) - φ_rep z) -
          ((Complex.I * (lam : ℂ)) * φ_rep z - rawX M φ_rep z)‖ ^ 2‖ ≤ B := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hmem_R : ∀ᵐ z ∂ν, z ∈ ℛ := by rw [ae_iff]; exact hℛ_null
    filter_upwards [hmem_R] with z hz
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 := hM_bound z hz h hh
    have h2 : ‖(Complex.I * (lam : ℂ)) * φ_rep z - rawX M φ_rep z‖ ≤ |lam| * C_φ + C_X := by
      calc ‖(Complex.I * (lam : ℂ)) * φ_rep z - rawX M φ_rep z‖
          ≤ ‖(Complex.I * (lam : ℂ)) * φ_rep z‖ + ‖rawX M φ_rep z‖ := norm_sub_le _ _
        _ ≤ |lam| * C_φ + C_X := by
            rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
            exact add_le_add (mul_le_mul_of_nonneg_left (hCφ_le _) (abs_nonneg _)) (hCX_le _)
    have htri : ‖((h⁻¹ : ℝ) : ℂ) * (Complex.exp (Complex.I * (lam : ℂ) * (h : ℂ)) * φ_rep (Φ.flow (-h) z) - φ_rep z) -
          ((Complex.I * (lam : ℂ)) * φ_rep z - rawX M φ_rep z)‖ ≤ 2 * (|lam| * C_φ + C_X) := by
      linarith [norm_sub_le (((h⁻¹ : ℝ) : ℂ) * (Complex.exp (Complex.I * (lam : ℂ) * (h : ℂ)) * φ_rep (Φ.flow (-h) z) - φ_rep z))
        ((Complex.I * (lam : ℂ)) * φ_rep z - rawX M φ_rep z)]
    exact pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hF_lim : ∀ᵐ z ∂ν, Tendsto (fun h : ℝ =>
      ‖((h⁻¹ : ℝ) : ℂ) * (Complex.exp (Complex.I * (lam : ℂ) * (h : ℂ)) * φ_rep (Φ.flow (-h) z) - φ_rep z) -
        ((Complex.I * (lam : ℂ)) * φ_rep z - rawX M φ_rep z)‖ ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have hmem_R : ∀ᵐ z ∂ν, z ∈ ℛ := by rw [ae_iff]; exact hℛ_null
    filter_upwards [hmem_R] with z hz
    have hd0 := (hderiv_all z hz 0).tendsto_slope_zero
    simp only [zero_add, neg_zero, Φ.flow_zero z, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at hd0
    have hnorm0 : Tendsto (fun h : ℝ =>
        ‖((h⁻¹ : ℝ) : ℂ) * (Complex.exp (Complex.I * (lam : ℂ) * (h : ℂ)) * φ_rep (Φ.flow (-h) z) - φ_rep z) -
          ((Complex.I * (lam : ℂ)) * φ_rep z - rawX M φ_rep z)‖) (𝓝[≠] 0) (𝓝 0) := by
      have h1 := tendsto_iff_norm_sub_tendsto_zero.mp hd0
      simpa only [Complex.real_smul] using h1
    simpa using hnorm0.pow 2
  have hsq_lim : Tendsto (fun h : ℝ => ‖dq h - target‖ ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have hdom := tendsto_integral_filter_of_dominated_convergence (fun _ => B)
      hF_meas hF_bd (integrable_const B) hF_lim
    simp only [integral_zero] at hdom
    exact hdom.congr' (by filter_upwards [self_mem_nhdsWithin] with h hh; exact (hnorm_sq h hh).symm)
  have hrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
  simpa [Function.comp_def, dq, Real.sqrt_sq (norm_nonneg _)] using hrt

end WeakGradHarmonic

end PolyhedralBilliards

end
