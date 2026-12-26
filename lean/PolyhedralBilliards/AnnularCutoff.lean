-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.HarmonicShift

@[expose] public section

namespace PolyhedralBilliards

open scoped BigOperators InnerProductSpace ENNReal Topology ComplexConjugate Classical
open MeasureTheory Set Metric Filter PolyhedralBilliards.PestovCore

section

variable {d : ℕ} {hd : 2 ≤ d} (M : FlatConeMfd d hd)
variable {ν : Measure (UnitTangent M)} [IsProbabilityMeasure ν]
variable (hne : FlatBounds M)
variable (hν_chart : ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
  (A : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1)),
  MeasurableSet A → A ⊆ c.target ×ˢ Set.univ →
  ν { z | ∃ (hz : (utProj M z).1 ∈ c.source),
        (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } =
    (M.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure d)) A))

/-! ### Part 1: Smooth Annular Cutoff `χ` on `M°` -/

include hne in
/-- For any `0 < δ₁ < δ₂`, there exists `χ : MReg M → ℝ` satisfying `IsSmoothCompactOnM M χ`
    with `χ x = 1` whenever `δ₂ ≤ distToSigma M x` and `χ x = 0` whenever `distToSigma M x ≤ δ₁`. -/
lemma exists_smooth_cutoff_annulus {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₁₂ : δ₁ < δ₂) :
    ∃ χ : MReg M → ℝ, IsSmoothCompactOnM M χ ∧
      (∀ x : MReg M, δ₂ ≤ distToSigma M x → χ x = 1) ∧
      (∀ x : MReg M, distToSigma M x ≤ δ₁ → χ x = 0) := by
  let K : Set M.core.Carrier := { p | δ₂ ≤ regularScale p M.core.Sigma }
  have hK_comp : IsCompact K := isCompact_infDist_ge M δ₂
  let U : Set M.core.Carrier := { p | δ₁ < regularScale p M.core.Sigma }
  have hU_open : IsOpen U := isOpen_lt continuous_const (continuous_regularScale_pt M.core.Sigma)
  have hKU : K ⊆ U := fun p hp => lt_of_lt_of_le hδ₁₂ hp
  -- For each `p ∈ K`, pick a flat chart `c` and small closed ball inside `c.target` whose preimage lies in `U`!
  have hloc : ∀ p ∈ K, ∃ (c : FlatChart M.core.Carrier M.core.Sigma d) (_ : c ∈ M.charts)
      (y : EuclideanVec d) (r : ℝ), 0 < r ∧ Metric.closedBall y r ⊆ c.target ∧
      p ∈ c.invFun '' Metric.ball y (r / 2) ∧
      c.invFun '' Metric.closedBall y r ⊆ U := by
    intro p hp
    have hp_reg : p ∉ M.core.Sigma := fun hm => by
      have hp' : δ₂ ≤ regularScale p M.core.Sigma := hp
      rw [regularScale_zero_of_mem hm] at hp'; linarith
    obtain ⟨c, hc, hps⟩ := M.oriented_atlas.1 p hp_reg
    have hop : IsOpen (c.target ∩ c.invFun ⁻¹' U) :=
      c.continuousOn_invFun.isOpen_inter_preimage c.isOpen_target hU_open
    have hmem : c.toFun p ∈ c.target ∩ c.invFun ⁻¹' U := by
      refine ⟨c.mapsTo hps, ?_⟩; rw [Set.mem_preimage, c.left_inv p hps]; exact hKU hp
    obtain ⟨r₀, hr₀, hsub₀⟩ := Metric.isOpen_iff.mp hop (c.toFun p) hmem
    refine ⟨c, hc, c.toFun p, r₀ / 2, by positivity, ?_, ?_, ?_⟩
    · exact (Metric.closedBall_subset_ball (by linarith)).trans (hsub₀.trans Set.inter_subset_left)
    · exact ⟨c.toFun p, Metric.mem_ball_self (by positivity), c.left_inv p hps⟩
    · rintro _ ⟨y', hy', rfl⟩
      exact (hsub₀ (Metric.closedBall_subset_ball (by linarith) hy')).2
  choose c_of hc_of y_of r_of hr_of hcb_of hp_of hU_of using hloc
  have hcov : K ⊆ ⋃ p : K, (c_of p.1 p.2).invFun '' Metric.ball (y_of p.1 p.2) (r_of p.1 p.2 / 2) :=
    fun p hp => Set.mem_iUnion.mpr ⟨⟨p, hp⟩, hp_of p hp⟩
  have hopen_cov : ∀ p : K, IsOpen ((c_of p.1 p.2).invFun '' Metric.ball (y_of p.1 p.2) (r_of p.1 p.2 / 2)) := fun p => by
    set c := c_of p.1 p.2
    have hsub : Metric.ball (y_of p.1 p.2) (r_of p.1 p.2 / 2) ⊆ c.target :=
      (Metric.ball_subset_ball (by linarith [hr_of p.1 p.2])).trans (Metric.ball_subset_closedBall.trans (hcb_of p.1 p.2))
    have heq : c.invFun '' Metric.ball (y_of p.1 p.2) (r_of p.1 p.2 / 2) =
        c.source ∩ c.toFun ⁻¹' Metric.ball (y_of p.1 p.2) (r_of p.1 p.2 / 2) := by
      ext q; constructor
      · rintro ⟨y', hy', rfl⟩; exact ⟨c.invMapsTo (hsub hy'), by rw [Set.mem_preimage, c.right_inv y' (hsub hy')]; exact hy'⟩
      · rintro ⟨hq, hy'⟩; exact ⟨c.toFun q, hy', c.left_inv q hq⟩
    rw [heq]; exact c.continuousOn_toFun.isOpen_inter_preimage c.isOpen_source Metric.isOpen_ball
  obtain ⟨S, hS⟩ := hK_comp.elim_finite_subcover _ hopen_cov hcov
  let e := S.equivFin; let N := S.card
  let ci : Fin N → FlatChart M.core.Carrier M.core.Sigma d := fun i => c_of (e.symm i).1.1 (e.symm i).1.2
  have hci : ∀ i, ci i ∈ M.charts := fun i => hc_of _ _
  let yi : Fin N → EuclideanVec d := fun i => y_of (e.symm i).1.1 (e.symm i).1.2
  let ri : Fin N → ℝ := fun i => r_of (e.symm i).1.1 (e.symm i).1.2
  have hri : ∀ i, 0 < ri i := fun i => hr_of _ _
  have hcbi : ∀ i, Metric.closedBall (yi i) (ri i) ⊆ (ci i).target := fun i => hcb_of _ _
  have hUi : ∀ i, (ci i).invFun '' Metric.closedBall (yi i) (ri i) ⊆ U := fun i => hU_of _ _
  let fi : Fin N → MReg M → ℝ := fun i => chartBumpOnM M (ci i) (yi i) (ri i) (hri i)
  have hfi_sm : ∀ i, IsSmoothCompactOnM M (fi i) := fun i =>
    isSmoothCompactOnM_chartBumpOnM M hne _ (hci i) _ _ (hri i) (hcbi i)
  let χ : MReg M → ℝ := fun x => 1 - ∏ i : Fin N, (1 - fi i x)
  have hχ_zero : ∀ x : MReg M, distToSigma M x ≤ δ₁ → χ x = 0 := by
    intro x hx
    have hprod : ∏ i : Fin N, (1 - fi i x) = 1 := by
      refine Finset.prod_eq_one fun i _ => ?_
      have h0 : fi i x = 0 := by
        apply chartBumpOnM_eq_zero_of_notMem M _ _ _ (hri i) (hcbi i)
        rintro ⟨z, hz, heq⟩
        exact (not_lt_of_ge hx) (hUi i ⟨z, Metric.ball_subset_closedBall hz, heq⟩)
      rw [h0, sub_zero]
    exact sub_eq_zero.mpr hprod.symm
  refine ⟨χ, ⟨⟨δ₁, hδ₁, fun x hx => hχ_zero x hx.le⟩, fun c' hc' => ?_⟩, ?_, hχ_zero⟩
  · have hprod_cd : ∀ s : Finset (Fin N), ContDiffOn ℝ (⊤ : ℕ∞)
        (fun y => ∏ i ∈ s, (1 - chartRepReal M c' (fi i) y)) c'.target := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using contDiffOn_const
      | insert i s hi ih =>
        have h : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => 1 - chartRepReal M c' (fi i) y) c'.target :=
          contDiffOn_const.sub ((hfi_sm i).2 c' hc')
        refine (h.mul ih).congr fun y _ => ?_
        simp [Finset.prod_insert hi]
    have hconst : ContDiffOn ℝ (⊤ : ℕ∞) (fun _ => (1:ℝ)) c'.target := contDiffOn_const
    refine (hconst.sub (hprod_cd Finset.univ)).congr fun y hyt => ?_
    simp [χ, chartRepReal, hyt]
  · intro x hx
    obtain ⟨p,hp,hxp⟩ := Set.mem_iUnion₂.mp (hS (show x.1 ∈ K from hx))
    let i : Fin N := e ⟨p, hp⟩
    have hi : (e.symm i).1 = p := by simp [i]
    have hmem : x.1 ∈ (ci i).invFun '' Metric.ball (yi i) (ri i / 2) := by
      simpa only [ci, yi, ri, hi] using hxp
    have hf : fi i x = 1 := chartBumpOnM_eq_one_of_mem M _ _ _ (hri i) (hcbi i) hmem
    unfold χ
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hf, sub_self]), sub_zero]

end
end PolyhedralBilliards
end

