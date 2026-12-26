-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module
public import PolyhedralBilliards.SpectralRigidity
@[expose] public section
namespace PolyhedralBilliards
open Filter
open scoped Topology InnerProductSpace
section
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
theorem shift_average (P : V → Prop) (hav : ∀ u v, P u → P v → P ((2:ℝ)⁻¹ • (u+v)))
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u : ℕ → V) (hu : ∀ n, P (u n))
    (K : ℝ) (hb : ∀ n, B (u n) (u n) ≤ K)
    (hc : ∃ l : ℕ → ℝ, Tendsto l atTop (𝓝 0) ∧
      ∀ n, Tendsto (fun j => B (u n) (u j) + B (u j) (u n)) atTop (𝓝 (l n)))
    (δ : ℝ) (hδ : 0 < δ) : ∃ v, P v ∧ B v v ≤ δ := by
  let mid : V → V → V := fun a b => (2:ℝ)⁻¹ • (a+b)
  let cross : V → V → ℝ := fun a b => B a b + B b a
  have diag a b : B (mid a b) (mid a b) =
      (B a a + B b b + cross a b)/4 := by
    simp only [mid, cross, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul]
    ring
  have pair a b x y : cross (mid a b) (mid x y) =
      (cross a x + cross a y + cross b x + cross b y)/4 := by
    simp only [mid, cross, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul]
    ring
  have step : ∀ k : ℕ, ∃ (v : ℕ → V) (l : ℕ → ℝ),
      (∀ n, P (v n)) ∧ (∀ n, B (v n) (v n) ≤ K / 2^k + δ/2) ∧
      Tendsto l atTop (𝓝 0) ∧
      ∀ n, Tendsto (fun j => cross (v n) (v j)) atTop (𝓝 (l n)) := by
    intro k
    induction k with
    | zero =>
      obtain ⟨l, hl, hv⟩ := hc
      refine ⟨u, l, hu, fun n => ?_, hl, hv⟩
      rw [pow_zero, div_one]
      linarith [hb n]
    | succ k ih =>
      obtain ⟨v,l,hv,hb',hl,hc'⟩ := ih
      have hi : ∀ n : ℕ, ∃ i ≥ n, l i < δ/2 := fun n =>
        ((eventually_ge_atTop n).and (hl.eventually (gt_mem_nhds (half_pos hδ)))).exists
      choose i hi hil using hi
      have hj : ∀ n : ℕ, ∃ j ≥ n, cross (v (i n)) (v j) < δ := fun n =>
        ((eventually_ge_atTop n).and ((hc' (i n)).eventually
          (gt_mem_nhds (lt_trans (hil n) (half_lt_self hδ))))).exists
      choose j hj hjc using hj
      have ti := tendsto_atTop_mono hi (show Tendsto (fun n : ℕ => n) atTop atTop from tendsto_id)
      have tj := tendsto_atTop_mono hj (show Tendsto (fun n : ℕ => n) atTop atTop from tendsto_id)
      refine ⟨fun n => mid (v (i n)) (v (j n)), fun n => (l (i n) + l (j n))/2,
        fun n => hav _ _ (hv _) (hv _), ?_, ?_, ?_⟩
      · intro n
        rw [diag, pow_succ, ← div_div]
        linarith [hb' (i n), hb' (j n), hjc n]
      · simpa [Function.comp_def] using (((hl.comp ti).add (hl.comp tj)).div_const (2:ℝ))
      · intro n
        have lim := (((((hc' (i n)).comp ti).add ((hc' (i n)).comp tj)).add
          ((hc' (j n)).comp ti)).add ((hc' (j n)).comp tj)).div_const (4:ℝ)
        rw [show (l (i n)+l (i n)+l (j n)+l (j n))/4 = (l (i n)+l (j n))/2 by ring] at lim
        exact lim.congr fun m => (pair _ _ _ _).symm
  have hlim : Tendsto (fun n : ℕ => K / 2^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  obtain ⟨k,hk⟩ := (hlim.eventually (gt_mem_nhds (half_pos hδ))).exists
  obtain ⟨v, _, hv, hb', _⟩ := step k
  exact ⟨v 0, hv 0, by linarith [hb' 0]⟩

end
end PolyhedralBilliards
end


