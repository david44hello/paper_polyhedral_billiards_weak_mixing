-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.HardPointGasFull

/-!
# Physical meaning of the hard-point gas flows (§6.2 and §6.3)

`intervalGasFlowMap` and `ringGasFlowMap` are defined by conjugating the billiard flow with the
mass-weighted change of coordinates.  This file shows that they are the physical gas evolutions.

* `HardPointTrajectory` is a complete trajectory of `N` point particles written only in physical
  positions and velocities: free affine flight inside an open ordering sector between consecutive
  collision times, collision times unbounded in both directions, and a prescribed collision rule.
* `IntervalCollision` and `RingCollision` are the physical collision rules.  At each collision
  time exactly one contact occurs (one wall, or one adjacent pair, including the cyclic pair
  last-first on the ring), the contact is approached with strictly incoming velocity, and the
  velocities change by `elasticWallBounce` or `elasticPairCollision`.
* `intervalGasFlowMap_physical` and `ringGasFlowMap_physical`: every initial datum whose
  mass-weighted image has a complete nonsingular billiard flight chain has a physical trajectory,
  and the defined flow map follows it at all times.
* `intervalGasFlowMap_eq_of_trajectory` and `ringGasFlowMap_eq_of_trajectory`: conversely the
  defined flow map follows every physical trajectory, so there is only one.
* `intervalGas_ae_physical` and `ringGas_ae_physical`: if almost every billiard phase point is
  regular, then almost every gas initial datum has such a trajectory.
-/

@[expose] public section

namespace PolyhedralBilliards

open scoped BigOperators InnerProductSpace
open Set Metric MeasureTheory

/-! ## Physical trajectories of point particles on a line -/

section PhysicalDefinitions

variable {N : ℕ}

/-- A complete trajectory of `N` point particles through the initial positions `x₀` and
    velocities `v₀`.  `time k` is the time of the `k`-th collision, `pos k` are the positions at
    that time and `vel k` are the velocities just after it.  Time `0` lies strictly between the
    collisions `0` and `1`. -/
structure HardPointTrajectory (sector shell : Set (Fin N → ℝ))
    (collides : (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ) → Prop) (x₀ v₀ : Fin N → ℝ) where
  time : ℤ → ℝ
  pos : ℤ → Fin N → ℝ
  vel : ℤ → Fin N → ℝ
  strictMono_time : StrictMono time
  unbounded_below : ∀ t : ℝ, ∃ k : ℤ, time k < t
  unbounded_above : ∀ t : ℝ, ∃ k : ℤ, t < time k
  zero_before : time 0 < 0
  zero_after : 0 < time 1
  /-- The velocities satisfy the conservation laws. -/
  vel_mem : ∀ k : ℤ, vel k ∈ shell
  /-- Every particle moves freely from one collision to the next. -/
  flight : ∀ (k : ℤ) (i : Fin N), pos (k + 1) i = pos k i + (time (k + 1) - time k) * vel k i
  /-- Strictly between two consecutive collisions there is no contact. -/
  inside : ∀ (k : ℤ) (t : ℝ), time k < t → t < time (k + 1) →
    (fun i => pos k i + (t - time k) * vel k i) ∈ sector
  start_pos : ∀ i : Fin N, x₀ i = pos 0 i + (0 - time 0) * vel 0 i
  start_vel : v₀ = vel 0
  /-- Positions, velocities just before and velocities just after collision `k`. -/
  collision : ∀ k : ℤ, collides (pos k) (vel (k - 1)) (vel k)

/-- Contact-free configurations on `[0, 1]`: `0 < x_0 < x_1 < ... < x_{N-1} < 1`. -/
def intervalSector (N : ℕ) : Set (Fin N → ℝ) :=
  { x | (∀ k : Fin N, 0 < x k) ∧ (∀ k : Fin N, x k < 1) ∧
        ∀ (k : Fin N) (hk : k.val + 1 < N), x k < x ⟨k.val + 1, hk⟩ }

/-- Velocities of kinetic energy `E`: `∑ m_k v_k ^ 2 = 2 E`. -/
def intervalVelocityShell (M : MassTuple N) (E : ℝ) : Set (Fin N → ℝ) :=
  { v | ∑ k : Fin N, M.m k * (v k) ^ 2 = 2 * E }

/-- A single physical collision on `[0, 1]` at positions `x`, with velocities `v` just before
    and `v'` just after.  In every case all the other gaps are strictly positive. -/
inductive IntervalCollision (hN : 2 ≤ N) (M : MassTuple N) (x v v' : Fin N → ℝ) : Prop
  /-- Particle `0` hits the wall `0`. -/
  | leftWall (contact : x ⟨0, by omega⟩ = 0)
      (gaps : ∀ (k : Fin N) (hk : k.val + 1 < N), x k < x ⟨k.val + 1, hk⟩)
      (right : x ⟨N - 1, by omega⟩ < 1)
      (incoming : v ⟨0, by omega⟩ < 0)
      (law : v' = elasticWallBounce ⟨0, by omega⟩ v)
  /-- Particle `N - 1` hits the wall `1`. -/
  | rightWall (contact : x ⟨N - 1, by omega⟩ = 1)
      (left : 0 < x ⟨0, by omega⟩)
      (gaps : ∀ (k : Fin N) (hk : k.val + 1 < N), x k < x ⟨k.val + 1, hk⟩)
      (incoming : 0 < v ⟨N - 1, by omega⟩)
      (law : v' = elasticWallBounce ⟨N - 1, by omega⟩ v)
  /-- The neighbours `j` and `j + 1` collide elastically. -/
  | pair (j : Fin N) (hj : j.val + 1 < N)
      (contact : x j = x ⟨j.val + 1, hj⟩)
      (left : 0 < x ⟨0, by omega⟩)
      (gaps : ∀ (k : Fin N) (hk : k.val + 1 < N), k ≠ j → x k < x ⟨k.val + 1, hk⟩)
      (right : x ⟨N - 1, by omega⟩ < 1)
      (incoming : v ⟨j.val + 1, hj⟩ < v j)
      (law : v' = elasticPairCollision M j ⟨j.val + 1, hj⟩ v)

/-- Complete physical trajectory of the hard-point gas on `[0, 1]` at energy `E`. -/
abbrev IntervalGasTrajectory (hN : 2 ≤ N) (M : MassTuple N) (E : ℝ) (x₀ v₀ : Fin N → ℝ) :=
  HardPointTrajectory (intervalSector N) (intervalVelocityShell M E) (IntervalCollision hN M) x₀ v₀

/-- Contact-free lifted configurations on the ring in the centre-of-mass gauge:
    `x_0 < x_1 < ... < x_{N-1} < x_0 + 1` and `∑ m_k x_k = 0`. -/
def ringSector (hN : 2 ≤ N) (M : MassTuple N) : Set (Fin N → ℝ) :=
  { x | ∑ k : Fin N, M.m k * x k = 0 ∧
        (∀ (k : Fin N) (hk : k.val + 1 < N), x k < x ⟨k.val + 1, hk⟩) ∧
        x ⟨N - 1, by omega⟩ < x ⟨0, by omega⟩ + 1 }

/-- Velocities of zero total momentum and kinetic energy `E`. -/
def ringVelocitySet (M : MassTuple N) (E : ℝ) : Set (Fin N → ℝ) :=
  { v | ∑ k : Fin N, M.m k * v k = 0 ∧ ∑ k : Fin N, M.m k * (v k) ^ 2 = 2 * E }

/-- A single physical collision on the ring at lifted positions `x`, with velocities `v` just
    before and `v'` just after.  In both cases all the other gaps are strictly positive. -/
inductive RingCollision (hN : 2 ≤ N) (M : MassTuple N) (x v v' : Fin N → ℝ) : Prop
  /-- The neighbours `j` and `j + 1` collide elastically. -/
  | pair (j : Fin N) (hj : j.val + 1 < N)
      (contact : x j = x ⟨j.val + 1, hj⟩)
      (gaps : ∀ (k : Fin N) (hk : k.val + 1 < N), k ≠ j → x k < x ⟨k.val + 1, hk⟩)
      (closing : x ⟨N - 1, by omega⟩ < x ⟨0, by omega⟩ + 1)
      (incoming : v ⟨j.val + 1, hj⟩ < v j)
      (law : v' = elasticPairCollision M j ⟨j.val + 1, hj⟩ v)
  /-- The last particle meets the first one after a full turn of the ring. -/
  | lastFirst (contact : x ⟨N - 1, by omega⟩ = x ⟨0, by omega⟩ + 1)
      (gaps : ∀ (k : Fin N) (hk : k.val + 1 < N), x k < x ⟨k.val + 1, hk⟩)
      (incoming : v ⟨0, by omega⟩ < v ⟨N - 1, by omega⟩)
      (law : v' = elasticPairCollision M ⟨N - 1, by omega⟩ ⟨0, by omega⟩ v)

/-- Complete physical trajectory of the hard-point gas on the ring, in the centre-of-mass gauge,
    with zero total momentum and energy `E`. -/
abbrev RingGasTrajectory (hN : 2 ≤ N) (M : MassTuple N) (E : ℝ) (x₀ v₀ : Fin N → ℝ) :=
  HardPointTrajectory (ringSector hN M) (ringVelocitySet M E) (RingCollision hN M) x₀ v₀

end PhysicalDefinitions

/-! ## Facet points of a polytope given by finitely many half-spaces -/

section Halfspaces

variable {d : ℕ} {hd : 2 ≤ d} {ι : Type*} [Finite ι]

lemma mem_interior_halfspaces (Q : BoundedPolytope d hd) (u : ι → EuclideanVec d) (b : ι → ℝ)
    (hu : ∀ i, ‖u i‖ = 1) (hQ : ∀ y, y ∈ Q.carrier ↔ ∀ i, ⟪u i, y⟫_ℝ ≤ b i)
    (y : EuclideanVec d) :
    y ∈ interior Q.carrier ↔ ∀ i, ⟪u i, y⟫_ℝ < b i := by
  constructor
  · intro hy i
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
    have hmem : y + (r / 2) • u i ∈ Metric.ball y r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hu i,
        Real.norm_of_nonneg (by linarith)]
      linarith
    have h := (hQ _).mp (interior_subset (hball hmem)) i
    rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hu i] at h
    linarith
  · intro hy
    have hopen : IsOpen (⋂ i, {y : EuclideanVec d | ⟪u i, y⟫_ℝ < b i}) :=
      isOpen_iInter_of_finite fun i =>
        isOpen_lt (continuous_const.inner continuous_id) continuous_const
    have hsub : (⋂ i, {y : EuclideanVec d | ⟪u i, y⟫_ℝ < b i}) ⊆ Q.carrier := fun w hw =>
      (hQ w).mpr fun i => (Set.mem_iInter.mp hw i).le
    exact interior_maximal hsub hopen (Set.mem_iInter.mpr hy)

/-- The ambient facet points are the points where exactly one of the constraints is tight. -/
lemma isAmbientFacetPoint_halfspaces (Q : BoundedPolytope d hd) (u : ι → EuclideanVec d)
    (b : ι → ℝ) (hu : ∀ i, ‖u i‖ = 1) (hQ : ∀ y, y ∈ Q.carrier ↔ ∀ i, ⟪u i, y⟫_ℝ ≤ b i)
    (hinj : Function.Injective u) (x n : EuclideanVec d) (h : ℝ) :
    IsAmbientFacetPoint Q x n h ↔
      ∃ i, n = u i ∧ h = b i ∧ ⟪u i, x⟫_ℝ = b i ∧ ∀ j, j ≠ i → ⟪u j, x⟫_ℝ < b j := by
  have hint := mem_interior_halfspaces Q u b hu hQ
  have hclosed : closure Q.carrier = Q.carrier := by
    rw [← Q.closure_interior_eq, closure_closure]
  constructor
  · rintro ⟨hn, hfr, hnx, r, hr, hball⟩
    have hxQ : x ∈ Q.carrier := by
      have hx := frontier_subset_closure hfr
      rwa [hclosed] at hx
    have hle : ∀ i, ⟪u i, x⟫_ℝ ≤ b i := (hQ x).mp hxQ
    have hnot : ¬ ∀ i, ⟪u i, x⟫_ℝ < b i := fun hall => hfr.2 ((hint x).mpr hall)
    have huniq : ∀ i, ⟪u i, x⟫_ℝ = b i → u i = n := by
      intro i hi
      by_contra hne
      have hc : ⟪n, u i⟫_ℝ < 1 :=
        (inner_lt_one_iff_real_of_norm_eq_one hn (hu i)).mpr (Ne.symm hne)
      have hw : 0 < ‖u i - n‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      obtain ⟨s, hs, hsw⟩ : ∃ s : ℝ, 0 < s ∧ s * ‖u i - n‖ = r / 2 :=
        ⟨r / 2 / ‖u i - n‖, div_pos (by linarith) hw, div_mul_cancel₀ _ hw.ne'⟩
      have hmem : x + s • (u i - n) ∈ Metric.ball x r := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hs.le, hsw]
        linarith
      have h1 : ⟪n, x + s • (u i - n)⟫_ℝ < h := by
        rw [inner_add_right, inner_smul_right, inner_sub_right, hnx, real_inner_self_eq_norm_sq, hn]
        nlinarith
      have h2 := (hint _).mp ((hball _ hmem).mpr h1) i
      rw [inner_add_right, inner_smul_right, inner_sub_right, hi, real_inner_self_eq_norm_sq,
        hu i, real_inner_comm] at h2
      nlinarith
    push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    have hti : ⟪u i, x⟫_ℝ = b i := le_antisymm (hle i) hi
    refine ⟨i, (huniq i hti).symm, ?_, hti, fun j hj => lt_of_le_of_ne (hle j) fun htj =>
      hj (hinj ((huniq j htj).trans (huniq i hti).symm))⟩
    rw [← hnx, ← hti, huniq i hti]
  · rintro ⟨i, rfl, rfl, hi, hlt⟩
    have hopen : IsOpen (⋂ j : {j : ι // j ≠ i}, {y : EuclideanVec d | ⟪u j.1, y⟫_ℝ < b j.1}) :=
      isOpen_iInter_of_finite fun j =>
        isOpen_lt (continuous_const.inner continuous_id) continuous_const
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen x
      (Set.mem_iInter.mpr fun j => hlt j.1 j.2)
    refine ⟨hu i, ⟨subset_closure ((hQ x).mpr fun j => ?_), fun hx => ?_⟩, hi, r, hr,
      fun y hy => ?_⟩
    · by_cases hj : j = i
      · rw [hj]; exact hi.le
      · exact (hlt j hj).le
    · exact absurd ((hint x).mp hx i) (by rw [hi]; exact lt_irrefl _)
    · rw [hint y]
      refine ⟨fun hall => hall i, fun hyi j => ?_⟩
      by_cases hj : j = i
      · rw [hj]; exact hyi
      · exact Set.mem_iInter.mp (hball hy) ⟨j, hj⟩

end Halfspaces

/-! ## Transfer between billiard flight chains and physical trajectories -/

section Transfer

variable {d N : ℕ} {hd : 2 ≤ d} {Q : BoundedPolytope d hd}
  {sector shell : Set (Fin N → ℝ)}
  {collides : (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ) → Prop}

/-- A linear decoding `S` of billiard coordinates into physical ones turns a billiard flight chain
    into a physical trajectory with speed factor `L`. -/
theorem trajectory_of_flightChain (S : EuclideanVec d →ₗ[ℝ] (Fin N → ℝ)) {L : ℝ} (hL : 0 < L)
    (hinside : ∀ y ∈ interior Q.carrier, S y ∈ sector)
    (hshell : ∀ w : Metric.sphere (0 : EuclideanVec d) 1, L • S w.1 ∈ shell)
    (hcoll : ∀ (y n w : EuclideanVec d) (h s : ℝ) (hf : IsAmbientFacetPoint Q y n h), 0 < s →
      y - s • w ∈ interior Q.carrier →
      collides (S y) (S w) (S (orthApply (reflOrth n hf.1) w)))
    {z : BilliardPhase d} {x₀ v₀ : Fin N → ℝ} (hx₀ : S z.1 = x₀) (hv₀ : L • S z.2.1 = v₀)
    (c : BilliardFlightChain Q z) :
    ∃ τ : HardPointTrajectory sector shell collides x₀ v₀,
      (∀ k, τ.time k = c.time k / L) ∧ (∀ k, τ.pos k = S (c.point k)) ∧
      ∀ k, τ.vel k = L • S (c.dir k).1 := by
  have key : ∀ (y w : EuclideanVec d) (a b : ℝ) (i : Fin N),
      S y i + (a / L - b / L) * (L • S w) i = S (y + (a - b) • w) i := by
    intro y w a b i
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
  refine ⟨
    { time := fun k => c.time k / L
      pos := fun k => S (c.point k)
      vel := fun k => L • S (c.dir k).1
      strictMono_time := fun a b hab => div_lt_div_of_pos_right (c.strictMono_time hab) hL
      unbounded_below := fun t => by
        obtain ⟨k, hk⟩ := c.unbounded_below (t * L)
        exact ⟨k, (div_lt_iff₀ hL).mpr hk⟩
      unbounded_above := fun t => by
        obtain ⟨k, hk⟩ := c.unbounded_above (t * L)
        exact ⟨k, (lt_div_iff₀ hL).mpr hk⟩
      zero_before := div_neg_of_neg_of_pos c.zero_before hL
      zero_after := div_pos c.zero_after hL
      vel_mem := fun k => hshell (c.dir k)
      flight := fun k i => by
        rw [key, ← c.flight k]
      inside := fun k t h1 h2 => by
        have h := c.inside k (t * L) ((div_lt_iff₀ hL).mp h1) ((lt_div_iff₀ hL).mp h2)
        have heq : (fun i => S (c.point k) i + (t - c.time k / L) * (L • S (c.dir k).1) i) =
            S (c.point k + (t * L - c.time k) • (c.dir k).1) := by
          funext i
          rw [← key, mul_div_cancel_right₀ _ hL.ne']
        rw [heq]
        exact hinside _ h
      start_pos := fun i => by
        have h := key (c.point 0) (c.dir 0).1 0 (c.time 0) i
        rw [zero_div, zero_sub (c.time 0), ← c.start_point, hx₀] at h
        exact h.symm
      start_vel := by rw [← hv₀, c.start_dir]
      collision := fun k => ?_ }, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  have hidx : k - 1 + 1 = k := by ring
  have hlt : c.time (k - 1) < c.time k := c.strictMono_time (sub_one_lt k)
  have hflight := c.flight (k - 1)
  have hins := c.inside (k - 1) ((c.time (k - 1) + c.time k) / 2) (by linarith)
    (by rw [hidx]; linarith)
  rw [hidx] at hflight
  have hspos : 0 < (c.time k - c.time (k - 1)) / 2 / L := div_pos (by linarith) hL
  have hback : c.point k - ((c.time k - c.time (k - 1)) / 2 / L) • (L • (c.dir (k - 1)).1) =
      c.point (k - 1) +
        ((c.time (k - 1) + c.time k) / 2 - c.time (k - 1)) • (c.dir (k - 1)).1 := by
    rw [hflight, smul_smul, div_mul_cancel₀ _ hL.ne']
    module
  have h := hcoll (c.point k) (c.normal k) (L • (c.dir (k - 1)).1) (c.offset k) _ (c.on_facet k)
    hspos (by rw [hback]; exact hins)
  rw [orthApply_smul, ← c.specular k, map_smul, map_smul] at h
  exact h

/-- Conversely, a physical trajectory comes from a billiard flight chain. -/
theorem flightChain_of_trajectory (S : EuclideanVec d →ₗ[ℝ] (Fin N → ℝ)) {L : ℝ} (hL : 0 < L)
    (hinj : Function.Injective S)
    (hsector : ∀ x ∈ sector, ∃ y ∈ interior Q.carrier, S y = x)
    (hshell : ∀ v ∈ shell, ∃ w : Metric.sphere (0 : EuclideanVec d) 1, L • S w.1 = v)
    (hcoll : ∀ y w w' : EuclideanVec d, collides (S y) (S w) (S w') →
      ∃ (n : EuclideanVec d) (h : ℝ) (hf : IsAmbientFacetPoint Q y n h),
        w' = orthApply (reflOrth n hf.1) w)
    {z : BilliardPhase d} {x₀ v₀ : Fin N → ℝ} (hx₀ : S z.1 = x₀) (hv₀ : L • S z.2.1 = v₀)
    (τ : HardPointTrajectory sector shell collides x₀ v₀) :
    ∃ c : BilliardFlightChain Q z,
      (∀ k, c.time k = L * τ.time k) ∧ (∀ k, S (c.point k) = τ.pos k) ∧
      ∀ k, L • S (c.dir k).1 = τ.vel k := by
  choose dir hdir using fun k => hshell (τ.vel k) (τ.vel_mem k)
  have hpt : ∀ k, ∃ y, S y = τ.pos k := by
    intro k
    have hlt : τ.time k < τ.time (k + 1) := τ.strictMono_time (lt_add_one k)
    obtain ⟨y, -, hy⟩ := hsector _ (τ.inside k ((τ.time k + τ.time (k + 1)) / 2)
      (by linarith) (by linarith))
    refine ⟨y - ((τ.time k + τ.time (k + 1)) / 2 - τ.time k) • (L • (dir k).1), ?_⟩
    funext i
    rw [map_sub, map_smul, map_smul, hdir k, hy]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  choose point hpoint using hpt
  have key : ∀ (k : ℤ) (t : ℝ),
      S (point k + (L * t - L * τ.time k) • (dir k).1) =
        fun i => τ.pos k i + (t - τ.time k) * τ.vel k i := by
    intro k t
    funext i
    rw [← hdir k, ← hpoint k]
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hrefl : ∀ k, ∃ (n : EuclideanVec d) (h : ℝ) (hf : IsAmbientFacetPoint Q (point k) n h),
      (dir k).1 = orthApply (reflOrth n hf.1) (dir (k - 1)).1 := by
    intro k
    have h := τ.collision k
    rw [← hdir k, ← hdir (k - 1), ← hpoint k, ← map_smul, ← map_smul] at h
    obtain ⟨n, h', hf, heq⟩ := hcoll _ _ _ h
    rw [orthApply_smul] at heq
    exact ⟨n, h', hf, smul_right_injective _ hL.ne' heq⟩
  choose normal offset hfacet hspec using hrefl
  refine ⟨
    { time := fun k => L * τ.time k
      point := point
      dir := dir
      normal := normal
      offset := offset
      strictMono_time := fun a b hab => mul_lt_mul_of_pos_left (τ.strictMono_time hab) hL
      unbounded_below := fun t => by
        obtain ⟨k, hk⟩ := τ.unbounded_below (t / L)
        exact ⟨k, by rw [lt_div_iff₀ hL] at hk; linarith⟩
      unbounded_above := fun t => by
        obtain ⟨k, hk⟩ := τ.unbounded_above (t / L)
        exact ⟨k, by rw [div_lt_iff₀ hL] at hk; linarith⟩
      zero_before := mul_neg_of_pos_of_neg hL τ.zero_before
      zero_after := mul_pos hL τ.zero_after
      on_facet := hfacet
      flight := fun k => hinj (by
        rw [key k (τ.time (k + 1)), hpoint (k + 1)]
        exact funext (τ.flight k))
      inside := fun k t h1 h2 => by
        have ht : t = L * (t / L) := (mul_div_cancel₀ t hL.ne').symm
        have h1' : τ.time k < t / L := by rw [lt_div_iff₀ hL]; linarith
        have h2' : t / L < τ.time (k + 1) := by rw [div_lt_iff₀ hL]; linarith
        obtain ⟨y, hy, hSy⟩ := hsector _ (τ.inside k (t / L) h1' h2')
        rw [← key k (t / L), ← ht] at hSy
        rw [← hinj hSy]
        exact hy
      start_point := hinj (by
        have h := key 0 0
        rw [mul_zero, zero_sub (L * τ.time 0)] at h
        rw [h, hx₀]
        exact funext τ.start_pos)
      start_dir := Subtype.ext (hinj (smul_right_injective _ hL.ne' (by
        change L • S z.2.1 = L • S (dir 0).1
        rw [hv₀, hdir 0]
        exact τ.start_vel)))
      specular := hspec }, fun _ => rfl, hpoint, hdir⟩

/-- The billiard flow at time `L * t`, read in physical coordinates, is free flight from the last
    collision before `t`. -/
lemma decode_billiardFlowMap (S : EuclideanVec d →ₗ[ℝ] (Fin N → ℝ)) {L : ℝ} (hL : 0 < L)
    {z : BilliardPhase d} {x₀ v₀ : Fin N → ℝ} (c : BilliardFlightChain Q z)
    (τ : HardPointTrajectory sector shell collides x₀ v₀)
    (htime : ∀ k, c.time k = L * τ.time k) (hpos : ∀ k, S (c.point k) = τ.pos k)
    (hvel : ∀ k, L • S (c.dir k).1 = τ.vel k) (k : ℤ) (t : ℝ)
    (h1 : τ.time k ≤ t) (h2 : t < τ.time (k + 1)) :
    S (billiardFlowMap Q (L * t) z).1 = (fun i => τ.pos k i + (t - τ.time k) * τ.vel k i) ∧
      L • S (billiardFlowMap Q (L * t) z).2.1 = τ.vel k := by
  have h1' : c.time k ≤ L * t := by rw [htime]; exact mul_le_mul_of_nonneg_left h1 hL.le
  have h2' : L * t < c.time (k + 1) := by rw [htime]; exact mul_lt_mul_of_pos_left h2 hL
  rw [billiardFlowMap_eq_eval Q c, c.eval_eq_of_interval Q h1' h2']
  refine ⟨?_, hvel k⟩
  funext i
  rw [← hvel k, ← hpos k, htime k]
  simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

end Transfer

/-- An almost-sure property pulls back along a bijection to the comap measure. -/
lemma ae_comap_equiv {α β : Type*} [mβ : MeasurableSpace β] {ν : Measure β} (e : α ≃ β)
    {P : β → Prop} (h : ∀ᵐ z ∂ν, P z) :
    letI : MeasurableSpace α := MeasurableSpace.comap e mβ
    ∀ᵐ x ∂(Measure.comap e ν), P (e x) := by
  let mα : MeasurableSpace α := MeasurableSpace.comap e mβ
  obtain ⟨T, hsub, hT, hT0⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  have himg : ∀ s : Set α, MeasurableSet s → MeasurableSet (e '' s) := by
    rintro s ⟨t, ht, rfl⟩
    rwa [Set.image_preimage_eq t e.surjective]
  have hpre : MeasurableSet (e ⁻¹' T) := ⟨T, hT, rfl⟩
  have hzero : Measure.comap e ν (e ⁻¹' T) = 0 := by
    rw [Measure.comap_apply e e.injective himg ν hpre, Set.image_preimage_eq T e.surjective, hT0]
  exact ae_iff.mpr (measure_mono_null (fun x hx => hsub hx) hzero)

/-! ## Mass-weighted coordinates -/

section MassWeighted

variable {N : ℕ} (M : MassTuple N)

/-- Physical coordinates `x_k = y_k / √(m_k)` of a mass-weighted vector, as a linear map. -/
noncomputable def massDecode : EuclideanVec N →ₗ[ℝ] (Fin N → ℝ) where
  toFun := massWeightInv M
  map_add' y w := by
    funext k
    change (y k + w k) / Real.sqrt (M.m k) = y k / Real.sqrt (M.m k) + w k / Real.sqrt (M.m k)
    exact add_div _ _ _
  map_smul' a y := by
    funext k
    change (a * y k) / Real.sqrt (M.m k) = a * (y k / Real.sqrt (M.m k))
    exact mul_div_assoc _ _ _

lemma massDecode_apply (y : EuclideanVec N) (k : Fin N) : massDecode M y k = physCoord M y k := rfl

lemma massWeightMap_massDecode (y : EuclideanVec N) : massWeightMap M (massDecode M y) = y := by
  ext k
  change Real.sqrt (M.m k) * (y k / Real.sqrt (M.m k)) = y k
  exact mul_div_cancel₀ _ (Real.sqrt_pos.mpr (M.pos k)).ne'

lemma massDecode_massWeightMap (x : Fin N → ℝ) : massDecode M (massWeightMap M x) = x := by
  funext k
  change (Real.sqrt (M.m k) * x k) / Real.sqrt (M.m k) = x k
  exact mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (M.pos k)).ne'

lemma massDecode_injective : Function.Injective (massDecode M) :=
  Function.LeftInverse.injective (massWeightMap_massDecode M)

/-- A velocity law `f` intertwined by `massWeightMap` with the reflection in `n` is what the
    reflection in the outward normal `-n` does to the physical velocities. -/
lemma massDecode_reflOrth {n : EuclideanVec N} (hn : ‖n‖ = 1) (hneg : ‖-n‖ = 1)
    (f : (Fin N → ℝ) → (Fin N → ℝ))
    (hf : ∀ v, massWeightMap M (f v) = orthApply (reflOrth n hn) (massWeightMap M v))
    (w : EuclideanVec N) :
    massDecode M (orthApply (reflOrth (-n) hneg) w) = f (massDecode M w) := by
  have h := hf (massDecode M w)
  rw [massWeightMap_massDecode] at h
  rw [reflOrth_neg_simplex hn hneg, ← h, massDecode_massWeightMap]

end MassWeighted

/-! ## The gas on the interval -/

section Interval

variable {N : ℕ} (M : MassTuple N)

lemma intervalIndex_cases (i : Fin (N + 1)) :
    i = ⟨0, by omega⟩ ∨ i = ⟨N, by omega⟩ ∨
      ∃ (k : Fin N) (_ : k.val + 1 < N), i = ⟨k.val + 1, by omega⟩ := by
  by_cases h0 : i.val = 0
  · exact Or.inl (Fin.ext h0)
  by_cases hN : i.val = N
  · exact Or.inr (Or.inl (Fin.ext hN))
  · have hlt := i.isLt
    exact Or.inr (Or.inr ⟨⟨i.val - 1, by omega⟩, by simp only; omega,
      Fin.ext (by simp only; omega)⟩)

lemma outwardIntervalNormal_injective (hN : 2 ≤ N) :
    Function.Injective (outwardIntervalNormal M (by omega : 1 ≤ N)) := by
  intro i j hij
  by_contra hne
  have h1 := inner_outward_intervalFacetPoint_lt M hN i j (Ne.symm hne)
  have h2 := inner_outward_intervalFacetPoint_lt M hN j i hne
  rw [← hij, inner_outward_intervalFacetPoint_eq M hN i] at h1
  rw [hij, inner_outward_intervalFacetPoint_eq M hN j] at h2
  linarith

lemma interval_slack_left (hN : 1 ≤ N) (y : EuclideanVec N) :
    ⟪outwardIntervalNormal M hN ⟨0, by omega⟩, y⟫_ℝ < outwardIntervalRHS M hN ⟨0, by omega⟩ ↔
      0 < massDecode M y ⟨0, by omega⟩ := by
  rw [inner_outwardIntervalNormal_lt_iff]
  simp [massDecode_apply]

lemma interval_slack_right (hN : 1 ≤ N) (y : EuclideanVec N) :
    ⟪outwardIntervalNormal M hN ⟨N, by omega⟩, y⟫_ℝ < outwardIntervalRHS M hN ⟨N, by omega⟩ ↔
      massDecode M y ⟨N - 1, by omega⟩ < 1 := by
  have hne : N ≠ 0 := by omega
  rw [inner_outwardIntervalNormal_lt_iff]
  simp [massDecode_apply, hne]

lemma interval_slack_pair (hN : 1 ≤ N) (y : EuclideanVec N) (k : Fin N) (hk : k.val + 1 < N) :
    ⟪outwardIntervalNormal M hN ⟨k.val + 1, by omega⟩, y⟫_ℝ <
        outwardIntervalRHS M hN ⟨k.val + 1, by omega⟩ ↔
      massDecode M y k < massDecode M y ⟨k.val + 1, hk⟩ := by
  have hneN : k.val + 1 ≠ N := by omega
  rw [inner_outwardIntervalNormal_lt_iff]
  simp [massDecode_apply, hneN]

lemma interval_tight_left (hN : 1 ≤ N) (y : EuclideanVec N) :
    ⟪outwardIntervalNormal M hN ⟨0, by omega⟩, y⟫_ℝ = outwardIntervalRHS M hN ⟨0, by omega⟩ ↔
      massDecode M y ⟨0, by omega⟩ = 0 := by
  rw [eq_iff_le_not_lt, interval_slack_left, inner_outwardIntervalNormal_le_iff]
  simp only [↓reduceDIte, massDecode_apply, not_lt]
  exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩

lemma interval_tight_right (hN : 1 ≤ N) (y : EuclideanVec N) :
    ⟪outwardIntervalNormal M hN ⟨N, by omega⟩, y⟫_ℝ = outwardIntervalRHS M hN ⟨N, by omega⟩ ↔
      massDecode M y ⟨N - 1, by omega⟩ = 1 := by
  have hne : N ≠ 0 := by omega
  rw [eq_iff_le_not_lt, interval_slack_right, inner_outwardIntervalNormal_le_iff]
  simp only [hne, ↓reduceDIte, massDecode_apply, not_lt]
  exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩

lemma interval_tight_pair (hN : 1 ≤ N) (y : EuclideanVec N) (k : Fin N) (hk : k.val + 1 < N) :
    ⟪outwardIntervalNormal M hN ⟨k.val + 1, by omega⟩, y⟫_ℝ =
        outwardIntervalRHS M hN ⟨k.val + 1, by omega⟩ ↔
      massDecode M y k = massDecode M y ⟨k.val + 1, hk⟩ := by
  have hneN : k.val + 1 ≠ N := by omega
  have hne0 : k.val + 1 ≠ 0 := by omega
  rw [eq_iff_le_not_lt, interval_slack_pair M hN y k hk, inner_outwardIntervalNormal_le_iff]
  simp only [hne0, hneN, ↓reduceDIte, massDecode_apply, not_lt, Nat.add_sub_cancel]
  exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩

lemma interval_facetPoint_iff (hN : 2 ≤ N) (y n : EuclideanVec N) (h : ℝ) :
    IsAmbientFacetPoint (intervalPolytope M hN) y n h ↔
      ∃ i : Fin (N + 1), n = outwardIntervalNormal M (by omega) i ∧
        h = outwardIntervalRHS M (by omega) i ∧
        ⟪outwardIntervalNormal M (by omega) i, y⟫_ℝ = outwardIntervalRHS M (by omega) i ∧
        ∀ j, j ≠ i →
          ⟪outwardIntervalNormal M (by omega) j, y⟫_ℝ < outwardIntervalRHS M (by omega) j :=
  isAmbientFacetPoint_halfspaces (intervalPolytope M hN) _ _
    (norm_outwardIntervalNormal M (by omega)) (mem_intervalSimplex_iff_outward M (by omega))
    (outwardIntervalNormal_injective M hN) y n h

lemma mem_interior_intervalPolytope_iff (hN : 2 ≤ N) (y : EuclideanVec N) :
    y ∈ interior (intervalPolytope M hN).carrier ↔ massDecode M y ∈ intervalSector N := by
  change y ∈ interior (intervalSimplex M) ↔ _
  rw [interior_intervalSimplex_eq]
  rfl

/-- Reflections in the facets of the interval simplex are the physical collision laws. -/
lemma massDecode_reflect_left (hN : 2 ≤ N)
    (hnorm : ‖outwardIntervalNormal M (by omega : 1 ≤ N) ⟨0, by omega⟩‖ = 1)
    (w : EuclideanVec N) :
    massDecode M (orthApply (reflOrth _ hnorm) w) =
      elasticWallBounce ⟨0, by omega⟩ (massDecode M w) :=
  have hn : ‖intervalNormals (by omega : 1 ≤ N) M ⟨0, by omega⟩‖ = 1 := by
    rw [← norm_neg]; exact hnorm
  massDecode_reflOrth M hn hnorm _ (massWeight_intertwines_wall0 hN M hn) w

lemma massDecode_reflect_right (hN : 2 ≤ N)
    (hnorm : ‖outwardIntervalNormal M (by omega : 1 ≤ N) ⟨N, by omega⟩‖ = 1)
    (w : EuclideanVec N) :
    massDecode M (orthApply (reflOrth _ hnorm) w) =
      elasticWallBounce ⟨N - 1, by omega⟩ (massDecode M w) :=
  have hn : ‖intervalNormals (by omega : 1 ≤ N) M ⟨N, by omega⟩‖ = 1 := by
    rw [← norm_neg]; exact hnorm
  massDecode_reflOrth M hn hnorm _ (massWeight_intertwines_wall1 hN M hn) w

lemma succ_mod_eq (k : Fin N) (hk : k.val + 1 < N) :
    (⟨(k.val + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = ⟨k.val + 1, hk⟩ :=
  Fin.ext (Nat.mod_eq_of_lt hk)

lemma intervalNormals_eq_ringNormalAmbient (hN : 1 ≤ N) (k : Fin N) (hk : k.val + 1 < N) :
    intervalNormals hN M ⟨k.val + 1, by omega⟩ = ringNormalAmbient hN M k := by
  have hneN : k.val + 1 ≠ N := by omega
  simp only [intervalNormals, ringNormalAmbient, succ_mod_eq k hk, hneN, Nat.add_eq_zero_iff,
    one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]

lemma massDecode_reflect_pair (hN : 2 ≤ N) (k : Fin N) (hk : k.val + 1 < N)
    (hnorm : ‖outwardIntervalNormal M (by omega : 1 ≤ N) ⟨k.val + 1, by omega⟩‖ = 1)
    (w : EuclideanVec N) :
    massDecode M (orthApply (reflOrth _ hnorm) w) =
      elasticPairCollision M k ⟨k.val + 1, hk⟩ (massDecode M w) := by
  have heq := intervalNormals_eq_ringNormalAmbient M (by omega) k hk
  have hn : ‖intervalNormals (by omega : 1 ≤ N) M ⟨k.val + 1, by omega⟩‖ = 1 := by
    rw [← norm_neg]; exact hnorm
  have hn' : ‖ringNormalAmbient (by omega) M k‖ = 1 := by rw [← heq]; exact hn
  refine massDecode_reflOrth M hn hnorm _ (fun v => ?_) w
  have h := massWeight_intertwines_pair hN M k hn' v
  simp only [succ_mod_eq k hk] at h
  rw [h]
  congr 2
  exact heq.symm

/-- A billiard reflection of the interval simplex is a physical collision. -/
lemma intervalCollision_of_facet (hN : 2 ≤ N) (y n w : EuclideanVec N) (h s : ℝ)
    (hf : IsAmbientFacetPoint (intervalPolytope M hN) y n h) (hs : 0 < s)
    (hback : y - s • w ∈ interior (intervalPolytope M hN).carrier) :
    IntervalCollision hN M (massDecode M y) (massDecode M w)
      (massDecode M (orthApply (reflOrth n hf.1) w)) := by
  have hb := (mem_interior_intervalPolytope_iff M hN _).mp hback
  rw [map_sub, map_smul] at hb
  obtain ⟨hb0, hb1, hbs⟩ := hb
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hb0 hb1 hbs
  obtain ⟨i, rfl, rfl, hi, hlt⟩ := (interval_facetPoint_iff M hN y n h).mp hf
  rcases intervalIndex_cases i with rfl | rfl | ⟨j, hj, rfl⟩
  · have hc := (interval_tight_left M (by omega) y).mp hi
    refine .leftWall hc (fun k hk => (interval_slack_pair M (by omega) y k hk).mp (hlt _ ?_))
      ((interval_slack_right M (by omega) y).mp (hlt _ ?_)) ?_
      (massDecode_reflect_left M hN hf.1 w)
    · simp [Fin.ext_iff]
    · simp only [ne_eq, Fin.ext_iff]; omega
    · have h0 := hb0 ⟨0, by omega⟩
      rw [hc] at h0
      by_contra hv
      push Not at hv
      nlinarith [mul_nonneg hs.le hv]
  · have hc := (interval_tight_right M (by omega) y).mp hi
    refine .rightWall hc ((interval_slack_left M (by omega) y).mp (hlt _ ?_))
      (fun k hk => (interval_slack_pair M (by omega) y k hk).mp (hlt _ ?_)) ?_
      (massDecode_reflect_right M hN hf.1 w)
    · simp only [ne_eq, Fin.ext_iff]; omega
    · simp only [ne_eq, Fin.ext_iff]; omega
    · have h1 := hb1 ⟨N - 1, by omega⟩
      rw [hc] at h1
      by_contra hv
      push Not at hv
      nlinarith [mul_nonneg hs.le (neg_nonneg.mpr hv)]
  · have hc := (interval_tight_pair M (by omega) y j hj).mp hi
    refine .pair j hj hc ((interval_slack_left M (by omega) y).mp (hlt _ ?_))
      (fun k hk hkj => (interval_slack_pair M (by omega) y k hk).mp (hlt _ ?_))
      ((interval_slack_right M (by omega) y).mp (hlt _ ?_)) ?_
      (massDecode_reflect_pair M hN j hj hf.1 w)
    · simp [Fin.ext_iff]
    · simp only [ne_eq, Fin.ext_iff] at hkj ⊢; omega
    · simp only [ne_eq, Fin.ext_iff]; omega
    · have hg := hbs j hj
      rw [hc] at hg
      by_contra hv
      push Not at hv
      nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hv)]

/-- A physical collision on the interval is a billiard reflection of the interval simplex. -/
lemma facet_of_intervalCollision (hN : 2 ≤ N) (y w w' : EuclideanVec N)
    (hcol : IntervalCollision hN M (massDecode M y) (massDecode M w) (massDecode M w')) :
    ∃ (n : EuclideanVec N) (h : ℝ) (hf : IsAmbientFacetPoint (intervalPolytope M hN) y n h),
      w' = orthApply (reflOrth n hf.1) w := by
  rcases hcol with ⟨hc, hg, hr, -, hlaw⟩ | ⟨hc, hl, hg, -, hlaw⟩ | ⟨j, hj, hc, hl, hg, hr, -, hlaw⟩
  · have hf := (interval_facetPoint_iff M hN y _ _).mpr ⟨⟨0, by omega⟩, rfl, rfl,
      (interval_tight_left M (by omega) y).mpr hc, fun i hi => by
        rcases intervalIndex_cases i with rfl | rfl | ⟨k, hk, rfl⟩
        · exact absurd rfl hi
        · exact (interval_slack_right M (by omega) y).mpr hr
        · exact (interval_slack_pair M (by omega) y k hk).mpr (hg k hk)⟩
    exact ⟨_, _, hf, massDecode_injective M
      (hlaw.trans (massDecode_reflect_left M hN hf.1 w).symm)⟩
  · have hf := (interval_facetPoint_iff M hN y _ _).mpr ⟨⟨N, by omega⟩, rfl, rfl,
      (interval_tight_right M (by omega) y).mpr hc, fun i hi => by
        rcases intervalIndex_cases i with rfl | rfl | ⟨k, hk, rfl⟩
        · exact (interval_slack_left M (by omega) y).mpr hl
        · exact absurd rfl hi
        · exact (interval_slack_pair M (by omega) y k hk).mpr (hg k hk)⟩
    exact ⟨_, _, hf, massDecode_injective M
      (hlaw.trans (massDecode_reflect_right M hN hf.1 w).symm)⟩
  · have hf := (interval_facetPoint_iff M hN y _ _).mpr ⟨⟨j.val + 1, by omega⟩, rfl, rfl,
      (interval_tight_pair M (by omega) y j hj).mpr hc, fun i hi => by
        rcases intervalIndex_cases i with rfl | rfl | ⟨k, hk, rfl⟩
        · exact (interval_slack_left M (by omega) y).mpr hl
        · exact (interval_slack_right M (by omega) y).mpr hr
        · exact (interval_slack_pair M (by omega) y k hk).mpr
            (hg k hk fun hkj => hi (by subst hkj; rfl))⟩
    exact ⟨_, _, hf, massDecode_injective M
      (hlaw.trans (massDecode_reflect_pair M hN j hj hf.1 w).symm)⟩

lemma intervalGas_decode {E : ℝ} (hE : 0 < E) (p : (Fin N → ℝ) × PhysicalEnergyShell M E) :
    massDecode M (intervalGasToBilliardEquiv M hE p).1 = p.1 ∧
      Real.sqrt (2 * E) • massDecode M (intervalGasToBilliardEquiv M hE p).2.1 = p.2.1 := by
  have h := (intervalGasToBilliardEquiv M hE).symm_apply_apply p
  exact ⟨congrArg Prod.fst h, congrArg (fun q => q.2.1) h⟩

lemma interval_flightChain_of_trajectory (hN : 2 ≤ N) {E : ℝ} (hE : 0 < E)
    (p : (Fin N → ℝ) × PhysicalEnergyShell M E)
    (τ : IntervalGasTrajectory hN M E p.1 p.2.1) :
    ∃ c : BilliardFlightChain (intervalPolytope M hN) (intervalGasToBilliardEquiv M hE p),
      (∀ k, c.time k = Real.sqrt (2 * E) * τ.time k) ∧
      (∀ k, massDecode M (c.point k) = τ.pos k) ∧
      ∀ k, Real.sqrt (2 * E) • massDecode M (c.dir k).1 = τ.vel k := by
  refine flightChain_of_trajectory (massDecode M) (Real.sqrt_pos.mpr (by linarith))
    (massDecode_injective M) (fun x hx => ⟨massWeightMap M x, ?_, massDecode_massWeightMap M x⟩)
    (fun v hv => ⟨(intervalGasToBilliardEquiv M hE (0, ⟨v, hv⟩)).2,
      (intervalGas_decode M hE (0, ⟨v, hv⟩)).2⟩)
    (facet_of_intervalCollision M hN) (intervalGas_decode M hE p).1 (intervalGas_decode M hE p).2 τ
  rw [mem_interior_intervalPolytope_iff, massDecode_massWeightMap]
  exact hx

/-- **The interval gas flow is the physical evolution.**  If the mass-weighted image of the
    initial datum `p` has a complete nonsingular billiard flight chain, then the gas has a complete
    physical trajectory `τ` through `p` at energy `E`, with free flight between collisions and with
    the elastic pair and wall laws at the collisions, and `intervalGasFlowMap` follows `τ`. -/
theorem intervalGasFlowMap_physical (hN : 2 ≤ N) {E : ℝ} (hE : 0 < E)
    (p : (Fin N → ℝ) × PhysicalEnergyShell M E)
    (c : BilliardFlightChain (intervalPolytope M hN) (intervalGasToBilliardEquiv M hE p)) :
    ∃ τ : IntervalGasTrajectory hN M E p.1 p.2.1,
      (∀ k, τ.time k = c.time k / Real.sqrt (2 * E)) ∧
      ∀ (k : ℤ) (t : ℝ), τ.time k ≤ t → t < τ.time (k + 1) →
        (intervalGasFlowMap hN M hE t p).1 = (fun i => τ.pos k i + (t - τ.time k) * τ.vel k i) ∧
        (intervalGasFlowMap hN M hE t p).2.1 = τ.vel k := by
  have hL : 0 < Real.sqrt (2 * E) := Real.sqrt_pos.mpr (by linarith)
  obtain ⟨τ, htime, hpos, hvel⟩ := trajectory_of_flightChain
    (sector := intervalSector N) (shell := intervalVelocityShell M E)
    (collides := IntervalCollision hN M) (massDecode M) hL
    (fun y hy => (mem_interior_intervalPolytope_iff M hN y).mp hy)
    (fun w => ((intervalGasToBilliardEquiv M hE).symm (0, w)).2.2)
    (intervalCollision_of_facet M hN) (intervalGas_decode M hE p).1 (intervalGas_decode M hE p).2 c
  exact ⟨τ, htime, decode_billiardFlowMap (massDecode M) hL c τ
    (fun k => by rw [htime, mul_div_cancel₀ _ hL.ne']) (fun k => (hpos k).symm)
    (fun k => (hvel k).symm)⟩

/-- The interval gas flow follows every physical trajectory. -/
theorem intervalGasFlowMap_eq_of_trajectory (hN : 2 ≤ N) {E : ℝ} (hE : 0 < E)
    (p : (Fin N → ℝ) × PhysicalEnergyShell M E)
    (τ : IntervalGasTrajectory hN M E p.1 p.2.1) (k : ℤ) (t : ℝ)
    (h1 : τ.time k ≤ t) (h2 : t < τ.time (k + 1)) :
    (intervalGasFlowMap hN M hE t p).1 = (fun i => τ.pos k i + (t - τ.time k) * τ.vel k i) ∧
      (intervalGasFlowMap hN M hE t p).2.1 = τ.vel k := by
  obtain ⟨c, htime, hpos, hvel⟩ := interval_flightChain_of_trajectory M hN hE p τ
  exact decode_billiardFlowMap (massDecode M) (Real.sqrt_pos.mpr (by linarith)) c τ
    htime hpos hvel k t h1 h2

/-- The physical trajectory through an initial datum is unique. -/
theorem intervalGasTrajectory_unique (hN : 2 ≤ N) {E : ℝ} (hE : 0 < E)
    (p : (Fin N → ℝ) × PhysicalEnergyShell M E)
    (τ₁ τ₂ : IntervalGasTrajectory hN M E p.1 p.2.1) :
    τ₁.time = τ₂.time ∧ τ₁.pos = τ₂.pos ∧ τ₁.vel = τ₂.vel := by
  have hL : Real.sqrt (2 * E) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  obtain ⟨c₁, ht₁, hp₁, hv₁⟩ := interval_flightChain_of_trajectory M hN hE p τ₁
  obtain ⟨c₂, ht₂, hp₂, hv₂⟩ := interval_flightChain_of_trajectory M hN hE p τ₂
  obtain ⟨ht, hp, hv⟩ := BilliardFlightChain.unique _ c₁ c₂
  refine ⟨funext fun k => mul_left_cancel₀ hL ?_, funext fun k => ?_, funext fun k => ?_⟩
  · rw [← ht₁, ← ht₂, ht]
  · rw [← hp₁, ← hp₂, hp]
  · rw [← hv₁, ← hv₂, hv]

/-- The regular initial data of the billiard are exactly the initial data of complete physical
    trajectories. -/
theorem intervalGas_regular_iff (hN : 2 ≤ N) {E : ℝ} (hE : 0 < E)
    (p : (Fin N → ℝ) × PhysicalEnergyShell M E) :
    intervalGasToBilliardEquiv M hE p ∈ RegularBilliardSet (intervalPolytope M hN) ↔
      Nonempty (IntervalGasTrajectory hN M E p.1 p.2.1) := by
  constructor
  · rintro ⟨c⟩
    obtain ⟨τ, -⟩ := intervalGasFlowMap_physical M hN hE p c
    exact ⟨τ⟩
  · rintro ⟨τ⟩
    obtain ⟨c, -⟩ := interval_flightChain_of_trajectory M hN hE p τ
    exact ⟨c⟩

/-- If almost every phase point of the billiard is regular, then for almost every initial datum of
    the interval gas the defined flow map is a complete physical trajectory. -/
theorem intervalGas_ae_physical (hN : 2 ≤ N) {E : ℝ} (hE : 0 < E)
    (hreg : ∀ᵐ z ∂(billiardMeasure (intervalPolytope M hN)),
      z ∈ RegularBilliardSet (intervalPolytope M hN)) :
    letI : MeasurableSpace ((Fin N → ℝ) × PhysicalEnergyShell M E) :=
      intervalGasMeasurableSpace M hE
    ∀ᵐ p ∂(intervalGasMeasure hN M hE),
      ∃ τ : IntervalGasTrajectory hN M E p.1 p.2.1,
        ∀ (k : ℤ) (t : ℝ), τ.time k ≤ t → t < τ.time (k + 1) →
          (intervalGasFlowMap hN M hE t p).1 =
            (fun i => τ.pos k i + (t - τ.time k) * τ.vel k i) ∧
          (intervalGasFlowMap hN M hE t p).2.1 = τ.vel k := by
  let mα : MeasurableSpace ((Fin N → ℝ) × PhysicalEnergyShell M E) :=
    intervalGasMeasurableSpace M hE
  have h := ae_comap_equiv (intervalGasToBilliardEquiv M hE) hreg
  refine Filter.Eventually.mono h fun p hp => ?_
  obtain ⟨c⟩ := hp
  obtain ⟨τ, -, hflow⟩ := intervalGasFlowMap_physical M hN hE p c
  exact ⟨τ, hflow⟩

end Interval

/-! ## The gas on the ring -/

section Ring

variable {N : ℕ} (M : MassTuple N)

/-- Physical lifted coordinates of a point of `ℝ^{N-1}` seen in the relative hyperplane. -/
noncomputable def ringDecode (hN : 1 ≤ N) : EuclideanVec (N - 1) →ₗ[ℝ] (Fin N → ℝ) :=
  (massDecode M).comp
    ((RelativeHyperplane M).subtype.comp (ringHyperplaneEquiv M hN).toLinearEquiv.toLinearMap)

lemma ringDecode_eq (hN : 1 ≤ N) (y : EuclideanVec (N - 1)) :
    ringDecode M hN y = massDecode M (ringHyperplaneEquiv M hN y).1 := rfl

lemma ringDecode_injective (hN : 1 ≤ N) : Function.Injective (ringDecode M hN) := fun _ _ h =>
  (ringHyperplaneEquiv M hN).injective (Subtype.ext (massDecode_injective M h))

/-- The relative hyperplane is the centre-of-mass gauge. -/
lemma mem_relativeHyperplane_iff_gauge (y : EuclideanVec N) :
    y ∈ RelativeHyperplane M ↔ ∑ k : Fin N, M.m k * massDecode M y k = 0 := by
  have hterm : ∀ k : Fin N, M.m k * massDecode M y k = y k * Real.sqrt (M.m k) := by
    intro k
    change M.m k * (y k / Real.sqrt (M.m k)) = y k * Real.sqrt (M.m k)
    have hpos : Real.sqrt (M.m k) ≠ 0 := (Real.sqrt_pos.mpr (M.pos k)).ne'
    rw [mul_div_assoc', div_eq_iff hpos, mul_assoc, Real.mul_self_sqrt (M.pos k).le, mul_comm]
  have hinner : ⟪WithLp.toLp 2 (fun k : Fin N => Real.sqrt (M.m k)), y⟫_ℝ =
      ∑ k : Fin N, M.m k * massDecode M y k := by
    simp only [hterm, PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real]
  unfold RelativeHyperplane
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, hinner]

lemma ringDecode_gauge (hN : 1 ≤ N) (y : EuclideanVec (N - 1)) :
    ∑ k : Fin N, M.m k * ringDecode M hN y k = 0 :=
  (mem_relativeHyperplane_iff_gauge M _).mp (ringHyperplaneEquiv M hN y).2

lemma exists_ringDecode_eq (hN : 1 ≤ N) (x : Fin N → ℝ) (hx : ∑ k : Fin N, M.m k * x k = 0) :
    ∃ y, ringDecode M hN y = x := by
  have hmem : massWeightMap M x ∈ RelativeHyperplane M := by
    rw [mem_relativeHyperplane_iff_gauge, massDecode_massWeightMap]
    exact hx
  refine ⟨(ringHyperplaneEquiv M hN).symm ⟨massWeightMap M x, hmem⟩, ?_⟩
  rw [ringDecode_eq, LinearIsometryEquiv.apply_symm_apply, massDecode_massWeightMap]

/-- Cyclic successor of a particle. -/
def ringNext (hN : 2 ≤ N) (k : Fin N) : Fin N := ⟨(k.val + 1) % N, Nat.mod_lt _ (by omega)⟩

lemma ringNext_of_lt (hN : 2 ≤ N) (k : Fin N) (hk : k.val + 1 < N) :
    ringNext hN k = ⟨k.val + 1, hk⟩ := succ_mod_eq k hk

lemma ringNext_last (hN : 2 ≤ N) : ringNext hN ⟨N - 1, by omega⟩ = ⟨0, by omega⟩ :=
  Fin.ext (by simp only [ringNext, Nat.sub_add_cancel (by omega : 1 ≤ N), Nat.mod_self])

/-- Gap between particle `k` and its cyclic successor on the ring of length `1`. -/
noncomputable def ringGap (hN : 2 ≤ N) (x : Fin N → ℝ) (k : Fin N) : ℝ :=
  x (ringNext hN k) - x k + if k.val + 1 < N then 0 else 1

lemma ringGap_of_lt (hN : 2 ≤ N) (x : Fin N → ℝ) (k : Fin N) (hk : k.val + 1 < N) :
    ringGap hN x k = x ⟨k.val + 1, hk⟩ - x k := by
  rw [ringGap, ringNext_of_lt hN k hk, ite_eq_left hk, add_zero]

lemma ringGap_last (hN : 2 ≤ N) (x : Fin N → ℝ) :
    ringGap hN x ⟨N - 1, by omega⟩ = x ⟨0, by omega⟩ - x ⟨N - 1, by omega⟩ + 1 := by
  rw [ringGap, ringNext_last hN, ite_eq_right (by simp only; omega)]

lemma ringIndex_cases (hN : 2 ≤ N) (k : Fin N) :
    k.val + 1 < N ∨ k = ⟨N - 1, by omega⟩ := by
  by_cases hk : k.val + 1 < N
  · exact Or.inl hk
  · exact Or.inr (Fin.ext (by simp only; omega))

/-- Outward unit normal of the facet where particle `k` meets its cyclic successor. -/
noncomputable def ringOutward (hN : 2 ≤ N) (k : Fin N) : EuclideanVec (N - 1) :=
  -(ringNormalReduced M hN k)

noncomputable def ringCoef (hN : 2 ≤ N) (k : Fin N) : ℝ :=
  Real.sqrt (M.m k) * Real.sqrt (M.m (ringNext hN k)) /
    Real.sqrt (M.m k + M.m (ringNext hN k))

lemma ringCoef_pos (hN : 2 ≤ N) (k : Fin N) : 0 < ringCoef M hN k :=
  div_pos (mul_pos (Real.sqrt_pos.mpr (M.pos _)) (Real.sqrt_pos.mpr (M.pos _)))
    (Real.sqrt_pos.mpr (add_pos (M.pos _) (M.pos _)))

noncomputable def ringOffset (hN : 2 ≤ N) (k : Fin N) : ℝ :=
  if k.val + 1 < N then 0 else ringCoef M hN k

/-- The billiard constraint of index `k` is a positive multiple of the physical gap `k`. -/
lemma ringOffset_sub_inner (hN : 2 ≤ N) (y : EuclideanVec (N - 1)) (k : Fin N) :
    ringOffset M hN k - ⟪ringOutward M hN k, y⟫_ℝ =
      ringCoef M hN k * ringGap hN (ringDecode M (by omega) y) k := by
  have heq : ⟪ringOutward M hN k, y⟫_ℝ =
      -⟪ringNormalAmbient (by omega) M k, (ringHyperplaneEquiv M (by omega) y).1⟫_ℝ := by
    rw [← (ringHyperplaneEquiv M (by omega : 1 ≤ N)).inner_map_map, ringOutward, ringNormalReduced,
      map_neg, LinearIsometryEquiv.apply_symm_apply, inner_neg_left]
    rfl
  have hinner : ⟪ringNormalAmbient (by omega) M k, (ringHyperplaneEquiv M (by omega) y).1⟫_ℝ =
      (Real.sqrt (M.m k + M.m (ringNext hN k)))⁻¹ *
        (-Real.sqrt (M.m (ringNext hN k)) * (ringHyperplaneEquiv M (by omega) y).1 k +
          Real.sqrt (M.m k) * (ringHyperplaneEquiv M (by omega) y).1 (ringNext hN k)) := by
    simp only [ringNormalAmbient, inner_smul_left, inner_add_left, RCLike.conj_to_real,
      inner_stdBasisVec_right_simplex]
    rfl
  have hcoef : ringCoef M hN k *
      (ringDecode M (by omega) y (ringNext hN k) - ringDecode M (by omega) y k) =
      ⟪ringNormalAmbient (by omega) M k, (ringHyperplaneEquiv M (by omega) y).1⟫_ℝ := by
    rw [hinner]
    simp only [ringDecode_eq, massDecode_apply, physCoord, ringCoef]
    have h1 : Real.sqrt (M.m k) ≠ 0 := (Real.sqrt_pos.mpr (M.pos _)).ne'
    have h2 : Real.sqrt (M.m (ringNext hN k)) ≠ 0 := (Real.sqrt_pos.mpr (M.pos _)).ne'
    have h3 : Real.sqrt (M.m k + M.m (ringNext hN k)) ≠ 0 :=
      (Real.sqrt_pos.mpr (add_pos (M.pos _) (M.pos _))).ne'
    field_simp
    ring
  rw [heq, sub_neg_eq_add, ← hcoef, ringGap, ringOffset]
  split_ifs <;> ring

lemma ring_slack_iff (hN : 2 ≤ N) (y : EuclideanVec (N - 1)) (k : Fin N) :
    ⟪ringOutward M hN k, y⟫_ℝ < ringOffset M hN k ↔
      0 < ringGap hN (ringDecode M (by omega) y) k := by
  rw [← sub_pos, ringOffset_sub_inner, mul_pos_iff_of_pos_left (ringCoef_pos M hN k)]

lemma ring_le_iff (hN : 2 ≤ N) (y : EuclideanVec (N - 1)) (k : Fin N) :
    ⟪ringOutward M hN k, y⟫_ℝ ≤ ringOffset M hN k ↔
      0 ≤ ringGap hN (ringDecode M (by omega) y) k := by
  rw [← sub_nonneg, ringOffset_sub_inner, mul_nonneg_iff_of_pos_left (ringCoef_pos M hN k)]

lemma ring_tight_iff (hN : 2 ≤ N) (y : EuclideanVec (N - 1)) (k : Fin N) :
    ⟪ringOutward M hN k, y⟫_ℝ = ringOffset M hN k ↔
      ringGap hN (ringDecode M (by omega) y) k = 0 := by
  rw [eq_comm, ← sub_eq_zero, ringOffset_sub_inner, mul_eq_zero,
    or_iff_right (ringCoef_pos M hN k).ne']

lemma mem_ringPolytope_iff (hN : 3 ≤ N) (y : EuclideanVec (N - 1)) :
    y ∈ (ringPolytope M hN).carrier ↔
      ∀ k : Fin N, ⟪ringOutward M (by omega) k, y⟫_ℝ ≤ ringOffset M (by omega) k := by
  simp only [ring_le_iff]
  constructor
  · rintro ⟨hsteps, hclose⟩ k
    rcases ringIndex_cases (by omega) k with hk | rfl
    · rw [ringGap_of_lt _ _ k hk]
      exact sub_nonneg.mpr (hsteps k hk)
    · rw [ringGap_last]
      have h : ringDecode M (by omega) y ⟨N - 1, by omega⟩ ≤
          ringDecode M (by omega) y ⟨0, by omega⟩ + 1 := hclose
      linarith
  · intro hall
    refine ⟨fun k hk => ?_, ?_⟩
    · have h := hall k
      rw [ringGap_of_lt _ _ k hk] at h
      exact sub_nonneg.mp h
    · have h := hall ⟨N - 1, by omega⟩
      rw [ringGap_last] at h
      change ringDecode M (by omega) y ⟨N - 1, by omega⟩ ≤
        ringDecode M (by omega) y ⟨0, by omega⟩ + 1
      linarith

lemma norm_ringOutward (hN : 3 ≤ N) (k : Fin N) : ‖ringOutward M (by omega) k‖ = 1 :=
  ((isAmbientFacetNormal_ringPolytope M hN _).mpr ⟨k, rfl⟩).1

lemma norm_ringNormalAmbient_eq_one (hN : 3 ≤ N) (k : Fin N) :
    ‖ringNormalAmbient (by omega) M k‖ = 1 := by
  have h := norm_ringOutward M hN k
  rw [ringOutward, norm_neg, ringNormalReduced, LinearIsometryEquiv.norm_map] at h
  exact h

lemma ringNormalAmbient_coord_neg_iff (hN : 2 ≤ N) (k i : Fin N) :
    ringNormalAmbient (by omega) M k i < 0 ↔ i = k := by
  have hpos : 0 < (Real.sqrt (M.m k + M.m (ringNext hN k)))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr (add_pos (M.pos _) (M.pos _)))
  have hk : 0 < Real.sqrt (M.m k) := Real.sqrt_pos.mpr (M.pos _)
  have hk1 : 0 < Real.sqrt (M.m (ringNext hN k)) := Real.sqrt_pos.mpr (M.pos _)
  have hne : k ≠ ringNext hN k := by
    rcases ringIndex_cases hN k with h | h
    · rw [ringNext_of_lt hN k h]
      simp [Fin.ext_iff]
    · rw [h, ringNext_last hN]
      simp only [ne_eq, Fin.ext_iff]
      omega
  have hcoord : ringNormalAmbient (by omega) M k i =
      (Real.sqrt (M.m k + M.m (ringNext hN k)))⁻¹ *
        (-Real.sqrt (M.m (ringNext hN k)) * (if i = k then 1 else 0) +
          Real.sqrt (M.m k) * (if i = ringNext hN k then 1 else 0)) := by
    simp only [ringNormalAmbient, stdBasisVec, EuclideanSpace.single, PiLp.smul_apply,
      PiLp.add_apply, smul_eq_mul, PiLp.single_apply]
    rfl
  rw [hcoord]
  by_cases hik : i = k
  · subst hik
    simp only [↓reduceIte, hne, mul_one, mul_zero, add_zero, iff_true]
    exact mul_neg_of_pos_of_neg hpos (neg_neg_of_pos hk1)
  · simp only [hik, ↓reduceIte, mul_zero, zero_add, iff_false, not_lt]
    split_ifs <;> positivity

lemma ringOutward_injective (hN : 2 ≤ N) : Function.Injective (ringOutward M hN) := by
  intro j k hjk
  have h := (ringHyperplaneEquiv M (by omega)).symm.injective (neg_injective hjk)
  have h' : ringNormalAmbient (by omega) M j = ringNormalAmbient (by omega) M k :=
    congrArg Subtype.val h
  have hneg := (ringNormalAmbient_coord_neg_iff M hN j j).mpr rfl
  rw [h'] at hneg
  exact (ringNormalAmbient_coord_neg_iff M hN k j).mp hneg

lemma ring_facetPoint_iff (hN : 3 ≤ N) (y n : EuclideanVec (N - 1)) (h : ℝ) :
    IsAmbientFacetPoint (ringPolytope M hN) y n h ↔
      ∃ i : Fin N, n = ringOutward M (by omega) i ∧ h = ringOffset M (by omega) i ∧
        ⟪ringOutward M (by omega) i, y⟫_ℝ = ringOffset M (by omega) i ∧
        ∀ j, j ≠ i → ⟪ringOutward M (by omega) j, y⟫_ℝ < ringOffset M (by omega) j :=
  isAmbientFacetPoint_halfspaces (ringPolytope M hN) _ _ (norm_ringOutward M hN)
    (mem_ringPolytope_iff M hN) (ringOutward_injective M (by omega)) y n h

lemma mem_interior_ringPolytope_iff (hN : 3 ≤ N) (y : EuclideanVec (N - 1)) :
    y ∈ interior (ringPolytope M hN).carrier ↔
      ringDecode M (by omega) y ∈ ringSector (by omega) M := by
  rw [mem_interior_halfspaces (ringPolytope M hN) _ _ (norm_ringOutward M hN)
    (mem_ringPolytope_iff M hN)]
  simp only [ring_slack_iff]
  constructor
  · intro hall
    refine ⟨ringDecode_gauge M _ y, fun k hk => ?_, ?_⟩
    · have h := hall k
      rw [ringGap_of_lt _ _ k hk] at h
      exact sub_pos.mp h
    · have h := hall ⟨N - 1, by omega⟩
      rw [ringGap_last] at h
      linarith
  · rintro ⟨-, hsteps, hclose⟩ k
    rcases ringIndex_cases (by omega) k with hk | rfl
    · rw [ringGap_of_lt _ _ k hk]
      exact sub_pos.mpr (hsteps k hk)
    · rw [ringGap_last]
      linarith

/-- Reflections in the facets of the ring simplex are the physical pair collisions. -/
lemma ringDecode_reflect (hN : 3 ≤ N) (k : Fin N)
    (hnorm : ‖ringOutward M (by omega : 2 ≤ N) k‖ = 1) (w : EuclideanVec (N - 1)) :
    ringDecode M (by omega) (orthApply (reflOrth _ hnorm) w) =
      elasticPairCollision M k (ringNext (by omega) k) (ringDecode M (by omega) w) := by
  have hn := norm_ringNormalAmbient_eq_one M hN k
  have hneg : ‖-(ringNormalAmbient (by omega) M k)‖ = 1 := by rw [norm_neg]; exact hn
  have he : (ringHyperplaneEquiv M (by omega) (ringOutward M (by omega : 2 ≤ N) k)).1 =
      -(ringNormalAmbient (by omega) M k) := by
    rw [ringOutward, ringNormalReduced, map_neg, LinearIsometryEquiv.apply_symm_apply]
    rfl
  have hinner : ⟪ringOutward M (by omega : 2 ≤ N) k, w⟫_ℝ =
      ⟪-(ringNormalAmbient (by omega) M k), (ringHyperplaneEquiv M (by omega) w).1⟫_ℝ := by
    rw [← he, ← (ringHyperplaneEquiv M (by omega : 1 ≤ N)).inner_map_map]
    rfl
  have hrefl : (ringHyperplaneEquiv M (by omega) (orthApply (reflOrth _ hnorm) w)).1 =
      orthApply (reflOrth _ hneg) (ringHyperplaneEquiv M (by omega) w).1 := by
    rw [reflOrth_apply, reflOrth_apply, map_sub, map_smul, hinner]
    change (ringHyperplaneEquiv M (by omega) w).1 -
      _ • (ringHyperplaneEquiv M (by omega) (ringOutward M (by omega : 2 ≤ N) k)).1 = _
    rw [he]
  rw [ringDecode_eq, hrefl]
  exact massDecode_reflOrth M hn hneg _
    (massWeight_intertwines_pair (by omega) M k hn) (ringHyperplaneEquiv M (by omega) w).1

/-- A billiard reflection of the ring simplex is a physical collision. -/
lemma ringCollision_of_facet (hN : 3 ≤ N) (y n w : EuclideanVec (N - 1)) (h s : ℝ)
    (hf : IsAmbientFacetPoint (ringPolytope M hN) y n h) (hs : 0 < s)
    (hback : y - s • w ∈ interior (ringPolytope M hN).carrier) :
    RingCollision (by omega) M (ringDecode M (by omega) y) (ringDecode M (by omega) w)
      (ringDecode M (by omega) (orthApply (reflOrth n hf.1) w)) := by
  have hb := (mem_interior_ringPolytope_iff M hN _).mp hback
  rw [map_sub, map_smul] at hb
  obtain ⟨-, hbs, hbc⟩ := hb
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hbs hbc
  obtain ⟨j, rfl, rfl, hi, hlt⟩ := (ring_facetPoint_iff M hN y n h).mp hf
  have hc := (ring_tight_iff M (by omega) y j).mp hi
  have hlaw := ringDecode_reflect M hN j hf.1 w
  have hgaps : ∀ (k : Fin N) (hk : k.val + 1 < N), k ≠ j →
      ringDecode M (by omega) y k < ringDecode M (by omega) y ⟨k.val + 1, hk⟩ := by
    intro k hk hkj
    have hg := (ring_slack_iff M (by omega) y k).mp (hlt k hkj)
    rw [ringGap_of_lt _ _ k hk] at hg
    exact sub_pos.mp hg
  rcases ringIndex_cases (by omega) j with hj | rfl
  · rw [ringGap_of_lt _ _ j hj] at hc
    rw [ringNext_of_lt _ j hj] at hlaw
    have hc' := (sub_eq_zero.mp hc).symm
    refine .pair j hj hc' hgaps ?_ ?_ hlaw
    · have hg := (ring_slack_iff M (by omega) y ⟨N - 1, by omega⟩).mp
        (hlt _ (by simp only [ne_eq, Fin.ext_iff]; omega))
      rw [ringGap_last] at hg
      linarith
    · have hg := hbs j hj
      rw [hc'] at hg
      by_contra hv
      push Not at hv
      nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hv)]
  · rw [ringGap_last] at hc
    rw [ringNext_last] at hlaw
    refine .lastFirst (by linarith) (fun k hk => hgaps k hk ?_) ?_ hlaw
    · simp only [ne_eq, Fin.ext_iff]; omega
    · by_contra hv
      push Not at hv
      nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hv)]

/-- A physical collision on the ring is a billiard reflection of the ring simplex. -/
lemma facet_of_ringCollision (hN : 3 ≤ N) (y w w' : EuclideanVec (N - 1))
    (hcol : RingCollision (by omega) M (ringDecode M (by omega) y) (ringDecode M (by omega) w)
      (ringDecode M (by omega) w')) :
    ∃ (n : EuclideanVec (N - 1)) (h : ℝ) (hf : IsAmbientFacetPoint (ringPolytope M hN) y n h),
      w' = orthApply (reflOrth n hf.1) w := by
  rcases hcol with ⟨j, hj, hc, hg, hcl, -, hlaw⟩ | ⟨hc, hg, -, hlaw⟩
  · have hf := (ring_facetPoint_iff M hN y _ _).mpr ⟨j, rfl, rfl,
      (ring_tight_iff M (by omega) y j).mpr (by
        rw [ringGap_of_lt _ _ j hj, hc, sub_self]), fun k hk => by
        rw [ring_slack_iff]
        rcases ringIndex_cases (by omega) k with hk1 | rfl
        · rw [ringGap_of_lt _ _ k hk1]
          exact sub_pos.mpr (hg k hk1 hk)
        · rw [ringGap_last]
          linarith⟩
    have hr := ringDecode_reflect M hN j hf.1 w
    rw [ringNext_of_lt _ j hj] at hr
    exact ⟨_, _, hf, ringDecode_injective M _ (hlaw.trans hr.symm)⟩
  · have hf := (ring_facetPoint_iff M hN y _ _).mpr ⟨⟨N - 1, by omega⟩, rfl, rfl,
      (ring_tight_iff M (by omega) y _).mpr (by rw [ringGap_last]; linarith), fun k hk => by
        rw [ring_slack_iff]
        rcases ringIndex_cases (by omega) k with hk1 | hk1
        · rw [ringGap_of_lt _ _ k hk1]
          exact sub_pos.mpr (hg k hk1)
        · exact absurd hk1 hk⟩
    have hr := ringDecode_reflect M hN _ hf.1 w
    rw [ringNext_last] at hr
    exact ⟨_, _, hf, ringDecode_injective M _ (hlaw.trans hr.symm)⟩

lemma ringGas_decode (hN : 2 ≤ N) {E : ℝ} (hE : 0 < E)
    (p : RingPositionGauge M × RingVelocityShell M E) :
    ringDecode M (by omega) (ringGasToBilliardEquiv hN M hE p).1 = p.1.1 ∧
      Real.sqrt (2 * E) • ringDecode M (by omega) (ringGasToBilliardEquiv hN M hE p).2.1 =
        p.2.1 := by
  have h := (ringGasToBilliardEquiv hN M hE).symm_apply_apply p
  exact ⟨congrArg (fun q => q.1.1) h, congrArg (fun q => q.2.1) h⟩

lemma ring_flightChain_of_trajectory (hN : 3 ≤ N) {E : ℝ} (hE : 0 < E)
    (p : RingPositionGauge M × RingVelocityShell M E)
    (τ : RingGasTrajectory (by omega) M E p.1.1 p.2.1) :
    ∃ c : BilliardFlightChain (ringPolytope M hN) (ringGasToBilliardEquiv (by omega) M hE p),
      (∀ k, c.time k = Real.sqrt (2 * E) * τ.time k) ∧
      (∀ k, ringDecode M (by omega) (c.point k) = τ.pos k) ∧
      ∀ k, Real.sqrt (2 * E) • ringDecode M (by omega) (c.dir k).1 = τ.vel k := by
  refine flightChain_of_trajectory (ringDecode M (by omega)) (Real.sqrt_pos.mpr (by linarith))
    (ringDecode_injective M _) (fun x hx => ?_)
    (fun v hv => ⟨(ringGasToBilliardEquiv (by omega) M hE (p.1, ⟨v, hv⟩)).2,
      (ringGas_decode M (by omega) hE (p.1, ⟨v, hv⟩)).2⟩)
    (facet_of_ringCollision M hN) (ringGas_decode M (by omega) hE p).1
    (ringGas_decode M (by omega) hE p).2 τ
  obtain ⟨y, hy⟩ := exists_ringDecode_eq M (by omega) x hx.1
  exact ⟨y, (mem_interior_ringPolytope_iff M hN y).mpr (by rw [hy]; exact hx), hy⟩

/-- **The ring gas flow is the physical evolution.**  If the mass-weighted image of the initial
    datum `p` has a complete nonsingular billiard flight chain, then the gas on the ring has a
    complete physical trajectory `τ` through `p`, in the centre-of-mass gauge with zero total
    momentum and energy `E`, with free flight between collisions and with the elastic pair law at
    the collisions, the cyclic pair last-first included, and `ringGasFlowMap` follows `τ`. -/
theorem ringGasFlowMap_physical (hN : 3 ≤ N) {E : ℝ} (hE : 0 < E)
    (p : RingPositionGauge M × RingVelocityShell M E)
    (c : BilliardFlightChain (ringPolytope M hN) (ringGasToBilliardEquiv (by omega) M hE p)) :
    ∃ τ : RingGasTrajectory (by omega) M E p.1.1 p.2.1,
      (∀ k, τ.time k = c.time k / Real.sqrt (2 * E)) ∧
      ∀ (k : ℤ) (t : ℝ), τ.time k ≤ t → t < τ.time (k + 1) →
        (ringGasFlowMap hN M hE t p).1.1 = (fun i => τ.pos k i + (t - τ.time k) * τ.vel k i) ∧
        (ringGasFlowMap hN M hE t p).2.1 = τ.vel k := by
  have hL : 0 < Real.sqrt (2 * E) := Real.sqrt_pos.mpr (by linarith)
  obtain ⟨τ, htime, hpos, hvel⟩ := trajectory_of_flightChain
    (sector := ringSector (by omega) M) (shell := ringVelocitySet M E)
    (collides := RingCollision (by omega) M) (ringDecode M (by omega)) hL
    (fun y hy => (mem_interior_ringPolytope_iff M hN y).mp hy)
    (fun w => ((ringGasToBilliardEquiv (by omega) M hE).symm (0, w)).2.2)
    (ringCollision_of_facet M hN) (ringGas_decode M (by omega) hE p).1
    (ringGas_decode M (by omega) hE p).2 c
  exact ⟨τ, htime, decode_billiardFlowMap (ringDecode M (by omega)) hL c τ
    (fun k => by rw [htime, mul_div_cancel₀ _ hL.ne']) (fun k => (hpos k).symm)
    (fun k => (hvel k).symm)⟩

/-- The ring gas flow follows every physical trajectory. -/
theorem ringGasFlowMap_eq_of_trajectory (hN : 3 ≤ N) {E : ℝ} (hE : 0 < E)
    (p : RingPositionGauge M × RingVelocityShell M E)
    (τ : RingGasTrajectory (by omega) M E p.1.1 p.2.1) (k : ℤ) (t : ℝ)
    (h1 : τ.time k ≤ t) (h2 : t < τ.time (k + 1)) :
    (ringGasFlowMap hN M hE t p).1.1 = (fun i => τ.pos k i + (t - τ.time k) * τ.vel k i) ∧
      (ringGasFlowMap hN M hE t p).2.1 = τ.vel k := by
  obtain ⟨c, htime, hpos, hvel⟩ := ring_flightChain_of_trajectory M hN hE p τ
  exact decode_billiardFlowMap (ringDecode M (by omega)) (Real.sqrt_pos.mpr (by linarith)) c τ
    htime hpos hvel k t h1 h2

/-- The physical trajectory through an initial datum on the ring is unique. -/
theorem ringGasTrajectory_unique (hN : 3 ≤ N) {E : ℝ} (hE : 0 < E)
    (p : RingPositionGauge M × RingVelocityShell M E)
    (τ₁ τ₂ : RingGasTrajectory (by omega) M E p.1.1 p.2.1) :
    τ₁.time = τ₂.time ∧ τ₁.pos = τ₂.pos ∧ τ₁.vel = τ₂.vel := by
  have hL : Real.sqrt (2 * E) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  obtain ⟨c₁, ht₁, hp₁, hv₁⟩ := ring_flightChain_of_trajectory M hN hE p τ₁
  obtain ⟨c₂, ht₂, hp₂, hv₂⟩ := ring_flightChain_of_trajectory M hN hE p τ₂
  obtain ⟨ht, hp, hv⟩ := BilliardFlightChain.unique _ c₁ c₂
  refine ⟨funext fun k => mul_left_cancel₀ hL ?_, funext fun k => ?_, funext fun k => ?_⟩
  · rw [← ht₁, ← ht₂, ht]
  · rw [← hp₁, ← hp₂, hp]
  · rw [← hv₁, ← hv₂, hv]

/-- The regular initial data of the billiard are exactly the initial data of complete physical
    trajectories on the ring. -/
theorem ringGas_regular_iff (hN : 3 ≤ N) {E : ℝ} (hE : 0 < E)
    (p : RingPositionGauge M × RingVelocityShell M E) :
    ringGasToBilliardEquiv (by omega) M hE p ∈ RegularBilliardSet (ringPolytope M hN) ↔
      Nonempty (RingGasTrajectory (by omega) M E p.1.1 p.2.1) := by
  constructor
  · rintro ⟨c⟩
    obtain ⟨τ, -⟩ := ringGasFlowMap_physical M hN hE p c
    exact ⟨τ⟩
  · rintro ⟨τ⟩
    obtain ⟨c, -⟩ := ring_flightChain_of_trajectory M hN hE p τ
    exact ⟨c⟩

/-- The centre-of-mass gauge also holds at the collision times. -/
theorem ringGasTrajectory_pos_gauge (hN : 2 ≤ N) {E : ℝ} {x₀ v₀ : Fin N → ℝ}
    (τ : RingGasTrajectory hN M E x₀ v₀) (k : ℤ) : ∑ i : Fin N, M.m i * τ.pos k i = 0 := by
  have hlt : τ.time k < τ.time (k + 1) := τ.strictMono_time (lt_add_one k)
  have hx := (τ.inside k ((τ.time k + τ.time (k + 1)) / 2) (by linarith) (by linarith)).1
  have hv : ∑ i : Fin N, M.m i * τ.vel k i = 0 := (τ.vel_mem k).1
  have hsplit : ∑ i : Fin N, M.m i *
        (τ.pos k i + ((τ.time k + τ.time (k + 1)) / 2 - τ.time k) * τ.vel k i) =
      ∑ i : Fin N, M.m i * τ.pos k i +
        ((τ.time k + τ.time (k + 1)) / 2 - τ.time k) * ∑ i : Fin N, M.m i * τ.vel k i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hv, mul_zero, add_zero] at hsplit
  rw [← hsplit]
  exact hx

/-- If almost every phase point of the billiard is regular, then for almost every initial datum of
    the ring gas the defined flow map is a complete physical trajectory. -/
theorem ringGas_ae_physical (hN : 3 ≤ N) {E : ℝ} (hE : 0 < E)
    (hreg : ∀ᵐ z ∂(billiardMeasure (ringPolytope M hN)),
      z ∈ RegularBilliardSet (ringPolytope M hN)) :
    letI : MeasurableSpace (RingPositionGauge M × RingVelocityShell M E) :=
      ringGasMeasurableSpace (by omega) M hE
    ∀ᵐ p ∂(ringGasMeasure hN M hE),
      ∃ τ : RingGasTrajectory (by omega) M E p.1.1 p.2.1,
        ∀ (k : ℤ) (t : ℝ), τ.time k ≤ t → t < τ.time (k + 1) →
          (ringGasFlowMap hN M hE t p).1.1 =
            (fun i => τ.pos k i + (t - τ.time k) * τ.vel k i) ∧
          (ringGasFlowMap hN M hE t p).2.1 = τ.vel k := by
  let mα : MeasurableSpace (RingPositionGauge M × RingVelocityShell M E) :=
    ringGasMeasurableSpace (by omega) M hE
  have h := ae_comap_equiv (ringGasToBilliardEquiv (by omega) M hE) hreg
  refine Filter.Eventually.mono h fun p hp => ?_
  obtain ⟨c⟩ := hp
  obtain ⟨τ, -, hflow⟩ := ringGasFlowMap_physical M hN hE p c
  exact ⟨τ, hflow⟩

end Ring

end PolyhedralBilliards

end
