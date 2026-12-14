/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! # Orbit-space distances for isometric group actions

Multiplicative selection from `TauCeti/Topology/MetricSpace/Orbit/Quotient.lean`.
The upstream revision and local edits are recorded in `NOTICE.ORBIT_METRIC.md`.
-/

@[expose] public section

noncomputable section

open Metric Set
open scoped Topology

namespace MulAction.orbitRel.Quotient

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]

/-- The distance from a point to an orbit does not change when the point is moved by `g`. -/
private theorem infDist_smul_orbit (g : G) (x y : X) :
    infDist (g • x) (MulAction.orbit G y) = infDist x (MulAction.orbit G y) := by
  have h := infDist_image (x := x) (t := MulAction.orbit G y) (isometry_smul X g)
  rwa [image_smul, MulAction.smul_orbit] at h

/-- The distance from `x` to the orbit of `y` is at most the distance from `y` to the orbit
of `x`. -/
private theorem infDist_orbit_le_comm (x y : X) :
    infDist x (MulAction.orbit G y) ≤ infDist y (MulAction.orbit G x) := by
  refine (le_infDist (MulAction.nonempty_orbit x)).2 ?_
  rintro _ ⟨g, rfl⟩
  rw [← infDist_smul_orbit g x y, dist_comm]
  exact infDist_le_dist_of_mem (MulAction.mem_orbit_self y)

/-- The triangle inequality for distances between orbits. -/
private theorem infDist_orbit_triangle (x y z : X) :
    infDist x (MulAction.orbit G z) ≤
      infDist x (MulAction.orbit G y) + infDist y (MulAction.orbit G z) := by
  -- Compare with `g • y` for every `g`, then take the infimum over the orbit of `y`.
  rw [← sub_le_iff_le_add]
  refine (le_infDist (MulAction.nonempty_orbit y)).2 ?_
  rintro _ ⟨g, rfl⟩
  have h := infDist_le_infDist_add_dist (x := x) (y := g • y) (s := MulAction.orbit G z)
  rw [infDist_smul_orbit] at h
  linarith

section Aux

/-! The two facts below hold for every pseudometric structure on the orbit space whose distance
is the distance between orbits; they are applied to the instance before and after its topology is
replaced by the quotient topology. -/

variable (m : PseudoMetricSpace (orbitRel.Quotient G X))
  (hm : ∀ x y : X, m.dist ⟦x⟧ ⟦y⟧ = infDist x (MulAction.orbit G y))
include hm

omit [IsIsometricSMul G X] in
private theorem ball_mk_aux (x : X) (ε : ℝ) :
    @ball _ m ⟦x⟧ ε = Quotient.mk _ '' ball x ε := by
  ext q
  induction q using Quotient.inductionOn with | h y => ?_
  rw [@mem_ball _ m, @dist_comm _ m, hm]
  constructor
  · intro h
    obtain ⟨_, ⟨g, rfl⟩, hg⟩ := (infDist_lt_iff (MulAction.nonempty_orbit y)).1 h
    exact ⟨g • y, mem_ball.2 (by rwa [dist_comm]), quotient_smul_eq⟩
  · rintro ⟨_, hz, hzy⟩
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.1 (orbitRel_apply.1 (Quotient.exact hzy))
    exact (infDist_le_dist_of_mem (MulAction.mem_orbit y g)).trans_lt
      (by rwa [dist_comm, ← mem_ball])

omit [IsIsometricSMul G X] in
/-- The distance between orbits induces the quotient topology. -/
private theorem instTopologicalSpaceQuotient_eq_aux :
    (instTopologicalSpaceQuotient : TopologicalSpace (orbitRel.Quotient G X)) =
      m.toUniformSpace.toTopologicalSpace := by
  ext U
  rw [isOpen_coinduced, @Metric.isOpen_iff _ m, Metric.isOpen_iff]
  constructor
  · -- An open saturated set contains a ball about each point, and balls are images of balls.
    intro hU p hp
    induction p using Quotient.inductionOn with | h x => ?_
    obtain ⟨ε, hε, hball⟩ := hU x hp
    refine ⟨ε, hε, ?_⟩
    rw [ball_mk_aux m hm, image_subset_iff]
    exact hball
  · -- Conversely, the ball about `x` maps into the ball about its orbit.
    intro hU x hx
    obtain ⟨ε, hε, hball⟩ := hU _ hx
    exact ⟨ε, hε, fun y hy ↦ hball <| (ball_mk_aux m hm x ε).symm ▸ mem_image_of_mem _ hy⟩

end Aux

/-- **The orbit-space pseudometric of an isometric action**:
`dist ⟦x⟧ ⟦y⟧ = ⨅ g : G, dist x (g • y)` (`MulAction.orbitRel.Quotient.dist_mk_mk`). Its topology
is the quotient topology of the orbit space. -/
instance instPseudoMetricSpace : PseudoMetricSpace (orbitRel.Quotient G X) :=
  PseudoMetricSpace.replaceTopology
    { dist p q := Quotient.liftOn₂' p q (fun x y ↦ infDist x (MulAction.orbit G y))
        fun x₁ y₁ x₂ y₂ hx hy ↦ by
          obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.1 (orbitRel_apply.1 hx)
          rw [MulAction.orbit_eq_iff.2 (orbitRel_apply.1 hy), infDist_smul_orbit]
      dist_self p := by
        induction p using Quotient.inductionOn with | h x => ?_
        exact infDist_zero_of_mem (MulAction.mem_orbit_self x)
      dist_comm p q := by
        induction p, q using Quotient.inductionOn₂ with | h x y => ?_
        exact (infDist_orbit_le_comm x y).antisymm (infDist_orbit_le_comm y x)
      dist_triangle p q r := by
        induction p, q, r using Quotient.inductionOn₃ with | h x y z => ?_
        exact infDist_orbit_triangle x y z }
    (by exact instTopologicalSpaceQuotient_eq_aux _ fun _ _ ↦ rfl)

/-- The distance between two orbits is the distance from a representative of the first to the
second orbit. -/
theorem dist_mk_mk_eq_infDist (x y : X) :
    dist (⟦x⟧ : orbitRel.Quotient G X) ⟦y⟧ = infDist x (MulAction.orbit G y) :=
  (rfl)

/-- The distance between two orbits is `⨅ g : G, dist x (g • y)`. -/
theorem dist_mk_mk (x y : X) :
    dist (⟦x⟧ : orbitRel.Quotient G X) ⟦y⟧ = ⨅ g : G, dist x (g • y) := by
  rw [dist_mk_mk_eq_infDist]
  refine le_antisymm (le_ciInf fun g ↦ infDist_le_dist_of_mem (MulAction.mem_orbit y g)) ?_
  refine (le_infDist (MulAction.nonempty_orbit y)).2 ?_
  rintro _ ⟨g, rfl⟩
  exact ciInf_le ⟨0, by rintro _ ⟨g', rfl⟩; exact dist_nonneg⟩ g

end MulAction.orbitRel.Quotient
