/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularAdjacentDistance
public import LowDimensionalTopology.Geometry.Hyperbolic.Convexity.TwistCrossingFiniteInduction
public import LowDimensionalTopology.Geometry.Hyperbolic.Convexity.DisjointGeodesicAffineConvexity
public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.CoerciveRealMinima

/-! Pass from a cut segment with its two true clocks to a minimum over
the common periodic endpoint. Both signs are kept until the endpoints agree. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ
local notation "Width" => Set.Ioo (0 : ℝ) (Real.pi / 2)


open Auxiliary.Analysis

theorem midpoint_control_of_shifted_distance
    (F : ℝ → ℍ ≃ₜ ℍ) (α : ℝ → ℝ → ℍ) (speed : ℝ → ℝ) (x y : ℝ)
    (hx : IsHGeodesicParam (α x)) (hy : IsHGeodesicParam (α y))
    (hd : Disjoint (range (α x)) (range (α y)))
    (heq : ∀ t u v, twistCrossingSegmentDistance F α x y t u v =
      dist (α x (u - speed x * t)) (α y (v + speed y * t))) :
    TwistCrossingSegmentMidpointControl F α speed x y := by
  intro t r u v u' v'
  rw [heq, heq, heq,
    show (u + u') / 2 - speed x * ((t + r) / 2) =
      ((u - speed x * t) + (u' - speed x * r)) / 2 by ring,
    show (v + v') / 2 + speed y * ((t + r) / 2) =
      ((v + speed y * t) + (v' + speed y * r)) / 2 by ring]
  obtain ⟨hle, hEq⟩ := disjoint_geodesicParams_midpoint_distance hx hy hd
    (u - speed x * t) (u' - speed x * r) (v + speed y * t) (v' + speed y * r)
  refine ⟨hle, fun h => ?_⟩
  obtain ⟨h₁, h₂⟩ := hEq.mp h
  constructor <;> linarith

/-- The common clock of a whole period shifts in opposite directions
at its two ends. Thus equality in the averaged comparison would force the
deformation times to be identical. The same signs control all sublevels. -/
theorem strictConvex_proper_of_periodic_clocks
    (F : ℝ → ℍ ≃ₜ ℍ) (α : ℝ → ℝ → ℍ) (speed : ℝ → ℝ) (x y : ℝ)
    (hmid : TwistCrossingSegmentMidpointControl F α speed x y)
    (hsub : TwistCrossingSegmentEndpointBounds F α speed x y)
    (hspeed : speed x = speed y) (hne : speed x ≠ 0)
    (f : ℝ → ℝ) (hc : Continuous f)
    (hlower : ∀ t u, f t ≤ twistCrossingSegmentDistance F α x y t u u)
    (hmin : ∀ t, ∃ u, f t = twistCrossingSegmentDistance F α x y t u u) :
    StrictConvexOn ℝ univ f ∧ IsProperMap f ∧ ∃! s : ℝ, ∀ r : ℝ, f s ≤ f r := by
  have hconv : StrictConvexOn ℝ univ f := by
    refine strictConvexOn_univ_of_continuous_strict_midpoint f hc ?_
    intro t r htr
    obtain ⟨u, hu⟩ := hmin t
    obtain ⟨v, hv⟩ := hmin r
    rw [hu, hv]
    obtain ⟨hle, he⟩ := hmid t r u u v v
    refine (hlower _ ((u + v) / 2)).trans_lt (lt_of_le_of_ne hle ?_)
    intro h
    obtain ⟨h₁, h₂⟩ := he h
    rw [← hspeed] at h₂
    exact mul_ne_zero hne (sub_ne_zero.mpr htr.symm) (by linarith)
  have hp : IsProperMap f := by
    apply isProperMap_of_upper_sublevel_bound f hc
    intro M
    obtain ⟨C, hC⟩ := hsub M
    refine ⟨C / |speed x|, ?_⟩
    intro t ht
    obtain ⟨u, hu⟩ := hmin t
    obtain ⟨ha, hb⟩ := hC t u u (hu ▸ ht)
    rw [← hspeed] at hb
    rw [le_div_iff₀ (abs_pos.mpr hne), mul_comm, ← abs_mul]
    rw [abs_le] at ha hb ⊢
    constructor <;> linarith
  refine ⟨hconv, hp, existsUnique_minimum_of_strictConvexOn_isProperMap f hconv hp ?_⟩
  intro t
  obtain ⟨u, hu⟩ := hmin t
  rw [hu]
  exact dist_nonneg

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
