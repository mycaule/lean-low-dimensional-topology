/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ShortArcIntersectionWitness
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicShortArcSelection
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.TwoArcGeometricIntersectionBound
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.FiniteFillingIntersectionLength

/-! Arbitrarily small coordinates in every nonzero limit of weighted simple-curve intersection profiles. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Teichmuller Mobius

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g)
local notation "C₀" => EssentialSimpleCircle X
local notation "A₀" => EssentialSimpleFreeClass X
local notation "ι" => geometricIntersectionNumber R hg hR

/-- Choose two crossings from a short block along a member of a finite
filling system. The two subarcs give an essential simple circle. Its short
length restricts it to a finite set of classes, and its intersection with
the running curve is bounded even though the two share a whole subarc. -/
theorem weightedIntersectionClosureSmallValues_proved :
    ∀ (f : NonnegativeSpectrum X),
      f ∈ nonzeroWeightedIntersectionSpectrumClosure R hg hR →
        ∀ ε : ℝ, 0 < ε → ∃ a : EssentialSimpleFreeClass X, (f a : ℝ) < ε := by
  let M := (R.hyperbolicOfGenusGeTwo hg hR).model
  obtain ⟨F, hgeo, D, hD, hbound⟩ :=
    exists_finite_geodesic_intersection_length_bound R hg hR M
  apply weighted_small_values_of_short_arcs R hg hR M F hgeo D hD hbound
  intro q r hq hr hne c hc K hK hN
  obtain ⟨A⟩ := q.exists_short_arc_pair r hq hr hne K hK hN
  obtain ⟨b, L, _, hL, hfirst, hsecond, hb⟩ := A.short_witness R hg hR M q r hne K
  refine ⟨b.freeClass, hb, short_arc_count_le hK hN A.crossings_le ?_⟩
  exact geometricIntersectionNumber_le_of_shared_lift R hg hR q hq c b hc L hL
    A.L A.L_trace.subset hfirst _ A.crossings_finite
    (fun t ht h => ⟨hsecond t ht, h⟩)

end LowDimensionalTopology.Geometry.Surfaces
