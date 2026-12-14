/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalFiniteTypeWholeModel
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCutEssentialCircles

/-! A common ambient model for finite cuts with or without retained boundary. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius DiscreteGroups

open LowDimensionalTopology.Unproved.Teichmuller

variable {S Y : Type} [TopologicalSpace S] [TopologicalSpace Y]
  {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
  {G : OriginalCompleteGeodesicBoundaryMetric U A} {C : Set (EssentialSimpleCircle S)}
  {R : RiemannSurface Y} {M : HyperbolicSurfaceModel R} {L : Set (Set Y)} {i : C(S, Y)}

/-- The original metric and its prescribed finite family inside a complete whole model.
Every genuine original cuff is retained alongside the new cut circles. -/
structure OriginalFiniteCutAmbient
    (G : OriginalCompleteGeodesicBoundaryMetric U A) (C : Set (EssentialSimpleCircle S))
    (M : HyperbolicSurfaceModel R) (L : Set (Set Y)) (i : C(S, Y)) : Prop where
  non_elementary : IsNonElementary M.group
  embedding : IsClosedEmbedding i
  distance : ∀ x y, M.distance (i x) (i y) = G.metric.dist x y
  interior_image : i '' (U : Set S) = interior (range i)
  closure_image : closure (i '' (U : Set S)) = range i
  area : letI : MeasurableSpace Y := borel _
         letI : BorelSpace Y := ⟨rfl⟩
         M.areaMeasure (range i) < ⊤
  finite : L.Finite
  disjoint : L.Pairwise Disjoint
  geodesic : ∀ T ∈ L, ∃ q : OriginalClosedGeodesic M,
    Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → Y) ∧ range q.curve = T
  cut_union : ⋃₀ L = i '' (hubbardCurveUnion C ∪ (U : Set S)ᶜ)
  cuts : ∀ c ∈ C, i '' range c.val ∈ L
  maximal : ∀ q : OriginalClosedGeodesic M,
    Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → Y) →
    ¬ range q.curve ⊆ i '' ((U : Set S) \ hubbardCurveUnion C)

end LowDimensionalTopology.Geometry.Surfaces
