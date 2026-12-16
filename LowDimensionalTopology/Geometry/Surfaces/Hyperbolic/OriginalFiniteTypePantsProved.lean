/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPrescribedPantsConstruction
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalFiniteTypeMulticurveFiniteness
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalFiniteCutAmbientExistence
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalFiniteCutRealization
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalFiniteCutDoubleFiber
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalFinitePantsPieceIdentification
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalFinitePantsGlobalAssembly
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCompletedPantsConformalFiniteness

/-! Finite prescribed pants decomposition and the original two-way finiteness criterion. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius

open LowDimensionalTopology.Geometry.Teichmuller

variable {S Y : Type} [TopologicalSpace S] [TopologicalSpace Y]
  {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
  {G : OriginalCompleteGeodesicBoundaryMetric U A} {C : Set (EssentialSimpleCircle S)}
  {R : RiemannSurface Y} {M : HyperbolicSurfaceModel R} {L : Set (Set Y)} {i : C(S, Y)}

/-- The finite-type decomposition theorem is the empty prescribed family case. -/
theorem exists_original_finite_type_pants
    (hnegative : OriginalNegativeEulerBetti S) (hno : OriginalHasNoFunnelEnds G)
    (hfinite : HasFiniteRetainedConformalPresentation U A) :
    ∃ V : OriginalFiniteCompletedPants G,
      Maximal (IsOriginalInteriorGeodesicMulticurve G) V.curves :=
  exists_finite_type_pants_of_prescribed G hnegative hno hfinite

/-- Finite retained conformal type and finite completed generalized pants are
equivalent on the original geodesically bordered surface without funnels. -/
theorem originalFiniteTypePantsEquivalence :
  ∀ (S : Type) (tS : TopologicalSpace S),
    letI := tS
    ∀ (U : TopologicalSpace.Opens S) (A : RiemannAtlas U)
      (G : OriginalCompleteGeodesicBoundaryMetric U A),
      OriginalNegativeEulerBetti S → OriginalHasNoFunnelEnds G →
        (HasFiniteRetainedConformalPresentation U A ↔ HasOriginalFiniteCompletedPants G) :=
  originalFiniteTypePantsEquivalence_of_finite_prescribed

end LowDimensionalTopology.Geometry.Surfaces
