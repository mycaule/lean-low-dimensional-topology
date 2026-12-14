/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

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

open LowDimensionalTopology.Unproved.Teichmuller

variable {S Y : Type} [TopologicalSpace S] [TopologicalSpace Y]
  {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
  {G : OriginalCompleteGeodesicBoundaryMetric U A} {C : Set (EssentialSimpleCircle S)}
  {R : RiemannSurface Y} {M : HyperbolicSurfaceModel R} {L : Set (Set Y)} {i : C(S, Y)}

/-- The chosen finite family gives intrinsic completed pants. New cut circles
have two copies and retained boundary circles have one. -/
theorem OriginalFiniteCutAmbient.exists_completed
    (D : OriginalFiniteCutAmbient G C M L i) (hfin : C.Finite)
    (hc : IsOriginalInteriorGeodesicMulticurve G C) :
    ∃ V : OriginalFiniteCompletedPants G, V.curves = C := by
  let B (j : HubbardPieceIndex C) := Classical.choice (D.exists_identifiedPiece hfin j
    (Classical.choice (D.exists_realization hfin j)))
  have hsub : hubbardCurveUnion C ⊆ (U : Set S) := iUnion₂_subset hc.2.1
  exact D.exists_completed_of_pieces hfin hc (fun j => (B j).B)
    (fun _ hx => D.fiber_card_two hfin B (hsub hx) hx)
    (fun _ hx => D.fiber_card_one hfin _ (fun h => hx (hsub h)))

/-- Every maximal original interior geodesic family on the given finite-type
surface produces a completed decomposition with exactly the same curves. -/
theorem OriginalCompleteGeodesicBoundaryMetric.completedPants_of_maximal
    (G : OriginalCompleteGeodesicBoundaryMetric U A)
    (hfinite : HasFiniteRetainedConformalPresentation U A)
    (hnegative : OriginalNegativeEulerBetti S) (hno : OriginalHasNoFunnelEnds G)
    (hmax : Maximal (IsOriginalInteriorGeodesicMulticurve G) C) :
    ∃ V : OriginalFiniteCompletedPants G, V.curves = C := by
  have hc := G.interiorMulticurve_finite_of_finite_type hfinite hnegative hmax.1
  obtain ⟨Y, tY, R, M, L, i, D⟩ := G.exists_finiteCutAmbient hfinite hnegative hno C hc hmax
  exact D.exists_completed hc hmax.1

/-- Prescribed extension on the finite-type surface with the original atlas,
actual metric, arbitrary cusp ends and all retained geodesic boundary. -/
theorem originalFiniteTypePrescribedPants : OriginalFiniteTypePrescribedPants := by
  intro S tS U A G hnegative hno hfinite F _hF hf
  obtain ⟨C, hFC, _, hmax⟩ :=
    G.exists_finite_maximal_interior_multicurve hfinite hnegative F hf
  obtain ⟨V, hv⟩ := G.completedPants_of_maximal hfinite hnegative hno hmax
  exact ⟨V, hv.symm ▸ hFC, hv.symm ▸ hmax⟩

/-- The finite-type decomposition theorem is the empty prescribed family case. -/
theorem exists_original_finite_type_pants
    (hnegative : OriginalNegativeEulerBetti S) (hno : OriginalHasNoFunnelEnds G)
    (hfinite : HasFiniteRetainedConformalPresentation U A) :
    ∃ V : OriginalFiniteCompletedPants G,
      Maximal (IsOriginalInteriorGeodesicMulticurve G) V.curves :=
  exists_finite_type_pants_of_prescribed G originalFiniteTypePrescribedPants hnegative hno hfinite

/-- Finite retained conformal type and finite completed generalized pants are
equivalent on the original geodesically bordered surface without funnels. -/
theorem originalFiniteTypePantsEquivalence : OriginalFiniteTypePantsEquivalence :=
  originalFiniteTypePantsEquivalence_of_finite_prescribed originalFiniteTypePrescribedPants

end LowDimensionalTopology.Geometry.Surfaces
