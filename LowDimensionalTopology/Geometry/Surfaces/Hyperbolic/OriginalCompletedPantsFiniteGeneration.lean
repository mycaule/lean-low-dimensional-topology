/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCompletedPantsArea
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalModelCoreAreaCriterion
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalBoundarylessCuspPresentation
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.FiniteAreaModelGroup

/-! Finite generation and conformal finiteness consequences of actual completed pants. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius

open Fuchsian MeasureTheory
open LowDimensionalTopology.Unproved.Teichmuller

variable {S : Type} [TopologicalSpace S] {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
  {G : OriginalCompleteGeodesicBoundaryMetric U A}

/-- The finite completed pieces force finite generation of the original
fundamental group. Retained geodesic boundary and cusps are allowed.
No finite-type presentation or absence of funnels enters this proof. -/
theorem OriginalFiniteCompletedPants.fundamentalGroup_fg
    (P : OriginalFiniteCompletedPants G) (hnegative : OriginalNegativeEulerBetti S)
    (s : S) : Group.FG (FundamentalGroup S s) := by
  rcases Set.eq_empty_or_nonempty (U : Set S)ᶜ with hB | hB
  · obtain ⟨R, M, _, _, _, hd⟩ := G.exists_boundaryless_hyperbolic_model hB
    let : MeasurableSpace S := borel _
    let : BorelSpace S := ⟨rfl⟩
    have ha := P.areaMeasure_range_lt_top M id continuous_id hd
    rw [range_id] at ha
    exact (M.fundamentalGroup_fg_iff s).mpr (M.group_fg_of_area_lt_top ha)
  · let input := G.withNonemptyBoundary hB
    apply input.fundamentalGroup_fg_of_area_lt_top hnegative _ s
    let : MeasurableSpace input.stabilizerSurface := borel _
    let : BorelSpace input.stabilizerSurface := ⟨rfl⟩
    exact P.areaMeasure_range_lt_top input.stabilizerModel input.stabilizerInclusion
      input.stabilizerInclusion.continuous input.stabilizerInclusion_distance

/-- With no retained boundary, the finite presentation in the given atlas is
equivalent to finite generation of the original fundamental group. -/
theorem OriginalCompleteGeodesicBoundaryMetric.finitePresentation_iff_fg_of_empty_boundary
    (G : OriginalCompleteGeodesicBoundaryMetric U A) (hB : (U : Set S)ᶜ = ∅)
    (hnegative : OriginalNegativeEulerBetti S) (hno : OriginalHasNoFunnelEnds G) (s : S) :
    HasFiniteRetainedConformalPresentation U A ↔ Group.FG (FundamentalGroup S s) :=
  ⟨fun h => h.fundamentalGroup_fg s,
    G.hasFinitePresentation_of_fg_of_empty_boundary hB hnegative hno s⟩

/-- Reverse implication for every original surface without retained boundary,
including all cusp counts. Only the original completed decomposition is supplied. -/
theorem OriginalFiniteCompletedPants.hasFinitePresentation_of_empty_boundary
    (P : OriginalFiniteCompletedPants G) (hB : (U : Set S)ᶜ = ∅)
    (hnegative : OriginalNegativeEulerBetti S) (hno : OriginalHasNoFunnelEnds G) :
    HasFiniteRetainedConformalPresentation U A := by
  let := G.connected
  let s := Classical.choice (inferInstance : Nonempty S)
  exact (G.finitePresentation_iff_fg_of_empty_boundary hB hnegative hno s).mpr
    (P.fundamentalGroup_fg hnegative s)


end LowDimensionalTopology.Geometry.Surfaces
