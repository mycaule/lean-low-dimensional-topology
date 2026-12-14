/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCutNielsenCore
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OpenLiftKernelArea
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalModelCoreAreaCriterion

/-! Finite-area cut kernels and the full Nielsen core, allowing cusps. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius Fuchsian DiscreteGroups MeasureTheory

open LowDimensionalTopology.Unproved.Teichmuller

variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R) (L : Set (Set X)) (hL : L.Finite)
  (hdis : L.Pairwise Disjoint)
  (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
    Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
  (P : Set X) (hP : P ∈ geodesicComplementComponents L) (s : M.discCover ⁻¹' P)

include hL hdis hgeo hP

local instance : MeasurableSpace (PantsNielsenExtension M P s) := borel _
local instance : BorelSpace (PantsNielsenExtension M P s) := ⟨rfl⟩

/-- The boundary cannot add an infinite amount of area to an open cut piece. -/
theorem HyperbolicSurfaceModel.finiteCut_closed_kernel_area_lt_top
    [MeasurableSpace X] [BorelSpace X] (ha : M.areaMeasure P < ⊤) :
    (pantsNielsenExtensionModel M P s).areaMeasure (closure (pantsNielsenKernel M P s)) < ⊤ := by
  have hgeo' : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M, range q.curve = C := by
    intro C hC
    obtain ⟨q, _, htrace⟩ := hgeo C hC
    exact ⟨q, htrace⟩
  let N := pantsNielsenExtensionModel M P s
  let K := pantsNielsenKernel M P s
  let W := M.geodesicComplementCutCompletion L hL hgeo' P hP s
  obtain ⟨ho, hc⟩ := M.geodesicComplement_open_pathConnected L hL hgeo' P hP
  have hi : N.areaMeasure K < ⊤ := (openLiftKernel_area_eq M P s ho hc).trans_lt ha
  have hf : IsCompact (frontier K) := by
    rw [show K = pantsNielsenKernel M P s from rfl,
      ← M.geodesicComplementCut_boundary_image_kernel L hL hgeo P hP s W]
    exact (M.geodesicComplementCut_boundary_isCompact L hL hdis hgeo P hP s W).image
      (continuous_subtype_val.comp (hubbardCutClosedKernelHomeomorph M P s).continuous)
  rw [closure_eq_self_union_frontier]
  exact (measure_union_le _ _).trans_lt
    (ENNReal.add_lt_top.mpr ⟨hi, N.areaMeasure_compact_lt_top hf⟩)

/-- The stabilizer is finitely generated, and both chosen lift and quotient kernel
coincide with the respective closed and open Nielsen cores. -/
theorem HyperbolicSurfaceModel.finiteCut_fg_and_core_of_finite_area
    [MeasurableSpace X] [BorelSpace X] (ha : M.areaMeasure P < ⊤)
    (hNE : IsNonElementary (pantsNielsenStabilizer M P s)) :
    (pantsNielsenStabilizer M P s).FG ∧
      closure (connectedComponentIn (M.discCover ⁻¹' P) s.val) =
        closure (fuchsianNielsenCore (originalHyperbolicDiscGroup
          (pantsNielsenExtensionModel M P s)) hNE) ∧
      pantsNielsenKernel M P s =
        threeBoundaryOpenCore (originalHyperbolicDiscGroup (pantsNielsenExtensionModel M P s)) hNE := by
  have hgeo' : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M, range q.curve = C := by
    intro C hC
    obtain ⟨q, _, htrace⟩ := hgeo C hC
    exact ⟨q, htrace⟩
  let N := pantsNielsenExtensionModel M P s
  have ht := M.finiteCut_closed_kernel_area_lt_top L hL hdis hgeo P hP s ha
  have he := M.closedLift_eq_closedCore_of_kernel_area L hL P hP s hdis hgeo ht hNE
  refine ⟨?_, he, M.kernel_eq_openCore_of_closedLift L hL P hP s hgeo' hNE he⟩
  apply N.group_fg_of_modelConvexCore_area_lt_top hNE
  rw [← N.discCover_surjective.image_preimage (originalModelConvexCore N hNE),
    N.preimage_modelConvexCore hNE]
  rw [← he, pantsNielsenExtensionModel_image_closure_component]
  exact ht

end LowDimensionalTopology.Geometry.Surfaces
