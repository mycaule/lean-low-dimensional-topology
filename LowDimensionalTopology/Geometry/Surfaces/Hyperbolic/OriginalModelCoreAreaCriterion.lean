/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalFiniteTypeCore
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCoverAreaTransport
public import LowDimensionalTopology.Geometry.Fuchsian.Nielsen.NielsenCoreCriterion

/-! Finite area of any part containing the actual convex core forces finite generation. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius

open Fuchsian MeasureTheory

local instance originalModelCoreAreaCriterionInst1 : MeasurableSpace ExtendedComplex := borel _
local instance originalModelCoreAreaCriterionInst2 : BorelSpace ExtendedComplex := ⟨rfl⟩
local instance originalModelCoreAreaCriterionInst3 : MeasurableSpace extendedUnitDisc := borel _
local instance originalModelCoreAreaCriterionInst4 : BorelSpace extendedUnitDisc := ⟨rfl⟩

variable {S : Type} [TopologicalSpace S] {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}

set_option backward.isDefEq.respectTransparency false in
/-- A Dirichlet patch meets the open core injectively, so finite actual
quotient area on the closed core bounds Nielsen's fundamental area. -/
theorem HyperbolicSurfaceModel.group_fg_of_modelConvexCore_area_lt_top
    [MeasurableSpace S] [BorelSpace S]
    {R : RiemannSurface S} (M : HyperbolicSurfaceModel R)
    (hNE : DiscreteGroups.IsNonElementary M.group)
    (ha : M.areaMeasure (originalModelConvexCore M hNE) < ⊤) : M.group.FG := by
  let P := originalHyperbolicDiscGroup M
  obtain ⟨w, hw⟩ := finite_area_exists_dirichlet_center P
  let D := dirichletDomain P w
  let C := fuchsianNielsenCore P hNE
  have hF : IsFuchsianFundamentalDomain P D := dirichletDomain_fundamental P w hw
  have hm : MeasurableSet (D ∩ C) := (hF.isOpen.inter (fuchsianNielsenCore_isOpen P hNE)).measurableSet
  have hi : InjOn M.discCover D := by
    intro z hz v hv he
    apply hF.eq_of_mem M.group P.domain.carrier hz hv
    exact M.homeomorph.symm.injective he
  have hsub : M.discCover '' (D ∩ C) ⊆ originalModelConvexCore M hNE := by
    rw [image_subset_iff, M.preimage_modelConvexCore]
    exact inter_subset_right.trans subset_closure
  apply finite_nielsenCoreArea_finitelyGenerated P hNE hF
  rw [fuchsianNielsenCoreArea, P.area_apply _ hm]
  change discHyperbolicArea (discFiniteHomeomorph '' (D ∩ C)) ≠ ⊤
  rw [← M.areaMeasure_discCover_image_subset_of_injOn D hF.isOpen hF.isConnected hi
    _ (show IsOpen (D ∩ C : Set extendedUnitDisc) from
      hF.isOpen.inter (fuchsianNielsenCore_isOpen P hNE)).measurableSet inter_subset_left]
  exact ne_of_lt ((measure_mono hsub).trans_lt ha)

/-- Actual geometric finiteness tested directly on the original quotient core. -/
theorem HyperbolicSurfaceModel.group_fg_iff_modelConvexCore_area_lt_top
    [MeasurableSpace S] [BorelSpace S]
    {R : RiemannSurface S} (M : HyperbolicSurfaceModel R)
    (hNE : DiscreteGroups.IsNonElementary M.group) :
    M.group.FG ↔ M.areaMeasure (originalModelConvexCore M hNE) < ⊤ :=
  ⟨M.areaMeasure_modelConvexCore_lt_top hNE, M.group_fg_of_modelConvexCore_area_lt_top hNE⟩

/-- On a geodesically bordered surface the original region already contains
the whole core. This direction needs neither a presentation nor absence of funnels. -/
theorem OriginalGeodesicBoundaryInput.fundamentalGroup_fg_of_area_lt_top
    (input : OriginalGeodesicBoundaryInput U A) (hnegative : OriginalNegativeEulerBetti S)
    (ha : letI : MeasurableSpace input.stabilizerSurface := borel _
      letI : BorelSpace input.stabilizerSurface := ⟨rfl⟩
      input.stabilizerModel.areaMeasure (range input.stabilizerInclusion) < ⊤) (s : S) :
    Group.FG (FundamentalGroup S s) := by
  let : MeasurableSpace input.stabilizerSurface := borel _
  let : BorelSpace input.stabilizerSurface := ⟨rfl⟩
  have hNE := input.stabilizerGroup_nonElementary_of_negative_betti hnegative
  have hsub : originalModelConvexCore input.stabilizerModel hNE ⊆
      range input.stabilizerInclusion := by
    rw [← input.stabilizerRegion_image,
      ← input.stabilizerModel.discCover_surjective.image_preimage
        (originalModelConvexCore input.stabilizerModel hNE),
      input.stabilizerModel.preimage_modelConvexCore]
    exact image_mono (input.stabilizerClosedCore_subset_region hNE)
  have hfg := input.stabilizerModel.group_fg_of_modelConvexCore_area_lt_top hNE
    ((measure_mono hsub).trans_lt ha)
  let := (input.stabilizerModel.fundamentalGroup_fg_iff (input.stabilizerInclusion s)).mpr hfg
  let E := (input.stabilizerFundamentalGroupEquiv s).symm
  exact Group.fg_of_surjective (f := E.toMonoidHom) E.surjective


end LowDimensionalTopology.Geometry.Surfaces
