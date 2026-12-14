/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.PaperLibPantsNielsenCore
public import LowDimensionalTopology.Geometry.Fuchsian.PantsCoreBoundaryComponents
public import LowDimensionalTopology.Geometry.Fuchsian.Signature.ThreeBoundaryAreaSignature
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCoverAreaTransport
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.CoveringAreaBound

/-! The actual standard tile stabilizer has genus-zero, three-boundary
original Nielsen signature. Three actual frontier components determine
the boundary class count, and the real two-hexagon domain bounds the
original core area by two pi. Neither invariant is supplied as data.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane MatrixGroups Pointwise

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Mobius Fuchsian DiscreteGroups
open TauCeti.UpperHalfPlane TauCeti.UpperHalfPlane.PantsDecomposition

local instance pantsSignatureSphereMeasurable : MeasurableSpace ExtendedComplex := borel _
local instance pantsSignatureSphereBorel : BorelSpace ExtendedComplex := ⟨rfl⟩
local instance pantsSignatureDiscMeasurable : MeasurableSpace extendedUnitDisc := borel _
local instance pantsSignatureDiscBorel : BorelSpace extendedUnitDisc := ⟨rfl⟩

variable {g : ℕ} (hg : 2 ≤ g) (p : Fin (2 * g - 3 + 1))
local notation "P" => standardPantsDecomposition hg
local notation "D" => paperLibPantsDiscData hg p
local notation "M" => paperLibPantsQuotientModel hg p
local notation "hNE" => paperLibPantsDiscGroup_nonElementary hg p
local notation "hFG" => paperLibPantsDiscGroup_fg hg p

/-- The actual same-group boundary cyclic class census is exactly three. -/
theorem paperLibPants_boundaryClass_count :
    Nat.card (FuchsianBoundaryHyperbolicCyclicConjugacyClasses (D).asFuchsianDisc) = 3 := by
  have hcount : {C | ∃ x ∈ frontier (paperLibPantsOriginalKernel hg p),
      connectedComponentIn (frontier (paperLibPantsOriginalKernel hg p)) x = C}.ncard = 3 := by
    rw [← paperLibPantsOriginalCuff_frontier_census hg p,
      ncard_range_of_injective (paperLibPantsOriginalCuff_distinct hg p)]
    simp
  obtain ⟨a, orders, c, b, hSig⟩ := finitelyGenerated_hasNielsenFuchsianSignature D hNE hFG
  obtain ⟨w, hw, hwN, J, hc, hv, _rest⟩ := hSig
  calc
    _ = {C | ∃ x ∈ frontier (threeBoundaryOpenCore D hNE),
        connectedComponentIn (frontier (threeBoundaryOpenCore D hNE)) x = C}.ncard :=
      (threeBoundaryOpenCore_frontierComponents_ncard_eq_classes
        (dirichletDomain_isConvexFuchsianPolygon D w hw) hNE hFG
        (finitelyGenerated_dirichlet_sides_finite D hNE hFG w hw) w
        (dirichletDomain_center_mem D w hw) hwN J hc hv).symm
    _ = 3 := by rw [← paperLibPantsOriginalKernel_eq_openCore hg p]; exact hcount

set_option backward.isDefEq.respectTransparency false in
/-- Every actual original Dirichlet core has area at most the genuine
compact two-hexagon tile domain, hence at most two pi. -/
theorem paperLibPants_coreArea_le_two_pi
    (w : (D).domain.carrier) (hw : IsDirichletCenter D w) :
    fuchsianNielsenCoreArea D hNE (dirichletDomain D w) ≤ ENNReal.ofReal (2 * Real.pi) := by
  let Q := MobiusDomainQuotient (D).domain
  let : MeasurableSpace Q := borel Q
  let : BorelSpace Q := ⟨rfl⟩
  let F := dirichletDomain D w
  let C := fuchsianNielsenCore D hNE
  have hfund : IsFuchsianFundamentalDomain D F := dirichletDomain_fundamental D w hw
  have hmeas : MeasurableSet (F ∩ C) :=
    hfund.isOpen.measurableSet.inter (fuchsianNielsenCore_isOpen D hNE).measurableSet
  have hinj : InjOn (M).discCover F := by
    intro u hu v hv huv
    exact hfund.eq_of_mem _ _ hu hv huv
  have harea : (M).areaMeasure ((M).discCover '' (F ∩ C)) = (D).area (F ∩ C) := by
    have hh := (M).areaMeasure_discCover_image_subset_of_injOn F
      hfund.isOpen hfund.isConnected hinj (F ∩ C)
      (@IsOpen.measurableSet extendedUnitDisc (F ∩ C) _ (borel _) inferInstance
        (hfund.isOpen.inter (fuchsianNielsenCore_isOpen D hNE))) inter_subset_left
    exact hh.trans ((D).area_apply _ hmeas).symm
  have himage : (M).discCover '' (F ∩ C) ⊆
      (M).halfPlaneCover '' (P).pantsOctagon p := by
    have hsub : (M).discCover '' (F ∩ C) ⊆ paperLibPantsOriginalKernel hg p := by
      rw [paperLibPantsOriginalKernel_eq_openCore]
      exact image_mono inter_subset_right
    have hdom := (P).image_pantsCover_eq_image_octagon (M).halfPlaneCover p
      (paperLibPantsQuotientModel_native_deck hg p)
    rw [← hdom, ← paperLibPantsOriginalKernel_closure]
    exact hsub.trans subset_closure
  calc
    fuchsianNielsenCoreArea D hNE (dirichletDomain D w) =
        (M).areaMeasure ((M).discCover '' (F ∩ C)) := harea.symm
    _ ≤ (M).areaMeasure ((M).halfPlaneCover '' (P).pantsOctagon p) := measure_mono himage
    _ ≤ volume ((P).pantsOctagon p) :=
      (M).areaMeasure_halfPlaneCover_image_le _ ((P).isCompact_pantsOctagon p).isClosed.measurableSet
    _ ≤ ENNReal.ofReal (2 * Real.pi) := (P).volume_pantsOctagon_le p

/-- Genus zero and the full three-boundary signature of the same actual
standard pants group follow from its produced boundary census and area. -/
theorem paperLibPants_originalNielsenSignature :
    HasNielsenFuchsianSignature D hNE hFG 0 [] 0 3 := by
  obtain ⟨w, hw⟩ := finite_area_exists_dirichlet_center D
  exact three_boundary_area_forces_signature D hNE hFG
    (paperLibPantsDiscGroup_noElliptic hg p)
    (le_of_eq (paperLibPants_boundaryClass_count hg p).symm) w hw
    (paperLibPants_coreArea_le_two_pi hg p w hw)

end LowDimensionalTopology.Geometry.Teichmuller
