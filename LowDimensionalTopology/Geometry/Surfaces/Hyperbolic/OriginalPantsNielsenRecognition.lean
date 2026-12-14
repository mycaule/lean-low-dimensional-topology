module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsBoundaryCore
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsKernelArea
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalFiniteAreaGeodesicRegionCore
public import LowDimensionalTopology.Geometry.Fuchsian.Nielsen.NielsenCoreRegularOpen

/-! The actual selected lift of an arbitrary original hyperbolic pants is
the genuine open Nielsen core of its exact stabilizer. The frontier already
lies in the closed core. Any additional off-core component would project
to infinite actual area, contradicting the proved original kernel area.
No core equality, peripheral basis, or normalization certificate is supplied. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped ENNReal

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius Fuchsian

variable {X : Type*} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R) (P : Set X) (z : M.discCover ⁻¹' P)

/-- If the actual chosen lift contains a point outside its same-group closed
Nielsen core, it contains that entire genuine off-core connected component. -/
theorem IsHyperbolicPairOfPants.offCoreComponent_subset_disc_component
    (hP : IsHyperbolicPairOfPants M P) {x : extendedUnitDisc}
    (hx : x ∈ connectedComponentIn (M.discCover ⁻¹' P) z.val)
    (hxN : x ∉ closure (fuchsianNielsenCore
      (originalHyperbolicDiscGroup (pantsNielsenExtensionModel M P z))
        (pantsNielsenStabilizer_nonElementary M P z hP))) :
    connectedComponentIn (closure (fuchsianNielsenCore
      (originalHyperbolicDiscGroup (pantsNielsenExtensionModel M P z))
        (pantsNielsenStabilizer_nonElementary M P z hP)))ᶜ x ⊆
      connectedComponentIn (M.discCover ⁻¹' P) z.val := by
  let C := connectedComponentIn (M.discCover ⁻¹' P) z.val
  let K := closure (fuchsianNielsenCore
    (originalHyperbolicDiscGroup (pantsNielsenExtensionModel M P z))
      (pantsNielsenStabilizer_nonElementary M P z hP))
  let := discRiemannSurface.toRiemannAtlas.locallyPathConnectedSpace
  have hCo : IsOpen C := (hP.1.preimage M.discCover_covering.continuous).connectedComponentIn
  have hcover : connectedComponentIn Kᶜ x ⊆ C ∪ (closure C)ᶜ := by
    intro y hy
    have hyK : y ∉ K := connectedComponentIn_subset Kᶜ x hy
    by_cases hyC : y ∈ C
    · exact Or.inl hyC
    · refine Or.inr fun hycl => hyK (hP.frontier_disc_component_subset_closedNielsen M P z ?_)
      change y ∈ frontier C
      rw [frontier, hCo.interior_eq]
      exact ⟨hycl, hyC⟩
  rcases IsPreconnected.subset_or_subset hCo isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) hcover
      isPreconnected_connectedComponentIn with h | h
  · exact h
  · exact False.elim (h (mem_connectedComponentIn hxN) (subset_closure hx))

/-- Finite actual original area excludes every extra component, so the SAME
selected original lift is exactly its exact stabilizer's genuine Nielsen core. -/
theorem pantsOriginalLift_eq_nielsenCore (hP : IsHyperbolicPairOfPants M P) :
    connectedComponentIn (M.discCover ⁻¹' P) z.val =
      fuchsianNielsenCore (originalHyperbolicDiscGroup (pantsNielsenExtensionModel M P z))
        (pantsNielsenStabilizer_nonElementary M P z hP) := by
  let N := pantsNielsenExtensionModel M P z
  let C := connectedComponentIn (M.discCover ⁻¹' P) z.val
  let hNE := pantsNielsenStabilizer_nonElementary M P z hP
  let K := fuchsianNielsenCore (originalHyperbolicDiscGroup N) hNE
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let : MeasurableSpace (PantsNielsenExtension M P z) := borel _
  let : BorelSpace (PantsNielsenExtension M P z) := ⟨rfl⟩
  let := discRiemannSurface.toRiemannAtlas.locallyPathConnectedSpace
  have hCo : IsOpen C := (hP.1.preimage M.discCover_covering.continuous).connectedComponentIn
  have hsub : C ⊆ closure K := by
    intro x hx
    by_contra hxK
    have hB := hP.offCoreComponent_subset_disc_component M P z hx hxK
    have hproj : N.discCover '' connectedComponentIn (closure K)ᶜ x ⊆
        pantsNielsenKernel M P z := by
      rw [← pantsNielsenExtensionModel_component_image M P z]
      exact image_mono hB
    have hfinite := (measure_mono hproj).trans_lt (pantsNielsenKernel_area_lt_top M P z hP)
    have hinfinite := N.offCoreComponent_area_eq_top hNE x hxK
    rw [hinfinite] at hfinite
    exact lt_irrefl _ hfinite
  apply Set.Subset.antisymm
  · have hi := hCo.subset_interior_iff.mpr hsub
    have hreg : interior (closure K) = K :=
      fuchsianNielsenCore_interior_closure (originalHyperbolicDiscGroup N) hNE
    exact hi.trans hreg.subset
  · intro x hx
    have hregion : (originalHyperbolicDiscGroup N).asFuchsianDisc.nielsenRegion hNE ⊆
        pantsNielsenLiftCarrier M P z := pantsNielsenRegion_subset_originalLift M P z hP
    exact Subtype.val_injective.mem_set_image.mp (hregion hx)

/-- The actual original kernel in the unchanged whole-disk extension is its
own open Nielsen core, with the literal original orbit projection. -/
theorem pantsOriginalKernel_eq_projected_nielsenCore (hP : IsHyperbolicPairOfPants M P) :
    pantsNielsenKernel M P z = (pantsNielsenExtensionModel M P z).discCover ''
      fuchsianNielsenCore (originalHyperbolicDiscGroup (pantsNielsenExtensionModel M P z))
        (pantsNielsenStabilizer_nonElementary M P z hP) := by
  rw [← pantsNielsenExtensionModel_component_image M P z, pantsOriginalLift_eq_nielsenCore M P z hP]

end LowDimensionalTopology.Geometry.Surfaces
