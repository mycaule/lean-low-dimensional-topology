module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalFiniteAreaGeodesicRegionCore

/-! A nonempty retained geodesic boundary forces the whole original
extension to have infinite area. Its actual finite-area region is the closed
Nielsen core; an actual point outside it lies in an infinite-area off-core
component. No funnel or area conclusion is supplied as an assumption. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped ENNReal

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic LowDimensionalTopology.Geometry.Teichmuller

theorem OriginalGeodesicBoundaryRegion.areaMeasure_univ_eq_top
    {Y : Type} [TopologicalSpace Y] {RY : RiemannSurface Y}
    {M : HyperbolicSurfaceModel RY} (D : OriginalGeodesicBoundaryRegion M) :
    letI : MeasurableSpace Y := borel Y
    letI : BorelSpace Y := ⟨rfl⟩
    M.areaMeasure univ = ⊤ := by
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  obtain ⟨c, hc⟩ := D.boundary_nonempty
  have hcU : c.val (1 : Circle) ∈ hubbardCurveUnion D.boundary :=
    mem_iUnion.mpr ⟨c, mem_iUnion.mpr ⟨hc, ⟨1, rfl⟩⟩⟩
  obtain ⟨z, hz⟩ := M.discCover_surjective (c.val (1 : Circle))
  have hzF : z ∈ frontier D.region := by
    rw [D.frontier_eq]
    change M.discCover z ∈ hubbardCurveUnion D.boundary
    exact hz.symm ▸ hcU
  have hproper : D.region ≠ univ := by
    intro he
    rw [he, frontier_univ] at hzF
    exact hzF
  obtain ⟨w, hw⟩ := Set.nonempty_compl.mpr hproper
  have hwCore : w ∉ closure
      (Fuchsian.fuchsianNielsenCore (originalHyperbolicDiscGroup M) D.non_elementary) := by
    rw [← D.eq_closedNielsenCore]
    exact hw
  have hi := M.offCoreComponent_area_eq_top D.non_elementary w hwCore
  exact top_unique (hi ▸ measure_mono (subset_univ _))

end LowDimensionalTopology.Geometry.Surfaces
