module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.December2026.DiskGlobalFamilies

/-! # Two local projectivities differ by one target deck transformation -/

@[expose] public section
noncomputable section

open Set Function
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.December2026

open Hyperbolic Surfaces Envelope Collapse

theorem projectivities_of_two_disks {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (S : ClosedHyperbolicSurface X) (T : ClosedHyperbolicSurface Y) (f : X ≃ Y)
    (A B : Matrix3) {U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V)
    (hUn : U.Nonempty) (hVn : V.Nonempty) (hUd : U ⊆ Metric.ball 0 1) (hVd : V ⊆ Metric.ball 0 1)
    (hA : ∀ z, halfPlaneKleinCoordinate z ∈ U → ProjectiveCoverAgreementAt S T f A z)
    (hB : ∀ z, halfPlaneKleinCoordinate z ∈ V → ProjectiveCoverAgreementAt S T f B z)
    (hpres : ∀ L : HalfPlaneLine, ∃ M, f '' projectedCarrier S.model.halfPlaneCover L =
      projectedCarrier T.model.halfPlaneCover M) :
    ∃ g : T.model.halfPlaneDeckGroup, GloballyProportional B (kleinDeckMatrix g.val * A) := by
  classical
  let := T.model.halfPlaneDeckGroup_countable
  let W := graphMeets (realChartSet U) ∩ graphMeets (realChartSet V)
  have hWo : IsOpen W := (graphMeets_open (realChartSet_open hU)).inter
    (graphMeets_open (realChartSet_open hV))
  have hWn : W.Nonempty := graphMeets_inter_nonempty (realChartSet_open hV)
    (realChartSet_nonempty hUn) (realChartSet_nonempty hVn)
  obtain ⟨g, hg⟩ := countable_open_proportional (dualMatrix B)
    (fun g : T.model.halfPlaneDeckGroup => dualMatrix (kleinDeckMatrix g.val * A)) hWo hWn (by
      intro p hp
      obtain ⟨L, hL, hLU, hLV⟩ := native_graph_meets hUd hVd hp.1 hp.2
      obtain ⟨N, hN, hNA⟩ := local_projective_carrier S T f f.bijective A hU hA L
        (graphPlane p) (graphPlane_finrank p) hL hLU (hpres L)
      obtain ⟨M, hM, hMB⟩ := local_projective_carrier S T f f.bijective B hV hB L
        (graphPlane p) (graphPlane_finrank p) hL hLV (hpres L)
      obtain ⟨g, hNM⟩ := (model_projectedCarrier_eq_iff_exists_deck T.model M N).mp
        (hM.symm.trans hN)
      refine ⟨g, proportional_of_native_line (column_ne_zero _ _) (column_ne_zero _ _) M ?_ ?_⟩
      · intro w hw
        exact (mem_mapped_graphPlane B p _).mp ((hMB w).mp hw)
      · intro w hw
        obtain ⟨z, hz, rfl⟩ := hNM.symm ▸ hw
        exact (mem_mapped_graphPlane (kleinDeckMatrix g.val * A) p _).mp
          (mappedKleinPlane_deck A (graphPlane p) g.val z ((hNA z).mp hz)))
  exact ⟨g, globallyProportional_of_dual hg⟩

end LowDimensionalTopology.Geometry.GeodesicRigidity.December2026
