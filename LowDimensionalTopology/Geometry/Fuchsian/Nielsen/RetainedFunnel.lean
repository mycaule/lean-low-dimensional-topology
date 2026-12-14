module
public import LowDimensionalTopology.Geometry.Fuchsian.Nielsen.OpenFunnelGeometry

/-! A closed region with frontier in the closed Nielsen core either omits
an entire exterior component or retains its whole closed standard funnel. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Fuchsian
open Hyperbolic

/-- An actual off-core point of a closed region whose frontier lies in the
closed core forces a whole canonical closed funnel into that same region.
No finite-area or finite-generation assumption is required. -/
theorem UnitDiscFuchsianGroup.exists_closedFunnel_subset_of_offCore
    {H : Subgroup Mobius.complexMobiusGroup} (D : UnitDiscFuchsianGroup H)
    (hNE : DiscreteGroups.IsNonElementary H)
    (K : Set D.domain.carrier) (hK : IsClosed K)
    (hfront : frontier K ⊆ closure (fuchsianNielsenCore D hNE))
    (w : D.domain.carrier) (hw : w ∈ fuchsianNielsenCore D hNE)
    {x : D.domain.carrier} (hx : x ∈ K)
    (hxcore : x ∉ closure (fuchsianNielsenCore D hNE)) :
    ∃ L : DiscLine, L ∈ nielsenBoundaryDiscLineFamily D hNE ∧
      nielsenOriginalClosedFunnel D L w ⊆ K := by
  have hxcover : x ∈ closure (fuchsianNielsenCore D hNE) ∪
      ⋃ L : nielsenBoundaryDiscLineFamily D hNE, nielsenOriginalClosedFunnel D L.val w := by
    rw [← nielsenOriginalClosedFunnels_cover D hNE w hw]
    exact mem_univ x
  obtain ⟨L, hxF⟩ := mem_iUnion.mp (hxcover.resolve_left hxcore)
  have hcut := nielsenOriginalClosedFunnel_inter_core_closure D hNE L.val L.property w hw
  have hgeo := nielsenOriginalOpenFunnel_geometry D hNE L.val L.property w hw
  have hxopen : x ∈ nielsenOriginalOpenFunnel D L.val w :=
    ⟨hxF, fun ha => hxcore ((hcut.symm ▸ ha).2)⟩
  have hopen : nielsenOriginalOpenFunnel D L.val w ⊆ interior K ∪ Kᶜ := by
    intro z hz
    have hzcore : z ∉ closure (fuchsianNielsenCore D hNE) := by
      intro h
      exact hz.2 (hcut ▸ (show z ∈ nielsenOriginalClosedFunnel D L.val w ∩
        closure (fuchsianNielsenCore D hNE) from ⟨hz.1, h⟩))
    by_cases hzK : z ∈ K
    · exact Or.inl ((mem_interior_iff_notMem_frontier hzK).mpr (fun h => hzcore (hfront h)))
    · exact Or.inr hzK
  have hsub : nielsenOriginalOpenFunnel D L.val w ⊆ interior K := by
    rcases IsPreconnected.subset_or_subset isOpen_interior hK.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset) hopen hgeo.2.2.1.isPreconnected with h | h
    · exact h
    · exact False.elim (h hxopen hx)
  refine ⟨L.val, L.property, ?_⟩
  rw [← hgeo.2.2.2.1]
  exact closure_minimal (hsub.trans interior_subset) hK

end LowDimensionalTopology.Geometry.Fuchsian
