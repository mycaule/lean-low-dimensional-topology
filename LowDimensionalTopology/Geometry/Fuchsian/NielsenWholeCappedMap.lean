/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Fuchsian.PantsCoreCappedComplement

/-! The actual WHOLE Nielsen quotient maps into the same capped surface
used by the open-core cap-complement homeomorphism. The original closed
and open core squares hold pointwise. Every continuous frontier circle
maps into one actual cap. Thus homotopies on the whole extension, rather
than merely on its compact cut, can be transported to the same cap model.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace LowDimensionalTopology.Geometry.Fuchsian
open LeanEval.Topology.ClassificationOfSurfaces
open FiniteCyclicPresentation

variable {H : Subgroup Mobius.complexMobiusGroup} {P : UnitDiscFuchsianGroup H}
  {D : Set P.domain.carrier} (hD : IsConvexFuchsianPolygon P D)
  (hNE : DiscreteGroups.IsNonElementary H) (hFG : H.FG)
  (hfin : {T : Set P.domain.carrier | IsFuchsianPolygonSide P D T}.Finite)
  (w : P.domain.carrier) (hwD : w ∈ D) (hwN : w ∈ fuchsianNielsenCore P hNE)
  (J : Moise.PolygonalCircle)
  (hc : J.carrier = Polygon.discPolygonKleinPlane ''
    (⋃ s : NielsenBoundarySide hD hNE, s.carrier))
  (hv : ∀ p, J.IsVertexPoint p ↔ p ∈ Polygon.discPolygonKleinPlane ''
    nielsenCanonicalBoundaryMarks hD hNE hFG)
  {n : ℕ} (S : Polygon.CyclicDiscPolygonSupportData n)
  (hr : S.toCenteredData.kleinRegion =
    fuchsianPolygonCompactKlein P (D ∩ fuchsianNielsenCore P hNE))

local notation "Pcap" => nielsenCappedPresentation hD hNE hFG hfin w hwD hwN J hc hv
local notation "valid" => nielsenCappedPresentation_valid hD hNE hFG hfin w hwD hwN J hc hv
local notation "W" => FiniteCyclicPresentation.PolygonalRealization (Pcap) (valid)
local notation "A" => {f : FiniteCyclicPresentation.Face (Pcap) //
  f ≠ nielsenCappedOriginalFace hD hNE hFG hfin w hwD hwN J hc hv}
local notation "Ecore" => nielsenWholeCoreCappedEmbedding hD hNE hFG hfin w hwD hwN J hc hv S hr
local notation "Eopen" => nielsenOpenCoreCappedEmbedding hD hNE hFG hfin w hwD hwN J hc hv S hr
local notation "cap" => nielsenActualCapDisc hD hNE hFG hfin w hwD hwN J hc hv
local notation "marks" => nielsenCappedEndMarks hD hNE hFG hfin w hwD hwN J hc hv S hr

/-- The same actual capped realization receives the WHOLE actual quotient.
The map retains both core embeddings pointwise, misses precisely the actual
end marks, and sends every entire actual frontier circle into one real cap. -/
theorem exists_nielsen_whole_quotient_capped_map :
    ∃ F : C(Surfaces.MobiusDomainQuotient P.domain, W),
      Topology.IsEmbedding F ∧ (∀ x, F x ∉ marks) ∧
      (∀ x : threeBoundaryClosedCore P hNE, F x.val = Ecore x) ∧
      (∀ x : threeBoundaryOpenCore P hNE, F x.val = Eopen x) ∧
      ∀ c : C(Circle, Surfaces.MobiusDomainQuotient P.domain),
        range c ⊆ frontier (threeBoundaryOpenCore P hNE) →
          ∃ f : A, range (F.comp c) ⊆ range (cap f) := by
  obtain ⟨E, hE, _hEinv⟩ :=
    nielsenWholeQuotient_same_capped_surface hD hNE hFG hfin w hwD hwN J hc hv S hr
  let F : C(Surfaces.MobiusDomainQuotient P.domain, W) :=
    ⟨fun x => (E x).val, continuous_subtype_val.comp E.continuous⟩
  have hcore (x : threeBoundaryClosedCore P hNE) : F x.val = Ecore x := by
    have hh := congrArg Subtype.val (hE none x)
    exact hh.trans (nielsenWholeQuotientPieceHomeomorph_core_coe hD hNE hFG hfin w hwD hwN J hc hv S hr x)
  refine ⟨F, Topology.IsEmbedding.subtypeVal.comp E.isEmbedding, fun x => (E x).property,
    hcore, fun x => hcore ⟨x.val, threeBoundaryOpenCore_subset_closed P hNE x.property⟩, ?_⟩
  intro c hfront
  have hx : c 1 ∈ frontier (threeBoundaryOpenCore P hNE) := hfront (mem_range_self 1)
  rw [← nielsenProjectedBoundaryCycles_eq_openCore_frontier hD hNE hFG hfin w hwD hwN J hc hv] at hx
  obtain ⟨b, hxb⟩ := mem_iUnion.mp hx
  have hcsub : range c ⊆ nielsenProjectedBoundaryCycle hD hNE hFG hfin w hwD hwN J hc hv b := by
    rw [← nielsenProjectedBoundaryCycle_eq_connectedComponentIn hD hNE hFG hfin w hwD hwN J hc hv b hxb]
    exact (isPreconnected_range c.continuous).subset_connectedComponentIn (mem_range_self 1) hfront
  let index := nielsenCappedCapBoundaryCycleEquiv hD hNE hFG hfin w hwD hwN J hc hv
  obtain ⟨f, hf⟩ := index.surjective b
  refine ⟨f, ?_⟩
  rintro _ ⟨z, rfl⟩
  have hz : c z ∈ threeBoundaryClosedCore P hNE := by
    rw [← closure_threeBoundaryOpenCore]
    exact frontier_subset_closure (hfront (mem_range_self z))
  change F (c z) ∈ range (cap f)
  rw [hcore ⟨c z, hz⟩]
  apply (nielsenWholeCoreCappedEmbedding_mem_cap_iff hD hNE hFG hfin w hwD hwN J hc hv S hr _ f).mpr
  change c z ∈ nielsenProjectedBoundaryCycle hD hNE hFG hfin w hwD hwN J hc hv (index f)
  rw [hf]
  exact hcsub (mem_range_self z)

end LowDimensionalTopology.Geometry.Fuchsian
