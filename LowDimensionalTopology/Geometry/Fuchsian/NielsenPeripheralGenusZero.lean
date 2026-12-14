/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Fuchsian.NielsenWholeCappedMap
public import LowDimensionalTopology.Geometry.Surfaces.Topology.CappedPeripheralGenus
public import LowDimensionalTopology.Geometry.Surfaces.Topology.GenusClosedSurfaceCharts
public import LowDimensionalTopology.Geometry.Surfaces.Topology.ThreeSphericalDiscsProved
import all LowDimensionalTopology.Geometry.Surfaces.Topology.ThreeSphericalDiscsProved

/-! Peripheral simple classes on the WHOLE original quotient force zero
genus of its same actual capped Nielsen surface. The proof retains the
whole-quotient map, the actual cap family and the actual open-core square;
no homotopy is silently restricted to a compact cut.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace LowDimensionalTopology.Geometry.Fuchsian
open LeanEval.Topology.ClassificationOfSurfaces
open Surfaces

set_option backward.isDefEq.respectTransparency false in
/-- With no cusp classes, if every essential simple circle in the actual
open core is homotopic on the WHOLE actual quotient to a frontier circle,
the genus in its actual original Nielsen signature is zero. -/
theorem HasNielsenFuchsianSignature.genus_eq_zero_of_peripheral_simple_circles
    {H : Subgroup Mobius.complexMobiusGroup} {P : UnitDiscFuchsianGroup H}
    {hNE : DiscreteGroups.IsNonElementary H} {hFG : H.FG}
    {g : ℕ} {orders : List ℕ} {t : ℕ}
    (h : HasNielsenFuchsianSignature P hNE hFG g orders 0 t)
    (hperipheral : ∀ c : EssentialSimpleCircle (MobiusDomainQuotient P.domain),
      range c.val ⊆ threeBoundaryOpenCore P hNE →
        ∃ d : C(Circle, MobiusDomainQuotient P.domain),
          c.val.Homotopic d ∧ range d ⊆ frontier (threeBoundaryOpenCore P hNE)) : g = 0 := by
  classical
  obtain ⟨w, hw, hwN, J, hc, hv, n, S, hr, hg, _ho, hp, _ht⟩ := h
  let hD := dirichletDomain_isConvexFuchsianPolygon P w hw
  let hfin := finitelyGenerated_dirichlet_sides_finite P hNE hFG w hw
  let hwD := dirichletDomain_center_mem P w hw
  let Pcap := nielsenCappedPresentation hD hNE hFG hfin w hwD hwN J hc hv
  let W := Pcap.PolygonalRealization (nielsenCappedPresentation_valid hD hNE hFG hfin w hwD hwN J hc hv)
  let A := {f : Pcap.Face // f ≠ nielsenCappedOriginalFace hD hNE hFG hfin w hwD hwN J hc hv}
  let cap := nielsenActualCapDisc hD hNE hFG hfin w hwD hwN J hc hv
  let Rg := closedRiemannSurfaceOfGenus g
  let eW : W ≃ₜ GenusSurfaceCarrier g := hg.some.trans (genusSurfaceHomeomorph g).symm
  let := Rg.connectedSpace
  let : ConnectedSpace W := eW.symm.surjective.connectedSpace eW.symm.continuous
  have hW : GraphMinor.Surface.IsClosedSurface W := hg.graphMinorClosedSurface
  let index : Fin (Fintype.card A) ≃ A := (Fintype.equivFin A).symm
  let caps (i : Fin (Fintype.card A)) : Set W := range (cap (index i))
  have hcap (i : Fin (Fintype.card A)) : GraphMinor.Surface.IsClosedDisc (caps i) :=
    ⟨graphMinorClosedDiscHomeomorph.trans
      (nielsenActualCapDisc_isClosedEmbedding hD hNE hFG hfin w hwD hwN J hc hv (index i)).isEmbedding.toHomeomorph⟩
  have hdis : Pairwise (fun i j : Fin (Fintype.card A) => Disjoint (caps i) (caps j)) := by
    intro i j hij
    change Disjoint
      (range (nielsenActualCapDisc hD hNE hFG hfin w hwD hwN J hc hv (index i)))
      (range (nielsenActualCapDisc hD hNE hFG hfin w hwD hwN J hc hv (index j)))
    rw [nielsenActualCapDisc_range hD hNE hFG hfin w hwD hwN J hc hv (index i),
      nielsenActualCapDisc_range hD hNE hFG hfin w hwD hwN J hc hv (index j)]
    exact nielsenCappedClosedCap_pairwise_disjoint hD hNE hFG hfin w hwD hwN J hc hv
      (fun h => hij (index.injective h))
  have hUnion : (⋃ f : A, range (cap f)) = ⋃ i : Fin (Fintype.card A), caps i := by
    ext x
    constructor
    · rintro hx
      obtain ⟨f, hf⟩ := mem_iUnion.mp hx
      obtain ⟨i, rfl⟩ := index.surjective f
      exact mem_iUnion.mpr ⟨i, hf⟩
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨index i, hi⟩
  have hfinite := finite_sided_polygon_parabolic_classes_finite hD hfin
  let : IsEmpty (FuchsianCyclicConjugacyClasses P.asFuchsianDisc .parabolic) :=
    (Nat.card_eq_zero.mp hp.symm).resolve_right hfinite.not_infinite
  let E : threeBoundaryOpenCore P hNE ≃ₜ ↥((⋃ i, caps i)ᶜ) :=
    (nielsenOpenCoreCappedComplementHomeomorph hD hNE hFG hfin w hwD hwN J hc hv S hr).trans
      (Homeomorph.setCongr (congrArg (fun T : Set W => Tᶜ) hUnion))
  obtain ⟨F, _hFi, _hmiss, _hclosed, hopen, hfront⟩ :=
    exists_nielsen_whole_quotient_capped_map hD hNE hFG hfin w hwD hwN J hc hv S hr
  apply capped_genus_eq_zero_of_peripheral_simple_circles hg hW (Fintype.card A) caps hcap hdis
    (threeBoundaryOpenCore P hNE) E F (fun x => hopen x) _ hperipheral
  intro d hd
  obtain ⟨f, hf⟩ := hfront d hd
  refine ⟨index.symm f, ?_⟩
  simpa only [caps, index.apply_symm_apply] using hf

end LowDimensionalTopology.Geometry.Fuchsian
