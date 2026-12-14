/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Fuchsian.NielsenWholeCappedMap
public import LowDimensionalTopology.Geometry.Surfaces.Topology.CappedSpherePeripheralCount
public import LowDimensionalTopology.Geometry.Surfaces.Topology.GenusClosedSurfaceCharts
public import LowDimensionalTopology.Geometry.Surfaces.Topology.ThreeSphericalDiscsProved
import all LowDimensionalTopology.Geometry.Surfaces.Topology.ThreeSphericalDiscsProved

/-!
# A spherical actual Nielsen core with peripheral simple classes has at most three ends

The raw signature supplies the same actual capped surface, genuine complete
cap family and original end marks. Its whole-extension embedding retains the
actual open-core square and sends every actual frontier circle into one cap.
The genuine separating-circle construction therefore excludes four or more
boundary ends when every simple essential class in the open core is
peripheral on the same whole quotient.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace LowDimensionalTopology.Geometry.Fuchsian
open LeanEval.Topology.ClassificationOfSurfaces
open Surfaces

set_option backward.isDefEq.respectTransparency false in
/-- The actual original genus-zero, cusp-free Nielsen signature has at
most three boundary ends if all original open-core essential simple circles
are peripheral on the unchanged WHOLE quotient. -/
theorem HasNielsenFuchsianSignature.boundary_count_le_three_of_peripheral_simple_circles
    {H : Subgroup Mobius.complexMobiusGroup} {P : UnitDiscFuchsianGroup H}
    {hNE : DiscreteGroups.IsNonElementary H} {hFG : H.FG}
    {orders : List ℕ} {t : ℕ}
    (h : HasNielsenFuchsianSignature P hNE hFG 0 orders 0 t)
    (hperipheral : ∀ c : EssentialSimpleCircle (MobiusDomainQuotient P.domain),
      range c.val ⊆ threeBoundaryOpenCore P hNE →
        ∃ d : C(Circle, MobiusDomainQuotient P.domain),
          c.val.Homotopic d ∧ range d ⊆ frontier (threeBoundaryOpenCore P hNE)) : t ≤ 3 := by
  classical
  obtain ⟨w, hw, hwN, J, hc, hv, n, S, hr, hg, _ho, hp, ht⟩ := h
  let hD := dirichletDomain_isConvexFuchsianPolygon P w hw
  let hfin := finitelyGenerated_dirichlet_sides_finite P hNE hFG w hw
  let hwD := dirichletDomain_center_mem P w hw
  let Pcap := nielsenCappedPresentation hD hNE hFG hfin w hwD hwN J hc hv
  let W := Pcap.PolygonalRealization (nielsenCappedPresentation_valid hD hNE hFG hfin w hwD hwN J hc hv)
  let A := {f : Pcap.Face // f ≠ nielsenCappedOriginalFace hD hNE hFG hfin w hwD hwN J hc hv}
  let cap := nielsenActualCapDisc hD hNE hFG hfin w hwD hwN J hc hv
  have hW : GraphMinor.Surface.IsClosedSurface W := hg.graphMinorClosedSurface
  have hsphere : GraphMinor.Surface.IsSphere W := by
    let e : OnePoint GraphMinor.Surface.EuclideanPlane ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      onePointEquivSphereOfFinrankEq (by simp)
    exact ⟨hg.some.trans e.symm⟩
  let index : Fin (Fintype.card A) ≃ A := (Fintype.equivFin A).symm
  let caps (i : Fin (Fintype.card A)) : Set W := range (cap (index i))
  have hcap (i : Fin (Fintype.card A)) : GraphMinor.Surface.IsClosedDisc (caps i) :=
    ⟨graphMinorClosedDiscHomeomorph.trans
      (nielsenActualCapDisc_isClosedEmbedding hD hNE hFG hfin w hwD hwN J hc hv (index i)).isEmbedding.toHomeomorph⟩
  have hdis : Pairwise (fun i j : Fin (Fintype.card A) => Disjoint (caps i) (caps j)) := by
    intro i j hij
    dsimp only [caps, cap]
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
  obtain ⟨F, hFi, hmiss, _hclosed, hopen, hfront⟩ :=
    exists_nielsen_whole_quotient_capped_map hD hNE hFG hfin w hwD hwN J hc hv S hr
  let p (i : Fin (Fintype.card A)) : W := cap (index i) 0
  have hpCap (i : Fin (Fintype.card A)) : p i ∈ caps i := mem_range_self _
  have hpMiss (i : Fin (Fintype.card A)) : p i ∉ range F := by
    rintro ⟨x, hx⟩
    apply hmiss x
    rw [hx]
    exact (nielsenActualCapDisc_mem_endMarks_iff hD hNE hFG hfin w hwD hwN J hc hv S hr (index i) 0).mpr rfl
  have hcount : Fintype.card A ≤ 3 := by
    apply capped_sphere_cap_count_le_three_of_peripheral_simple_circles hW hsphere
      (Fintype.card A) caps hcap hdis p hpCap (threeBoundaryOpenCore P hNE) E F hFi hpMiss
      (fun x => hopen x) _ hperipheral
    intro d hd
    obtain ⟨f, hf⟩ := hfront d hd
    refine ⟨index.symm f, ?_⟩
    simpa only [caps, index.apply_symm_apply] using hf
  have hcard : Fintype.card A = t := by
    rw [← Nat.card_eq_fintype_card, nielsenCappedCapFaceCount_eq hD hNE hFG hfin w hwD hwN J hc hv,
      ← ht]
  exact hcard ▸ hcount

end LowDimensionalTopology.Geometry.Fuchsian
