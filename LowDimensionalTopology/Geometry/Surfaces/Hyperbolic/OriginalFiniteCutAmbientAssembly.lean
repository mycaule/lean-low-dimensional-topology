/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalFiniteCutAmbient
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalInteriorCutMaximality

/-! Combine the actual original interior cuts with the actual retained cuffs
inside one isometric split whole model. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic
open LowDimensionalTopology.Geometry.Teichmuller

/-- All geometric and maximality fields are derived for the literal union of
new original cuts and the pre-existing whole-model boundary geodesics. -/
theorem exists_finiteCutAmbient_of_isometric_split
    {S Y : Type} [TopologicalSpace S] [TopologicalSpace Y]
    {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
    (G : OriginalCompleteGeodesicBoundaryMetric U A) {R : RiemannSurface Y}
    (M : HyperbolicSurfaceModel R) (i : C(S, Y)) (r : C(Y, S))
    (hret : ∀ x, r (i x) = x) (hi : IsClosedEmbedding i)
    (hmetric : ∀ x y, M.distance (i x) (i y) = G.metric.dist x y)
    (hinterior : i '' (U : Set S) = interior (range i))
    (hclosure : closure (i '' (U : Set S)) = range i)
    (harea : letI : MeasurableSpace Y := borel _
      letI : BorelSpace Y := ⟨rfl⟩; M.areaMeasure (range i) < ⊤)
    (hNE : DiscreteGroups.IsNonElementary M.group)
    (C : Set (EssentialSimpleCircle S)) (hCfinite : C.Finite)
    (hmax : Maximal (IsOriginalInteriorGeodesicMulticurve G) C)
    (B : Set (EssentialSimpleCircle Y)) (hBfinite : B.Finite) (hBgeo : IsGeodesicMulticurve M B)
    (hBunion : hubbardCurveUnion B = i '' (U : Set S)ᶜ) :
    ∃ L : Set (Set Y), OriginalFiniteCutAmbient G C M L i := by
  let N : Set (Set Y) := (fun c : EssentialSimpleCircle S => i '' range c.val) '' C
  let Q : Set (Set Y) := (fun c : EssentialSimpleCircle Y => range c.val) '' B
  let L := N ∪ Q
  have hCN : IsGeodesicMulticurve M
      ((EssentialSimpleCircle.mapRetraction i r hret hi.injective) '' C) := by
    refine ⟨hmax.1.1.mapRetraction i r hret hi.injective, ?_⟩
    rintro _ ⟨c, hc, rfl⟩
    exact exists_originalClosedGeodesic_of_isometric_retraction_circle G M i r hret hi.injective
      (fun x y => (hmetric x y).symm) c (hmax.1.2.2 c hc)
  have hcross (c : EssentialSimpleCircle S) (hc : c ∈ C)
      (d : EssentialSimpleCircle Y) (hd : d ∈ B) :
      Disjoint (i '' range c.val) (range d.val) := by
    apply disjoint_left.mpr
    rintro y ⟨x, hx, hix⟩ hy
    have hB : y ∈ hubbardCurveUnion B := mem_iUnion₂.mpr ⟨d, hd, hy⟩
    rw [hBunion] at hB
    obtain ⟨z, hz, hiz⟩ := hB
    have he : x = z := hi.injective (hix.trans hiz.symm)
    exact hz (he ▸ hmax.1.2.1 c hc hx)
  refine ⟨L, ?_⟩
  refine
    { non_elementary := hNE
      embedding := hi
      distance := hmetric
      interior_image := hinterior
      closure_image := hclosure
      area := harea
      finite := (hCfinite.image _).union (hBfinite.image _)
      disjoint := ?_
      geodesic := ?_
      cut_union := ?_
      cuts := fun c hc => Or.inl ⟨c, hc, rfl⟩
      maximal := fun q hq => maximal_originalInteriorMulticurve_no_geodesic G M i r hret
        hi.injective hmetric C hmax q hq }
  · intro T hT V hV hTV
    rcases hT with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
    · rcases hV with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
      · exact disjoint_image_of_injective hi.injective
          (hmax.1.1.1 hc hd (fun he => hTV (congrArg (fun a : EssentialSimpleCircle S => i '' range a.val) he)))
      · exact hcross c hc d hd
    · rcases hV with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
      · exact (hcross d hd c hc).symm
      · exact hBgeo.1.1 hc hd (fun he => hTV (congrArg (fun a : EssentialSimpleCircle Y => range a.val) he))
  · intro T hT
    rcases hT with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
    · let cm := c.mapRetraction i r hret hi.injective
      obtain ⟨q, hq, htrace⟩ := hCN.single_traversal_witnesses cm ⟨c, hc, rfl⟩
      refine ⟨q, hq, htrace.trans ?_⟩
      change range (i ∘ c.val) = i '' range c.val
      exact range_comp i c.val
    · exact hBgeo.single_traversal_witnesses c hc
  · ext y
    constructor
    · rintro ⟨T, hT, hy⟩
      rcases hT with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
      · obtain ⟨x, hx, hix⟩ := hy
        exact ⟨x, Or.inl (mem_iUnion₂.mpr ⟨c, hc, hx⟩), hix⟩
      · have hB : y ∈ hubbardCurveUnion B := mem_iUnion₂.mpr ⟨c, hc, hy⟩
        rw [hBunion] at hB
        obtain ⟨x, hx, hix⟩ := hB
        exact ⟨x, Or.inr hx, hix⟩
    · rintro ⟨x, hx | hx, hix⟩
      · obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp hx
        exact ⟨i '' range c.val, Or.inl ⟨c, hc, rfl⟩, x, hxc, hix⟩
      · have hBi : y ∈ i '' (U : Set S)ᶜ := ⟨x, hx, hix⟩
        have hB : y ∈ hubbardCurveUnion B := hBunion.symm.subset hBi
        obtain ⟨c, hc, hy⟩ := mem_iUnion₂.mp hB
        exact ⟨range c.val, Or.inr ⟨c, hc, rfl⟩, hy⟩

end LowDimensionalTopology.Geometry.Surfaces
