/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalEmbeddedGeodesicNormalization
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNoncompactGeodesicCircle
public import LowDimensionalTopology.Geometry.Surfaces.EssentialSimpleCircleRangeClassUnconditional
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedCuffExistence
import all LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedCuffExistence
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.GeodesicDecomposingSystemExistence

/-! # Maximal extension of actual original geodesic circles

Zorn extension preserves every prescribed circle as the same map. Its trace
family is a maximal original simple geodesic family, because any missing
disjoint geodesic supplies an actual essential circle that can be inserted.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Surfaces
open Teichmuller

/-- Actual geodesic circle traces are equal whenever their unoriented free
classes are equal, including arbitrary original circle parametrizations. -/
theorem EssentialSimpleCircle.geodesic_trace_eq_of_freeClass_eq
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (c d : EssentialSimpleCircle X)
    (hc : ∃ q : OriginalClosedGeodesic M, range q.curve = range c.val)
    (hd : ∃ q : OriginalClosedGeodesic M, range q.curve = range d.val)
    (hclass : c.freeClass = d.freeClass) : range c.val = range d.val := by
  let := R.t2Space
  obtain ⟨q, hq⟩ := hc
  obtain ⟨r, hr⟩ := hd
  obtain ⟨q', hq', hqt⟩ := c.exists_single_traversal_geodesic_of_trace q hq
  obtain ⟨r', hr', hrt⟩ := d.exists_single_traversal_geodesic_of_trace r hr
  obtain ⟨a, hat, haf⟩ := q'.exists_essentialSimpleCircle_general hq'
  obtain ⟨b, hbt, hbf⟩ := r'.exists_essentialSimpleCircle_general hr'
  have hac : a.freeClass = c.freeClass := a.freeClass_eq_of_range_eq c (hat.trans hqt)
  have hbd : b.freeClass = d.freeClass := b.freeClass_eq_of_range_eq d (hbt.trans hrt)
  exact hqt.symm.trans ((trace_eq_of_circle_class_eq q' r' hr' a b haf hbf
    (hac.trans (hclass.trans hbd.symm))).trans hrt)

/-- A disjoint new actual geodesic circle can be added to the actual
multicurve. Distinct free classes follow from geodesic trace uniqueness. -/
theorem IsGeodesicMulticurve.insert_of_disjoint
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} {Y : Set (EssentialSimpleCircle X)}
    (hY : IsGeodesicMulticurve M Y) (c : EssentialSimpleCircle X)
    (hc : ∃ q : OriginalClosedGeodesic M, range q.curve = range c.val)
    (hdis : ∀ d ∈ Y, Disjoint (range c.val) (range d.val)) :
    IsGeodesicMulticurve M (insert c Y) := by
  have hclass (d : EssentialSimpleCircle X) (hd : d ∈ Y) : c.freeClass ≠ d.freeClass := by
    intro heq
    have ht := c.geodesic_trace_eq_of_freeClass_eq d hc (hY.2 d hd) heq
    have hx : c.val 1 ∈ range d.val := ht ▸ mem_range_self 1
    exact disjoint_left.mp (hdis d hd) (mem_range_self 1) hx
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro a ha b hb hab
    rcases mem_insert_iff.mp ha with rfl | haY
    · rcases mem_insert_iff.mp hb with rfl | hbY
      · exact (hab rfl).elim
      · exact hdis b hbY
    · rcases mem_insert_iff.mp hb with rfl | hbY
      · exact (hdis a haY).symm
      · exact hY.1.1 haY hbY hab
  · intro a ha b hb hab
    rcases mem_insert_iff.mp ha with rfl | haY
    · rcases mem_insert_iff.mp hb with rfl | hbY
      · rfl
      · exact (hclass b hbY hab).elim
    · rcases mem_insert_iff.mp hb with rfl | hbY
      · exact (hclass a haY hab.symm).elim
      · exact hY.1.2 haY hbY hab
  · intro a ha
    rcases mem_insert_iff.mp ha with rfl | ha
    · exact hc
    · exact hY.2 a ha

/-- Actual geodesic multicurves are closed under unions of inclusion chains. -/
theorem IsGeodesicMulticurve.sUnion_of_isChain
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} {c : Set (Set (EssentialSimpleCircle X))}
    (hchain : IsChain (· ⊆ ·) c) (hc : ∀ Y ∈ c, IsGeodesicMulticurve M Y) :
    IsGeodesicMulticurve M (⋃₀ c) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro a ha b hb hab
    obtain ⟨Y, hY, haY⟩ := mem_sUnion.mp ha
    obtain ⟨Z, hZ, hbZ⟩ := mem_sUnion.mp hb
    rcases hchain.total hY hZ with hYZ | hZY
    · exact (hc Z hZ).1.1 (hYZ haY) hbZ hab
    · exact (hc Y hY).1.1 haY (hZY hbZ) hab
  · intro a ha b hb hab
    obtain ⟨Y, hY, haY⟩ := mem_sUnion.mp ha
    obtain ⟨Z, hZ, hbZ⟩ := mem_sUnion.mp hb
    rcases hchain.total hY hZ with hYZ | hZY
    · exact (hc Z hZ).1.2 (hYZ haY) hbZ hab
    · exact (hc Y hY).1.2 haY (hZY hbZ) hab
  · intro a ha
    obtain ⟨Y, hY, haY⟩ := mem_sUnion.mp ha
    exact (hc Y hY).2 a haY

/-- Extend a prescribed actual family without changing any of its circles. -/
theorem IsGeodesicMulticurve.exists_maximal_superset
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} {F : Set (EssentialSimpleCircle X)}
    (hF : IsGeodesicMulticurve M F) :
    ∃ Y : Set (EssentialSimpleCircle X), F ⊆ Y ∧ Maximal (IsGeodesicMulticurve M) Y := by
  classical
  refine zorn_subset_nonempty {Y | IsGeodesicMulticurve M Y} ?_ F hF
  intro c hc hchain _hcne
  refine ⟨⋃₀ c, IsGeodesicMulticurve.sUnion_of_isChain hchain (fun Y hY => hc hY), ?_⟩
  exact fun Y hY => Set.subset_sUnion_of_mem hY

/-- The trace family of a maximal actual geodesic multicurve is a maximal
original simple-geodesic family. No choice of replacement circles is made. -/
theorem maximal_geodesicMulticurve_trace_decomposingSystem
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {Y : Set (EssentialSimpleCircle X)}
    (hY : Maximal (IsGeodesicMulticurve M) Y) :
    IsGeodesicDecomposingSystem M ((fun c : EssentialSimpleCircle X => range c.val) '' Y) := by
  let L := (fun c : EssentialSimpleCircle X => range c.val) '' Y
  have hL : IsSimpleGeodesicFamily M L := by
    constructor
    · rintro T ⟨c, hc, rfl⟩
      exact hY.1.single_traversal_witnesses c hc
    · rintro T ⟨c, hc, rfl⟩ V ⟨d, hd, rfl⟩ hne
      exact hY.1.1.1 hc hd (fun he => hne (congrArg (fun a => range a.val) he))
  refine ⟨hL, ?_⟩
  intro K hK hLK T hTK
  by_contra hTL
  obtain ⟨q, hq, hqt⟩ := hK.1 T hTK
  obtain ⟨c, hct, _hcf⟩ := q.exists_essentialSimpleCircle_general hq
  have hcT : range c.val = T := hct.trans hqt
  have hc : ∃ r : OriginalClosedGeodesic M, range r.curve = range c.val := ⟨q, hct.symm⟩
  have hdis (d : EssentialSimpleCircle X) (hd : d ∈ Y) :
      Disjoint (range c.val) (range d.val) := by
    rw [hcT]
    exact hK.2 hTK (hLK (mem_image_of_mem _ hd))
      (fun he => hTL (he.symm ▸ mem_image_of_mem _ hd))
  have hi := hY.1.insert_of_disjoint c hc hdis
  have hcY : c ∈ Y := hY.2 hi (subset_insert c Y) (mem_insert c Y)
  exact hTL ⟨c, hcY, hcT⟩

end LowDimensionalTopology.Geometry.Surfaces
