/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalStabilizerPrescribedCircles
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicMulticurveMaximalExtension

/-! Original maximal interior families exclude every actual simple geodesic
contained in their complement inside an isometric split ambient model. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Teichmuller
open LowDimensionalTopology.Unproved.Teichmuller
variable {S Y : Type} [TopologicalSpace S] [TopologicalSpace Y]
  {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
  (G : OriginalCompleteGeodesicBoundaryMetric U A) {R : RiemannSurface Y}
  (M : HyperbolicSurfaceModel R) (i : C(S, Y)) (r : C(Y, S))
  (hret : ∀ x, r (i x) = x) (hi : Function.Injective i)
  (hmetric : ∀ x y, M.distance (i x) (i y) = G.metric.dist x y)

include r hret hmetric in
/-- Pull the same simple full geodesic trace back through the actual isometric inclusion. -/
theorem exists_original_circle_of_simple_geodesic_in_split_image
    (V : Set S) (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → Y))
    (hsub : range q.curve ⊆ i '' V) :
    ∃ c : EssentialSimpleCircle S, i '' range c.val = range q.curve ∧
      range c.val ⊆ V ∧ OriginalGeodesicCircleImage G c.val := by
  obtain ⟨cY, hct, _⟩ := q.exists_essentialSimpleCircle_general hq
  have hir {y : Y} (hy : y ∈ range q.curve) : i (r y) = y := by
    obtain ⟨x, _, hx⟩ := hsub hy
    rw [← hx, hret]
  let cS : C(Circle, S) := r.comp cY.val
  have hcS : Function.Injective cS := by
    intro z w h
    apply cY.property.1
    exact (hir (hct ▸ mem_range_self z)).symm.trans
      ((congrArg i h).trans (hir (hct ▸ mem_range_self w)))
  have heq : i.comp cS = cY.val := by
    apply ContinuousMap.ext
    intro z
    exact hir (hct ▸ mem_range_self z)
  let c : EssentialSimpleCircle S := ⟨cS, hcS, by
    intro hn
    apply cY.property.2
    simpa only [heq] using hn.comp_right i⟩
  have hcsource : range c.val ⊆ V := by
    rintro x ⟨z, rfl⟩
    obtain ⟨x, hx, he⟩ := hsub (hct ▸ mem_range_self z)
    change r (cY.val z) ∈ V
    rw [← he, hret]
    exact hx
  refine ⟨c, ?_, hcsource, ?_⟩
  · rw [← range_comp]
    exact (congrArg (fun f : C(Circle, Y) => range f) heq).trans hct
  · obtain ⟨aY, haY, haTrace, ell, hell, hlocal⟩ := q.exists_constantSpeed_circle hq
    let aS : C(Circle, S) := r.comp aY
    have haS : Function.Injective aS := by
      intro z w h
      apply haY
      exact (hir (haTrace ▸ mem_range_self z)).symm.trans
        ((congrArg i h).trans (hir (haTrace ▸ mem_range_self w)))
    refine ⟨aS, haS, ?_, ell, hell, ?_⟩
    · change range (r ∘ aY) = range (r ∘ cY.val)
      rw [range_comp, range_comp, haTrace, hct]
    · intro t
      obtain ⟨eps, heps, hd⟩ := hlocal t
      refine ⟨eps, heps, ?_⟩
      intro s hs u hu
      change G.metric.dist _ _ = ell * |s - u|
      rw [← hmetric]
      change M.distance (i (r (aY (Circle.exp (2 * Real.pi * s)))))
        (i (r (aY (Circle.exp (2 * Real.pi * u))))) = ell * |s - u|
      rw [hir (haTrace ▸ mem_range_self _), hir (haTrace ▸ mem_range_self _)]
      exact hd s hs u hu

include r hret hi hmetric in
/-- No simple whole-model geodesic can hide in the uncut original interior. -/
theorem maximal_originalInteriorMulticurve_no_geodesic
    (C : Set (EssentialSimpleCircle S))
    (hmax : Maximal (IsOriginalInteriorGeodesicMulticurve G) C)
    (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → Y)) :
    ¬ range q.curve ⊆ i '' ((U : Set S) \ hubbardCurveUnion C) := by
  intro hsub
  obtain ⟨c, htrace, hcsub, hcgeo⟩ :=
    exists_original_circle_of_simple_geodesic_in_split_image G M i r hret hmetric _ q hq hsub
  have hdis (d : EssentialSimpleCircle S) (hd : d ∈ C) : Disjoint (range c.val) (range d.val) := by
    apply disjoint_left.mpr
    intro x hx hxd
    exact (hcsub hx).2 (mem_iUnion₂.mpr ⟨d, hd, hxd⟩)
  have hclass (d : EssentialSimpleCircle S) (hd : d ∈ C) : c.freeClass ≠ d.freeClass := by
    intro heq
    let cm := c.mapRetraction i r hret hi
    let dm := d.mapRetraction i r hret hi
    have hcm : range cm.val = range q.curve := by
      change range (i ∘ c.val) = _
      rw [range_comp]
      exact htrace
    have hdm := exists_originalClosedGeodesic_of_isometric_retraction_circle G M i r hret hi
      (fun x y => (hmetric x y).symm) d (hmax.1.2.2 d hd)
    have ht := cm.geodesic_trace_eq_of_freeClass_eq dm ⟨q, hcm.symm⟩ hdm
      ((c.mapRetraction_freeClass_eq_iff i r hret hi d).mpr heq)
    have hx : i (c.val 1) ∈ range dm.val := ht ▸ (show i (c.val 1) ∈ range cm.val from mem_range_self 1)
    obtain ⟨z, hz⟩ := hx
    exact disjoint_left.mp (hdis d hd) (mem_range_self 1) ⟨z, hi hz⟩
  have hins : IsOriginalInteriorGeodesicMulticurve G (insert c C) := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro a ha b hb hab
      rcases mem_insert_iff.mp ha with rfl | haC
      · rcases mem_insert_iff.mp hb with rfl | hbC
        · exact (hab rfl).elim
        · exact hdis b hbC
      · rcases mem_insert_iff.mp hb with rfl | hbC
        · exact (hdis a haC).symm
        · exact hmax.1.1.1 haC hbC hab
    · intro a ha b hb hab
      rcases mem_insert_iff.mp ha with rfl | haC
      · rcases mem_insert_iff.mp hb with rfl | hbC
        · rfl
        · exact (hclass b hbC hab).elim
      · rcases mem_insert_iff.mp hb with rfl | hbC
        · exact (hclass a haC hab.symm).elim
        · exact hmax.1.1.2 haC hbC hab
    · intro a ha
      rcases mem_insert_iff.mp ha with rfl | ha
      · exact fun x hx => (hcsub hx).1
      · exact hmax.1.2.1 a ha
    · intro a ha
      rcases mem_insert_iff.mp ha with rfl | ha
      · exact hcgeo
      · exact hmax.1.2.2 a ha
  have hcC := hmax.2 hins (subset_insert c C) (mem_insert c C)
  exact (hcsub (mem_range_self 1)).2 (mem_iUnion₂.mpr ⟨c, hcC, mem_range_self 1⟩)

end LowDimensionalTopology.Geometry.Surfaces
