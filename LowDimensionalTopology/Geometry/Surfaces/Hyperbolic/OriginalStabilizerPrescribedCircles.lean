/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalMetricGeodesicCircle
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenStabilizerHomotopyType
public import LowDimensionalTopology.Statements.Teichmuller.OriginalFiniteTypePantsEquivalence

/-! Literal prescribed circle maps enter the actual whole stabilizer through
its isometric inclusion and its literal retraction, preserving essential free
classes, disjointness and actual metric-geodesic traces. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

variable {S Y : Type} [TopologicalSpace S] [TopologicalSpace Y]

/-- An actual split embedding preserves essentiality of the same circle map. -/
def EssentialSimpleCircle.mapRetraction (j : C(S, Y)) (r : C(Y, S))
    (hret : ∀ x, r (j x) = x) (hj : Function.Injective j) (c : EssentialSimpleCircle S) :
    EssentialSimpleCircle Y :=
  ⟨j.comp c.val, hj.comp c.property.1, by
    intro h
    apply c.property.2
    have hn := h.comp_right r
    have he : r.comp (j.comp c.val) = c.val := by ext z; exact hret _
    rwa [he] at hn⟩

theorem EssentialSimpleCircle.mapRetraction_injective (j : C(S, Y)) (r : C(Y, S))
    (hret : ∀ x, r (j x) = x) (hj : Function.Injective j) :
    Function.Injective (EssentialSimpleCircle.mapRetraction j r hret hj) := by
  intro c d he
  apply Subtype.ext
  ext z
  apply hj
  exact congrArg (fun e : EssentialSimpleCircle Y => e.val z) he

/-- The literal retraction reflects both orientations of a free homotopy. -/
theorem EssentialSimpleCircle.mapRetraction_freeClass_eq_iff
    (j : C(S, Y)) (r : C(Y, S)) (hret : ∀ x, r (j x) = x) (hj : Function.Injective j)
    (c d : EssentialSimpleCircle S) :
    (c.mapRetraction j r hret hj).freeClass = (d.mapRetraction j r hret hj).freeClass ↔
      c.freeClass = d.freeClass := by
  have hc : r.comp (c.mapRetraction j r hret hj).val = c.val := by ext z; exact hret _
  have hd : r.comp (d.mapRetraction j r hret hj).val = d.val := by ext z; exact hret _
  have hdr : r.comp ((d.mapRetraction j r hret hj).val.comp circleReversal) =
      d.val.comp circleReversal := by rw [← ContinuousMap.comp_assoc, hd]
  constructor
  · intro h
    apply (EssentialSimpleCircle.freeClass_eq_iff c d).mpr
    rcases (EssentialSimpleCircle.freeClass_eq_iff _ _).mp h with h | h
    · left
      simpa only [hc, hd] using (ContinuousMap.Homotopic.refl r).comp h
    · right
      simpa only [hc, hdr] using (ContinuousMap.Homotopic.refl r).comp h
  · intro h
    apply (EssentialSimpleCircle.freeClass_eq_iff _ _).mpr
    rcases (EssentialSimpleCircle.freeClass_eq_iff c d).mp h with h | h
    · exact Or.inl ((ContinuousMap.Homotopic.refl j).comp h)
    · right
      have hh := (ContinuousMap.Homotopic.refl j).comp h
      simpa only [EssentialSimpleCircle.mapRetraction, ContinuousMap.comp_assoc] using hh

/-- A prescribed multicurve stays the same nonparallel disjoint family under
an actual split embedding; equality of target free classes is reflected. -/
theorem IsMulticurve.mapRetraction (j : C(S, Y)) (r : C(Y, S))
    (hret : ∀ x, r (j x) = x) (hj : Function.Injective j)
    {F : Set (EssentialSimpleCircle S)} (hF : IsMulticurve F) :
    IsMulticurve ((EssentialSimpleCircle.mapRetraction j r hret hj) '' F) := by
  constructor
  · rintro _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ hne
    apply disjoint_left.mpr
    rintro y ⟨z, hz⟩ ⟨w, hw⟩
    have he : c.val z = d.val w := hj (hz.trans hw.symm)
    exact disjoint_left.mp (hF.1 hc hd (fun h => hne (congrArg _ h)))
      (mem_range_self z) ⟨w, he.symm⟩
  · rintro _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ hclass
    exact congrArg _ (hF.2 hc hd ((c.mapRetraction_freeClass_eq_iff j r hret hj d).mp hclass))

/-- A local geodesic in the original point metric becomes a genuine native
closed-geodesic trace under the same isometric split inclusion. -/
theorem exists_originalClosedGeodesic_of_isometric_retraction_circle
    {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
    (G : OriginalCompleteGeodesicBoundaryMetric U A)
    {R : RiemannSurface Y} (M : HyperbolicSurfaceModel R)
    (j : C(S, Y)) (r : C(Y, S)) (hret : ∀ x, r (j x) = x) (hj : Function.Injective j)
    (hmetric : ∀ x y : S, G.metric.dist x y = M.distance (j x) (j y))
    (c : EssentialSimpleCircle S) (hc : OriginalGeodesicCircleImage G c.val) :
    ∃ q : OriginalClosedGeodesic M,
      range q.curve = range (c.mapRetraction j r hret hj).val := by
  obtain ⟨e, heinj, herange, ell, hell, hlocal⟩ := hc
  refine exists_originalClosedGeodesic_of_locally_scaled_circle M
    (c.mapRetraction j r hret hj) (j.comp e) (hj.comp heinj) ?_ ell hell ?_
  · change range (j ∘ e) = range (j ∘ c.val)
    rw [range_comp, range_comp, herange]
  · intro x
    obtain ⟨eps, heps, hd⟩ := hlocal x
    refine ⟨eps, heps, ?_⟩
    intro s hs t ht
    exact (hmetric _ _).symm.trans (hd s hs t ht)

variable {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}

/-- Every original specified circle enters the actual whole stabilizer as
that literal composed circle, not a replacement geodesic representative. -/
def OriginalGeodesicBoundaryInput.stabilizerCircleEmbedding
    (input : OriginalGeodesicBoundaryInput U A) :
    EssentialSimpleCircle S ↪ EssentialSimpleCircle input.stabilizerSurface where
  toFun := EssentialSimpleCircle.mapRetraction input.stabilizerInclusion input.stabilizerRetraction
    input.stabilizerRetraction_inclusion input.stabilizerInclusion_isEmbedding.injective
  inj' := EssentialSimpleCircle.mapRetraction_injective _ _ _ _

/-- The actual given interior geodesic family supplies a genuine geodesic
multicurve in the same stabilizer model, retaining all source parametrizations. -/
theorem IsOriginalInteriorGeodesicMulticurve.map_stabilizer
    (input : OriginalGeodesicBoundaryInput U A)
    {F : Set (EssentialSimpleCircle S)}
    (hF : IsOriginalInteriorGeodesicMulticurve input.toOriginalCompleteGeodesicBoundaryMetric F) :
    IsGeodesicMulticurve input.stabilizerModel (input.stabilizerCircleEmbedding '' F) := by
  refine ⟨hF.1.mapRetraction input.stabilizerInclusion input.stabilizerRetraction
    input.stabilizerRetraction_inclusion input.stabilizerInclusion_isEmbedding.injective, ?_⟩
  rintro _ ⟨c, hc, rfl⟩
  exact exists_originalClosedGeodesic_of_isometric_retraction_circle
    input.toOriginalCompleteGeodesicBoundaryMetric input.stabilizerModel
    input.stabilizerInclusion input.stabilizerRetraction input.stabilizerRetraction_inclusion
    input.stabilizerInclusion_isEmbedding.injective
    (fun x y => (input.stabilizerInclusion_distance x y).symm) c (hF.2.2 c hc)

end LowDimensionalTopology.Geometry.Surfaces
