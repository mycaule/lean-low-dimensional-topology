/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalFiniteCutAmbientAssembly
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalFiniteTypeCore

/-! The original finite-type no-funnel hypotheses produce the whole-model
ambient for a prescribed finite maximal cut family, including retained cuffs. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic
open LowDimensionalTopology.Geometry.Teichmuller

/-- The complete actual ambient is a conclusion of the original finite-type
hypotheses. Neither model, area, boundary geodesics nor complement maximality
is requested as an additional certificate. -/
theorem OriginalCompleteGeodesicBoundaryMetric.exists_finiteCutAmbient
    {S : Type} [TopologicalSpace S] {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
    (G : OriginalCompleteGeodesicBoundaryMetric U A)
    (hfinite : HasFiniteRetainedConformalPresentation U A) (hnegative : OriginalNegativeEulerBetti S)
    (hno : OriginalHasNoFunnelEnds G) (C : Set (EssentialSimpleCircle S)) (hCfinite : C.Finite)
    (hmax : Maximal (IsOriginalInteriorGeodesicMulticurve G) C) :
    ∃ (Y : Type) (tY : TopologicalSpace Y), letI := tY
      ∃ (R : RiemannSurface Y) (M : HyperbolicSurfaceModel R) (L : Set (Set Y)) (i : C(S, Y)),
        OriginalFiniteCutAmbient G C M L i := by
  rcases Set.eq_empty_or_nonempty (U : Set S)ᶜ with hB | hB
  · obtain ⟨R, M, _, _, _, hmetric, hNE, _, harea⟩ :=
      G.exists_boundaryless_finite_area_model hB hfinite hnegative hno
    have hU : (U : Set S) = univ := eq_univ_iff_forall.mpr (originalInterior_full_of_empty_boundary U hB)
    let i : C(S, S) := ContinuousMap.id S
    have hret (x : S) : i (i x) = x := rfl
    have hi : IsClosedEmbedding i := IsClosedEmbedding.id
    have hinterior : i '' (U : Set S) = interior (range i) := by
      change id '' (U : Set S) = interior (range id)
      simp only [hU, image_id, range_id, interior_univ]
    have hclosure : closure (i '' (U : Set S)) = range i := by
      change closure (id '' (U : Set S)) = range id
      simp only [hU, image_id, range_id, closure_univ]
    have harea' : letI : MeasurableSpace S := borel _
        letI : BorelSpace S := ⟨rfl⟩; M.areaMeasure (range i) < ⊤ := by
      simpa only [i, ContinuousMap.coe_id, range_id] using harea
    have hBgeo : IsGeodesicMulticurve M (∅ : Set (EssentialSimpleCircle S)) := by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro a ha; exact False.elim ha
      · intro a ha; exact False.elim ha
      · intro a ha; exact False.elim ha
    have hBunion : hubbardCurveUnion (∅ : Set (EssentialSimpleCircle S)) = i '' (U : Set S)ᶜ := by
      simp [hubbardCurveUnion, hB]
    obtain ⟨L, hL⟩ := exists_finiteCutAmbient_of_isometric_split G M i i hret hi hmetric
      hinterior hclosure harea' hNE C hCfinite hmax ∅ finite_empty hBgeo hBunion
    exact ⟨S, inferInstance, R, M, L, i, hL⟩
  · let input := G.withNonemptyBoundary hB
    let R := input.stabilizerRiemannSurface
    let M := input.stabilizerModel
    let i := input.stabilizerInclusion
    let r := input.stabilizerRetraction
    have hi : IsClosedEmbedding i :=
      ⟨input.stabilizerInclusion_isEmbedding, input.isClosed_stabilizerInclusion_range⟩
    have himage : i '' (U : Set S) = range input.stabilizerInteriorInclusion := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, rfl⟩
      · rintro ⟨x, rfl⟩
        exact ⟨x.val, x.property, rfl⟩
    have hinterior : i '' (U : Set S) = interior (range i) :=
      himage.trans input.interior_stabilizerInclusion_range.symm
    have hclosure : closure (i '' (U : Set S)) = range i := by
      rw [himage]
      exact input.closure_stabilizerInteriorInclusion_range
    have hNE := input.stabilizerGroup_nonElementary_of_negative_betti hnegative
    have harea := input.stabilizerOriginalArea_finite_of_noFunnel hfinite hNE hno
    obtain ⟨B, hBfinite, _, hBgeo, hBunion⟩ :=
      input.exists_stabilizerGeodesicBoundary_of_finite_presentation hfinite
    obtain ⟨L, hL⟩ := exists_finiteCutAmbient_of_isometric_split G M i r
      input.stabilizerRetraction_inclusion hi input.stabilizerInclusion_distance
      hinterior hclosure harea hNE C hCfinite hmax B hBfinite hBgeo hBunion
    exact ⟨input.stabilizerSurface, inferInstance, R, M, L, i, hL⟩

end LowDimensionalTopology.Geometry.Surfaces
