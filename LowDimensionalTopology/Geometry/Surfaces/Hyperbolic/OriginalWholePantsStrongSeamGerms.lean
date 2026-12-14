/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalPantsMarkingInputs
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalWholePantsFiniteSeams

/-! The actual two-sector collar changes retain the stronger analytic
germ input used for positive marking. The boundary homeomorphism is the
one induced by the same actual collar map. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic

/-- Actual whole-pants sector data give the full analytic strong germ
of their same collar-induced boundary homeomorphism. -/
theorem originalAnalyticSeamGerms_of_whole_pants_seam
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {S : RiemannSurface Y}
    {M : HyperbolicSurfaceModel R} {N : HyperbolicSurfaceModel S}
    (q : OriginalClosedGeodesic M) (r : OriginalClosedGeodesic N)
    (K : Set X) (U : Set Y)
    (hKpants : IsHyperbolicPairOfPants M K) (hUpants : IsHyperbolicPairOfPants N U)
    (hKdisc : IsPreconnected (M.discCover ⁻¹' K))
    (hUdisc : IsPreconnected (N.discCover ⁻¹' U))
    (hqfront : range q.curve ⊆ frontier K)
    (G : q.tubularNeighborhood (collarHalfWidth q.length.toReal) ≃ₜ
      r.tubularNeighborhood (collarHalfWidth r.length.toReal))
    (hGtrace : G '' {x | x.val ∈ range q.curve} = {y | y.val ∈ range r.curve})
    (e : OpenPartialHomeomorph X Y)
    (hes : e.source = q.tubularNeighborhood (collarHalfWidth q.length.toReal))
    (heG : ∀ x, e x.val = (G x).val)
    (hea : RiemannAnalyticMap q.collarAtlas S.toRiemannAtlas (fun x => e x.val))
    (htile : ∀ x ∈ range q.curve, ∀ᶠ z in 𝓝 x,
      (z ∈ closure K ∨ e z ∈ closure U) ∧
      (z ∈ closure K → e z ∈ closure U → z ∈ range q.curve)) :
    OriginalAnalyticSeamGerms R S K U (range q.curve) (range r.curve)
      (q.boundaryHomeomorphOfCollar r G hGtrace) := by
  have hKreg : interior (closure K) = K :=
    original_region_regular_of_native_regular M K
      (hKpants.actual_preimage_regular_line_germs M K hKdisc).1
  have hUreg : interior (closure U) = U :=
    original_region_regular_of_native_regular N U
      (hUpants.actual_preimage_regular_line_germs N U hUdisc).1
  have hAK : ∀ x ∈ range q.curve, x ∉ K := by
    intro x hx
    have hn := (hqfront hx).2
    rwa [hKpants.1.interior_eq] at hn
  have hsource (z : range q.curve) : z.val ∈ e.source := by
    rw [hes]
    exact q.trace_subset_tubularNeighborhood _ (collarHalfWidth_pos q.length_toReal_pos) z.property
  have hpoint (z : range q.curve) :
      e z.val = (q.boundaryHomeomorphOfCollar r G hGtrace z).val := by
    rw [q.boundaryHomeomorphOfCollar_apply r G hGtrace]
    exact heG ⟨z.val, q.trace_subset_tubularNeighborhood _
      (collarHalfWidth_pos q.length_toReal_pos) z.property⟩
  intro z
  refine ⟨e, hsource z, hpoint z, ?_, Filter.Eventually.of_forall (fun w =>
    ⟨hsource w, hpoint w⟩), ?_⟩
  · let f : e.source → q.tubularNeighborhood (collarHalfWidth q.length.toReal) :=
      fun x => ⟨x.val, hes ▸ x.property⟩
    have hf : Continuous f := continuous_subtype_val.subtype_mk _
    have hfa : RiemannAnalyticMap
        (R.toRiemannAtlas.liftLocalHomeomorph (Subtype.val : e.source → X)
          e.open_source.isOpenEmbedding_subtypeVal.isLocalHomeomorph) q.collarAtlas f :=
      RiemannAnalyticMap.liftLocalHomeomorph Subtype.val Subtype.val
        e.open_source.isOpenEmbedding_subtypeVal.isLocalHomeomorph
        (q.isOpen_tubularNeighborhood _
          (collarHalfWidth_pos q.length_toReal_pos)).isOpenEmbedding_subtypeVal.isLocalHomeomorph
        id f (RiemannAnalyticMap.id _) hf (fun _ => rfl)
    exact hea.comp hfa
  · have hins := two_sector_inside_iff_outside_closed e K (range q.curve) U
      hKreg hAK z.val (hsource z) (htile z.val z.property)
    exact two_regular_regions_seam_sides e K U hKreg hUpants.1 hUreg z.val (hsource z)
      (hins.mono (fun _ h => h.mp))
      ((htile z.val z.property).mono (fun _ h => h.1))

end LowDimensionalTopology.Geometry.Teichmuller
