/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalConvexCircleStraightening

/-! # Every intrinsic essential circle of a maximal cut is peripheral

The circle, the entire free homotopy and the geodesic all live in the same
exact-stabilizer extension. Its actual convex kernel controls straightening;
maximality on the original surface then forces the actual geodesic onto the
intrinsic frontier. Ambient and intrinsic cuffs are not silently identified.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Topology UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Fuchsian Mobius Teichmuller
open LowDimensionalTopology.Unproved.Teichmuller

/-- Every actual essential embedded circle in the intrinsic kernel of an
arbitrary maximal original cut is freely homotopic in the SAME extension to
an actual single-traversal geodesic on the SAME intrinsic frontier. -/
theorem IsGeodesicDecomposingSystem.intrinsic_circle_straightens_to_boundary
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {L : Set (Set X)}
    (hL : IsGeodesicDecomposingSystem M L) (hfinite : L.Finite)
    (P : Set X) (hP : P ∈ hL.pantsDecomposition) (s : M.discCover ⁻¹' P)
    (W : HubbardCutCompletion M P s)
    (c : EssentialSimpleCircle (PantsNielsenExtension M P s))
    (hc : range c.val ⊆ pantsNielsenKernel M P s) :
    ∃ q : OriginalClosedGeodesic (pantsNielsenExtensionModel M P s),
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → PantsNielsenExtension M P s) ∧
      LiZhongQC.FreelyHomotopic (circleRepresentativeLoop c.val) q.toLoop ∧
      range q.curve ⊆ frontier (pantsNielsenKernel M P s) := by
  let := R.compactSpace
  let N := pantsNielsenExtensionModel M P s
  let K := pantsNielsenKernel M P s
  let π := pantsNielsenExtensionProjection M P s
  obtain ⟨d, hd, hdP⟩ := HubbardCutCompletion.exists_projected_essentialSimpleCircle M P s W c hc
  let := (pantsNielsenExtensionRiemannSurface M P s).toRiemannAtlas.toChartedSpace
  let := (pantsNielsenExtensionRiemannSurface M P s).t2Space
  obtain ⟨ΓN, _hΓN, hpN⟩ := N.exists_halfPlaneCover_uniformization
  obtain ⟨A, hAΓN, hcovN⟩ := LiZhongQC.s30a_exists_covers hpN (circleRepresentativeLoop c.val)
  have hA : realSLMobius A ≠ 1 := fun he => essentialSimpleCircle_loop_not_null c
    ((isNullHomotopicLoop_iff_cover_eq_one hpN hAΓN hcovN).mpr he)
  have hdeckM (u : ℍ) : M.halfPlaneCover (A • u) = M.halfPlaneCover u :=
    congrArg π (LiZhongQC.s30a_p_smul hpN hAΓN u)
  have hcovM : LiZhongQC.Covers M.halfPlaneCover A (circleRepresentativeLoop d.val) := by
    rw [hd]
    obtain ⟨γ, hγ, hproj, hend⟩ := hcovN
    refine ⟨γ, hγ, ?_, hend⟩
    intro t ht
    have hh := congrArg π (hproj t ht)
    rw [Path.extend_apply _ ht]
    rw [Path.extend_apply _ ht] at hh
    exact hh
  let := R.toRiemannSurface.toRiemannAtlas.toChartedSpace
  let := R.t2Space
  obtain ⟨ΓM, hΓM, hpM⟩ := M.exists_halfPlaneCover_uniformization
  have hAΓM : A ∈ ΓM := (hΓM A).mpr hdeckM
  have h1 : A ≠ 1 := by
    intro h
    exact hA (by rw [h, map_one])
  have hm1 : A ≠ -1 := by
    intro h
    exact hA (by rw [h, realSLMobius_neg, map_one])
  have hhyper := LiZhongQC.s27f_hyp hpM hAΓM h1 hm1
  have habs : 2 < |Matrix.trace A.val| := by
    simpa only [LiZhongQC.IsHyperbolic, LiZhongQC.slTrace, Matrix.trace_fin_two] using hhyper
  have ht : 4 < (Matrix.trace A.val) ^ 2 := by
    nlinarith [sq_abs (Matrix.trace A.val)]
  obtain ⟨q, hqcov, hq⟩ := N.exists_original_simple_closed_geodesic_of_simple_primitive_deck
    hpN A hAΓN hA ht (isSimple_of_covers_embeddedCircle hpN c.val c.property.1 A hAΓN hA ht hcovN)
    (isPrimitive_of_covers_embeddedCircle hpN c.val c.property.1 A hAΓN hA ht hcovN)
  obtain ⟨r, hrcov, hr⟩ := M.exists_original_simple_closed_geodesic_of_simple_primitive_deck
    hpM A hAΓM hA ht (isSimple_of_covers_embeddedCircle hpM d.val d.property.1 A hAΓM hA ht hcovM)
    (isPrimitive_of_covers_embeddedCircle hpM d.val d.property.1 A hAΓM hA ht hcovM)
  have hfreeN : LiZhongQC.FreelyHomotopic (circleRepresentativeLoop c.val) q.toLoop :=
    LiZhongQC.s30a_fh_of_conj hpN hAΓN ΓN.one_mem (κ := 1) (fun _ => by simp) hcovN hqcov
  have hfreeM : LiZhongQC.FreelyHomotopic (circleRepresentativeLoop d.val) r.toLoop :=
    LiZhongQC.s30a_fh_of_conj hpM hAΓM ΓM.one_mem (κ := 1) (fun _ => by simp) hcovM hrcov
  have hrL : range r.curve ∈ L :=
    hL.geodesic_trace_mem_of_circle_in_component R hfinite P hP d hdP r hr hfreeM
  have hgeo : ∀ C ∈ L, ∃ a : OriginalClosedGeodesic M, range a.curve = C := by
    intro C hC
    obtain ⟨a, _ha, hatrace⟩ := hL.exists_geodesic hC
    exact ⟨a, hatrace⟩
  let E := originalSLDiscCoordinate
  let seed : M.halfPlaneCover ⁻¹' P := ⟨E.symm s.val, by
    change M.discCover (E (E.symm s.val)) ∈ P
    rw [E.apply_symm_apply]
    exact s.property⟩
  have hconv : HConvex (N.halfPlaneCover ⁻¹' K) := by
    rw [pantsNielsenExtensionModel_halfPlane_preimage_kernel]
    exact M.halfPlane_geodesicComplement_component_hConvex L hgeo P hP seed
  have hcl := q.trace_subset_closure_of_convex_circle_cover hpN K hconv c.val hc A hAΓN hA ht
    hcovN hqcov
  have hproj : π '' range q.curve = range r.curve := by
    rw [q.trace_eq_axis_image_of_covers hpN A hAΓN hA ht hqcov,
      r.trace_eq_axis_image_of_covers hpM A hAΓM hA ht hrcov, ← image_comp]
    rfl
  have hPc : P ⊆ (⋃₀ L)ᶜ := by
    obtain ⟨x, _hx, rfl⟩ := hP
    exact connectedComponentIn_subset _ _
  refine ⟨q, hq, hfreeN, ?_⟩
  intro x hx
  refine ⟨hcl hx, ?_⟩
  intro hxint
  have hxP : π x ∈ P := by
    exact (HubbardCutCompletion.projection_kernel_image M P s W).subset
      (mem_image_of_mem π (interior_subset hxint))
  have hxr : π x ∈ range r.curve := hproj ▸ mem_image_of_mem π hx
  exact hPc hxP (mem_sUnion.mpr ⟨range r.curve, hrL, hxr⟩)

end LowDimensionalTopology.Geometry.Surfaces
