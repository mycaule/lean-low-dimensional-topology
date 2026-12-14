/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.AtMostOneInteriorSimpleClass
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalMaximalCutIntrinsicCircles
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNoncompactGeodesicCircle

/-! If an actual finite-cut component contains at most one original simple
geodesic image, its exact-stabilizer extension contains at most one
nonperipheral unoriented simple-circle class. Both geodesic representatives
use the same complete covering element; projection injectivity is used only
inside the actual intrinsic open kernel. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Fuchsian Mobius Teichmuller
open LowDimensionalTopology.Unproved.Teichmuller

private theorem cutExtension_frontier_projection_subset
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (P : Set X) (s : M.discCover ⁻¹' P) (hP : IsOpen P) :
    pantsNielsenExtensionProjection M P s '' frontier (pantsNielsenKernel M P s) ⊆ frontier P := by
  let := discRiemannSurface.toRiemannAtlas.locallyPathConnectedSpace
  let N := pantsNielsenExtensionModel M P s
  let C := connectedComponentIn (M.discCover ⁻¹' P) s.val
  rintro y ⟨x, hx, rfl⟩
  obtain ⟨w, rfl⟩ := N.discCover_surjective x
  have hw : w ∈ frontier C := (pantsNielsenExtensionModel_preimage_frontier_kernel M P s) ▸ hx
  have hV : IsOpen (M.discCover ⁻¹' P) := hP.preimage M.discCover_covering.continuous
  have hf := frontier_connectedComponentIn_open_subset hV s.val hw
  rw [← M.discCover_covering.isLocalHomeomorph.isOpenMap.preimage_frontier_eq_frontier_preimage
    M.discCover_covering.continuous P] at hf
  exact hf

set_option backward.isDefEq.respectTransparency false in
private theorem cut_circle_boundary_or_unique_image
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (M : HyperbolicSurfaceModel R.toRiemannSurface) (L : Set (Set X))
    (hfinite : L.Finite) (hL : IsSimpleGeodesicFamily M L)
    (P : Set X) (hP : P ∈ geodesicComplementComponents L) (s : M.discCover ⁻¹' P)
    (W : HubbardCutCompletion M P s) (q₀ : OriginalClosedGeodesic M)
    (honly : ∀ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) →
      range q.curve ⊆ P → range q.curve = range q₀.curve)
    (c : EssentialSimpleCircle (PantsNielsenExtension M P s))
    (hc : range c.val ⊆ pantsNielsenKernel M P s) :
    ∃ d : EssentialSimpleCircle (PantsNielsenExtension M P s), c.val.Homotopic d.val ∧
      (range d.val ⊆ frontier (pantsNielsenKernel M P s) ∨
        (range d.val ⊆ pantsNielsenKernel M P s ∧
          pantsNielsenExtensionProjection M P s '' range d.val = range q₀.curve)) := by
  let := R.compactSpace
  let N := pantsNielsenExtensionModel M P s
  let K := pantsNielsenKernel M P s
  let π := pantsNielsenExtensionProjection M P s
  obtain ⟨e, he, heP⟩ := HubbardCutCompletion.exists_projected_essentialSimpleCircle M P s W c hc
  let := (pantsNielsenExtensionRiemannSurface M P s).toRiemannAtlas.toChartedSpace
  let := (pantsNielsenExtensionRiemannSurface M P s).t2Space
  obtain ⟨ΓN, _hΓN, hpN⟩ := N.exists_halfPlaneCover_uniformization
  obtain ⟨A, hAΓN, hcovN⟩ := LiZhongQC.s30a_exists_covers hpN (circleRepresentativeLoop c.val)
  have hA : realSLMobius A ≠ 1 := fun h => essentialSimpleCircle_loop_not_null c
    ((isNullHomotopicLoop_iff_cover_eq_one hpN hAΓN hcovN).mpr h)
  have hdeckM (u : ℍ) : M.halfPlaneCover (A • u) = M.halfPlaneCover u :=
    congrArg π (LiZhongQC.s30a_p_smul hpN hAΓN u)
  have hcovM : LiZhongQC.Covers M.halfPlaneCover A (circleRepresentativeLoop e.val) := by
    rw [he]
    obtain ⟨γ, hγ, hproj, hend⟩ := hcovN
    refine ⟨γ, hγ, ?_, hend⟩
    intro t ht
    have hh := congrArg π (hproj t ht)
    rw [Path.extend_apply _ ht]
    rw [Path.extend_apply _ ht] at hh
    exact hh
  let := R.toRiemannAtlas.toChartedSpace
  let := R.t2Space
  obtain ⟨ΓM, hΓM, hpM⟩ := M.exists_halfPlaneCover_uniformization
  have hAΓM : A ∈ ΓM := (hΓM A).mpr hdeckM
  have h1 : A ≠ 1 := fun h => hA (by rw [h, map_one])
  have hm1 : A ≠ -1 := fun h => hA (by rw [h, realSLMobius_neg, map_one])
  have hhyper := LiZhongQC.s27f_hyp hpM hAΓM h1 hm1
  have habs : 2 < |Matrix.trace A.val| := by
    simpa only [LiZhongQC.IsHyperbolic, LiZhongQC.slTrace, Matrix.trace_fin_two] using hhyper
  have ht : 4 < (Matrix.trace A.val) ^ 2 := by nlinarith [sq_abs (Matrix.trace A.val)]
  obtain ⟨q, hqcov, hq⟩ := N.exists_original_simple_closed_geodesic_of_simple_primitive_deck
    hpN A hAΓN hA ht (isSimple_of_covers_embeddedCircle hpN c.val c.property.1 A hAΓN hA ht hcovN)
    (isPrimitive_of_covers_embeddedCircle hpN c.val c.property.1 A hAΓN hA ht hcovN)
  obtain ⟨r, hrcov, hr⟩ := M.exists_original_simple_closed_geodesic_of_simple_primitive_deck
    hpM A hAΓM hA ht (isSimple_of_covers_embeddedCircle hpM e.val e.property.1 A hAΓM hA ht hcovM)
    (isPrimitive_of_covers_embeddedCircle hpM e.val e.property.1 A hAΓM hA ht hcovM)
  have hfreeN : LiZhongQC.FreelyHomotopic (circleRepresentativeLoop c.val) q.toLoop :=
    LiZhongQC.s30a_fh_of_conj hpN hAΓN ΓN.one_mem (κ := 1) (fun _ => by simp) hcovN hqcov
  have hfreeM : LiZhongQC.FreelyHomotopic (circleRepresentativeLoop e.val) r.toLoop :=
    LiZhongQC.s30a_fh_of_conj hpM hAΓM ΓM.one_mem (κ := 1) (fun _ => by simp) hcovM hrcov
  have hgeo : ∀ C ∈ L, ∃ a : OriginalClosedGeodesic M, range a.curve = C := by
    intro C hC
    obtain ⟨a, _ha, haC⟩ := hL.1 C hC
    exact ⟨a, haC⟩
  let E := originalSLDiscCoordinate
  let seed : M.halfPlaneCover ⁻¹' P := ⟨E.symm s.val, by
    change M.discCover (E (E.symm s.val)) ∈ P
    rw [E.apply_symm_apply]
    exact s.property⟩
  have hconv : HConvex (N.halfPlaneCover ⁻¹' K) := by
    rw [pantsNielsenExtensionModel_halfPlane_preimage_kernel]
    exact M.halfPlane_geodesicComplement_component_hConvex L hgeo P hP seed
  have hcl := q.trace_subset_closure_of_convex_circle_cover hpN K hconv c.val hc A hAΓN hA ht hcovN hqcov
  have hproj : π '' range q.curve = range r.curve := by
    rw [q.trace_eq_axis_image_of_covers hpN A hAΓN hA ht hqcov,
      r.trace_eq_axis_image_of_covers hpM A hAΓM hA ht hrcov, ← image_comp]
    rfl
  have hPc : P ⊆ (⋃₀ L)ᶜ := by
    obtain ⟨x, _hx, rfl⟩ := hP
    exact connectedComponentIn_subset _ _
  obtain ⟨d, hdtrace, hdfree⟩ := q.exists_essentialSimpleCircle_general hq
  have hcd : c.val.Homotopic d.val :=
    (circleRepresentativeLoop_freelyHomotopic_iff c.val d.val).mp
      (LiZhongQC.s30b_fh_trans hfreeN (LiZhongQC.s30b_fh_symm hdfree))
  refine ⟨d, hcd, ?_⟩
  by_cases hrL : range r.curve ∈ L
  · left
    rw [hdtrace]
    intro x hx
    refine ⟨hcl hx, ?_⟩
    intro hxint
    have hxP : π x ∈ P := (HubbardCutCompletion.projection_kernel_image M P s W).subset
      (mem_image_of_mem π (interior_subset hxint))
    have hxr : π x ∈ range r.curve := hproj ▸ mem_image_of_mem π hx
    exact hPc hxP (mem_sUnion.mpr ⟨range r.curve, hrL, hxr⟩)
  · have hclM := r.trace_subset_cut_closure_of_circle L hgeo P hP e heP hfreeM
    have hdis (C : Set X) (hC : C ∈ L) : Disjoint (range r.curve) C := by
      obtain ⟨a, ha, hatrace⟩ := hL.1 C hC
      obtain ⟨b, hbtrace, hbfree⟩ := a.exists_essentialSimpleCircle ha
      have hne : range r.curve ≠ range a.curve := fun h => hrL (h.symm ▸ hatrace.symm ▸ hC)
      rw [← hatrace]
      apply r.disjoint_of_disjoint_circle_representatives_of_trace_ne a e b hfreeM hbfree _ hne
      apply disjoint_left.mpr
      intro x hxe hxb
      exact hPc (heP hxe) (mem_sUnion.mpr ⟨C, hC, hatrace ▸ hbtrace ▸ hxb⟩)
    have hrP : range r.curve ⊆ P := by
      intro x hx
      by_contra hxP
      have hfront : x ∈ frontier P := ⟨hclM hx, fun h => hxP (interior_subset h)⟩
      obtain ⟨C, hC, hxC⟩ := M.geodesicComplement_frontier_subset_cut L hfinite hgeo P hP hfront
      exact disjoint_left.mp (hdis C hC) hx hxC
    have hPopen := (M.geodesicComplement_open_pathConnected L hfinite hgeo P hP).1
    have hqK : range q.curve ⊆ K := by
      intro x hx
      by_contra hxK
      have hxfront : x ∈ frontier K := ⟨hcl hx, fun h => hxK (interior_subset h)⟩
      have hpxfront : π x ∈ frontier P :=
        cutExtension_frontier_projection_subset M P s hPopen (mem_image_of_mem π hxfront)
      have hpxP : π x ∈ P := hrP (hproj ▸ mem_image_of_mem π hx)
      exact hpxfront.2 (by rw [hPopen.interior_eq]; exact hpxP)
    right
    rw [hdtrace]
    exact ⟨hqK, hproj.trans (honly r hr hrP)⟩

set_option backward.isDefEq.respectTransparency false in
/-- At most one actual simple interior geodesic image forces at most one
nonperipheral unoriented simple-circle class in the SAME exact extension.
Maximality of the supplied finite cutting family is unnecessary. -/
theorem atMostOneInteriorSimpleClass_of_unique_interior_geodesic
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (M : HyperbolicSurfaceModel R.toRiemannSurface) (L : Set (Set X))
    (hfinite : L.Finite) (hL : IsSimpleGeodesicFamily M L)
    (P : Set X) (hP : P ∈ geodesicComplementComponents L) (s : M.discCover ⁻¹' P)
    (W : HubbardCutCompletion M P s) (q : OriginalClosedGeodesic M)
    (honly : ∀ r : OriginalClosedGeodesic M,
      Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → X) →
      range r.curve ⊆ P → range r.curve = range q.curve) :
    AtMostOneInteriorSimpleClass (pantsNielsenKernel M P s) := by
  let := (pantsNielsenExtensionRiemannSurface M P s).t2Space
  intro c d hc hd
  obtain ⟨c', hcc', hc'⟩ :=
    cut_circle_boundary_or_unique_image R M L hfinite hL P hP s W q honly c hc
  obtain ⟨d', hdd', hd'⟩ :=
    cut_circle_boundary_or_unique_image R M L hfinite hL P hP s W q honly d hd
  rcases hc' with hcb | ⟨hcK, hcimage⟩
  · exact Or.inl ⟨c'.val, hcc', hcb⟩
  rcases hd' with hdb | ⟨hdK, hdimage⟩
  · exact Or.inr (Or.inl ⟨d'.val, hdd', hdb⟩)
  have hinj := HubbardCutCompletion.projection_kernel_injOn M P s W
  have htrace : range c'.val = range d'.val := by
    apply subset_antisymm
    · intro x hx
      have hm := mem_image_of_mem (pantsNielsenExtensionProjection M P s) hx
      rw [hcimage, ← hdimage] at hm
      obtain ⟨y, hy, he⟩ := hm
      exact hinj (hdK hy) (hcK hx) he ▸ hy
    · intro x hx
      have hm := mem_image_of_mem (pantsNielsenExtensionProjection M P s) hx
      rw [hdimage, ← hcimage] at hm
      obtain ⟨y, hy, he⟩ := hm
      exact hinj (hcK hy) (hdK hx) he ▸ hy
  have hcc : c.freeClass = c'.freeClass := (c.freeClass_eq_iff c').mpr (Or.inl hcc')
  have hdd : d.freeClass = d'.freeClass := (d.freeClass_eq_iff d').mpr (Or.inl hdd')
  exact Or.inr (Or.inr (hcc.trans ((c'.freeClass_eq_of_range_eq d' htrace).trans hdd.symm)))

end LowDimensionalTopology.Geometry.Surfaces
