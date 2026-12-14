/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCutCircleStraightening
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCutEssentialCircles
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsCuffPrimitiveProjection

/-! # Straightening in the same convex intrinsic kernel

The full covering matrix and actual convex preimage keep the straightened
circle inside the closure of the same kernel, also on a noncompact quotient.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Topology UpperHalfPlane OnePoint Pointwise

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Fuchsian Mobius Teichmuller

/-- A full-period circle contained in a set with convex covering preimage
has its same-period geodesic in the closure of that same set. -/
theorem OriginalClosedGeodesic.trace_subset_closure_of_convex_circle_cover
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R}
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hp : let := R.toRiemannAtlas.toChartedSpace
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (K : Set X) (hK : HConvex (M.halfPlaneCover ⁻¹' K))
    (c : C(Circle, X)) (hc : range c ⊆ K)
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hAΓ : A ∈ Γ)
    (hA : realSLMobius A ≠ 1) (ht : 4 < (Matrix.trace A.val) ^ 2)
    (hcA : LiZhongQC.Covers M.halfPlaneCover A (circleRepresentativeLoop c))
    (q : OriginalClosedGeodesic M) (hqA : LiZhongQC.Covers M.halfPlaneCover A q.toLoop) :
    range q.curve ⊆ closure K := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.t2Space
  obtain ⟨Q, S, haxis, _hclosed, _hconn, hzero, hinfty, _hboundary, hproj⟩ :=
    exists_normalized_periodic_trace_of_covers_circle hp c A hAΓ hA ht hcA
  let V := (fun u : ℍ => Q • u) '' (M.halfPlaneCover ⁻¹' K)
  have hSV : S ⊆ V := by
    intro u hu
    exact ⟨Q⁻¹ • u, hc (hproj u hu), smul_inv_smul Q u⟩
  have hV : HConvex V := hK.isometry_image
    (realGL_isometry (Matrix.SpecialLinearGroup.mapGL ℝ Q))
  have hends : (HalfPlaneLine.vertical 0).idealEndpoints ⊆
      closure (halfPlaneBoundaryPoint '' V) := by
    rw [vertical_idealEndpoints]
    intro v hv
    have hcl := closure_mono (image_mono (f := halfPlaneBoundaryPoint) hSV)
    rcases hv with rfl | rfl
    · exact hcl (by simpa only [Complex.ofReal_zero] using hzero)
    · exact hcl hinfty
  have hline := halfPlaneLine_subset_closure_of_ideal_closure V hV
    (HalfPlaneLine.vertical 0) hends
  rw [q.trace_eq_axis_image_of_covers hp A hAΓ hA ht hqA]
  rintro _ ⟨u, hu, rfl⟩
  have hu' : Q • u ∈ closure V := hline (by rw [← haxis]; exact ⟨u, hu, rfl⟩)
  have hm : M.halfPlaneCover (Q⁻¹ • (Q • u)) ∈ closure K := by
    apply map_mem_closure
      (M.halfPlaneCover_covering.continuous.comp (continuous_const_smul Q⁻¹)) hu'
    rintro _ ⟨v, hv, rfl⟩
    change M.halfPlaneCover (Q⁻¹ • (Q • v)) ∈ K
    rw [inv_smul_smul]
    exact hv
  simpa only [inv_smul_smul] using hm

/-- On a maximal actual cut, the simple geodesic representative of any
actual essential circle inside a component is one of the cutting cuffs. -/
theorem IsGeodesicDecomposingSystem.geodesic_trace_mem_of_circle_in_component
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {L : Set (Set X)}
    (hL : IsGeodesicDecomposingSystem M L) (hfinite : L.Finite)
    (P : Set X) (hP : P ∈ hL.pantsDecomposition)
    (c : EssentialSimpleCircle X) (hcP : range c.val ⊆ P)
    (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (hfree : LiZhongQC.FreelyHomotopic (circleRepresentativeLoop c.val) q.toLoop) :
    range q.curve ∈ L := by
  let := R.compactSpace
  have hgeo : ∀ C ∈ L, ∃ r : OriginalClosedGeodesic M, range r.curve = C := by
    intro C hC
    obtain ⟨r, _hr, htrace⟩ := hL.exists_geodesic hC
    exact ⟨r, htrace⟩
  have hclosure := q.trace_subset_cut_closure_of_circle L hgeo P hP c hcP hfree
  by_contra hqL
  have hPc : P ⊆ (⋃₀ L)ᶜ := by
    obtain ⟨x, _hx, rfl⟩ := hP
    exact connectedComponentIn_subset _ _
  have hdis (C : Set X) (hC : C ∈ L) : Disjoint (range q.curve) C := by
    obtain ⟨r, hr, hrtrace⟩ := hL.exists_geodesic hC
    obtain ⟨d, hdtrace, hdfree⟩ := r.exists_essentialSimpleCircle hr
    have hne : range q.curve ≠ range r.curve := by
      intro he
      exact hqL (he.symm ▸ hrtrace.symm ▸ hC)
    rw [← hrtrace]
    apply q.disjoint_of_disjoint_circle_representatives_of_trace_ne r c d hfree hdfree _ hne
    apply disjoint_left.mpr
    intro x hxc hxd
    exact hPc (hcP hxc) (mem_sUnion.mpr ⟨C, hC, hrtrace ▸ hdtrace ▸ hxd⟩)
  apply hL.not_simple_closed_geodesic_subset_pantsComponent hP q hq
  intro x hx
  by_contra hxP
  have hfront : x ∈ frontier P := ⟨hclosure hx, fun h => hxP (interior_subset h)⟩
  obtain ⟨C, hC, hxC⟩ := M.geodesicComplement_frontier_subset_cut L hfinite hgeo P hP hfront
  exact disjoint_left.mp (hdis C hC) hx hxC

end LowDimensionalTopology.Geometry.Surfaces
