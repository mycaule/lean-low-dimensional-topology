/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsAnalyticBoundaryCharts
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ConnectedPantsExtension

/-! Actual whole-preimage pants inherit the original regular geodesic
boundary germs without replacing their ambient surface by a new extension.
This applies to the prescribed annular Nielsen cores. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius

set_option backward.isDefEq.respectTransparency false in
/-- If an actual original pants has connected whole lifted interior, its
same original half-plane preimage is regular open with real geodesic-line
germs at every frontier point. The finite cut and intrinsic comparison are
constructed from the pants itself. -/
theorem IsHyperbolicPairOfPants.actual_preimage_regular_line_germs
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (P : Set X) (hP : IsHyperbolicPairOfPants M P)
    (hconn : IsPreconnected (M.discCover ⁻¹' P)) :
    interior (closure (M.halfPlaneCover ⁻¹' P)) = M.halfPlaneCover ⁻¹' P ∧
      ∀ u ∈ frontier (M.halfPlaneCover ⁻¹' P), ∃ L : HalfPlaneLine,
        ∀ᶠ v in 𝓝 u, v ∈ frontier (M.halfPlaneCover ⁻¹' P) ↔ v ∈ L.carrier := by
  obtain ⟨x, hx⟩ := hP.isPathConnected.nonempty
  obtain ⟨z, hz⟩ := M.discCover_surjective x
  let s : M.discCover ⁻¹' P := ⟨z, (show M.discCover z ∈ P from hz.symm ▸ hx)⟩
  let E : ℍ ≃ₜ extendedUnitDisc := cayleyHomeomorph.trans discFiniteHomeomorph.symm
  have hhalf : IsPreconnected (M.halfPlaneCover ⁻¹' P) := E.isPreconnected_preimage.mpr hconn
  have hseed : discToHalfPlane (discFiniteHomeomorph s.val) ∈ M.halfPlaneCover ⁻¹' P := by
    change M.discCover (discFiniteHomeomorph.symm
      (halfPlaneToDisc (discToHalfPlane (discFiniteHomeomorph s.val)))) ∈ P
    rw [halfPlaneToDisc_discToHalfPlane, discFiniteHomeomorph.symm_apply_apply]
    exact s.property
  have he : (pantsNielsenExtensionModel M P s).halfPlaneCover ⁻¹' pantsNielsenKernel M P s =
      M.halfPlaneCover ⁻¹' P := by
    rw [pantsNielsenExtensionModel_halfPlane_preimage_kernel]
    exact hhalf.connectedComponentIn hseed
  obtain ⟨L, hL, hdis, hgeo, _hUnion, hcomp⟩ := hP.frontier_geodesic_cut
  have hgeo' : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M, range q.curve = C := by
    intro C hC
    obtain ⟨q, _hq, hqC⟩ := hgeo C hC
    exact ⟨q, hqC⟩
  have hreg := M.geodesicComplement_nativeKernel_regular L hL hgeo' P hcomp s
  have hline := M.geodesicComplement_nativeKernel_line_germs L hL hdis hgeo P hcomp s
  rw [he] at hreg hline
  exact ⟨hreg, hline⟩

/-- The same original ambient model, rather than a replacement extension,
has a true analytic inward chart at every physical pants boundary point. -/
theorem IsHyperbolicPairOfPants.actual_analytic_boundary_chart
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (P : Set X) (hP : IsHyperbolicPairOfPants M P)
    (hconn : IsPreconnected (M.discCover ⁻¹' P)) (x : X) (hx : x ∈ frontier P) :
    ∃ e : OpenPartialHomeomorph X ℍ,
      x ∈ e.source ∧ (e x).re = 0 ∧
      (∀ y ∈ e.source, y ∈ P ↔ 0 < (e y).re) ∧
      (∀ y ∈ e.source, y ∈ closure P ↔ 0 ≤ (e y).re) ∧
      RiemannAnalyticMap
        (R.toRiemannAtlas.liftLocalHomeomorph (Subtype.val : e.source → X)
          e.open_source.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
        (RiemannAtlas.ofManifold ℍ) (fun y : e.source => e y.val) := by
  obtain ⟨hreg, hloc⟩ := hP.actual_preimage_regular_line_germs M P hconn
  exact M.exists_analytic_closedRegion_boundary_chart P hP.1 hreg hloc x hx

end LowDimensionalTopology.Geometry.Surfaces
