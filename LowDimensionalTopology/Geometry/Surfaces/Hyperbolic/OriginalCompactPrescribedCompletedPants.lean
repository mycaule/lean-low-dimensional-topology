/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalMetricGeodesicCircle
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalClosedFiniteCompletedPants
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalClosedHubbardPrescribedDecomposition
public import LowDimensionalTopology.Geometry.Surfaces.Topology.Genus.ClosedHyperbolicExistence
public import LowDimensionalTopology.Statements.Teichmuller.OriginalFiniteTypePantsEquivalence

/-! The exact prescribed completed-pants conclusion on every compact
boundaryless original metric. Every input circle is retained literally. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Teichmuller

/-- The two genuine geodesic-multicurve predicates agree in a matching whole
model. The original circles and the original metric are unchanged. -/
theorem isOriginalInteriorGeodesicMulticurve_iff_of_matching_boundaryless_model
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R)
    {U : TopologicalSpace.Opens X} {A : RiemannAtlas U}
    (G : OriginalCompleteGeodesicBoundaryMetric U A) (hB : (U : Set X)ᶜ = ∅)
    (hmetric : ∀ x y : X, G.metric.dist x y = M.distance x y)
    (C : Set (EssentialSimpleCircle X)) :
    IsOriginalInteriorGeodesicMulticurve G C ↔ IsGeodesicMulticurve M C := by
  constructor
  · intro hC
    exact ⟨hC.1, fun c hc => exists_originalClosedGeodesic_of_metric_circle M G hmetric c (hC.2.2 c hc)⟩
  · intro hC
    refine ⟨hC.1, fun _ _ _ _ => originalInterior_full_of_empty_boundary U hB _, ?_⟩
    intro c hc
    obtain ⟨q, hq, htrace⟩ := hC.single_traversal_witnesses c hc
    exact originalGeodesicCircleImage_of_simple_originalGeodesic M G hmetric q hq c.val htrace.symm

/-- A given actual multicurve extends to a finite completed decomposition
with the same maximal curve family, in the unchanged matching point metric. -/
theorem OriginalCompleteGeodesicBoundaryMetric.exists_prescribedCompletedPants_of_closed_model
    {X : Type} [TopologicalSpace X] {U : TopologicalSpace.Opens X} {A : RiemannAtlas U}
    (G : OriginalCompleteGeodesicBoundaryMetric U A) (hB : (U : Set X)ᶜ = ∅)
    (R : ClosedRiemannSurface X) {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    (M : HyperbolicSurfaceModel R.toRiemannSurface)
    (hmetric : ∀ x y : X, G.metric.dist x y = M.distance x y)
    (F : Set (EssentialSimpleCircle X)) (hF : IsOriginalInteriorGeodesicMulticurve G F) :
    ∃ D : OriginalFiniteCompletedPants G, F ⊆ D.curves ∧
      Maximal (IsOriginalInteriorGeodesicMulticurve G) D.curves := by
  have hpred (C : Set (EssentialSimpleCircle X)) :=
    isOriginalInteriorGeodesicMulticurve_iff_of_matching_boundaryless_model M G hB hmetric C
  have hFnative : IsGeodesicMulticurve M F := (hpred F).mp hF
  obtain ⟨Y, hFY, hY⟩ := hFnative.exists_maximal_superset
  let L := (fun c : EssentialSimpleCircle X => range c.val) '' Y
  have hL : IsGeodesicDecomposingSystem M L := maximal_geodesicMulticurve_trace_decomposingSystem hY
  have hfinite : Y.Finite := original_isMulticurve_finite R hg hgenus hY.1.1
  obtain ⟨D, hD⟩ := hL.exists_originalFiniteCompletedPants_of_circle_family R hg hgenus G hB
    hmetric Y hfinite hY.1.1 rfl
  refine ⟨D, hD.symm ▸ hFY, ?_⟩
  rw [hD]
  refine ⟨(hpred Y).mpr hY.1, ?_⟩
  intro Z hZ hYZ
  exact hY.2 ((hpred Z).mp hZ) hYZ

/-- Compactness and empty retained boundary suffice for the complete exact
prescribed conclusion of the original finite-type pants statement. The given
atlas, point distances, specified circles, all completed pieces and both cut
sides are preserved. No genus or model certificate is an extra premise. -/
theorem OriginalCompleteGeodesicBoundaryMetric.exists_prescribedCompletedPants_of_compact
    {X : Type} [TopologicalSpace X] [CompactSpace X]
    {U : TopologicalSpace.Opens X} {A : RiemannAtlas U}
    (G : OriginalCompleteGeodesicBoundaryMetric U A) (hB : (U : Set X)ᶜ = ∅)
    (F : Set (EssentialSimpleCircle X)) (hF : IsOriginalInteriorGeodesicMulticurve G F) :
    ∃ D : OriginalFiniteCompletedPants G, F ⊆ D.curves ∧
      Maximal (IsOriginalInteriorGeodesicMulticurve G) D.curves := by
  obtain ⟨R, M, _hcomplete, _hforward, _hbackward, hmetric⟩ :=
    G.exists_boundaryless_hyperbolic_model hB
  let Rc := ClosedRiemannSurface.ofRiemannSurface R
  obtain ⟨g, hg, hgenus⟩ := Rc.exists_hasGenus_ge_two_of_model M
  exact G.exists_prescribedCompletedPants_of_closed_model hB Rc hg hgenus M
    (fun x y => (hmetric x y).symm) F hF

end LowDimensionalTopology.Geometry.Surfaces
