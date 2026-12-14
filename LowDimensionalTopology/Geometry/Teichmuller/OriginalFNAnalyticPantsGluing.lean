/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMatchedPantsImages
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.AnalyticLocalDescent
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.AnalyticHomeomorphMetricTransport
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.GeodesicCutAnalyticRemovability

/-! Actual whole intrinsic analytic comparisons agreeing pointwise on
the paired cuff copies descend to an analytic homeomorphism of the same
original closed surfaces. The original projections, open components and
global cuff traces are all retained. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : ClosedRiemannSurface X} {S : ClosedRiemannSurface Y}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {N : HyperbolicSurfaceModel S.toRiemannSurface}
    {g : ℕ} {inc : OriginalFNCuffIncidence g}

/-- The actual closed-kernel projection squares give complex
differentiability off the original finite cut, in the original atlases. -/
theorem OriginalFNRealization.matchedMap_mdifferentiable_off_cut
    (D : OriginalFNRealization M inc) (E : OriginalFNRealization N inc)
    (F : ∀ a, (D.pants a).Extension ≃ₜ (E.pants a).Extension)
    (hF : ∀ a, RiemannAnalyticMap (D.pants a).riemannSurface.toRiemannAtlas
      (E.pants a).riemannSurface.toRiemannAtlas (F a))
    (G : X → Y) (hG : Continuous G)
    (hsquare : ∀ a (x : closure (D.pants a).kernel),
      G ((D.pants a).projection x.val) = (E.pants a).projection (F a x.val)) :
    let := R.toRiemannAtlas.toChartedSpace
    let := S.toRiemannAtlas.toChartedSpace
    ∀ x ∉ ⋃₀ range (fun j => range (D.cuff j).curve), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G x := by
  let := R.toRiemannAtlas.toChartedSpace
  let := S.toRiemannAtlas.toChartedSpace
  dsimp only
  intro x hx
  obtain ⟨⟨a, y⟩, hy⟩ := D.completedCutProjection_surjective x
  have hyK : y.val ∈ (D.pants a).kernel := by
    apply (D.completedPoint_kernel_iff_off_cut a y).mpr
    change D.completedCutProjection ⟨a, y⟩ ∉ _
    rwa [hy]
  have hxP : x ∈ (D.component a).val :=
    (D.pants a).projection_kernel_image.le ⟨y.val, hyK, hy⟩
  have hp : RiemannAnalyticMap
      (pantsOriginalRiemannSurface M (D.component a).val (D.pants a).pants).toRiemannAtlas
      R.toRiemannAtlas (Subtype.val : (D.component a).val → X) :=
    R.toRiemannAtlas.liftLocalHomeomorph_projection_analytic Subtype.val
      (D.pants a).pants.1.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  exact hp.mdifferentiableAt_of_comp_localHomeomorph
    (D.pants a).pants.1.isOpenEmbedding_subtypeVal.isLocalHomeomorph hG
    (D.matchedMap_component_analytic E F hF G hsquare a) ⟨x, hxP⟩

/-- Matching the actual two cuff-copy maps glues the specified analytic
pants comparisons into a whole analytic homeomorphism. Its values on all
completed pieces and its original component and cuff images are derived.
This statement makes no assertion about a marking homotopy. -/
theorem OriginalFNRealization.exists_analytic_homeomorph_of_matched_pants
    (D : OriginalFNRealization M inc) (E : OriginalFNRealization N inc)
    (F : ∀ a, (D.pants a).Extension ≃ₜ (E.pants a).Extension)
    (hF : ∀ a, RiemannAnalyticMap (D.pants a).riemannSurface.toRiemannAtlas
      (E.pants a).riemannSurface.toRiemannAtlas (F a))
    (hK : ∀ a, F a '' (D.pants a).kernel = (E.pants a).kernel)
    (hlabel : ∀ a i, F a '' range ((D.pants a).cuff i).curve = range ((E.pants a).cuff i).curve)
    (hmatch : ∀ j,
      (D.copyCuffTraceComparison E F hlabel (j, 0) : range (D.cuff j).curve → range (E.cuff j).curve) =
      (D.copyCuffTraceComparison E F hlabel (j, 1) : range (D.cuff j).curve → range (E.cuff j).curve)) :
    ∃ G : X ≃ₜ Y,
      RiemannAnalyticMap R.toRiemannAtlas S.toRiemannAtlas G ∧
      (∀ a (x : closure (D.pants a).kernel),
        G ((D.pants a).projection x.val) = (E.pants a).projection (F a x.val)) ∧
      (∀ a, G '' (D.component a).val = (E.component a).val) ∧
      ∀ j, G '' range (D.cuff j).curve = range (E.cuff j).curve := by
  have hmatch' (j : Fin (3 * g - 3)) : D.copyCuffTraceComparison E F hlabel (j, 0) =
      D.copyCuffTraceComparison E F hlabel (j, 1) := DFunLike.coe_injective (hmatch j)
  obtain ⟨G, hsquare⟩ := D.exists_homeomorph_of_matched_pants E F hK hlabel hmatch'
  let L := range (fun j => range (D.cuff j).curve)
  have hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C := by
    rintro C ⟨j, rfl⟩
    exact ⟨D.cuff j, D.simple j, rfl⟩
  have ha : RiemannAnalyticMap R.toRiemannAtlas S.toRiemannAtlas G :=
    M.riemannAnalyticMap_of_off_geodesicCut S.toRiemannSurface L (finite_range _)
      D.decomposing.1.2 hgeo G G.continuous
      (D.matchedMap_mdifferentiable_off_cut E F hF G G.continuous hsquare)
  exact ⟨G, ha, hsquare, D.matchedMap_component_image E F hK G hsquare,
    D.matchedMap_cuff_image E F hlabel hmatch' G hsquare⟩

/-- The same glued analytic map has one positive determinant-one lift
between the two original prescribed whole covers, and preserves the actual
native distances. No replacement hyperbolic model is selected. -/
theorem OriginalFNRealization.exists_native_isometry_of_matched_pants
    (D : OriginalFNRealization M inc) (E : OriginalFNRealization N inc)
    (F : ∀ a, (D.pants a).Extension ≃ₜ (E.pants a).Extension)
    (hF : ∀ a, RiemannAnalyticMap (D.pants a).riemannSurface.toRiemannAtlas
      (E.pants a).riemannSurface.toRiemannAtlas (F a))
    (hK : ∀ a, F a '' (D.pants a).kernel = (E.pants a).kernel)
    (hlabel : ∀ a i, F a '' range ((D.pants a).cuff i).curve = range ((E.pants a).cuff i).curve)
    (hmatch : ∀ j,
      (D.copyCuffTraceComparison E F hlabel (j, 0) : range (D.cuff j).curve → range (E.cuff j).curve) =
      (D.copyCuffTraceComparison E F hlabel (j, 1) : range (D.cuff j).curve → range (E.cuff j).curve)) :
    ∃ (G : X ≃ₜ Y) (A : Matrix.SpecialLinearGroup (Fin 2) ℝ),
      RiemannAnalyticMap R.toRiemannAtlas S.toRiemannAtlas G ∧
      (∀ u, N.halfPlaneCover (A • u) = G (M.halfPlaneCover u)) ∧
      (∀ x y, N.distance (G x) (G y) = M.distance x y) ∧
      (∀ a (x : closure (D.pants a).kernel),
        G ((D.pants a).projection x.val) = (E.pants a).projection (F a x.val)) ∧
      (∀ a, G '' (D.component a).val = (E.component a).val) ∧
      ∀ j, G '' range (D.cuff j).curve = range (E.cuff j).curve := by
  obtain ⟨G, hG, hsquare, hcomponent, hcuff⟩ :=
    D.exists_analytic_homeomorph_of_matched_pants E F hF hK hlabel hmatch
  obtain ⟨A, hA⟩ := M.exists_analyticHomeomorph_realSL N G hG
  exact ⟨G, A, hG, hA, M.analyticHomeomorph_distance N G hG, hsquare, hcomponent, hcuff⟩

end LowDimensionalTopology.Geometry.Teichmuller
