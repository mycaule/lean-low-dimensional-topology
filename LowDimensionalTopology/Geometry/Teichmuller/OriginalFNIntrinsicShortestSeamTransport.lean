/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNShortestSeamFootUniqueness
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalShortestSeamTransport

/-! A genuine whole analytic comparison preserving kernels and prescribed
cuff-copy labels transports the actual endpoints of the given shortest
seams. Target rectifiability and ALL-competitor minimality are proved from
the original fields, followed by actual ordered endpoint uniqueness.
Producing those label-preserving comparisons is a separate geometric step. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped unitInterval
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic

/-- A true whole analytic comparison preserving the given intrinsic cuff
labels transports the actual endpoints of any two specified shortest C1
seams. Its target shortest image and its full ALL-rectifiable minimum are
produced inside the proof; no endpoint or clock equality is assumed. -/
theorem OriginalFNIntrinsicPants.shortest_c1_seam_endpoints_eq_of_analytic_comparison
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : ClosedRiemannSurface X} {S : ClosedRiemannSurface Y}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {N : HyperbolicSurfaceModel S.toRiemannSurface}
    {C : Set X} {U : Set Y}
    {cuffM : Fin 3 → OriginalClosedGeodesic M} {cuffN : Fin 3 → OriginalClosedGeodesic N}
    (D : OriginalFNIntrinsicPants M C cuffM) (E : OriginalFNIntrinsicPants N U cuffN)
    (F : D.Extension ≃ₜ E.Extension)
    (hF : RiemannAnalyticMap D.riemannSurface.toRiemannAtlas E.riemannSurface.toRiemannAtlas F)
    (hK : F '' D.kernel = E.kernel)
    (hlabel : ∀ i, F '' range (D.cuff i).curve = range (E.cuff i).curve)
    (i j : Fin 3) (hij : i ≠ j)
    (p : HyperbolicSurfaceC1CurvePiece D.model) (r : HyperbolicSurfaceC1CurvePiece E.model)
    (hp₀ : p.curve 0 ∈ range (D.cuff i).curve) (hp₁ : p.curve 1 ∈ range (D.cuff j).curve)
    (hr₀ : r.curve 0 ∈ range (E.cuff i).curve) (hr₁ : r.curve 1 ∈ range (E.cuff j).curve)
    (hminp : ∀ s : RiemannSurfaceRectifiableCurvePiece D.riemannSurface,
      range s.curve ⊆ closure D.kernel → s.curve 0 ∈ range (D.cuff i).curve → s.curve 1 ∈ range (D.cuff j).curve →
        ENNReal.ofReal p.length ≤ D.model.rectifiableCurveLength s)
    (hminr : ∀ s : RiemannSurfaceRectifiableCurvePiece E.riemannSurface,
      range s.curve ⊆ closure E.kernel → s.curve 0 ∈ range (E.cuff i).curve → s.curve 1 ∈ range (E.cuff j).curve →
        ENNReal.ofReal r.length ≤ E.model.rectifiableCurveLength s) :
    F (p.curve 0) = r.curve 0 ∧ F (p.curve 1) = r.curve 1 := by
  have hminp' (s : RiemannSurfaceRectifiableCurvePiece D.riemannSurface)
      (hs : range s.curve ⊆ closure D.kernel)
      (hs₀ : s.curve 0 ∈ range (D.cuff i).curve) (hs₁ : s.curve 1 ∈ range (D.cuff j).curve) :
      D.model.rectifiableCurveLength p.toRectifiable ≤ D.model.rectifiableCurveLength s := by
    rw [p.toRectifiable_length]
    exact hminp s hs hs₀ hs₁
  obtain ⟨p', hp, _hlen, hpmin⟩ := D.model.exists_analyticHomeomorph_shortest_image E.model F hF
    D.kernel (range (D.cuff i).curve) (range (D.cuff j).curve) p.toRectifiable hminp'
  rw [hK, hlabel i, hlabel j] at hpmin
  have hp₀' : p'.curve 0 ∈ range (E.cuff i).curve := by
    rw [hp, ← hlabel i]
    exact mem_image_of_mem F hp₀
  have hp₁' : p'.curve 1 ∈ range (E.cuff j).curve := by
    rw [hp, ← hlabel j]
    exact mem_image_of_mem F hp₁
  have hminr' (s : RiemannSurfaceRectifiableCurvePiece E.riemannSurface)
      (hs : range s.curve ⊆ closure E.kernel)
      (hs₀ : s.curve 0 ∈ range (E.cuff i).curve) (hs₁ : s.curve 1 ∈ range (E.cuff j).curve) :
      E.model.rectifiableCurveLength r.toRectifiable ≤ E.model.rectifiableCurveLength s := by
    rw [r.toRectifiable_length]
    exact hminr s hs hs₀ hs₁
  have hends := E.shortest_rectifiable_seam_endpoints_unique i j hij p' r.toRectifiable
    hp₀' hp₁' hr₀ hr₁ hpmin hminr'
  exact ⟨(hp 0).symm.trans hends.1, (hp 1).symm.trans hends.2⟩

end LowDimensionalTopology.Geometry.Teichmuller
