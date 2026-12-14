/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularOriginalShortestSeamUniqueness
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNShortestSeamHalfPeriod

/-! The actual original ALL-rectifiable minimum determines both ordered
feet of a seam between the same two specified intrinsic cuffs, on any given
original FN pants model. The actual whole annular comparison is produced
inside the proof and both given curves are retained. This proves seam-foot
choice independence for fixed geometry and incidence labels; it does not
assert independence across all compatible marked realization choices. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Mobius Fuchsian
variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
  {M : HyperbolicSurfaceModel R.toRiemannSurface} {C : Set X}
  {globalCuff : Fin 3 → OriginalClosedGeodesic M}

/-- Two given original rectifiable seams, globally shortest between the
same two specified intrinsic cuffs, have the same actual ordered endpoints
in the unchanged independent original model. No parameterization or whole
curve equality is asserted. -/
theorem OriginalFNIntrinsicPants.shortest_rectifiable_seam_endpoints_unique
    (D : OriginalFNIntrinsicPants M C globalCuff)
    (i j : Fin 3) (hij : i ≠ j)
    (p r : RiemannSurfaceRectifiableCurvePiece D.riemannSurface)
    (hp₀ : p.curve 0 ∈ range (D.cuff i).curve) (hp₁ : p.curve 1 ∈ range (D.cuff j).curve)
    (hr₀ : r.curve 0 ∈ range (D.cuff i).curve) (hr₁ : r.curve 1 ∈ range (D.cuff j).curve)
    (hminp : ∀ s : RiemannSurfaceRectifiableCurvePiece D.riemannSurface,
      range s.curve ⊆ closure D.kernel → s.curve 0 ∈ range (D.cuff i).curve → s.curve 1 ∈ range (D.cuff j).curve →
        D.model.rectifiableCurveLength p ≤ D.model.rectifiableCurveLength s)
    (hminr : ∀ s : RiemannSurfaceRectifiableCurvePiece D.riemannSurface,
      range s.curve ⊆ closure D.kernel → s.curve 0 ∈ range (D.cuff i).curve → s.curve 1 ∈ range (D.cuff j).curve →
        D.model.rectifiableCurveLength r ≤ D.model.rectifiableCurveLength s) :
    p.curve 0 = r.curve 0 ∧ p.curve 1 = r.curve 1 := by
  classical
  obtain ⟨E, ρ, x, hE, hρ, hin, hout, f, _A, hf, hK, _hcl, _hcover, _hdist, _hlabels⟩ :=
    D.exists_annular_whole_model
  let G := (annularPairReflectionHalfPlaneData E ρ x hE hρ hin hout).cayleyData
  let hNE := annularPairReflectionDiscGroup_nonElementary E ρ x hE hρ hin
  let N := threeBoundaryQuotientModel G
    (annularPairReflectionDiscGroup_noElliptic E ρ x hE hρ hin hout)
  let U := threeBoundaryOpenCore G hNE
  have hcomp (a : Fin 3) : ∃ u ∈ frontier U,
      connectedComponentIn (frontier U) u = f '' range (D.cuff a).curve := by
    have ha : range (D.cuff a).curve ∈
        {T | ∃ y ∈ frontier D.kernel, connectedComponentIn (frontier D.kernel) y = T} :=
      D.frontier_census ▸ mem_range_self a
    have hh := mem_image_of_mem (fun T : Set D.Extension => f '' T) ha
    rw [frontier_component_census_image, hK] at hh
    exact hh
  have hneq : f '' range (D.cuff i).curve ≠ f '' range (D.cuff j).curve := by
    intro he
    exact (D.distinct.ne hij) (Set.image_injective.mpr f.injective he)
  obtain ⟨p', hp, _hplen, hpmin⟩ := D.model.exists_analyticHomeomorph_shortest_image N f hf
    D.kernel (range (D.cuff i).curve) (range (D.cuff j).curve) p hminp
  obtain ⟨r', hr, _hrlen, hrmin⟩ := D.model.exists_analyticHomeomorph_shortest_image N f hf
    D.kernel (range (D.cuff i).curve) (range (D.cuff j).curve) r hminr
  have hp₀' : p'.curve 0 ∈ f '' range (D.cuff i).curve := by
    rw [hp]
    exact mem_image_of_mem f hp₀
  have hp₁' : p'.curve 1 ∈ f '' range (D.cuff j).curve := by
    rw [hp]
    exact mem_image_of_mem f hp₁
  have hr₀' : r'.curve 0 ∈ f '' range (D.cuff i).curve := by
    rw [hr]
    exact mem_image_of_mem f hr₀
  have hr₁' : r'.curve 1 ∈ f '' range (D.cuff j).curve := by
    rw [hr]
    exact mem_image_of_mem f hr₁
  rw [hK] at hpmin hrmin
  have hends := annularOriginal_shortest_seam_endpoints_unique E ρ x hE hρ hin hout
    (f '' range (D.cuff i).curve) (f '' range (D.cuff j).curve)
    (hcomp i) (hcomp j) hneq p' r' hp₀' hp₁' hr₀' hr₁' hpmin hrmin
  constructor
  · apply f.injective
    rw [← hp 0, ← hr 0]
    exact hends.1
  · apply f.injective
    rw [← hp 1, ← hr 1]
    exact hends.2

/-- Direct use of the original C1 ALL-rectifiable minimum fields gives
actual ordered endpoint uniqueness, retaining both specified C1 curves. -/
theorem OriginalFNIntrinsicPants.shortest_c1_seam_endpoints_unique
    (D : OriginalFNIntrinsicPants M C globalCuff)
    (i j : Fin 3) (hij : i ≠ j)
    (p r : HyperbolicSurfaceC1CurvePiece D.model)
    (hp₀ : p.curve 0 ∈ range (D.cuff i).curve) (hp₁ : p.curve 1 ∈ range (D.cuff j).curve)
    (hr₀ : r.curve 0 ∈ range (D.cuff i).curve) (hr₁ : r.curve 1 ∈ range (D.cuff j).curve)
    (hminp : ∀ s : RiemannSurfaceRectifiableCurvePiece D.riemannSurface,
      range s.curve ⊆ closure D.kernel → s.curve 0 ∈ range (D.cuff i).curve → s.curve 1 ∈ range (D.cuff j).curve →
        ENNReal.ofReal p.length ≤ D.model.rectifiableCurveLength s)
    (hminr : ∀ s : RiemannSurfaceRectifiableCurvePiece D.riemannSurface,
      range s.curve ⊆ closure D.kernel → s.curve 0 ∈ range (D.cuff i).curve → s.curve 1 ∈ range (D.cuff j).curve →
        ENNReal.ofReal r.length ≤ D.model.rectifiableCurveLength s) :
    p.curve 0 = r.curve 0 ∧ p.curve 1 = r.curve 1 := by
  apply D.shortest_rectifiable_seam_endpoints_unique i j hij p.toRectifiable r.toRectifiable
    hp₀ hp₁ hr₀ hr₁
  · intro s hsC hs₀ hs₁
    rw [p.toRectifiable_length]
    exact hminp s hsC hs₀ hs₁
  · intro s hsC hs₀ hs₁
    rw [r.toRectifiable_length]
    exact hminr s hsC hs₀ hs₁

/-- Any other given shortest seam with the same actual incidence endpoints
has exactly the old selected projected foot. No projection injectivity or
whole-path equality is assumed. -/
theorem OriginalFNRealization.foot_eq_of_shortest_seam
    {g : ℕ} {inc : OriginalFNCuffIncidence g}
    (D : OriginalFNRealization M inc) (s : Fin (3 * g - 3) × Fin 2)
    (p : HyperbolicSurfaceC1CurvePiece (D.pants (inc.copy s).1).model)
    (hp₀ : p.curve 0 ∈ range ((D.pants (inc.copy s).1).cuff (inc.copy s).2).curve)
    (hp₁ : p.curve 1 ∈ range ((D.pants (inc.copy s).1).cuff (inc.other s)).curve)
    (hmin : ∀ r : RiemannSurfaceRectifiableCurvePiece (D.pants (inc.copy s).1).riemannSurface,
      range r.curve ⊆ closure (D.pants (inc.copy s).1).kernel →
      r.curve 0 ∈ range ((D.pants (inc.copy s).1).cuff (inc.copy s).2).curve →
      r.curve 1 ∈ range ((D.pants (inc.copy s).1).cuff (inc.other s)).curve →
        ENNReal.ofReal p.length ≤ (D.pants (inc.copy s).1).model.rectifiableCurveLength r)
    (c : range (D.cuff s.1).curve)
    (hc : c.val = (D.pants (inc.copy s).1).projection (p.curve 0)) :
    D.foot s = c := by
  have hends := (D.pants (inc.copy s).1).shortest_c1_seam_endpoints_unique
    (inc.copy s).2 (inc.other s) (inc.other_ne s).symm (D.seam s) p
    (D.seam_start s) (D.seam_end s) hp₀ hp₁ (D.seam_minimal s) hmin
  apply Subtype.ext
  change (D.pants (inc.copy s).1).projection ((D.seam s).curve 0) = c.val
  rw [hends.1]
  exact hc.symm

end LowDimensionalTopology.Geometry.Teichmuller
