/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.RestrictedCoveringShortestTransport
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNShortestSeamFootUniqueness

/-! Actual closed-kernel comparisons with restricted native covering
isometries identify the original selected shortest seam endpoints. No
whole-extension map or analytic ambient homeomorphism is required. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic

/-- The two actual closed kernels and their same-label intrinsic cuffs
suffice to transport the ALL-rectifiable seam minimum and identify both
selected endpoints. Distinct copies of a global cuff remain distinct. -/
theorem OriginalFNIntrinsicPants.shortest_c1_seam_endpoints_eq_of_closed_kernel_covering_isometries
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : ClosedRiemannSurface X} {S : ClosedRiemannSurface Y}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {N : HyperbolicSurfaceModel S.toRiemannSurface}
    {C : Set X} {U : Set Y}
    {cuffM : Fin 3 → OriginalClosedGeodesic M} {cuffN : Fin 3 → OriginalClosedGeodesic N}
    (D : OriginalFNIntrinsicPants M C cuffM) (E : OriginalFNIntrinsicPants N U cuffN)
    (F : closure D.kernel ≃ₜ closure E.kernel)
    (f g : ℍ → ℍ) (hf : Isometry f) (hg : Isometry g)
    (hforward : ∀ z (hz : D.model.halfPlaneCover z ∈ closure D.kernel),
      E.model.halfPlaneCover (f z) = (F ⟨D.model.halfPlaneCover z, hz⟩).val)
    (hback : ∀ z (hz : E.model.halfPlaneCover z ∈ closure E.kernel),
      D.model.halfPlaneCover (g z) = (F.symm ⟨E.model.halfPlaneCover z, hz⟩).val)
    (hlabel : ∀ i, (fun x : closure D.kernel => (F x).val) ''
      {x : closure D.kernel | x.val ∈ range (D.cuff i).curve} = range (E.cuff i).curve)
    (i j : Fin 3) (hij : i ≠ j)
    (p : HyperbolicSurfaceC1CurvePiece D.model) (r : HyperbolicSurfaceC1CurvePiece E.model)
    (hpK : range p.curve ⊆ closure D.kernel)
    (hp₀ : p.curve 0 ∈ range (D.cuff i).curve) (hp₁ : p.curve 1 ∈ range (D.cuff j).curve)
    (hr₀ : r.curve 0 ∈ range (E.cuff i).curve) (hr₁ : r.curve 1 ∈ range (E.cuff j).curve)
    (hminp : ∀ s : RiemannSurfaceRectifiableCurvePiece D.riemannSurface,
      range s.curve ⊆ closure D.kernel → s.curve 0 ∈ range (D.cuff i).curve → s.curve 1 ∈ range (D.cuff j).curve →
        ENNReal.ofReal p.length ≤ D.model.rectifiableCurveLength s)
    (hminr : ∀ s : RiemannSurfaceRectifiableCurvePiece E.riemannSurface,
      range s.curve ⊆ closure E.kernel → s.curve 0 ∈ range (E.cuff i).curve → s.curve 1 ∈ range (E.cuff j).curve →
        ENNReal.ofReal r.length ≤ E.model.rectifiableCurveLength s) :
    (F ⟨p.curve 0, hpK (mem_range_self (0 : I))⟩).val = r.curve 0 ∧
      (F ⟨p.curve 1, hpK (mem_range_self (1 : I))⟩).val = r.curve 1 := by
  have hminp' (s : RiemannSurfaceRectifiableCurvePiece D.riemannSurface)
      (hs : range s.curve ⊆ closure D.kernel)
      (hs₀ : s.curve 0 ∈ range (D.cuff i).curve) (hs₁ : s.curve 1 ∈ range (D.cuff j).curve) :
      D.model.rectifiableCurveLength p.toRectifiable ≤ D.model.rectifiableCurveLength s := by
    rw [p.toRectifiable_length]
    exact hminp s hs hs₀ hs₁
  obtain ⟨p', hp, _hlen, hpmin⟩ :=
    D.model.exists_shortest_rectifiable_image_of_restricted_covering_isometries E.model F f g hf hg
      hforward hback (range (D.cuff i).curve) (range (D.cuff j).curve) p.toRectifiable hpK hminp'
  rw [hlabel i, hlabel j] at hpmin
  have hp₀' : p'.curve 0 ∈ range (E.cuff i).curve := by
    rw [hp, ← hlabel i]
    exact ⟨⟨p.curve 0, hpK (mem_range_self (0 : I))⟩, hp₀, rfl⟩
  have hp₁' : p'.curve 1 ∈ range (E.cuff j).curve := by
    rw [hp, ← hlabel j]
    exact ⟨⟨p.curve 1, hpK (mem_range_self (1 : I))⟩, hp₁, rfl⟩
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
