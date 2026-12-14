/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedCopyComparison

/-! Transport one actual pants comparison to fixed realizations at the
same two marked targets. The old native points and their actual projected
values are retained, so existential choices made separately for each cuff
are not interchanged with a common choice for all cuffs. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces

/-- Move an actual whole comparison between two original intrinsic pants
to any two fixed realizations at the same marked targets. The source change
and the final comparison are analytic, match all labels, and preserve the
old-domain projected square pointwise. -/
theorem OriginalFNMarkedTransport.exists_comparison_on_fixed_realizations
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ}
    {inc : OriginalFNCuffIncidence g} {D₀ : OriginalFNRealization M inc}
    {m n : MarkedRiemannSurface.{0, 0} R}
    {N N' : HyperbolicSurfaceModel m.surface.toRiemannSurface}
    {P P' : HyperbolicSurfaceModel n.surface.toRiemannSurface}
    {D : OriginalFNRealization N inc} {D' : OriginalFNRealization N' inc}
    {E : OriginalFNRealization P inc} {E' : OriginalFNRealization P' inc}
    (tD : OriginalFNMarkedTransport D₀ m D) (tD' : OriginalFNMarkedTransport D₀ m D')
    (tE : OriginalFNMarkedTransport D₀ n E) (tE' : OriginalFNMarkedTransport D₀ n E')
    (a : Fin (2 * g - 2)) (F : (D.pants a).Extension ≃ₜ (E.pants a).Extension)
    (hF : RiemannAnalyticMap (D.pants a).riemannSurface.toRiemannAtlas
      (E.pants a).riemannSurface.toRiemannAtlas F)
    (hK : F '' (D.pants a).kernel = (E.pants a).kernel)
    (hlabel : ∀ i, F '' range ((D.pants a).cuff i).curve = range ((E.pants a).cuff i).curve) :
    ∃ (S : (D.pants a).Extension ≃ₜ (D'.pants a).Extension)
      (H : (D'.pants a).Extension ≃ₜ (E'.pants a).Extension),
      RiemannAnalyticMap (D.pants a).riemannSurface.toRiemannAtlas
        (D'.pants a).riemannSurface.toRiemannAtlas S ∧
      RiemannAnalyticMap (D'.pants a).riemannSurface.toRiemannAtlas
        (E'.pants a).riemannSurface.toRiemannAtlas H ∧
      (∀ x, (D'.pants a).projection (S x) = (D.pants a).projection x) ∧
      S '' (D.pants a).kernel = (D'.pants a).kernel ∧
      S '' closure (D.pants a).kernel = closure (D'.pants a).kernel ∧
      H '' (D'.pants a).kernel = (E'.pants a).kernel ∧
      H '' closure (D'.pants a).kernel = closure (E'.pants a).kernel ∧
      (∀ i, H '' range ((D'.pants a).cuff i).curve = range ((E'.pants a).cuff i).curve) ∧
      ∀ x, (E'.pants a).projection (H (S x)) = (E.pants a).projection (F x) := by
  obtain ⟨S, hS, hSproj, hSK, hScl, hSlab, _AS, _hAS, _hmetricS⟩ :=
    tD.exists_intrinsic_copy_comparison tD' a
  obtain ⟨T, hT, hTproj, hTK, _hTcl, hTlab, _AT, _hAT, _hmetricT⟩ :=
    tE.exists_intrinsic_copy_comparison tE' a
  let H := S.symm.trans (F.trans T)
  have hH : RiemannAnalyticMap (D'.pants a).riemannSurface.toRiemannAtlas
      (E'.pants a).riemannSurface.toRiemannAtlas H :=
    hT.comp (hF.comp (riemannAnalyticMap_homeomorph_symm S hS))
  have hcancel (V : Set (D.pants a).Extension) : S.symm '' (S '' V) = V := S.symm_image_image V
  have hHK : H '' (D'.pants a).kernel = (E'.pants a).kernel := by
    change (T ∘ F ∘ S.symm) '' (D'.pants a).kernel = _
    rw [image_comp, image_comp, ← hSK, hcancel, hK, hTK]
  refine ⟨S, H, hS, hH, hSproj, hSK, hScl, hHK, ?_, ?_, ?_⟩
  · rw [H.image_closure, hHK]
  · intro i
    change (T ∘ F ∘ S.symm) '' range ((D'.pants a).cuff i).curve = _
    rw [image_comp, image_comp, ← hSlab i, hcancel, hlabel i, hTlab i]
  · intro x
    change (E'.pants a).projection (T (F (S.symm (S x)))) = _
    rw [S.symm_apply_apply, hTproj]

end LowDimensionalTopology.Geometry.Teichmuller
