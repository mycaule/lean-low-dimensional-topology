/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedClosedComparison
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalHomotopicGeodesicTrace

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic
namespace OriginalFNMarkedTransport
variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
  {g : ℕ} {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
  {D₀ : OriginalFNRealization M inc} {m : MarkedRiemannSurface.{0,0} R}
  {N P : HyperbolicSurfaceModel m.surface.toRiemannSurface}
  {D : OriginalFNRealization N inc} {E : OriginalFNRealization P inc}

/-- At a fixed actual marked target, the same indexed intrinsic pants
have a genuine analytic identity comparison preserving every original
projection point and every prescribed boundary-copy label. The actual
homotopy lift, whole quotient comparison and label matching are produced. -/
theorem exists_intrinsic_copy_comparison
    (t : OriginalFNMarkedTransport D₀ m D) (u : OriginalFNMarkedTransport D₀ m E)
    (a : Fin (2 * g - 2)) :
    ∃ A : (D.pants a).Extension ≃ₜ (E.pants a).Extension,
      RiemannAnalyticMap (D.pants a).riemannSurface.toRiemannAtlas
        (E.pants a).riemannSurface.toRiemannAtlas A ∧
      (∀ x, (E.pants a).projection (A x) = (D.pants a).projection x) ∧
      A '' (D.pants a).kernel = (E.pants a).kernel ∧
      A '' closure (D.pants a).kernel = closure (E.pants a).kernel ∧
      (∀ i, A '' range ((D.pants a).cuff i).curve = range ((E.pants a).cuff i).curve) ∧
      ∃ B : Matrix.SpecialLinearGroup (Fin 2) ℝ,
        (∀ v, (E.pants a).model.halfPlaneCover (B • v) =
          A ((D.pants a).model.halfPlaneCover v)) ∧
        ∀ x y, (E.pants a).model.distance (A x) (A y) = (D.pants a).model.distance x y := by
  have hcomponent := t.component_eq_of_same_marked u a
  obtain ⟨A, hAa, hA, hAK, hAcl, B, hB, hmetric⟩ :=
    (D.pants a).exists_identity_comparison_of_component_eq (E.pants a) hcomponent
  let h : m.carrier ≃ₜ m.carrier := t.map.symm.trans u.map
  have hPP : h '' (D.component a).val = (D.component a).val := by
    calc
      h '' (D.component a).val = h '' (t.map '' (D₀.component a).val) :=
        congrArg (fun V : Set m.carrier => h '' V) (t.component_image a).symm
      _ = u.map '' (D₀.component a).val := by
        rw [image_image]
        congr 1
        funext x
        exact congrArg u.map (t.map.symm_apply_apply x)
      _ = (E.component a).val := u.component_image a
      _ = (D.component a).val := hcomponent.symm
  have hhom : ContinuousMap.Homotopic (ContinuousMap.ofClass h) (ContinuousMap.id m.carrier) := by
    have H := (u.marking_homotopy.trans t.marking_homotopy.symm).comp
      (ContinuousMap.Homotopic.refl (ContinuousMap.ofClass t.map.symm))
    have hleft : (ContinuousMap.ofClass u.map).comp (ContinuousMap.ofClass t.map.symm) =
        ContinuousMap.ofClass h := rfl
    have hright : (ContinuousMap.ofClass t.map).comp (ContinuousMap.ofClass t.map.symm) =
        ContinuousMap.id m.carrier := by
      ext x
      exact t.map.apply_symm_apply x
    rw [hleft, hright] at H
    exact H
  obtain ⟨F, hFhom, hFproj, hFK, _hFcl⟩ :=
    N.exists_homotopic_pantsNielsenExtension_homeomorph (D.component a).val
      (D.pants a).pants (D.pants a).seed h hhom hPP
  have hF (x : (D.pants a).Extension) : (D.pants a).projection (F x) =
      u.map (t.map.symm ((D.pants a).projection x)) :=
    ((D.pants a).projection_eq_canonical (F x)).trans
      ((hFproj x).trans (congrArg h ((D.pants a).projection_eq_canonical x).symm))
  refine ⟨A, hAa, hA, hAK, hAcl, ?_, B, hB, hmetric⟩
  intro i
  let ι : ℍ ≃ᵢ ℍ := hSLIsometry B
  have hinverse (v : ℍ) : (D.pants a).model.halfPlaneCover (ι.symm v) =
      A.symm ((E.pants a).model.halfPlaneCover v) := by
    apply A.injective
    rw [A.apply_symm_apply]
    calc
      A ((D.pants a).model.halfPlaneCover (ι.symm v)) =
          (E.pants a).model.halfPlaneCover (ι (ι.symm v)) := (hB (ι.symm v)).symm
      _ = (E.pants a).model.halfPlaneCover v :=
        congrArg (E.pants a).model.halfPlaneCover (ι.apply_symm_apply v)
  obtain ⟨r, hr, _hpoint, hrange, _hlen⟩ :=
    ((E.pants a).cuff i).exists_simple_image_of_covering_isometry
      ((E.pants a).simple i) A.symm ι.symm hinverse
  have hAF : A '' (F '' range ((D.pants a).cuff i).curve) =
      range ((E.pants a).cuff i).curve :=
    t.composed_cuff_image_identity_after_lift u a A hA hAK F hF hFK i
  have hFrange : F '' range ((D.pants a).cuff i).curve = range r.curve := by
    apply A.injective.image_injective
    calc
      A '' (F '' range ((D.pants a).cuff i).curve) =
          range ((E.pants a).cuff i).curve := hAF
      _ = A '' range r.curve := by
        rw [hrange, image_image]
        simp only [A.apply_symm_apply, image_id']
  have htrace := ((D.pants a).cuff i).trace_eq_of_homotopic_id_image r
    ((D.pants a).simple i) hr F hFhom hFrange
  calc
    A '' range ((D.pants a).cuff i).curve = A '' range r.curve :=
      congrArg (fun V => A '' V) htrace
    _ = range ((E.pants a).cuff i).curve := by
      rw [hrange, image_image]
      simp only [A.apply_symm_apply, image_id']

end OriginalFNMarkedTransport
end LowDimensionalTopology.Geometry.Teichmuller
