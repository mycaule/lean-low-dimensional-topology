/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMirrorMarkedTransport
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedReflectionFamily
/-! Produce the complete actual marked mirror realization. Every native
representative, model, cuff clock, intrinsic quotient, selected shortest
seam and marking-compatible closure map is constructed from the original
data. The same given-J incidence action determines both the orientation
choice and the final doubled BV phase law. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic GeneralQC Surfaces.HandlePresentation

set_option backward.isDefEq.respectTransparency false in
theorem originalFN_exists_marked_mirror_realization
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    {e : X ≃ₜ PolygonQuotient g}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (hA : ∀ m, Nonempty (NormalizedCanonicalFuchsianModel (R := R) hg e m))
    (D₀ : OriginalFNRealization M inc) (J : X ≃ₜ X)
    (hJ : @LiZhongQC.IsAnticonformalInvolution X inferInstance R.toRiemannAtlas.toChartedSpace J)
    (hJcuffs : ∀ j, J '' range (D₀.cuff j).curve = range (D₀.cuff j).curve)
    (hJpants : ∀ a, J '' (D₀.component a).val = (D₀.component a).val)
    (m : MarkedRiemannSurface.{0,0} R)
    (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
    (D : OriginalFNRealization N inc) (t : OriginalFNMarkedTransport D₀ m D) :
    ∃ (n : MarkedRiemannSurface.{0,0} R)
      (P : HyperbolicSurfaceModel n.surface.toRiemannSurface)
      (E : OriginalFNRealization P inc) (_u : OriginalFNMarkedTransport D₀ n E),
      TeichmullerSpace.mk n = originalNativeTeichmullerReflection R hg hgenus J hJ
        (TeichmullerSpace.mk m) ∧
      ∀ j, E.phase j ^ 2 = (D.phase j ^ 2)⁻¹ := by
  classical
  obtain ⟨sideAction, reflected, perm, hrefproj, _hinv, hrefcl, hrefcuff,
    hcopy, hfirst, hphase⟩ := D₀.exists_given_reflection_side_action J hJ hJpants hJcuffs
  obtain ⟨F, hF, hmark, hclass⟩ := exists_originalNativeReflectedMarked R hg hgenus J hJ m
  let n := originalNativeReflectedMarked R m F hF
  let P := (chosenCanonicalModel hA n).model
  let reverse (j : Fin (3 * g - 3)) : Bool := decide (sideAction (j, 0) = (j, 0))
  obtain ⟨_ι, target, _hcover, hsimple, hcurve, htrace⟩ := D.exists_actual_mirror_cuffs P reverse
  have hlabel (a : Fin (2 * g - 2)) (i : Fin 3) :
      (inc.copy.symm (a, perm a i)).1 = (inc.copy.symm (a, i)).1 := by
    let s := inc.copy.symm (a, i)
    have hc : inc.copy (sideAction s) = (a, perm a i) := by
      simpa only [s, inc.copy.apply_symm_apply] using hcopy s
    have hs : sideAction s = inc.copy.symm (a, perm a i) :=
      (inc.copy.symm_apply_apply _).symm.trans (congrArg inc.copy.symm hc)
    exact (congrArg Prod.fst hs).symm.trans (hfirst s)
  obtain ⟨C⟩ := D.exists_mirror_construction P target hsimple htrace perm hlabel
  have hclock (j : Fin (3 * g - 3)) (s : ℝ) : (target j).curve s =
      if sideAction (j, 0) = (j, 0) then (D.cuff j).curve (-s) else (D.cuff j).curve s := by
    simpa [reverse] using hcurve j s
  let u := OriginalFNMirrorConstruction.markedTransport D₀ m D t J hJcuffs hJpants
    sideAction perm reflected hrefproj hrefcl hrefcuff (fun j => hphase j 0)
    F hF hmark C hclock
  refine ⟨n, P, C.realization, u, hclass, ?_⟩
  intro j
  apply C.phase_sq_eq_inv D P target perm sideAction hfirst hcopy _ j
  intro l
  by_cases hl : sideAction (l, 0) = (l, 0)
  · simp only [hl, ite_true]
    intro s
    simpa only [hl, ite_true] using hclock l s
  · simp only [hl, ite_false]
    intro s
    simpa only [hl, ite_false] using hclock l s

end LowDimensionalTopology.Geometry.Teichmuller
