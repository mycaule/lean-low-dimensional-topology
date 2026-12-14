/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularFullTurnAnalytic
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNSelfMarkingShift
public import LowDimensionalTopology.Geometry.Teichmuller.ConformalSmooth

/-! Turn a full period of an actual angular deformation into a smooth
self marking in the inverse annular twist class. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ
local notation "Width" => Set.Ioo (0 : ℝ) (Real.pi / 2)

open MeasureTheory

set_option backward.isDefEq.respectTransparency false in
/-- The class of the full-period coefficient admits a positive smooth
self marking. Its inverse homotopy sign comes from the analytic correction. -/
theorem originalCuff_full_turn_smooth_marking
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hR : R.HasGenus g)
    {M : HyperbolicSurfaceModel R.toRiemannSurface}
    (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hAΓ : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))
    (C : X ≃ₜ X)
    (hcollar : ∀ z ∈ hCanonicalRegion (hLogDilationSL s),
      C (LiZhongQC.adjustProjection M.halfPlaneCover Q z) =
        LiZhongQC.adjustProjection M.halfPlaneCover Q
          (elementaryMap (canonicalBandWidth s hs) (-(2 * s)) z))
    (hoff : ∀ x, x ∉ LiZhongQC.adjustProjection M.halfPlaneCover Q '' closedCanonicalSlopeBand s →
      C x = x)

    (δ : TeichmullerSpace.{0, 0} R) :
    let := R.toRiemannAtlas.toChartedSpace
    ∀ (μ : LiZhongQC.MarkedRS X),
      Quot.mk (LiZhongQC.MarkedRS.Equiv (S₀ := X)) μ = TeichmullerSpace.toSource R δ →
      (LiZhongQC.s27u_liftCoeff (LiZhongQC.adjustProjection M.halfPlaneCover Q) μ.marking =ᵐ[
        volume.restrict LiZhongQC.upperHalf]
          rightCosetCoefficientSum (canonicalBandWidth s hs) (Γ.map (MulAut.conj Q).toMonoidHom)
            s (2 * s)) →
      ∃ (f : SmoothSurfaceEquiv R.toRiemannSurface R.toRiemannSurface)
        (hf : PreservesComplexOrientation R.toRiemannAtlas R.toRiemannAtlas f.toHomeomorph),
        ContinuousMap.Homotopic (ContinuousMap.ofClass f.toHomeomorph)
          (ContinuousMap.ofClass C.symm) ∧
        TeichmullerSpace.mk (originalFNSelfMarkedSurface R f hf) = δ := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.t2Space
  dsimp only
  intro μ hclass hcoeff
  let t := 2 * s
  let pQ := LiZhongQC.adjustProjection M.halfPlaneCover Q
  let ΓQ := Γ.map (MulAut.conj Q).toMonoidHom
  let θ := canonicalBandWidth s hs
  have hpQ : LiZhongQC.IsUniformization ΓQ pQ := LiZhongQC.adjustProjection_isUniformization hp Q
  let : Countable ΓQ :=
    (LiZhongQC.h36p_countable (LiZhongQC.utm_x2_isFuchsian hpQ)).to_subtype
  have hsep := originalCuff_angular_one_support_of_covers q hq hp A Q s hs hAΓ hcov hQA
  obtain ⟨μ', F, hMF⟩ := exists_actual_angular_marked_family R hpQ θ s hsep
  obtain ⟨γ, _hγzero, hγclass⟩ := exists_angular_native_class_path R hg hR hpQ θ s hsep
  have hrawclass : Quot.mk (LiZhongQC.MarkedRS.Equiv (S₀ := X)) μ =
      Quot.mk (LiZhongQC.MarkedRS.Equiv (S₀ := X)) (μ' t) :=
    (hγclass t μ hcoeff).trans (hγclass t (μ' t) (hMF t).2.2.2).symm
  obtain ⟨Fs, hFs, hhom, hsame⟩ := exists_same_target_native_marking R hg hR (μ' t)
  let n' := MarkedRiemannSurface.ofSourceRepresentative (R := R) (μ' t) Fs hFs
  let e := C.trans (μ' t).marking
  have ha := originalCuff_full_turn_analytic q hq hp A Q s hs hAΓ hcov hQA
    (μ' t).X (μ' t).marking (F t) (hMF t).1 (hMF t).2.1 C hcollar hoff
  have he := riemannAnalyticMap_homeomorph_symm e ha
  let f := Fs.trans (SmoothSurfaceEquiv.ofConformalHomeomorph
    (μ' t).X.toNative.toRiemannSurface R.toRiemannSurface e.symm he)
  have hf : PreservesComplexOrientation R.toRiemannAtlas R.toRiemannAtlas f.toHomeomorph :=
    (analyticHomeomorph_preservesComplexOrientation e.symm he).comp hFs Fs.toHomeomorph.continuous
  refine ⟨f, hf, ?_, ?_⟩
  · have hc := (ContinuousMap.Homotopic.refl (ContinuousMap.ofClass e.symm)).comp hhom.symm
    have hcancel : (ContinuousMap.ofClass e.symm).comp (ContinuousMap.ofClass (μ' t).marking) =
        ContinuousMap.ofClass C.symm := by
      ext x
      exact congrArg C.symm ((μ' t).marking.symm_apply_apply x)
    rw [hcancel] at hc
    exact hc
  · have hn : TeichmullerSpace.mk n' = δ := by
      apply TeichmullerSpace.toSource_injective R
      exact hsame.trans (hrawclass.symm.trans hclass)
    refine Eq.trans (Eq.symm (Quotient.sound ?_)) hn
    exact ⟨e.symm, he, ContinuousMap.Homotopic.refl _⟩

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
