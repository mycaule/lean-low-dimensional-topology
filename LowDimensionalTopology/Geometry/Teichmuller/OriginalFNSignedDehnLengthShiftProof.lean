/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularFullTurnTransverseClass
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNFullTurnSelfTransport

/-! The genuine signed Dehn length shift. Construct the distinguished
full turn, compare it with the specified annulus by its core, and act by
the resulting smooth marking on the full original space. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation TeichmullerSpace Hyperbolic Fuchsian AngularTwist

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    {e : X ≃ₜ PolygonQuotient g}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R hg e)
    (hAlt : ∀ m : MarkedRiemannSurface.{0,0} R,
      Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA m))
    (D₀ : OriginalFNRealization M inc) (B : OriginalFNThreeBlockData D₀)
    (φ : C(nativeFrickeImage hA, Fin (3*g-3) → Circle))
    (Θ : C(nativeFrickeImage hA, Fin (3*g-3) → ℝ))

set_option backward.isDefEq.respectTransparency false in
/-- A full annular twist acts on the measured length of the transverse
loop by translation by one signed turn of the real coordinate. -/
theorem originalFNSignedDehnLengthShift_proved :
    Unproved.Teichmuller.OriginalFNSignedDehnLengthShift R hg hgenus hA hAlt D₀ B φ Θ := by
  let := R.t2Space
  let := R.toRiemannAtlas.toChartedSpace
  let := nativeFrickeTopology hA
  unfold Unproved.Teichmuller.OriginalFNSignedDehnLengthShift
  intro hU hφ hΘ hRigid hRealize
  refine originalFNSignedDehnLengthShift_of_selfMarkings R hg hgenus hA hAlt D₀ B φ Θ
    hφ hΘ ?_ hU hφ hΘ hRigid hRealize
  intro j
  obtain ⟨Γ, _, hp⟩ := M.exists_halfPlaneCover_uniformization
  obtain ⟨A, hAΓ, hcov, hAne, htA⟩ := (D₀.cuff j).exists_actual_hyperbolic_cover hp
  obtain ⟨Q, s, hs, hQA⟩ := realSLMobius_hyperbolic_positive_log_normal_form A
    ((realSLMobius_hyperbolic_iff A hAne).mpr htA)
  let pQ := LiZhongQC.adjustProjection M.halfPlaneCover Q
  have hpQ := LiZhongQC.adjustProjection_isUniformization hp Q
  have hfib := originalCuff_normalized_canonical_fibers (D₀.cuff j) (D₀.simple j)
    hp A Q s hs hAΓ hcov hQA
  obtain ⟨E, he, ho, hE⟩ := exists_full_period_annulus pQ s hs hpQ.1.continuous
    hpQ.1.isLocalHomeomorph.isOpenMap hfib
  let C := dehnAmbientHomeomorph E he ho
  have hcollar := full_period_annulus_collar pQ s hs E he ho hE hfib
  have hoff := full_period_annulus_off pQ s hs E he ho hE
  obtain ⟨f, hf, hhom, ε, hε, hcoord⟩ := originalFN_smooth_marking_turn_coordinates
    R hg hgenus hA hAlt D₀ φ Θ hφ hΘ j hp A Q s hs hAΓ hcov hQA C hcollar hoff
  obtain ⟨tf⟩ := originalFNMarkedTransport_of_fullTurn D₀ j hp A Q s hs hAΓ hcov hQA
    C hcollar hoff f hf hhom
  refine ⟨f, hf, tf, ε, hε, hcoord, ?_⟩
  apply originalFN_full_turn_transverse_class B j C f.toHomeomorph hhom
  let U := B.annulus j
  have hc : 0 < (angularCoreHeight : ℝ) ∧ (angularCoreHeight : ℝ) < 1 := by
    norm_num [angularCoreHeight]
  apply dehnAmbientHomeomorph_homotopic_or_symm_of_core_trace_eq U.map E U.closedEmbedding
    he U.openInterior ho U.coreHeight angularCoreHeight U.coreHeight_mem hc
  exact (originalFN_annulus_core_trace U).trans
    ((originalCuff_normalized_axis_image (D₀.cuff j) hp A Q s hs hAΓ hcov hQA).trans
      (full_period_annulus_core pQ s hs E hE).symm)

end LowDimensionalTopology.Geometry.Teichmuller
