/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalPolygonPairDynamics
public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalEndpointNormalizationCriterion
public import LowDimensionalTopology.Geometry.Surfaces.Topology.Genus.Closed

/-! Every prescribed polygon marking has an actual ordered beta frame on
the unchanged original analytic surface. Its alpha attracting endpoint has
a nonzero real coordinate. This frame is produced from the original cover;
its sign is not assumed. Positivity is exactly the remaining original
normalized-model availability condition. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane OnePoint

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation Hyperbolic Mobius

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (e : X ≃ₜ PolygonQuotient g)

/-- A genuine ordered endpoint frame, including the actual original cover,
all prescribed endpoint deck maps and the dynamically labelled last pair.
No sign or availability assertion is a field. -/
structure OriginalCanonicalEndpointFrame where
  model : HyperbolicSurfaceModel R.toRiemannSurface
  liftBase : ℍ
  liftBase_proj : model.halfPlaneCover liftBase = e.symm (boundaryBase g).val
  matrices : Edge g → Matrix.SpecialLinearGroup (Fin 2) ℝ
  represents : ∀ (d : Edge g) (z : ℍ), matrices d • z =
    model.markedPolygonEndpointDeck e liftBase liftBase_proj d • z
  alphaAttract : ExtendedComplex
  betaAttract : ExtendedComplex
  betaRepel : ExtendedComplex
  alpha_attracting : MobiusAttractiveFixedPoint
    (realSLMobius (matrices (finalHandle hg, 0))) alphaAttract
  beta_attracting_repelling : IsMobiusAttractingRepellingPair
    (realSLMobius (matrices (finalHandle hg, 1))) betaAttract betaRepel
  frame : Matrix.SpecialLinearGroup (Fin 2) ℝ
  frame_beta_repel : (realSLMobius frame).val betaRepel = (0 : ℂ)
  frame_beta_attract : (realSLMobius frame).val betaAttract = ∞
  coordinate : ℝ
  frame_alpha_attract : (realSLMobius frame).val alphaAttract = ((coordinate : ℂ) : ExtendedComplex)
  coordinate_ne_zero : coordinate ≠ 0

private theorem fixed_zero_upperRight
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hfix : (realSLMobius A).val (0 : ℂ) = (0 : ℂ)) : A 0 1 = 0 := by
  have hp := (Mobius.Classification.fractionalLinear_fixed_coe_iff
    (Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.map Complex.ofRealHom A)) 0).mp
      (show Mobius.fractionalLinear _ ((0 : ℂ) : ExtendedComplex) = (0 : ℂ) by
        simpa only [realSLMobius, MonoidHom.comp_apply,
          Mobius.invariantDisc_specialLinear_action] using hfix)
  change (A 1 0 : ℂ) * (0 * 0) + ((A 1 1 : ℂ) - (A 0 0 : ℂ)) * 0 +
    -(A 0 1 : ℂ) = 0 at hp
  have hz : (A 0 1 : ℂ) = 0 := by simpa using hp
  exact Complex.ofReal_eq_zero.mp hz

/-- The actual original model produces the entire frame. In particular,
all endpoint dynamics and the nonzero middle coordinate are outputs. -/
theorem exists_originalCanonicalEndpointFrame_of_model
    (M : HyperbolicSurfaceModel R.toRiemannSurface) :
    ∃ F : OriginalCanonicalEndpointFrame R hg e, F.model = M := by
  obtain ⟨a, ha⟩ := M.halfPlaneCover_surjective (e.symm (boundaryBase g).val)
  obtain ⟨γ, hγ⟩ :=
    HyperbolicSurfaceModel.exists_markedPolygon_matrix_representatives M e a ha
  obtain ⟨attract, repel, hends⟩ :=
    M.markedPolygon_final_pair_dynamic_endpoints hg e a ha γ hγ
  obtain ⟨Q, hQr, hQb⟩ := realSLMobius_boundary_pair_normalizer (repel 1) (attract 1)
    (hends 1).2.2 (hends 1).2.1 (hends 1).1.1.symm
  obtain ⟨N, _hcover, hb, hrep⟩ := (MarkedRiemannSurface.refl R).exists_adjusted_markedPolygon_model
    M e a ha γ hγ Q
  let δ : Edge g → Matrix.SpecialLinearGroup (Fin 2) ℝ := fun d => Q * γ d * Q⁻¹
  have hβ' : IsMobiusAttractingRepellingPair (realSLMobius (δ (finalHandle hg, 1)))
      ∞ (0 : ℂ) := by
    have hh := (hends 1).1.conjugation (realSLMobius Q)
    rw [hQb, hQr] at hh
    simpa only [δ, map_mul, map_inv] using hh
  have hD01 : δ (finalHandle hg, 1) 0 1 = 0 := fixed_zero_upperRight _ hβ'.2.2.1
  have hD10 : δ (finalHandle hg, 1) 1 0 = 0 :=
    (realSLMobius_fixed_infty_iff _).mp hβ'.2.1
  have hnonzero := R.markedPolygon_matrices_bc_ne_zero hg N e (Q • a) hb δ hrep
    hD01 hD10 (finalHandle hg, 0) (by simp [edgeLabelEquiv_a])
  have hα' : MobiusAttractiveFixedPoint (realSLMobius (δ (finalHandle hg, 0)))
      ((realSLMobius Q).val (attract 0)) := by
    refine ⟨(realSLMobius Q).val (repel 0), ?_⟩
    simpa only [δ, map_mul, map_inv] using (hends 0).1.conjugation (realSLMobius Q)
  have hn0 : (realSLMobius Q).val (attract 0) ≠ (0 : ℂ) := by
    intro he
    apply hnonzero
    rw [he] at hα'
    exact mul_eq_zero.mpr (Or.inl (fixed_zero_upperRight _ hα'.choose_spec.2.1))
  have hninf : (realSLMobius Q).val (attract 0) ≠ ∞ := by
    intro he
    apply hnonzero
    rw [he] at hα'
    exact mul_eq_zero.mpr
      (Or.inr ((realSLMobius_fixed_infty_iff _).mp hα'.choose_spec.2.1))
  have hboundary := realSLMobius_maps_boundary Q (hends 0).2.1
  cases he : (realSLMobius Q).val (attract 0) using OnePoint.rec with
  | infty => exact False.elim (hninf he)
  | coe z =>
    have hzi : z.im = 0 := (coe_mem_halfPlaneIdealBoundary z).mp (he ▸ hboundary)
    have hzr : z = (z.re : ℂ) := by
      apply Complex.ext
      · simp
      · simpa using hzi
    have hcoord : (realSLMobius Q).val (attract 0) = ((z.re : ℂ) : ExtendedComplex) :=
      he.trans (congrArg (fun w : ℂ => (w : ExtendedComplex)) hzr)
    have hn : z.re ≠ 0 := by
      intro hz
      apply hn0
      rw [hcoord, hz]
      rfl
    exact ⟨{
      model := M
      liftBase := a
      liftBase_proj := ha
      matrices := γ
      represents := hγ
      alphaAttract := attract 0
      betaAttract := attract 1
      betaRepel := repel 1
      alpha_attracting := ⟨repel 0, (hends 0).1⟩
      beta_attracting_repelling := (hends 1).1
      frame := Q
      frame_beta_repel := hQr
      frame_beta_attract := hQb
      coordinate := z.re
      frame_alpha_attract := hcoord
      coordinate_ne_zero := hn }, rfl⟩

/-- Every prescribed polygon homeomorphism has such an actual frame;
the required hyperbolic model is constructed from that same homeomorphism. -/
theorem nonempty_originalCanonicalEndpointFrame :
    Nonempty (OriginalCanonicalEndpointFrame R hg e) := by
  have hgenus : R.HasGenus g :=
    ⟨e.trans (positiveHandlePolygonHomeomorph g (by omega)).symm⟩
  obtain ⟨M⟩ := (isHyperbolicType_iff_nonempty_model R.toRiemannSurface).mp
    (R.isHyperbolicType_of_genus_ge_two (by omega) hgenus)
  obtain ⟨F, _hmodel⟩ := exists_originalCanonicalEndpointFrame_of_model R hg e M
  exact ⟨F⟩

namespace OriginalCanonicalEndpointFrame

/-- The original full availability contract is exactly positivity of the
actual coordinate of this automatically produced original endpoint frame. -/
theorem availability_iff_positive (F : OriginalCanonicalEndpointFrame R hg e) :
    (∀ m, Nonempty (NormalizedCanonicalFuchsianModel (R := R) hg e m)) ↔ 0 < F.coordinate :=
  canonicalNormalizedModelsAvailable_iff_positive_reference_endpoint R hg e F.model
    F.liftBase F.liftBase_proj F.matrices F.represents F.alphaAttract F.betaAttract F.betaRepel
    F.alpha_attracting F.beta_attracting_repelling F.frame F.frame_beta_repel F.frame_beta_attract
    F.coordinate F.frame_alpha_attract

end OriginalCanonicalEndpointFrame
end LowDimensionalTopology.Geometry.Teichmuller
