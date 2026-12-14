/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularCorrectionSupport
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularPhysicalSupport

/-! The same actual raw angular solution is holomorphic outside its
proved smaller compact support. This leaves no annular gap between the
half-collar analytic comparison and the identity source correction. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

set_option backward.isDefEq.respectTransparency false in
/-- All actual raw coefficient terms vanish off the true smaller
projected compact support, with the original group and real parameter. -/
theorem rightCosetCoefficientSum_eq_zero_off_projected_slopeBand
    {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    {Γ : Subgroup Deck} {p : ℍ → Y} (hp : LiZhongQC.IsUniformization Γ p)
    (s : ℝ) (hs : 0 < s) (t : ℝ) (z : ℍ)
    (hz : p z ∉ p '' closedCanonicalSlopeBand s) :
    rightCosetCoefficientSum (canonicalBandWidth s hs) Γ s t z = 0 := by
  classical
  let θ := canonicalBandWidth s hs
  have hzero (u : Quotient (QuotientGroup.rightRel (projectiveDilationSubgroup Γ s))) :
      rightCosetInfinitesimalZeroExtension θ Γ s u (z : ℂ) = 0 := by
    refine Quotient.inductionOn u ?_
    intro γ
    by_contra hn
    change pullbackInfinitesimalZeroExtension θ γ.val (z : ℂ) ≠ 0 at hn
    have hband : γ.val • z ∈ closedAngularBand θ := by
      by_contra hb
      have hb' : Complex.arg ((γ.val • z : ℍ) : ℂ) ∉ interval θ := hb
      apply hn
      rw [pullbackInfinitesimalZeroExtension_coe, infinitesimal, ite_eq_right hb', zero_mul]
    exact hz ⟨γ.val • z,
      closedAngularBand_subset_closedCanonicalSlopeBand s hs hband,
      LiZhongQC.s30a_p_smul hp γ.property z⟩
  change rightCosetCoefficientSum θ Γ s t (z : ℂ) = 0
  rw [rightCosetCoefficientSum_eq_scalar]
  simp only [hzero, tsum_zero, mul_zero]

/-- The actual open plane domain over the complement of the smaller
projected compact angular support. -/
def angularCompactExteriorPlane {Y : Type} [TopologicalSpace Y] (p : ℍ → Y) (s : ℝ) : Set ℂ :=
  ((↑) : ℍ → ℂ) '' (p ⁻¹' (p '' closedCanonicalSlopeBand s)ᶜ)

set_option backward.isDefEq.respectTransparency false in
/-- For every prescribed simple full cuff frame, the actual raw symmetric
solution is holomorphic on the WHOLE complement of its smaller compact
support. No one-support or QC-solution certificate is supplied. -/
theorem originalCuff_canonical_solution_holomorphic_outside_compact_support
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hAΓ : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s)) (t : ℝ) :
    DifferentiableOn ℂ (LiZhongQC.s27u_fSym (rightCosetCoefficientSum (canonicalBandWidth s hs)
      (Γ.map (MulAut.conj Q).toMonoidHom) s t))
      (angularCompactExteriorPlane (LiZhongQC.adjustProjection M.halfPlaneCover Q) s) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.t2Space
  let ΓQ := Γ.map (MulAut.conj Q).toMonoidHom
  let pQ := LiZhongQC.adjustProjection M.halfPlaneCover Q
  have hpQ : LiZhongQC.IsUniformization ΓQ pQ := LiZhongQC.adjustProjection_isUniformization hp Q
  let : Countable ΓQ := (LiZhongQC.h36p_countable (LiZhongQC.utm_x2_isFuchsian hpQ)).to_subtype
  let θ := canonicalBandWidth s hs
  let U := angularCompactExteriorPlane pQ s
  have hcompact := originalCuff_projected_slopeBand_isCompact q hq hp A Q s hs hAΓ hcov hQA
  have hU : IsOpen U := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _
    (hcompact.isClosed.isOpen_compl.preimage hpQ.1.continuous)
  have hUH : U ⊆ LiZhongQC.upperHalf := by rintro _ ⟨z, _hz, rfl⟩; exact z.im_pos
  obtain ⟨μ, _hzero, hμ⟩ := exists_continuous_angular_ball_curve θ ΓQ s
    (LiZhongQC.utm_x2_isFuchsian hpQ)
    (originalCuff_angular_one_support_of_covers q hq hp A Q s hs hAΓ hcov hQA)
  have hraw := (domain_isBeltramiCoeff_congr_ae (hμ t)).mp
    (GammaMeasurableBeltrami.planeRepresentative_isBeltramiCoeff (μ t).val.val)
  obtain ⟨_himage, _hreal, _hconj, hG, hcoeff⟩ := LiZhongQC.s27u_fSym_upperHalf
    (norm_nonneg (μ t).val.val) (GammaMeasurableBeltrami.Ball.norm_lt_one (μ t)) hraw
  apply LiZhongQC.nx_differentiableOn_of_dilatation_zero
    (LiZhongQC.nx_isKQC_restrict hG hU hUH)
  have hc := ae_restrict_of_ae_restrict_of_subset hUH hcoeff
  filter_upwards [hc, ae_restrict_mem hU.measurableSet] with z hcz hz
  obtain ⟨w, hw, rfl⟩ := hz
  rw [hcz]
  exact rightCosetCoefficientSum_eq_zero_off_projected_slopeBand hpQ s hs t w hw

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
