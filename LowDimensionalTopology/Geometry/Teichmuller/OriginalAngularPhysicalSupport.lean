/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularCollarUntwisting

/-! The literal angular coefficient is supported over the actual projected
canonical cuff collar. Its actual canonical solution is holomorphic over
the complement of that collar's closure. The original covering projection
and every real deformation parameter are retained. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

/-- Every real raw coefficient vanishes away from the actual projected
canonical collar. The complete sum and the given projection are unchanged. -/
theorem rightCosetCoefficientSum_eq_zero_off_projected_collar
    {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    {Γ : Subgroup Deck} {p : ℍ → X} (hp : LiZhongQC.IsUniformization Γ p)
    (s : ℝ) (hs : 0 < s) (t : ℝ) (z : ℍ)
    (hz : p z ∉ p '' hCanonicalRegion (hLogDilationSL s)) :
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
      closedAngularBand_canonicalBandWidth_subset_hCanonicalRegion s hs hband,
      LiZhongQC.s30a_p_smul hp γ.property z⟩
  change rightCosetCoefficientSum θ Γ s t (z : ℂ) = 0
  rw [rightCosetCoefficientSum_eq_scalar]
  simp only [hzero, tsum_zero, mul_zero]

/-- The open plane domain lying over the physical exterior of the actual
projected full canonical collar. -/
def angularPhysicalExteriorPlane {X : Type} [TopologicalSpace X] (p : ℍ → X) (s : ℝ) : Set ℂ :=
  ((↑) : ℍ → ℂ) '' (p ⁻¹' (closure (p '' hCanonicalRegion (hLogDilationSL s)))ᶜ)

theorem angularPhysicalExteriorPlane_isOpen
    {X : Type} [TopologicalSpace X] (p : ℍ → X) (hp : Continuous p) (s : ℝ) :
    IsOpen (angularPhysicalExteriorPlane p s) := by
  exact UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ (isClosed_closure.isOpen_compl.preimage hp)

/-- The actual symmetric normalized solution is holomorphic over the
physical collar exterior. This follows from its actual vanishing
dilatation there, without a supplied conformal replacement. -/
theorem angular_canonical_solution_holomorphic_on_physical_exterior
    {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [T2Space X]
    {Γ : Subgroup Deck} {p : ℍ → X} (hp : LiZhongQC.IsUniformization Γ p)
    (s : ℝ) (hs : 0 < s) [Countable Γ]
    (hsep : ∀ ζ : ℂ,
      ∀ u v : Quotient (QuotientGroup.rightRel (projectiveDilationSubgroup Γ s)),
        rightCosetInfinitesimalZeroExtension (canonicalBandWidth s hs) Γ s u ζ ≠ 0 →
          rightCosetInfinitesimalZeroExtension (canonicalBandWidth s hs) Γ s v ζ ≠ 0 → u = v)
    (t : ℝ) :
    DifferentiableOn ℂ
      (LiZhongQC.s27u_fSym (rightCosetCoefficientSum (canonicalBandWidth s hs) Γ s t))
      (angularPhysicalExteriorPlane p s) := by
  let θ := canonicalBandWidth s hs
  let U := angularPhysicalExteriorPlane p s
  have hU := angularPhysicalExteriorPlane_isOpen p hp.1.continuous s
  have hUH : U ⊆ LiZhongQC.upperHalf := by rintro _ ⟨z, _hz, rfl⟩; exact z.im_pos
  obtain ⟨μ, _hzero, hμ⟩ := exists_continuous_angular_ball_curve θ Γ s
    (LiZhongQC.utm_x2_isFuchsian hp) hsep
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
  exact rightCosetCoefficientSum_eq_zero_off_projected_collar hp s hs t w
    (fun hh => hw (subset_closure hh))

/-- Every prescribed simple original cuff frame supplies this physical
exterior conformality for its same actual canonical solution, with no
additional one-support or QC-solution assumption. -/
theorem originalCuff_canonical_solution_holomorphic_outside_collar
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hA : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s)) (t : ℝ) :
    DifferentiableOn ℂ (LiZhongQC.s27u_fSym (rightCosetCoefficientSum (canonicalBandWidth s hs)
      (Γ.map (MulAut.conj Q).toMonoidHom) s t))
      (angularPhysicalExteriorPlane (LiZhongQC.adjustProjection M.halfPlaneCover Q) s) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.t2Space
  let ΓQ := Γ.map (MulAut.conj Q).toMonoidHom
  have hpQ : LiZhongQC.IsUniformization ΓQ (LiZhongQC.adjustProjection M.halfPlaneCover Q) :=
    LiZhongQC.adjustProjection_isUniformization hp Q
  let : Countable ΓQ := (LiZhongQC.h36p_countable (LiZhongQC.utm_x2_isFuchsian hpQ)).to_subtype
  exact angular_canonical_solution_holomorphic_on_physical_exterior hpQ s hs
    (originalCuff_angular_one_support_of_covers q hq hp A Q s hs hA hcov hQA) t

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
