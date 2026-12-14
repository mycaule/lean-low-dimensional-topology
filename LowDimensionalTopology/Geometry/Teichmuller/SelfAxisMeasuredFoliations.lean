module

public import LowDimensionalTopology.Geometry.Teichmuller.SelfAxisNaturalHeightScaling
public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticNaturalScalingHomothety
public import LowDimensionalTopology.Geometry.Surfaces.PseudoAnosov

/-! A normalized actual self-axis map acts by genuine homotheties of canonical measured foliations. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Complex Set Filter Topology MeasureTheory
open scoped Manifold ContDiff ComplexConjugate ENNReal

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC
variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
  {q : HolomorphicQuadraticDifferential R.toRiemannAtlas}

theorem canonicalTransverseMeasure_eq_on_arc {A : SingularFoliationAtlas R}
    (hA : IsHorizontalFoliationAtlasOf R q A) (μ : TransverseInvariantMeasure A)
    (hμ : HasCanonicalQuadraticTransverseMeasure R q A μ) (α : A.TransverseArc) :
    μ.measure α = canonicalQuadraticArcMeasure (q := q) α := by
  apply quadraticArcMeasureLaw_unique hA α
  · intro P
    exact hμ P.chart P.natural α P.left P.right P.left_le_right P.source P.monotone
  · exact canonicalQuadraticArcMeasure_law hA α

theorem measuredFoliationHomothety_of_natural_scaling
    (F : SingularMeasuredFoliation R) (hF : IsHorizontalFoliationAtlasOf R q F.atlas)
    (hμ : HasCanonicalQuadraticTransverseMeasure R q F.atlas F.transverse)
    {f : X ≃ₜ X} {c : ℝ} (hc : 0 < c)
    (hregular : let := R.toRiemannAtlas.toChartedSpace
      ∀ p : X, IsRegularPoint (q : X → ℂ → ℂ) p ↔ IsRegularPoint (q : X → ℂ → ℂ) (f p))
    (hscale : ScalesQuadraticNaturalTransversals R q f c) : IsMeasuredFoliationHomothety F f c := by
  obtain ⟨_, hsing, hplaques, hforward, hbackward, hmeasure⟩ :=
    canonicalQuadraticFoliationHomothety_of_natural_scaling hF hc hregular hscale
  refine ⟨hc, hsing, hplaques, hforward, hbackward, ?_⟩
  intro α β hcurve
  rw [canonicalTransverseMeasure_eq_on_arc hF F.transverse hμ α,
    canonicalTransverseMeasure_eq_on_arc hF F.transverse hμ β]
  exact hmeasure α β hcurve

theorem measuredFoliationHomothety_of_selfAxis
    (F : SingularMeasuredFoliation R) (hF : IsHorizontalFoliationAtlasOf R q F.atlas)
    (hμ : HasCanonicalQuadraticTransverseMeasure R q F.atlas F.transverse)
    {f : X ≃ₜ X} {K : ℝ}
    (hf : let := R.toRiemannAtlas.toChartedSpace
      IsAxisTeichmullerMap f (q : X → ℂ → ℂ) ((K : ℂ) • (q : X → ℂ → ℂ)) K) :
    IsMeasuredFoliationHomothety F f (Real.sqrt K)⁻¹ := by
  let := R.toRiemannAtlas.toChartedSpace
  have hKc : (K : ℂ) ≠ 0 := by exact_mod_cast hf.factor_pos.ne'
  apply measuredFoliationHomothety_of_natural_scaling F hF hμ
    (inv_pos.mpr (Real.sqrt_pos.mpr hf.factor_pos))
  · dsimp only
    intro p
    exact (hf.regular_iff p).trans (s26_isRegularPoint_smul hKc (f p))
  · intro e d he hd p hp hfp
    exact selfAxis_natural_abs_height_scaling R q hf he hd p hp hfp

/-- Rotation of the actual flat coordinates converts the normalized horizontal
self-axis map to the normalized vertical self-axis map. -/
theorem selfAxis_neg {f : X ≃ₜ X} {K : ℝ}
    (hf : let := R.toRiemannAtlas.toChartedSpace
      IsAxisTeichmullerMap f (q : X → ℂ → ℂ) ((K : ℂ) • (q : X → ℂ → ℂ)) K) :
    let := R.toRiemannAtlas.toChartedSpace
    IsAxisTeichmullerMap f ((-q : HolomorphicQuadraticDifferential R.toRiemannAtlas) : X → ℂ → ℂ)
      (((K⁻¹ : ℝ) : ℂ) • ((-q : HolomorphicQuadraticDifferential R.toRiemannAtlas) : X → ℂ → ℂ)) K⁻¹ := by
  let := R.toRiemannAtlas.toChartedSpace
  have hKc : (K : ℂ) ≠ 0 := by exact_mod_cast hf.factor_pos.ne'
  have hcoef : (I / (K : ℂ)) ^ 2 * (K : ℂ) = -(K : ℂ)⁻¹ := by
    rw [div_pow, I_sq]
    field_simp
  have hterm : (I / (K : ℂ)) ^ 2 • ((K : ℂ) • (q : X → ℂ → ℂ)) =
      (((K⁻¹ : ℝ) : ℂ) • ((-q : HolomorphicQuadraticDifferential R.toRiemannAtlas) : X → ℂ → ℂ)) := by
    rw [smul_smul, hcoef]
    funext x z
    simp only [Pi.smul_apply, smul_eq_mul, Submodule.coe_neg, Pi.neg_apply, Complex.ofReal_inv]
    ring
  have hrot := hf.rotate
  rw [hterm, I_sq, neg_one_smul] at hrot
  exact hrot

/-- A genuine transverse canonical pair turns a normalized self-axis map into a PA homeomorphism. -/
theorem selfAxis_isPseudoAnosov_of_transverse_pair
    (F G : SingularMeasuredFoliation R)
    (hF : IsHorizontalFoliationAtlasOf R (-q) F.atlas)
    (hG : IsHorizontalFoliationAtlasOf R q G.atlas)
    (hμF : HasCanonicalQuadraticTransverseMeasure R (-q) F.atlas F.transverse)
    (hμG : HasCanonicalQuadraticTransverseMeasure R q G.atlas G.transverse)
    (hFn : F.IsNondegenerate) (hGn : G.IsNondegenerate) (hFG : AreTransverseMeasuredFoliations F G)
    {f : X ≃ₜ X} {K : ℝ}
    (hf : let := R.toRiemannAtlas.toChartedSpace
      IsAxisTeichmullerMap f (q : X → ℂ → ℂ) ((K : ℂ) • (q : X → ℂ → ℂ)) K)
    (hK : 1 < K) : IsPseudoAnosov R f := by
  let := R.toRiemannAtlas.toChartedSpace
  have hH := measuredFoliationHomothety_of_selfAxis G hG hμG hf
  have hV := measuredFoliationHomothety_of_selfAxis F hF hμF (selfAxis_neg hf)
  have hV' : IsMeasuredFoliationHomothety F f (Real.sqrt K) := by
    simpa only [Real.sqrt_inv, inv_inv] using hV
  have hroot : 1 < Real.sqrt K := by
    nlinarith [Real.sq_sqrt hf.factor_pos.le, Real.sqrt_nonneg K]
  exact ⟨s28q_isOrientationPreservingRS_of_isQCRS hf.qc,
    F, G, hFn, hGn, hFG, Real.sqrt K, hroot, hV', hH⟩

end LowDimensionalTopology.Geometry.Teichmuller
