module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeHarmonicBeltrami
public import LowDimensionalTopology.Geometry.Teichmuller.GammaCoefficientEncoding
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Smooth regularization of an actual Teichmüller coefficient

For the original quadratic differential and the given uniformization, put
`a(z) = Im(z)^2 * conj(q(z))`. The literal coefficient
`k * a / sqrt(normSq a + δ^2)` is smooth for `δ > 0`, including at zeros
of the differential. It has norm at most `k` and satisfies the same deck
equation. As `δ` tends to zero it converges almost everywhere to the actual
lifted coefficient of the given Teichmüller map.

The harmonic lift and the identification of a Teichmüller map's coefficient
use Wu Xiaobin's Li-Zhong-QC-formalization, commit
`1c0d5473c020b66ed5106331a38a61536760b9b2` (Apache-2.0), through the installed
native interfaces. See `THIRD_PARTY_NOTICES.md`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Complex Set Filter MeasureTheory Topology
open scoped ENNReal UpperHalfPlane ComplexConjugate Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.ExtremalRegularization

open Surfaces QuadraticBergman GammaMeasurableBeltrami LiZhongQC

/-- The radial formula used at every point, with no choice at a zero. -/
def radial (k δ : ℝ) (a : ℂ) : ℂ :=
  (k : ℂ) * a / (Real.sqrt (Complex.normSq a + δ ^ 2) : ℂ)

private theorem radial_denominator_pos {δ : ℝ} (hδ : 0 < δ) (a : ℂ) :
    0 < Real.sqrt (Complex.normSq a + δ ^ 2) := by
  apply Real.sqrt_pos.mpr
  exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg a) (sq_pos_of_pos hδ)

/-- Regularization retains the original sharp coefficient bound. -/
theorem norm_radial_le {k δ : ℝ} (hk : 0 ≤ k) (hδ : 0 < δ) (a : ℂ) :
    ‖radial k δ a‖ ≤ k := by
  have hden := radial_denominator_pos hδ a
  have ha : ‖a‖ ≤ Real.sqrt (Complex.normSq a + δ ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    rw [Complex.normSq_eq_norm_sq]
    exact le_add_of_nonneg_right (sq_nonneg δ)
  rw [radial, norm_div, norm_mul, Complex.norm_of_nonneg hk,
    Complex.norm_of_nonneg hden.le]
  exact (div_le_iff₀ hden).mpr (mul_le_mul_of_nonneg_left ha hk)

/-- A unit complex phase commutes with this specific radial formula. -/
theorem radial_unit_mul (k δ : ℝ) {u : ℂ} (hu : ‖u‖ = 1) (a : ℂ) :
    radial k δ (u * a) = u * radial k δ a := by
  have hn : Complex.normSq (u * a) = Complex.normSq a := by
    rw [Complex.normSq_eq_norm_sq, norm_mul, hu, one_mul,
      Complex.normSq_eq_norm_sq]
  simp only [radial, hn]
  ring

/-- The scalar formula is smooth even at `a = 0` when `δ > 0`. -/
theorem radial_contDiff (k : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (radial k δ) := by
  have hsq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun a : ℂ => Complex.normSq a + δ ^ 2) := by
    have hre : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun a : ℂ => a.re) :=
      Complex.reCLM.contDiff
    have him : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun a : ℂ => a.im) :=
      Complex.imCLM.contDiff
    simp only [Complex.normSq_apply]
    exact ((hre.mul hre).add (him.mul him)).add contDiff_const
  have hsqrt := hsq.sqrt (fun a =>
    (add_pos_of_nonneg_of_pos (Complex.normSq_nonneg a) (sq_pos_of_pos hδ)).ne')
  have hden : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun a : ℂ => (Real.sqrt (Complex.normSq a + δ ^ 2) : ℂ)) := by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
      Complex.ofRealCLM.contDiff.comp hsqrt
  have hne (a : ℂ) : (Real.sqrt (Complex.normSq a + δ ^ 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (radial_denominator_pos hδ a).ne'
  have hnum : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun a : ℂ => (k : ℂ) * a) :=
    contDiff_const.mul contDiff_id
  have hformula : radial k δ = fun a : ℂ =>
      (k : ℂ) * a * (Real.sqrt (Complex.normSq a + δ ^ 2) : ℂ)⁻¹ := by
    funext a
    exact div_eq_mul_inv _ _
  rw [hformula]
  exact hnum.mul (hden.fun_inv hne)

/-- The limit is the actual phase coefficient; at `a = 0` both sides vanish. -/
theorem radial_tendsto_zero (k : ℝ) (a : ℂ) :
    Tendsto (fun δ : ℝ => radial k δ a) (𝓝 0)
      (𝓝 ((k : ℂ) * a / (‖a‖ : ℂ))) := by
  by_cases ha : a = 0
  · simp only [ha, radial, mul_zero, zero_div, norm_zero, Complex.ofReal_zero]
    exact tendsto_const_nhds
  have hbase : Tendsto (fun δ : ℝ => Complex.normSq a + δ ^ 2) (𝓝 0)
      (𝓝 (Complex.normSq a)) := by
    have hid : Tendsto (fun δ : ℝ => δ) (𝓝 (0 : ℝ)) (𝓝 0) := tendsto_id
    simpa only [zero_pow (by decide : 2 ≠ 0), add_zero] using
      (tendsto_const_nhds (x := Complex.normSq a)).add (hid.pow 2)
  have hden : Tendsto (fun δ : ℝ => (Real.sqrt (Complex.normSq a + δ ^ 2) : ℂ))
      (𝓝 0) (𝓝 (‖a‖ : ℂ)) := by
    simpa only [Function.comp_def, Complex.norm_def] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp
        (Real.continuous_sqrt.continuousAt.tendsto.comp hbase)
  exact tendsto_const_nhds.div hden
    (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha))

universe u v
variable {X : Type u} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} (p : ℍ → X)

/-- The literal regularized coefficient of the original differential. -/
def coefficient (q : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    (k δ : ℝ) (z : ℂ) : ℂ :=
  radial k δ ((z.im : ℂ) ^ 2 * conj (uniformizedQuadratic R p q z))

theorem coefficient_coe (q : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    (k δ : ℝ) (z : ℍ) :
    coefficient R p q k δ (z : ℂ) =
      radial k δ (NativeHarmonicBeltrami.coefficient R p q z) := rfl

/-- Smoothness uses the original holomorphic lift, with no removed zero set. -/
theorem coefficient_contDiffOn
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (k : ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (coefficient R p q k δ) upperHalf := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  have hq : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (uniformizedQuadratic R p q) upperHalf :=
    ((utm_liftQD_differentiableOn q.property hp).contDiffOn isOpen_upperHalf).restrict_scalars ℝ
  have him : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : ℂ => (z.im : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff
  exact (radial_contDiff k hδ).comp_contDiffOn
    ((him.pow 2).contDiffOn.mul (Complex.conjCLE.contDiff.comp_contDiffOn hq))

theorem norm_coefficient_le
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    {k δ : ℝ} (hk : 0 ≤ k) (hδ : 0 < δ) (z : ℂ) :
    ‖coefficient R p q k δ z‖ ≤ k :=
  norm_radial_le hk hδ _

/-- The very same group acts by the original pointwise Beltrami tensor law. -/
theorem coefficient_compatible
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (k δ : ℝ)
    (γ : Deck) (hγ : γ ∈ Γ) (z : ℍ) :
    coefficient R p q k δ (z : ℂ) =
      phase γ z * coefficient R p q k δ ((γ • z : ℍ) : ℂ) := by
  rw [coefficient_coe, coefficient_coe,
    NativeHarmonicBeltrami.coefficient_compatible R p hp q γ hγ z]
  exact radial_unit_mul k δ (norm_phase γ z) _

theorem coefficient_isGammaCompatible
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (k δ : ℝ) :
    IsGammaCompatible Γ (coefficient R p q k δ) := by
  intro γ hγ
  apply ae_plane_iff.mpr
  apply Eventually.of_forall
  intro z
  have h := coefficient_compatible R p hp q k δ γ hγ z
  rw [h23l_b_coe_smul] at h
  simpa only [phase, denominator, mul_comm] using h

theorem coefficient_isBeltramiCoeff
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    {k δ : ℝ} (hk : 0 ≤ k) (hδ : 0 < δ) :
    IsBeltramiCoeff (coefficient R p q k δ) upperHalf k :=
  ⟨(coefficient_contDiffOn R p hp q k hδ).continuousOn.aestronglyMeasurable
      isOpen_upperHalf.measurableSet,
    Eventually.of_forall (norm_coefficient_le R p q hk hδ)⟩

/-- The regularized coefficient in the original compatible Banach ball. -/
def nativeBall
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    {k δ : ℝ} (hk : 0 ≤ k) (hk1 : k < 1) (hδ : 0 < δ) : Ball Γ :=
  ofCoefficientBall hk hk1 (coefficient_isBeltramiCoeff R p hp q hk hδ)
    (coefficient_isGammaCompatible R p hp q k δ)

theorem norm_nativeBall_le
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    {k δ : ℝ} (hk : 0 ≤ k) (hk1 : k < 1) (hδ : 0 < δ) :
    ‖(nativeBall R p hp q hk hk1 hδ).val‖ ≤ k :=
  norm_ofCoefficient_le hk (coefficient_isBeltramiCoeff R p hp q hk hδ)
    (coefficient_isGammaCompatible R p hp q k δ)

theorem nativeBall_coe_ae
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    {k δ : ℝ} (hk : 0 ≤ k) (hk1 : k < 1) (hδ : 0 < δ) :
    (nativeBall R p hp q hk hk1 hδ).val.val =ᵐ[volume]
      fun z : ℍ => coefficient R p q k δ (z : ℂ) :=
  ofCoefficient_coe_ae (coefficient_isBeltramiCoeff R p hp q hk hδ)
    (coefficient_isGammaCompatible R p hp q k δ)

/-- The smooth literal function represents the original native class. -/
theorem nativeBall_plane_ae
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    {k δ : ℝ} (hk : 0 ≤ k) (hk1 : k < 1) (hδ : 0 < δ) :
    planeRepresentative (nativeBall R p hp q hk hk1 hδ).val.val
      =ᵐ[volume.restrict upperHalf] coefficient R p q k δ := by
  apply ae_plane_iff.mpr
  filter_upwards [nativeBall_coe_ae R p hp q hk hk1 hδ] with z hz
  exact (planeRepresentative_coe _ z).trans hz

/-- The positive hyperbolic weight cancels in the limiting phase. -/
theorem coefficient_tendsto_zero
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (k : ℝ)
    {z : ℂ} (hz : z ∈ upperHalf) :
    Tendsto (fun δ : ℝ => coefficient R p q k δ z) (𝓝 0)
      (𝓝 ((k : ℂ) * conj (uniformizedQuadratic R p q z) /
        (‖uniformizedQuadratic R p q z‖ : ℂ))) := by
  have hweight : (z.im : ℂ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (ne_of_gt hz))
  have heq : (k : ℂ) * ((z.im : ℂ) ^ 2 * conj (uniformizedQuadratic R p q z)) /
      (‖(z.im : ℂ) ^ 2 * conj (uniformizedQuadratic R p q z)‖ : ℂ) =
      (k : ℂ) * conj (uniformizedQuadratic R p q z) /
        (‖uniformizedQuadratic R p q z‖ : ℂ) := by
    rw [norm_mul, norm_pow, Complex.norm_of_nonneg (le_of_lt hz), Complex.norm_conj,
      Complex.ofReal_mul, Complex.ofReal_pow]
    rw [show (k : ℂ) * ((z.im : ℂ) ^ 2 * conj (uniformizedQuadratic R p q z)) =
      (z.im : ℂ) ^ 2 * ((k : ℂ) * conj (uniformizedQuadratic R p q z)) by ring]
    exact mul_div_mul_left _ _ hweight
  rw [← heq]
  exact radial_tendsto_zero k ((z.im : ℂ) ^ 2 * conj (uniformizedQuadratic R p q z))

/-- The limit is the coefficient of the supplied map on the original surfaces. -/
theorem teichmullerMap_coefficient_tendsto_ae
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    {Y : Type v} [TopologicalSpace Y] (S : ClosedRiemannSurface Y)
    (f : X ≃ₜ Y) (q : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    (q' : HolomorphicQuadraticDifferential S.toRiemannAtlas) {k : ℝ}
    (hf : let := R.toRiemannAtlas.toChartedSpace
      let := S.toRiemannAtlas.toChartedSpace
      IsTeichmullerMap f q q' k) :
    let := R.toRiemannAtlas.toChartedSpace
    let := S.toRiemannAtlas.toChartedSpace
    ∀ᵐ z ∂(volume.restrict upperHalf),
      Tendsto (fun δ : ℝ => coefficient R p q k δ z) (𝓝 0)
        (𝓝 (s27u_liftCoeff p f z)) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := S.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  let := R.t2Space
  let := R.connectedSpace
  filter_upwards [s27v_liftCoeff_teichmullerMap hp hf,
    ae_restrict_mem isOpen_upperHalf.measurableSet] with z hcoeff hz
  rw [hcoeff.2]
  exact coefficient_tendsto_zero R p q k hz

/-- Countably many native representatives have the same actual a.e. limit. -/
theorem nativeBall_tendsto_ae
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    {Y : Type v} [TopologicalSpace Y] (S : ClosedRiemannSurface Y)
    (f : X ≃ₜ Y) (q : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    (q' : HolomorphicQuadraticDifferential S.toRiemannAtlas) {k : ℝ}
    (hf : let := R.toRiemannAtlas.toChartedSpace
      let := S.toRiemannAtlas.toChartedSpace
      IsTeichmullerMap f q q' k)
    (hk : 0 ≤ k) (hk1 : k < 1) (δ : ℕ → ℝ)
    (hδ : ∀ n, 0 < δ n) (hδ0 : Tendsto δ atTop (𝓝 0)) :
    let := R.toRiemannAtlas.toChartedSpace
    let := S.toRiemannAtlas.toChartedSpace
    ∀ᵐ z : ℍ ∂volume,
      Tendsto (fun n => (nativeBall R p hp q hk hk1 (hδ n)).val.val z)
        atTop (𝓝 (s27u_liftCoeff p f (z : ℂ))) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := S.toRiemannAtlas.toChartedSpace
  have hrep : ∀ᵐ z : ℍ ∂volume, ∀ n,
      (nativeBall R p hp q hk hk1 (hδ n)).val.val z = coefficient R p q k (δ n) (z : ℂ) :=
    ae_all_iff.mpr fun n => nativeBall_coe_ae R p hp q hk hk1 (hδ n)
  filter_upwards [hrep,
    ae_plane_iff.mp (teichmullerMap_coefficient_tendsto_ae R p hp S f q q' hf)]
    with z hz ht
  have heq : (fun n => (nativeBall R p hp q hk hk1 (hδ n)).val.val z) =
      fun n => coefficient R p q k (δ n) (z : ℂ) := funext hz
  rw [heq]
  exact ht.comp hδ0

end LowDimensionalTopology.Geometry.Teichmuller.ExtremalRegularization
