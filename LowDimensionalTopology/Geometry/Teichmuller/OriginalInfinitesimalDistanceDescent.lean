module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalCoefficientDistanceComparison
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalBersCoefficientSection
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalInfinitesimalTeichmullerFunction
public import LowDimensionalTopology.Geometry.Teichmuller.NativeNonzeroTangentQuotient
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-!
# Descent of the original infinitesimal full-log distance

At a common actual marked point, use one fixed differentiable local
coefficient section of the original Bers projection. Equal original Bers
tangent directions give equal first derivatives of the lifted curves. Their
actual full-log distance is then `o(t)`, so the original totalized positive
directional limits agree.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace

open Surfaces GammaMeasurableBeltrami NormalizedCoefficientTransport

private theorem limUnder_congr_eventually {α : Type*} {l : Filter α} {f j : α → ℝ}
    (h : f =ᶠ[l] j) : Filter.limUnder l f = Filter.limUnder l j :=
  congrArg Filter.lim (Filter.map_congr h)

private theorem hasDerivAt_coefficientLine {Γ : Subgroup Deck} (ξ η : Space Γ) :
    HasDerivAt (fun t : ℝ => ξ + (t : ℂ) • η) η 0 := by
  have h : HasDerivAt (fun t : ℝ => ξ + t • η) η 0 := by
    simpa only [id_eq, one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const η).const_add ξ
  have hsmul (t : ℝ) : t • η = (t : ℂ) • η := by
    apply Subtype.ext
    change (t • η.val : Ambient) = (t : ℂ) • η.val
    exact RCLike.real_smul_eq_coe_smul (K := ℂ) t η.val
  simpa only [hsmul] using h

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    {Γ : Subgroup Deck} (hΓ : LiZhongQC.IsFuchsian Γ) (hfree : LiZhongQC.ActsFreely Γ)
    {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)

local notation "π" => coefficientProjection R hg hgenus hΓ hfree hp

/-- The original directional full-log function depends only on the same
actual projected point and the same actual Bers tangent derivative. -/
theorem originalInfinitesimalDistanceDescent :
    ∀ (ξ ξ' : Ball Γ) (η η' : Space Γ),
      coefficientProjectionBall R hg hgenus hΓ hfree hp ξ =
        coefficientProjectionBall R hg hgenus hΓ hfree hp ξ' →
      nonzeroBersDerivative R hp hg hgenus hΓ ξ η =
        nonzeroBersDerivative R hp hg hgenus hΓ ξ' η' →
      coefficientInfinitesimalTeichmullerFunction R hg hgenus hΓ hfree hp ξ η =
        coefficientInfinitesimalTeichmullerFunction R hg hgenus hΓ hfree hp ξ' η' := by
  intro ξ ξ' η η' hpoint hdir
  let B := BersWeighted.automorphicProjection hΓ
  let S := originalBersCoefficientSection hΓ ξ
  let D := originalBersCoefficientSectionDerivative R hp hg hgenus hΓ ξ
  have hbase : baseBersValue hΓ ξ' = baseBersValue hΓ ξ := by
    apply (weightedLinearBersCoordinates R hg hgenus hΓ hp).injective
    calc
      _ = bersCoordinates R hg hgenus hΓ hfree hp
          (coefficientProjectionBall R hg hgenus hΓ hfree hp ξ') :=
        (coefficientProjectionBall_coordinates R hg hgenus hΓ hfree hp ξ').symm
      _ = bersCoordinates R hg hgenus hΓ hfree hp
          (coefficientProjectionBall R hg hgenus hΓ hfree hp ξ) :=
        congrArg (bersCoordinates R hg hgenus hΓ hfree hp) hpoint.symm
      _ = _ := coefficientProjectionBall_coordinates R hg hgenus hΓ hfree hp ξ
  have hsec : HasFDerivAt S D (B ξ.val) :=
    hasFDerivAt_originalBersCoefficientSection R hp hg hgenus hΓ ξ
  have hsec' : HasFDerivAt S D (B ξ'.val) := by
    change HasFDerivAt S D (baseBersValue hΓ ξ')
    rw [hbase]
    exact hsec
  let f : ℝ → Space Γ := fun t => S (B (ξ.val + (t : ℂ) • η))
  let j : ℝ → Space Γ := fun t => S (B (ξ'.val + (t : ℂ) • η'))
  have hf : HasDerivAt f (D (nonzeroBersDerivative R hp hg hgenus hΓ ξ η)) 0 := by
    have hd := hsec.comp ξ.val
      (hasFDerivAt_automorphicProjection_nonzero R hp hg hgenus hΓ ξ)
    exact (hd.restrictScalars ℝ).comp_hasDerivAt_of_eq 0
      (hasDerivAt_coefficientLine ξ.val η) (by simp)
  have hj : HasDerivAt j (D (nonzeroBersDerivative R hp hg hgenus hΓ ξ η)) 0 := by
    rw [hdir]
    have hd := hsec'.comp ξ'.val
      (hasFDerivAt_automorphicProjection_nonzero R hp hg hgenus hΓ ξ')
    exact (hd.restrictScalars ℝ).comp_hasDerivAt_of_eq 0
      (hasDerivAt_coefficientLine ξ'.val η') (by simp)
  have hf0 : f 0 = ξ.val := by
    change S (B (ξ.val + (0 : ℂ) • η)) = ξ.val
    rw [zero_smul, add_zero]
    exact originalBersCoefficientSection_base hΓ ξ
  have hj0 : j 0 = ξ.val := by
    change S (B (ξ'.val + (0 : ℂ) • η')) = ξ.val
    rw [zero_smul, add_zero]
    change S (baseBersValue hΓ ξ') = ξ.val
    rw [hbase]
    exact originalBersCoefficientSection_base hΓ ξ
  have hunit : ‖f 0‖ < 1 := by rw [hf0]; exact Ball.norm_lt_one ξ
  have hlimits := limUnder_fromQCDistance_coefficient_curves_eq R hg hgenus hΓ hfree hp
    (π ξ.val) hf hj (hf0.trans hj0.symm) hunit
  have hline : Tendsto (fun t : ℝ => ξ.val + (t : ℂ) • η)
      (𝓝 0) (𝓝 ξ.val) := by
    simpa only [ContinuousAt, Complex.ofReal_zero, zero_smul, add_zero] using
      (hasDerivAt_coefficientLine ξ.val η).continuousAt
  have hline' : Tendsto (fun t : ℝ => ξ'.val + (t : ℂ) • η')
      (𝓝 0) (𝓝 ξ'.val) := by
    simpa only [ContinuousAt, Complex.ofReal_zero, zero_smul, add_zero] using
      (hasDerivAt_coefficientLine ξ'.val η').continuousAt
  have hproj : ∀ᶠ t in 𝓝[>] (0 : ℝ), π (f t) = π (ξ.val + (t : ℂ) • η) :=
    (hline.eventually (coefficientProjection_originalBersCoefficientSection_eventually
      R hg hgenus hΓ hfree hp ξ ξ rfl)).filter_mono nhdsWithin_le_nhds
  have hproj' : ∀ᶠ t in 𝓝[>] (0 : ℝ), π (j t) = π (ξ'.val + (t : ℂ) • η') :=
    (hline'.eventually (coefficientProjection_originalBersCoefficientSection_eventually
      R hg hgenus hΓ hfree hp ξ ξ' hbase)).filter_mono nhdsWithin_le_nhds
  have hπ (μ : Ball Γ) : π μ.val =
      coefficientProjectionBall R hg hgenus hΓ hfree hp μ := by
    unfold coefficientProjection
    rw [dite_eq_left (Ball.norm_lt_one μ)]
  have hpoint' : π ξ.val = π ξ'.val :=
    (hπ ξ).trans (hpoint.trans (hπ ξ').symm)
  unfold coefficientInfinitesimalTeichmullerFunction
  rw [← hpoint']
  calc
    _ = Filter.limUnder (𝓝[>] (0 : ℝ))
        (fun t => fromQCDistance R (π ξ.val) (π (f t)) / t) := by
      apply limUnder_congr_eventually
      filter_upwards [hproj] with t ht
      rw [ht]
    _ = Filter.limUnder (𝓝[>] (0 : ℝ))
        (fun t => fromQCDistance R (π ξ.val) (π (j t)) / t) := hlimits
    _ = _ := by
      apply limUnder_congr_eventually
      filter_upwards [hproj'] with t ht
      rw [ht]

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
