module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalCoefficientDistanceComparison
public import LowDimensionalTopology.Geometry.Teichmuller.NativeInverseBersGermContinuity
public import LowDimensionalTopology.Geometry.Teichmuller.BersWeightedCoordinates
public import Mathlib.Analysis.Complex.Exponential

/-!
# Original Bers differences controlled by the actual full-log distance

The literal weighted Bers norm is controlled by the original QC distance.
The quantitative source estimate is due to Wu Xiaobin under Apache-2.0;
see `THIRD_PARTY_NOTICES.md`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace

open Surfaces GammaMeasurableBeltrami

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    {Γ : Subgroup Deck} (hΓ : LiZhongQC.IsFuchsian Γ) (hfree : LiZhongQC.ActsFreely Γ)
    {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)

local notation "hP" => canonicalHandleGroupPresentation g
local notation "π" => coefficientProjection R hg hgenus hP hΓ hfree hp
local notation "B" => BersWeighted.automorphicProjection hΓ

/-- A small upper bound for the actual full-log distance controls the actual
weighted Bers difference, with no finite-coordinate norm substitution. -/
theorem norm_bersProjection_sub_le_three_mul_of_distance_lt
    (μ ν : Ball Γ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hd : fromQCDistance R (π μ.val) (π ν.val) < δ) :
    ‖B μ.val - B ν.val‖ ≤ 3 * δ := by
  let a : LiZhongQC.TeichGamma Γ := Quotient.mk _ (toSourceGamma μ)
  let b : LiZhongQC.TeichGamma Γ := Quotient.mk _ (toSourceGamma ν)
  have hπ (κ : Ball Γ) : π κ.val =
      coefficientProjectionBall R hg hgenus hP hΓ hfree hp κ := by
    simp only [coefficientProjection, dite_eq_left (Ball.norm_lt_one κ)]
  have hdist : fromQCDistance R (π μ.val) (π ν.val) =
      2 * LiZhongQC.teichDistanceGamma a b := by
    rw [hπ, hπ, fromQCDistance_eq_two_mul_gamma R hg hgenus hP hΓ hfree hp]
    change 2 * LiZhongQC.teichDistanceGamma
      ((gammaEquiv R hg hgenus hP hΓ hfree hp)
        ((gammaEquiv R hg hgenus hP hΓ hfree hp).symm a))
      ((gammaEquiv R hg hgenus hP hΓ hfree hp)
        ((gammaEquiv R hg hgenus hP hΓ hfree hp).symm b)) = _
    rw [(gammaEquiv R hg hgenus hP hΓ hfree hp).apply_symm_apply,
      (gammaEquiv R hg hgenus hP hΓ hfree hp).apply_symm_apply]
  have hdγ : LiZhongQC.teichDistanceGamma a b < δ / 2 := by
    rw [hdist] at hd
    linarith
  have hbers := LiZhongQC.lemma33_2 hΓ a b hδ hdγ
  rw [LiZhongQC.bg_bersMapGamma_eq (show Quotient.mk _ (toSourceGamma μ) = a from rfl),
    LiZhongQC.bg_bersMapGamma_eq (show Quotient.mk _ (toSourceGamma ν) = b from rfl)] at hbers
  have hsource : (((B μ.val - B ν.val).toSource : LiZhongQC.automorphicQD Γ) : ℂ → ℂ) =
      LiZhongQC.bersFunction (planeRepresentative μ.val.val) -
        LiZhongQC.bersFunction (planeRepresentative ν.val.val) := by
    have hs := congrArg (fun q : LiZhongQC.automorphicQD Γ => (q : ℂ → ℂ))
      (map_sub (BersWeighted.toSourceLinear Γ) (B μ.val) (B ν.val))
    change (((B μ.val - B ν.val).toSource : LiZhongQC.automorphicQD Γ) : ℂ → ℂ) =
      ((B μ.val).toSource : ℂ → ℂ) - ((B ν.val).toSource : ℂ → ℂ) at hs
    rw [BersWeighted.automorphicProjection_toSource_eq hΓ _ (Ball.norm_lt_one μ),
      BersWeighted.automorphicProjection_toSource_eq hΓ _ (Ball.norm_lt_one ν)] at hs
    exact hs
  have he0 : 0 ≤ Real.exp δ - 1 :=
    sub_nonneg.mpr (Real.one_le_exp_iff.mpr hδ.le)
  have hn := BersWeighted.Automorphic.norm_le_of_bersNormL_le (B μ.val - B ν.val)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) he0)
    (by rw [hsource]; exact hbers.le)
  have he := Real.abs_exp_sub_one_le (x := δ)
    (by simpa only [abs_of_pos hδ] using hδ1)
  rw [abs_of_nonneg he0, abs_of_pos hδ] at he
  nlinarith

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
