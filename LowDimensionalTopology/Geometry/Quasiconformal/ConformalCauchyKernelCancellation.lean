/-
Released under Apache 2.0 license as described in the file LICENSE.
The nonvanishing divided-difference argument adapts
TakhtajanTeo/Ch2/S2_Grunsky.lean, `univalent_dslope_ne_zero`, from
xiaodaonaoyangyang-prog/takhtajan_teo_wp commit
8f343944cb72613d5e5b76e23e6717ee06079637. Thanks to its contributors.
-/
module

public import LowDimensionalTopology.External.LiZhongQC.Ch03.S15_Distortion
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Removing the diagonal of a conformal Cauchy difference

Two successive divided differences remove the diagonal singularity before
integration. The resulting function is holomorphic in its evaluation point
and its off-diagonal derivative is the regular conformal correction.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Complex Set Filter MeasureTheory Topology

namespace LowDimensionalTopology.Geometry.Quasiconformal

open LiZhongQC

/-- The diagonal-filled difference of the pulled Cauchy kernel and the
ordinary Cauchy kernel. -/
def conformalCauchyDifference (F : ℂ → ℂ) (v y : ℂ) : ℂ :=
  dslope (dslope F y) y v / dslope F y v

/-- The divided difference is nonzero for an injective holomorphic map,
including at its filled diagonal. -/
theorem conformalCauchy_dslope_ne_zero {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F upperHalf) (hi : InjOn F upperHalf)
    {v y : ℂ} (hv : v ∈ upperHalf) (hy : y ∈ upperHalf) :
    dslope F y v ≠ 0 := by
  by_cases hvy : v = y
  · subst v
    rw [dslope_same]
    exact deriv_ne_zero_of_injOn isOpen_upperHalf hF hi hy
  · rw [dslope_of_ne F hvy, slope_def_field]
    exact div_ne_zero (sub_ne_zero.mpr (fun h => hvy (hi hv hy h))) (sub_ne_zero.mpr hvy)

/-- Away from the diagonal the removable expression is the literal
first-order conformal Cauchy kernel difference. -/
theorem conformalCauchyDifference_of_ne {F : ℂ → ℂ}
    {v y : ℂ} (hvy : v ≠ y) (hFvy : F v ≠ F y) :
    conformalCauchyDifference F v y =
      deriv F y / (F y - F v) - 1 / (y - v) := by
  simp only [conformalCauchyDifference, dslope_of_ne _ hvy, slope_def_field, dslope_same]
  field_simp [sub_ne_zero.mpr hvy, sub_ne_zero.mpr hvy.symm,
    sub_ne_zero.mpr hFvy, sub_ne_zero.mpr hFvy.symm]
  ring

/-- The diagonal-filled Cauchy difference is genuinely holomorphic on
the same upper half-plane for each upper integration point. -/
theorem conformalCauchyDifference_differentiableOn {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F upperHalf) (hi : InjOn F upperHalf)
    {y : ℂ} (hy : y ∈ upperHalf) :
    DifferentiableOn ℂ (fun v : ℂ => conformalCauchyDifference F v y) upperHalf := by
  have hq : DifferentiableOn ℂ (dslope F y) upperHalf :=
    (differentiableOn_dslope (isOpen_upperHalf.mem_nhds hy)).2 hF
  have hqq : DifferentiableOn ℂ (dslope (dslope F y) y) upperHalf :=
    (differentiableOn_dslope (isOpen_upperHalf.mem_nhds hy)).2 hq
  exact hqq.div hq (fun v hv => conformalCauchy_dslope_ne_zero hF hi hv hy)

/-- At every off-diagonal upper point its ordinary complex derivative is
the regular kernel appearing in the registered commutator statement. -/
theorem conformalCauchyDifference_hasDerivAt_of_ne {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F upperHalf) (hi : InjOn F upperHalf)
    {v y : ℂ} (hv : v ∈ upperHalf) (hy : y ∈ upperHalf) (hvy : v ≠ y) :
    HasDerivAt (fun z : ℂ => conformalCauchyDifference F z y)
      (deriv F v * deriv F y / (F v - F y) ^ 2 - 1 / (v - y) ^ 2) v := by
  have hFd := (hF.differentiableAt (isOpen_upperHalf.mem_nhds hv)).hasDerivAt
  have hFvy : F v ≠ F y := fun h => hvy (hi hv hy h)
  have hfirst := (hasDerivAt_const v (deriv F y)).div
    ((hasDerivAt_const v (F y)).sub hFd) (sub_ne_zero.mpr hFvy.symm)
  have hsecond := (hasDerivAt_const v (1 : ℂ)).div
    ((hasDerivAt_const v y).sub (hasDerivAt_id v)) (sub_ne_zero.mpr hvy.symm)
  have hd : HasDerivAt
      (fun z : ℂ => deriv F y / (F y - F z) - 1 / (y - z))
      (deriv F v * deriv F y / (F v - F y) ^ 2 - 1 / (v - y) ^ 2) v := by
    have hraw := hfirst.sub hsecond
    change HasDerivAt (fun z : ℂ => deriv F y / (F y - F z) - 1 / (y - z))
      ((0 * (F y - F v) - deriv F y * (0 - deriv F v)) / (F y - F v) ^ 2 -
        (0 * (y - v) - 1 * (0 - 1)) / (y - v) ^ 2) v at hraw
    have hval :
        (0 * (F y - F v) - deriv F y * (0 - deriv F v)) / (F y - F v) ^ 2 -
          (0 * (y - v) - 1 * (0 - 1)) / (y - v) ^ 2 =
        deriv F v * deriv F y / (F v - F y) ^ 2 - 1 / (v - y) ^ 2 := by
      rw [sub_sq_comm (F y) (F v), sub_sq_comm y v]
      ring
    rw [hval] at hraw
    exact hraw
  apply hd.congr_of_eventuallyEq
  filter_upwards [isOpen_upperHalf.mem_nhds hv, isOpen_ne.mem_nhds hvy] with z hz hzy
  exact conformalCauchyDifference_of_ne hzy (fun h => hzy (hi hz hy h))

end LowDimensionalTopology.Geometry.Quasiconformal
