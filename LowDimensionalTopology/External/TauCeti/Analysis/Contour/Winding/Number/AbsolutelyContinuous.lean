/- Adapted from https://github.com/TauCetiProject/TauCeti
Commit: d91980bdc255e6e50506be147ad9bcb88eb9fcc0
Original file: TauCeti/Analysis/Contour/Winding/Number/AbsolutelyContinuous.lean
Local adaptation: project-local import paths; original mathematical declarations retained.
See the adjacent LICENSE and source notices for attribution. -/
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import LowDimensionalTopology.External.TauCeti.Analysis.Contour.Winding.Number.Basic
public import LowDimensionalTopology.External.TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
-- Match the pinned upstream TauCeti package elaboration setting.
set_option autoImplicit true


/-!
# The winding integral for absolutely continuous curves

Off the compact trace of an absolutely continuous curve, the existing generalized winding
number is its ordinary winding integral, and the winding integrand is interval integrable.

These results extend the contour index API beyond piecewise `C¹` curves.
-/

public section

open MeasureTheory Set

namespace TauCeti.Contour

/-- The off-curve winding integrand of an absolutely continuous curve is interval integrable. -/
theorem _root_.AbsolutelyContinuousOnInterval.intervalIntegrable_inv_sub_mul_deriv
    {γ : ℝ → ℂ} {a b : ℝ} {z : ℂ} (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hz : z ∉ γ '' uIcc a b) :
    IntervalIntegrable (fun t ↦ (γ t - z)⁻¹ * deriv γ t) volume a b := by
  exact TauCeti.Contour.intervalIntegrable_inv_sub_mul_deriv hγ.continuousOn
    (fun t ht htz ↦ hz ⟨t, ht, htz⟩) hγ.intervalIntegrable_deriv_of_finiteDimensional

/-- The Cauchy principal value of `(w - z)⁻¹` along an absolutely continuous curve exists on any
sub-interval of `[a, b]` when `z` avoids the trace of the whole curve. -/
theorem _root_.AbsolutelyContinuousOnInterval.cauchyPVExistsAt_inv_sub_of_mem_uIcc
    {γ : ℝ → ℂ} {a b p q : ℝ} {z : ℂ} (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hp : p ∈ uIcc a b) (hq : q ∈ uIcc a b) (hz : z ∉ γ '' uIcc a b) :
    CauchyPVExistsAt γ p q (fun w ↦ (w - z)⁻¹) z := by
  have hsub := uIcc_subset_uIcc hp hq
  have hcell := hγ.mono hsub
  have hzcell : z ∉ γ '' uIcc p q := fun h ↦ hz (image_mono hsub h)
  exact cauchyPVExistsAt_of_avoidance hcell.continuousOn
    (fun t ht he ↦ hzcell ⟨t, ht, he⟩) (hcell.intervalIntegrable_inv_sub_mul_deriv hzcell)

/-- The existing winding number agrees with the ordinary winding integral for an absolutely
continuous curve away from its trace, in either orientation of the parameter interval. -/
theorem _root_.AbsolutelyContinuousOnInterval.windingNumber_eq_integral
    {γ : ℝ → ℂ} {a b : ℝ} {z : ℂ} (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hz : z ∉ γ '' uIcc a b) :
    windingNumber γ a b z = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ∫ t in a..b, (γ t - z)⁻¹ * deriv γ t :=
  windingNumber_eq_integral_of_avoidance hγ.continuousOn
    (fun t ht htz ↦ hz ⟨t, ht, htz⟩)
    (hγ.intervalIntegrable_inv_sub_mul_deriv hz)

end TauCeti.Contour
