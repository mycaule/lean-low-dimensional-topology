/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Hyperbolic.Geodesic.VerticalCommonPerpendicularFoot
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.Circle

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace LowDimensionalTopology.Geometry.Teichmuller
open Hyperbolic

/-- A positive analytic full period and two positive analytic actual heights
produce a real analytic normalized complex phase, using local scalar germs. -/
theorem analyticAt_log_height_twist_phase {n : ℕ}
    {L y₀ y₁ : (Fin n → ℝ) → ℝ} {v : Fin n → ℝ}
    (hL : AnalyticAt ℝ L v) (hy₀ : AnalyticAt ℝ y₀ v) (hy₁ : AnalyticAt ℝ y₁ v)
    (hLp : 0 < L v) (h₀ : 0 < y₀ v) (h₁ : 0 < y₁ v) :
    AnalyticAt ℝ (fun x =>
      (Circle.exp (2 * Real.pi / L x * (Real.log (y₁ x) - Real.log (y₀ x))) : ℂ)) v := by
  have hlog₀ : AnalyticAt ℝ (fun x => Real.log (y₀ x)) v := (analyticAt_log h₀).comp hy₀
  have hlog₁ : AnalyticAt ℝ (fun x => Real.log (y₁ x)) v := (analyticAt_log h₁).comp hy₁
  have hθ : AnalyticAt ℝ
      (fun x => 2 * Real.pi / L x * (Real.log (y₁ x) - Real.log (y₀ x))) v :=
    (analyticAt_const.div hL hLp.ne').mul (hlog₁.sub hlog₀)
  have hc : AnalyticAt ℝ
      (fun x => ((2 * Real.pi / L x * (Real.log (y₁ x) - Real.log (y₀ x)) : ℝ) : ℂ)) v :=
    (Complex.ofRealCLM.analyticAt _).comp hθ
  simpa only [Circle.coe_exp, Function.comp_def, Pi.mul_apply] using
    (analyticAt_cexp.restrictScalars).comp (hc.mul analyticAt_const)

/-- The positive square-root branches forced by genuine perpendicular feet
therefore give an analytic scalar phase whenever the endpoint germs are analytic. -/
theorem analyticAt_endpoint_product_twist_phase {n : ℕ}
    {L a₀ b₀ a₁ b₁ : (Fin n → ℝ) → ℝ} {v : Fin n → ℝ}
    (hL : AnalyticAt ℝ L v)
    (ha₀ : AnalyticAt ℝ a₀ v) (hb₀ : AnalyticAt ℝ b₀ v)
    (ha₁ : AnalyticAt ℝ a₁ v) (hb₁ : AnalyticAt ℝ b₁ v)
    (hLp : 0 < L v) (h₀ : 0 < a₀ v * b₀ v) (h₁ : 0 < a₁ v * b₁ v) :
    AnalyticAt ℝ (fun x =>
      (Circle.exp (2 * Real.pi / L x *
        (Real.log (Real.sqrt (a₁ x * b₁ x)) - Real.log (Real.sqrt (a₀ x * b₀ x)))) : ℂ)) v := by
  exact analyticAt_log_height_twist_phase hL
    (analyticAt_vertical_commonFoot_height ha₀ hb₀ h₀)
    (analyticAt_vertical_commonFoot_height ha₁ hb₁ h₁)
    hLp (Real.sqrt_pos.mpr h₀) (Real.sqrt_pos.mpr h₁)

end LowDimensionalTopology.Geometry.Teichmuller
