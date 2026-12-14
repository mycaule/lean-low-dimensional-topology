/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.AnalyticFamilyCircle

/-! The circle integral as a bounded linear functional on continuous boundary values. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter Metric
open scoped ENNReal NNReal
namespace LowDimensionalTopology.Geometry.Teichmuller.AnalyticFamily


local notation "S" => sphere (0 : ℂ)

variable {R : ℝ}

def extend (f : C(S R, ℂ)) (z : ℂ) : ℂ := by
  classical
  exact if h : z ∈ S R then f ⟨z, h⟩ else 0

theorem extend_eq (f : C(S R, ℂ)) {z : ℂ} (h : z ∈ S R) :
    extend f z = f ⟨z, h⟩ := by
  classical
  exact dite_eq_left h

theorem extend_integrable (hr : 0 ≤ R) (f : C(S R, ℂ)) :
    CircleIntegrable (extend f) 0 R := by
  apply ContinuousOn.circleIntegrable hr
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact f.continuous.congr fun x => (extend_eq f x.property).symm

def boundaryIntegralLinear (hr : 0 ≤ R) : C(S R, ℂ) →ₗ[ℂ] ℂ where
  toFun f := ∮ z in C(0, R), extend f z
  map_add' f g := by
    rw [← circleIntegral.integral_add (extend_integrable hr f) (extend_integrable hr g)]
    apply circleIntegral.integral_congr hr
    intro z hz
    simp only [extend_eq _ hz, ContinuousMap.add_apply]
  map_smul' a f := by
    change _ = a • ∮ z in C(0, R), extend f z
    rw [← circleIntegral.integral_smul]
    apply circleIntegral.integral_congr hr
    intro z hz
    simp only [extend_eq _ hz, ContinuousMap.smul_apply]

def boundaryIntegral (hr : 0 ≤ R) : C(S R, ℂ) →L[ℂ] ℂ :=
  (boundaryIntegralLinear hr).mkContinuous (2 * Real.pi * R) (fun f =>
    circleIntegral.norm_integral_le_of_norm_le_const hr fun z hz => by
      rw [extend_eq _ hz]
      exact f.norm_coe_le_norm _)

theorem boundaryIntegral_eq (hr : 0 ≤ R) (f : C(S R, ℂ)) (g : ℂ → ℂ)
    (he : ∀ w : S R, f w = g w.val) :
    boundaryIntegral hr f = ∮ z in C(0, R), g z :=
  circleIntegral.integral_congr hr fun z hz => (extend_eq f hz).trans (he ⟨z, hz⟩)

end LowDimensionalTopology.Geometry.Teichmuller.AnalyticFamily
