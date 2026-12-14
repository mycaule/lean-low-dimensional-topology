/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Hyperbolic.Models.HalfPlane.LocalTangentInverse
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.Atlas

/-! Restrict an actual complex local homeomorphism with positive source
and target heights to the native upper half-plane, retaining the same
functions and actual forward and inverse derivatives. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric
open scoped UpperHalfPlane Manifold

namespace LowDimensionalTopology.Geometry.Hyperbolic

/-- The native half-plane local map of the same complex local chart. -/
def complexLocalHalfPlaneRestriction (E : OpenPartialHomeomorph ℂ ℂ)
    (hS : ∀ z ∈ E.source, 0 < z.im) (hT : ∀ z ∈ E.target, 0 < z.im) :
    OpenPartialHomeomorph ℍ ℍ where
  toFun z := UpperHalfPlane.ofComplex (E (z : ℂ))
  invFun z := UpperHalfPlane.ofComplex (E.symm (z : ℂ))
  source := ((↑) : ℍ → ℂ) ⁻¹' E.source
  target := ((↑) : ℍ → ℂ) ⁻¹' E.target
  map_source' z hz := by
    change (UpperHalfPlane.ofComplex (E (z : ℂ)) : ℂ) ∈ E.target
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (hT _ (E.map_source hz))]
    exact E.map_source hz
  map_target' z hz := by
    change (UpperHalfPlane.ofComplex (E.symm (z : ℂ)) : ℂ) ∈ E.source
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (hS _ (E.map_target hz))]
    exact E.map_target hz
  left_inv' z hz := by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (hT _ (E.map_source hz))]
    change UpperHalfPlane.ofComplex (E.symm (E (z : ℂ))) = z
    rw [E.left_inv hz, UpperHalfPlane.ofComplex_apply]
  right_inv' z hz := by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (hS _ (E.map_target hz))]
    change UpperHalfPlane.ofComplex (E (E.symm (z : ℂ))) = z
    rw [E.right_inv hz, UpperHalfPlane.ofComplex_apply]
  open_source := E.open_source.preimage UpperHalfPlane.continuous_coe
  open_target := E.open_target.preimage UpperHalfPlane.continuous_coe
  continuousOn_toFun := by
    intro z hz
    exact ((((UpperHalfPlane.contMDiffAt_ofComplex (n := 1)
      (hT _ (E.map_source hz))).continuousAt).comp (E.continuousAt hz)).comp
      UpperHalfPlane.continuous_coe.continuousAt).continuousWithinAt
  continuousOn_invFun := by
    intro z hz
    exact ((((UpperHalfPlane.contMDiffAt_ofComplex (n := 1)
      (hS _ (E.map_target hz))).continuousAt).comp (E.symm.continuousAt hz)).comp
      UpperHalfPlane.continuous_coe.continuousAt).continuousWithinAt

theorem complexLocalHalfPlaneRestriction_source (E : OpenPartialHomeomorph ℂ ℂ)
    (hS : ∀ z ∈ E.source, 0 < z.im) (hT : ∀ z ∈ E.target, 0 < z.im) :
    (complexLocalHalfPlaneRestriction E hS hT).source = ((↑) : ℍ → ℂ) ⁻¹' E.source := rfl

theorem complexLocalHalfPlaneRestriction_target (E : OpenPartialHomeomorph ℂ ℂ)
    (hS : ∀ z ∈ E.source, 0 < z.im) (hT : ∀ z ∈ E.target, 0 < z.im) :
    (complexLocalHalfPlaneRestriction E hS hT).target = ((↑) : ℍ → ℂ) ⁻¹' E.target := rfl

/-- The actual complex value is retained on the entire original source. -/
theorem complexLocalHalfPlaneRestriction_coe (E : OpenPartialHomeomorph ℂ ℂ)
    (hS : ∀ z ∈ E.source, 0 < z.im) (hT : ∀ z ∈ E.target, 0 < z.im)
    {z : ℍ} (hz : (z : ℂ) ∈ E.source) :
    (complexLocalHalfPlaneRestriction E hS hT z : ℂ) = E (z : ℂ) := by
  change (UpperHalfPlane.ofComplex (E (z : ℂ)) : ℂ) = _
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos (hT _ (E.map_source hz))]

/-- The same retained complex value for the actual inverse map. -/
theorem complexLocalHalfPlaneRestriction_symm_coe (E : OpenPartialHomeomorph ℂ ℂ)
    (hS : ∀ z ∈ E.source, 0 < z.im) (hT : ∀ z ∈ E.target, 0 < z.im)
    {z : ℍ} (hz : (z : ℂ) ∈ E.target) :
    ((complexLocalHalfPlaneRestriction E hS hT).symm z : ℂ) = E.symm (z : ℂ) := by
  change (UpperHalfPlane.ofComplex (E.symm (z : ℂ)) : ℂ) = _
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos (hS _ (E.map_target hz))]

/-- The real derivative operator of the same analytic complex local map. -/
def complexLocalDerivative (E : OpenPartialHomeomorph ℂ ℂ) (z : ℍ) : ℂ →L[ℝ] ℂ :=
  ContinuousLinearMap.mul ℝ ℂ (deriv E (z : ℂ))

theorem complexLocalDerivative_apply (E : OpenPartialHomeomorph ℂ ℂ) (z : ℍ) (v : ℂ) :
    complexLocalDerivative E z v = deriv E (z : ℂ) * v :=
  ContinuousLinearMap.mul_apply' ℝ ℂ (deriv E (z : ℂ)) v

/-- Continuity of the actual derivative, on the entire original source. -/
theorem complexLocalDerivative_continuousOn (E : OpenPartialHomeomorph ℂ ℂ)
    (hE : AnalyticOnNhd ℂ E E.source) :
    ContinuousOn (complexLocalDerivative E) (((↑) : ℍ → ℂ) ⁻¹' E.source) := by
  have hc : ContinuousOn (fun z : ℍ => deriv E (z : ℂ)) (((↑) : ℍ → ℂ) ⁻¹' E.source) :=
    hE.deriv.continuousOn.comp UpperHalfPlane.continuous_coe.continuousOn (fun _ hz => hz)
  exact (ContinuousLinearMap.mul ℝ ℂ).continuous.comp_continuousOn hc

/-- The ordinary real derivative of the native restricted map is exactly
the original complex derivative operator, on the whole original source. -/
theorem complexLocalHalfPlaneRestriction_hasFDerivAt (E : OpenPartialHomeomorph ℂ ℂ)
    (hS : ∀ z ∈ E.source, 0 < z.im) (hT : ∀ z ∈ E.target, 0 < z.im)
    (hE : AnalyticOnNhd ℂ E E.source) {z : ℍ} (hz : (z : ℂ) ∈ E.source) :
    HasFDerivAt (fun w : ℂ =>
      (complexLocalHalfPlaneRestriction E hS hT (UpperHalfPlane.ofComplex w) : ℂ))
      (complexLocalDerivative E z) (z : ℂ) := by
  have heq : (fun w : ℂ =>
      (complexLocalHalfPlaneRestriction E hS hT (UpperHalfPlane.ofComplex w) : ℂ)) =ᶠ[𝓝 (z : ℂ)] E := by
    filter_upwards [E.open_source.mem_nhds hz] with w hw
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (hS w hw)]
    exact complexLocalHalfPlaneRestriction_coe E hS hT hw
  have hd := ((hE (z : ℂ) hz).differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  convert hd.congr_of_eventuallyEq heq using 1
  ext v
  simp [complexLocalDerivative, ContinuousLinearMap.mul_apply', mul_comm]

/-- The actual inverse derivative, obtained from the original analytic
inverse theorem rather than supplied as an additional regularity premise. -/
theorem complexLocalHalfPlaneRestriction_symm_hasFDerivAt (E : OpenPartialHomeomorph ℂ ℂ)
    (hS : ∀ z ∈ E.source, 0 < z.im) (hT : ∀ z ∈ E.target, 0 < z.im)
    (hE : AnalyticOnNhd ℂ E E.source) {z : ℍ} (hz : (z : ℂ) ∈ E.target) :
    HasFDerivAt (fun w : ℂ =>
      ((complexLocalHalfPlaneRestriction E hS hT).symm (UpperHalfPlane.ofComplex w) : ℂ))
      (complexLocalDerivative E.symm z) (z : ℂ) := by
  have hi := Surfaces.openPartialHomeomorph_analytic_inverse E hE
  have heq : (fun w : ℂ =>
      ((complexLocalHalfPlaneRestriction E hS hT).symm (UpperHalfPlane.ofComplex w) : ℂ)) =ᶠ[𝓝 (z : ℂ)] E.symm := by
    filter_upwards [E.open_target.mem_nhds hz] with w hw
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (hT w hw)]
    exact complexLocalHalfPlaneRestriction_symm_coe E hS hT hw
  have hd := ((hi (z : ℂ) hz).differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  convert hd.congr_of_eventuallyEq heq using 1
  ext v
  simp [complexLocalDerivative, ContinuousLinearMap.mul_apply', mul_comm]

end LowDimensionalTopology.Geometry.Hyperbolic
