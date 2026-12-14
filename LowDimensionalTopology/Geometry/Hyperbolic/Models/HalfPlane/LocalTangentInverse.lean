/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Hyperbolic.Models.HalfPlane.LocalTangentIsometry

/-! The inverse weighted tangent identity is a conclusion of the actual
local inverse relation and the forward identity. No second metric covariance
certificate is required. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric
open scoped UpperHalfPlane Manifold

namespace LowDimensionalTopology.Geometry.Hyperbolic

/-- The actual forward and inverse coordinate derivatives compose to the
identity, at every original target point of the given local homeomorphism. -/
theorem local_halfPlane_derivative_comp_inverse
    (e : OpenPartialHomeomorph ℍ ℍ) (D Di : ℍ → ℂ →L[ℝ] ℂ)
    (hD : ∀ z ∈ e.source, HasFDerivAt
      (fun w : ℂ => (e (UpperHalfPlane.ofComplex w) : ℂ)) (D z) (z : ℂ))
    (hDi : ∀ z ∈ e.target, HasFDerivAt
      (fun w : ℂ => (e.symm (UpperHalfPlane.ofComplex w) : ℂ)) (Di z) (z : ℂ))
    {y : ℍ} (hy : y ∈ e.target) :
    (D (e.symm y)).comp (Di y) = ContinuousLinearMap.id ℝ ℂ := by
  let f : ℂ → ℂ := fun w => (e (UpperHalfPlane.ofComplex w) : ℂ)
  let g : ℂ → ℂ := fun w => (e.symm (UpperHalfPlane.ofComplex w) : ℂ)
  have hf : HasFDerivAt f (D (e.symm y)) (g (y : ℂ)) := by
    simpa only [f, g, UpperHalfPlane.ofComplex_apply] using hD _ (e.map_target hy)
  have hg : HasFDerivAt g (Di y) (y : ℂ) := hDi y hy
  have hc := hf.comp (y : ℂ) hg
  have hOf : Tendsto (UpperHalfPlane.ofComplex : ℂ → ℍ) (𝓝 (y : ℂ)) (𝓝 y) := by
    simpa only [UpperHalfPlane.ofComplex_apply] using
      ((UpperHalfPlane.contMDiffAt_ofComplex (n := 1) y.im_pos).continuousAt).tendsto
  have heq : f ∘ g =ᶠ[𝓝 (y : ℂ)] id := by
    filter_upwards [hOf.eventually (e.open_target.mem_nhds hy),
      (isOpen_lt continuous_const Complex.continuous_im).mem_nhds y.im_pos] with w hw hi
    change (e (UpperHalfPlane.ofComplex (e.symm (UpperHalfPlane.ofComplex w) : ℂ)) : ℂ) = w
    rw [UpperHalfPlane.ofComplex_apply, e.right_inv hw, UpperHalfPlane.ofComplex_apply_of_im_pos hi]
  exact (hc.congr_of_eventuallyEq heq.symm).unique (hasFDerivAt_id (y : ℂ))

/-- The weighted tangent identity for the inverse is derived from the
same forward identity and the actual inverse derivative, in both tangent slots. -/
theorem local_halfPlane_inverse_weighted_tangent
    (e : OpenPartialHomeomorph ℍ ℍ) (D Di : ℍ → ℂ →L[ℝ] ℂ)
    (hD : ∀ z ∈ e.source, HasFDerivAt
      (fun w : ℂ => (e (UpperHalfPlane.ofComplex w) : ℂ)) (D z) (z : ℂ))
    (hDi : ∀ z ∈ e.target, HasFDerivAt
      (fun w : ℂ => (e.symm (UpperHalfPlane.ofComplex w) : ℂ)) (Di z) (z : ℂ))
    (hspeed : ∀ z ∈ e.source, ∀ v : ℂ, ‖D z v‖ / (e z).im = ‖v‖ / z.im)
    {y : ℍ} (hy : y ∈ e.target) (v : ℂ) :
    ‖Di y v‖ / (e.symm y).im = ‖v‖ / y.im := by
  have hc := congrArg (fun A : ℂ →L[ℝ] ℂ => A v)
    (local_halfPlane_derivative_comp_inverse e D Di hD hDi hy)
  have hh := hspeed (e.symm y) (e.map_target hy) (Di y v)
  rw [← ContinuousLinearMap.comp_apply, hc, ContinuousLinearMap.id_apply, e.right_inv hy] at hh
  exact hh.symm

/-- One actual weighted tangent identity, together with the actual local
analytic derivatives in both directions, supplies a positive real-SL germ. -/
theorem exists_realSL_germ_of_forward_weighted_tangent
    (e : OpenPartialHomeomorph ℍ ℍ) (D Di : ℍ → ℂ →L[ℝ] ℂ)
    (hDc : ContinuousOn D e.source) (hDic : ContinuousOn Di e.target)
    (hD : ∀ z ∈ e.source, HasFDerivAt
      (fun w : ℂ => (e (UpperHalfPlane.ofComplex w) : ℂ)) (D z) (z : ℂ))
    (hDi : ∀ z ∈ e.target, HasFDerivAt
      (fun w : ℂ => (e.symm (UpperHalfPlane.ofComplex w) : ℂ)) (Di z) (z : ℂ))
    (hspeed : ∀ z ∈ e.source, ∀ v : ℂ, ‖D z v‖ / (e z).im = ‖v‖ / z.im)
    {x : ℍ} (hx : x ∈ e.source)
    (hhol : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e x) :
    ∃ A : Matrix.SpecialLinearGroup (Fin 2) ℝ,
      (fun z : ℍ => A • z) =ᶠ[𝓝 x] e :=
  exists_realSL_germ_of_local_weighted_tangent e D Di hDc hDic hD hDi hspeed
    (fun _ hy v => local_halfPlane_inverse_weighted_tangent e D Di hD hDi hspeed hy v) hx hhol

end LowDimensionalTopology.Geometry.Hyperbolic
