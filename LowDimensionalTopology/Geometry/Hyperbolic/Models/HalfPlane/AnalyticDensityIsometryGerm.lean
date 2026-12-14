/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Hyperbolic.Models.HalfPlane.ComplexLocalRestriction

/-! An actual analytic local complex map preserving the half-plane
Poincare density is a genuine positive real SL2 isometry germ. Its
ordinary derivatives, inverse regularity, curve lengths and native point
distance equalities are all conclusions of the analytic and density inputs. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric
open scoped UpperHalfPlane Manifold

namespace LowDimensionalTopology.Geometry.Hyperbolic

/-- A genuine analytic half-plane local chart preserving the literal
Poincare density agrees near every original source point with one actual
positive determinant-one real Mobius action. -/
theorem exists_realSL_germ_of_analytic_halfPlane_density
    (E : OpenPartialHomeomorph ℂ ℂ)
    (hS : ∀ z ∈ E.source, 0 < z.im) (hT : ∀ z ∈ E.target, 0 < z.im)
    (hE : AnalyticOnNhd ℂ E E.source)
    (hρ : ∀ z ∈ E.source, ‖deriv E z‖ / (E z).im = 1 / z.im)
    {x : ℍ} (hx : (x : ℂ) ∈ E.source) :
    ∃ A : Matrix.SpecialLinearGroup (Fin 2) ℝ,
      (fun z : ℍ => ((A • z : ℍ) : ℂ)) =ᶠ[𝓝 x] (fun z : ℍ => E (z : ℂ)) := by
  let F := complexLocalHalfPlaneRestriction E hS hT
  let D := complexLocalDerivative E
  let Di := complexLocalDerivative E.symm
  have hi : AnalyticOnNhd ℂ E.symm E.target :=
    Surfaces.openPartialHomeomorph_analytic_inverse E hE
  have hDc : ContinuousOn D F.source := complexLocalDerivative_continuousOn E hE
  have hDic : ContinuousOn Di F.target := complexLocalDerivative_continuousOn E.symm hi
  have hD : ∀ z ∈ F.source, HasFDerivAt
      (fun w : ℂ => (F (UpperHalfPlane.ofComplex w) : ℂ)) (D z) (z : ℂ) :=
    fun _ hz => complexLocalHalfPlaneRestriction_hasFDerivAt E hS hT hE hz
  have hDi : ∀ z ∈ F.target, HasFDerivAt
      (fun w : ℂ => (F.symm (UpperHalfPlane.ofComplex w) : ℂ)) (Di z) (z : ℂ) :=
    fun _ hz => complexLocalHalfPlaneRestriction_symm_hasFDerivAt E hS hT hE hz
  have hspeed : ∀ z ∈ F.source, ∀ v : ℂ, ‖D z v‖ / (F z).im = ‖v‖ / z.im := by
    intro z hz v
    have hval := complexLocalHalfPlaneRestriction_coe E hS hT hz
    have him : (F z).im = (E (z : ℂ)).im := congrArg Complex.im hval
    change ‖complexLocalDerivative E z v‖ / (F z).im = _
    rw [complexLocalDerivative_apply, norm_mul, him]
    calc
      _ = (‖deriv E (z : ℂ)‖ / (E (z : ℂ)).im) * ‖v‖ := by ring
      _ = (1 / (z : ℂ).im) * ‖v‖ := by rw [hρ _ hz]
      _ = ‖v‖ / z.im := by rw [UpperHalfPlane.coe_im]; ring
  have heq : (fun w : ℂ => (F (UpperHalfPlane.ofComplex w) : ℂ)) =ᶠ[𝓝 (x : ℂ)] E := by
    filter_upwards [E.open_source.mem_nhds hx] with w hw
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (hS w hw)]
    exact complexLocalHalfPlaneRestriction_coe E hS hT hw
  have hdiff : DifferentiableAt ℂ (fun w : ℂ => (F (UpperHalfPlane.ofComplex w) : ℂ)) (x : ℂ) :=
    (hE (x : ℂ) hx).differentiableAt.congr_of_eventuallyEq heq
  have hco : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z : ℍ => (F z : ℂ)) x :=
    UpperHalfPlane.mdifferentiableAt_iff.mpr hdiff
  have hhol : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F x :=
    mdifferentiableAt_iff_target.mpr ⟨F.continuousAt hx, hco⟩
  obtain ⟨A, hA⟩ := exists_realSL_germ_of_forward_weighted_tangent F D Di hDc hDic hD hDi hspeed hx hhol
  refine ⟨A, ?_⟩
  filter_upwards [hA, F.open_source.mem_nhds hx] with z hz hzF
  exact (congrArg (fun w : ℍ => (w : ℂ)) hz).trans
    (complexLocalHalfPlaneRestriction_coe E hS hT hzF)

end LowDimensionalTopology.Geometry.Hyperbolic
