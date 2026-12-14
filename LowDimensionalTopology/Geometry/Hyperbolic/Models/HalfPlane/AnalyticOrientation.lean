module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.LinearAlgebra.Complex.Determinant
public import Mathlib.RingTheory.Complex
public import Mathlib.Tactic.NormNum

/-!
# Complex differentiability forces positive real fractional orientation

This existing general interface is moved without changing its full name,
type or proof from the original Nielsen analytic-seed module. Both the
original comparison and the original-double construction now reuse it
without making the construction depend on the comparison consumer.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane Manifold ContDiff Topology

namespace LowDimensionalTopology.Geometry.Hyperbolic

/-- A real matrix action complex differentiable at one actual half-plane
point preserves orientation, since the antiholomorphic branch has negative real Jacobian. -/
theorem realGL_det_pos_of_mdifferentiableAt_smul (g : GL (Fin 2) ℝ) (a : ℍ)
    (h : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z : ℍ => g • z) a) : 0 < g.det.val := by
  have hm : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z : ℍ => ((g • z : ℍ) : ℂ)) a :=
    UpperHalfPlane.mdifferentiable_coe.mdifferentiableAt.comp a h
  have hc : DifferentiableAt ℂ (fun z : ℂ => ((g • UpperHalfPlane.ofComplex z : ℍ) : ℂ)) (a : ℂ) :=
    UpperHalfPlane.mdifferentiableAt_iff.mp hm
  have hcr := hc.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have he := hcr.unique (UpperHalfPlane.hasStrictFDerivAt_smul g a).hasFDerivAt
  have hnonneg : 0 ≤ (UpperHalfPlane.smulFDeriv g (a : ℂ)).det := by
    rw [← he]
    simp [ContinuousLinearMap.det, LinearMap.det_restrictScalars, Algebra.norm_complex_eq]
    exact Complex.normSq_nonneg _
  by_contra hpos
  have hneg : g.det.val < 0 := g.det_ne_zero.lt_or_gt.resolve_right hpos
  rw [UpperHalfPlane.det_smulFDeriv, sign_neg hneg] at hnonneg
  have hden : 0 < ‖UpperHalfPlane.denom g (a : ℂ)‖ ^ 4 :=
    pow_pos (norm_pos_iff.mpr (UpperHalfPlane.denom_ne_zero g a)) _
  have hnum : 0 < (g : Matrix (Fin 2) (Fin 2) ℝ).det ^ 2 := by
    simpa only [Matrix.GeneralLinearGroup.val_det_apply] using sq_pos_of_ne_zero g.det_ne_zero
  norm_num at hnonneg
  have hquot : -(g : Matrix (Fin 2) (Fin 2) ℝ).det ^ 2 /
      ‖UpperHalfPlane.denom g (a : ℂ)‖ ^ 4 < 0 :=
    div_neg_of_neg_of_pos (neg_neg_of_pos hnum) hden
  exact (not_lt_of_ge hnonneg) hquot

end LowDimensionalTopology.Geometry.Hyperbolic
