/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Quasiconformal.IntrinsicQuadrilateralUnconditional
public import LowDimensionalTopology.Geometry.Quasiconformal.IntrinsicQuadrilateralModulus
public import LowDimensionalTopology.Geometry.Quasiconformal.IntrinsicQuadrilateralDistortion

/-!
# Intrinsic quadrilateral modulus and distortion with boundary order proved

The proved Jordan boundary-order comparison supplies the sole additional
input to the existing intrinsic results. Their original quadrilaterals,
image vertices, distortion constants and domain hypotheses are retained.

The rectangle and quasiconformal proofs are reused through the existing
public adapters of Wu Xiaobin's Apache-2.0 source at commit
`1c0d5473c020b66ed5106331a38a61536760b9b2`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory

namespace LowDimensionalTopology.Geometry.Quasiconformal

/-- The intrinsic modulus equals the side ratio of every actual rectangle model. -/
theorem intrinsicQuadrilateralModulus_eq_of_rectangular_model_unconditional
    (Q : IntrinsicQuadrilateral) {a b : ℝ}
    (h : LiZhongQC.EquivRect Q.dom Q.vert a b) :
    intrinsicQuadrilateralModulus Q = a / b :=
  intrinsicQuadrilateralModulus_eq_of_rectangular_model jordanBoundaryOrderComparison Q h

/-- Every intrinsic quadrilateral has a rectangle model, unique in side lengths
up to positive scaling, and all its models have the same modulus. -/
theorem intrinsic_quadrilateral_rectangular_model_complete_unconditional
    (Q : IntrinsicQuadrilateral) :
    (∃ a b : ℝ, LiZhongQC.EquivRect Q.dom Q.vert a b) ∧
      ∀ a b c d : ℝ,
        LiZhongQC.EquivRect Q.dom Q.vert a b →
          LiZhongQC.EquivRect Q.dom Q.vert c d →
            (∃ r : ℝ, 0 < r ∧ c = r * a ∧ d = r * b) ∧ a / b = c / d :=
  intrinsic_quadrilateral_rectangular_model_complete jordanBoundaryOrderComparison Q

/-- Analytic quasiconformality gives both modulus bounds for the same actual
intrinsic image quadrilateral, with the original constant. -/
theorem intrinsic_quadrilateral_modulus_bounds_analytic_unconditional
    {f : ℂ → ℂ} {D : Set ℂ} {K : ℝ}
    (hf : IsAnalyticallyKQuasiconformal f D K) (Q : IntrinsicQuadrilateral)
    (hQ : closure (LiZhongQC.toExt Q.dom) ⊆ LiZhongQC.toExt D) :
    ∃ Q' : IntrinsicQuadrilateral, Q.IsImageUnder Q' f ∧
      intrinsicQuadrilateralModulus Q / K ≤ intrinsicQuadrilateralModulus Q' ∧
        intrinsicQuadrilateralModulus Q' ≤ K * intrinsicQuadrilateralModulus Q :=
  intrinsic_quadrilateral_modulus_bounds_analytic jordanBoundaryOrderComparison hf Q hQ

/-- The literal linewise definition gives both bounds on the same intrinsic
image quadrilateral and with the original constant. -/
theorem intrinsic_quadrilateral_modulus_bounds_linewise_unconditional
    {f : ℂ → ℂ} {D : Set ℂ} {K : ℝ}
    (hf : IsLinewiseKQuasiconformal f D K) (Q : IntrinsicQuadrilateral)
    (hQ : closure (LiZhongQC.toExt Q.dom) ⊆ LiZhongQC.toExt D) :
    ∃ Q' : IntrinsicQuadrilateral, Q.IsImageUnder Q' f ∧
      intrinsicQuadrilateralModulus Q / K ≤ intrinsicQuadrilateralModulus Q' ∧
        intrinsicQuadrilateralModulus Q' ≤ K * intrinsicQuadrilateralModulus Q :=
  intrinsic_quadrilateral_modulus_bounds_linewise jordanBoundaryOrderComparison hf Q hQ

/-- The one-sided and two-sided intrinsic geometric conditions have exactly
the same admissible distortion constants. -/
theorem intrinsic_geometric_iff_two_sided_unconditional
    {f : ℂ → ℂ} {D : Set ℂ} {K : ℝ} :
    IsIntrinsicallyKQuasiconformal f D K ↔
      IsOpen D ∧ 1 ≤ K ∧ LiZhongQC.IsHomeomorphOnto f D (f '' D) ∧
        ∀ Q : IntrinsicQuadrilateral,
          closure (LiZhongQC.toExt Q.dom) ⊆ LiZhongQC.toExt D →
            ∃ Q' : IntrinsicQuadrilateral, Q.IsImageUnder Q' f ∧
              intrinsicQuadrilateralModulus Q / K ≤ intrinsicQuadrilateralModulus Q' ∧
                intrinsicQuadrilateralModulus Q' ≤ K * intrinsicQuadrilateralModulus Q :=
  intrinsic_geometric_iff_two_sided jordanBoundaryOrderComparison

/-- Intrinsic geometric quasiconformality is equivalent to the full literal
linewise analytic definition on the same original domain. -/
theorem intrinsic_quasiconformal_iff_linewise_unconditional
    {f : ℂ → ℂ} {D : Set ℂ} :
    IsIntrinsicallyQuasiconformal f D ↔ IsLinewiseQuasiconformal f D :=
  intrinsic_quasiconformal_iff_linewise jordanBoundaryOrderComparison

/-- On a nonempty domain, the infimum of intrinsic geometric constants is
the essential maximal dilatation of the same map. -/
theorem intrinsic_geometric_inf_eq_maxDilatation_unconditional
    {f : ℂ → ℂ} {D : Set ℂ} (hf : IsIntrinsicallyQuasiconformal f D)
    (hne : D.Nonempty) :
    sInf {K : ℝ | IsIntrinsicallyKQuasiconformal f D K} =
      (LiZhongQC.maxDilatation f D).toReal :=
  intrinsic_geometric_inf_eq_maxDilatation jordanBoundaryOrderComparison hf hne

/-- The actual intrinsic geometric condition implies ACL regularity. -/
theorem intrinsic_geometric_quasiconformal_isACL_unconditional
    {f : ℂ → ℂ} {D : Set ℂ} {K : ℝ}
    (hf : IsIntrinsicallyKQuasiconformal f D K) : LiZhongQC.IsACL f D :=
  intrinsic_geometric_quasiconformal_isACL jordanBoundaryOrderComparison hf

/-- The actual intrinsic geometric bound implies the same almost-everywhere
derivative inequality with the original distortion constant. -/
theorem intrinsic_geometric_quasiconformal_derivative_inequality_unconditional
    {f : ℂ → ℂ} {D : Set ℂ} {K : ℝ}
    (hf : IsIntrinsicallyKQuasiconformal f D K) :
    ∀ᵐ z ∂(MeasureTheory.volume.restrict D),
      ‖LiZhongQC.dz f z‖ + ‖LiZhongQC.dzbar f z‖ ≤
        K * (‖LiZhongQC.dz f z‖ - ‖LiZhongQC.dzbar f z‖) :=
  intrinsic_geometric_quasiconformal_derivative_inequality jordanBoundaryOrderComparison hf

end LowDimensionalTopology.Geometry.Quasiconformal
