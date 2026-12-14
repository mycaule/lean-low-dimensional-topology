/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Quasiconformal.IntrinsicQuadrilateral
public import LowDimensionalTopology.Geometry.Quasiconformal.JordanBoundaryOrderComparisonUnconditional

/-!
# Intrinsic quadrilateral models with positive boundary order proved

The actual winding-order comparison supplies the boundary input to the
existing presentation, rectangle and quasiconformal equivalences.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LowDimensionalTopology.Geometry.Quasiconformal

/-- The independently oriented bounded Jordan quadrilateral is equivalent
to its genuine conformal presentation. -/
theorem intrinsicQuadrilateral_iff_presented_unconditional
    {D : Set ℂ} {v : Fin 4 → LiZhongQC.ExtPlane} (hb : Bornology.IsBounded D) :
    IsIntrinsicQuadrilateral D v ↔ LiZhongQC.IsTopQuad D v :=
  intrinsicQuadrilateral_iff_presented jordanBoundaryOrderComparison hb

/-- Every actual intrinsic quadrilateral admits a conformal rectangle model
with its specified four boundary vertices. -/
theorem intrinsic_quadrilateral_rectangular_model_unconditional
    (Q : IntrinsicQuadrilateral) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      ∃ (f : ℂ → ℂ) (F : LiZhongQC.ExtPlane → LiZhongQC.ExtPlane),
        LiZhongQC.IsConformalOnto f Q.dom (LiZhongQC.rectangle a b) ∧
          LiZhongQC.IsHomeoExtension f Q.dom (LiZhongQC.rectangle a b) F ∧
            ∀ i, F (Q.vert i) = LiZhongQC.rectVert a b i :=
  intrinsic_quadrilateral_rectangular_model jordanBoundaryOrderComparison Q

/-- The actual intrinsic quadrilateral has positive conformal modulus. -/
theorem intrinsicQuadrilateralModulus_pos_unconditional
    (Q : IntrinsicQuadrilateral) : 0 < intrinsicQuadrilateralModulus Q :=
  intrinsicQuadrilateralModulus_pos jordanBoundaryOrderComparison Q

/-- The intrinsic geometric and analytic quasiconformal conditions agree
with the same distortion constant and original domains. -/
theorem intrinsic_geometric_iff_analytic_unconditional
    {f : ℂ → ℂ} {D : Set ℂ} {K : ℝ} :
    IsIntrinsicallyKQuasiconformal f D K ↔ IsAnalyticallyKQuasiconformal f D K :=
  intrinsic_geometric_iff_analytic jordanBoundaryOrderComparison

end LowDimensionalTopology.Geometry.Quasiconformal
