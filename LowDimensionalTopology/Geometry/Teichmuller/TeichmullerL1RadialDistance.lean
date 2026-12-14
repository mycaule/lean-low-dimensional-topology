module

public import LowDimensionalTopology.Geometry.Teichmuller.TeichmullerL1Parameters

/-!
# The actual full-log distance of the original L1 parameter from the basepoint

The source deformation formula and the proved factor-two normalization give
the precise distance of the same native parameter map from its original
basepoint. The zero parameter is included. This is a radial distance formula;
it does not assert pairwise distance preservation or straight-line uniqueness.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace

open Surfaces

universe u

/-- The actual native parameter has full-log distance
`log ((1 + ‖q‖₁) / (1 - ‖q‖₁))` from the unchanged original basepoint,
where the book norm is exactly `2 ∫ |q|`. -/
theorem l1ParameterMap_distance_basePoint
    {X : Type u} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (q : ↥(QuadraticL1.openUnitBall R)) :
    fromQCDistance R (basePoint R) (l1ParameterMap R hg hgenus q) =
      Real.log ((1 + QuadraticL1.bookNorm R q.val) /
        (1 - QuadraticL1.bookNorm R q.val)) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  let := R.t2Space
  let := R.connectedSpace
  let := R.compactSpace
  by_cases hq : q.val = 0
  · have hk : QuadraticL1.bookNorm R q.val = 0 := by
      let := QuadraticL1.normedAddCommGroup R
      rw [← QuadraticL1.norm_eq_bookNorm R q.val, hq, norm_zero]
    rw [l1ParameterMap_zero R hg hgenus q hq]
    change QCBookMetric.bookDistance (toSource R (basePoint R))
      (toSource R (basePoint R)) = _
    rw [QCBookMetric.bookDistance_eq_two_mul, LiZhongQC.s29_m_teichDistance_self, hk]
    norm_num
  · have hd := LiZhongQC.teichDistance_deformation hg (R.hasSourceGenus hgenus)
      LiZhongQC.isQCRS_refl (l1ParameterMap_deformation R hg hgenus q hq)
    change QCBookMetric.bookDistance (toSource R (basePoint R))
      (toSource R (l1ParameterMap R hg hgenus q)) = _
    rw [QCBookMetric.bookDistance_eq_two_mul]
    change 2 * LiZhongQC.teichDistance
      (LiZhongQC.TeichSpace.basePoint LiZhongQC.isQCRS_refl)
      (toSource R (l1ParameterMap R hg hgenus q)) = _
    rw [hd]
    ring

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
