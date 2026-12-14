module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSimpleCuffLiftDisjointness
public import LowDimensionalTopology.External.LiZhongQC.Ch08.S30_ModularGroupDiscontinuity

/-! Actual ordered crossing data for the full original deck period. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

/-- One full actual period based away from the cut, with all crossing
clocks, their exact deck matrices, and genuine cyclic axis separation. -/
structure NativeCrossingPeriodData
    {X : Type} [TopologicalSpace X] (p : ℍ → X)
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ))
    (Z : Set X) (b : LiZhongQC.Loop X) (T : ℝ) (n : ℕ) where
  deck : Matrix.SpecialLinearGroup (Fin 2) ℝ
  deck_mem : deck ∈ Γ
  covers : LiZhongQC.Covers p deck b
  period_pos : 0 < T
  clock : ℝ → ℍ
  geodesic : IsHGeodesicParam clock
  equivariance : ∀ t : ℝ, clock (t + T) = deck • clock t
  base_off : p (clock 0) ∉ Z
  times : Fin n ↪o ℝ
  bounds : ∀ i, 0 < times i ∧ times i < T
  exhaustive : ∀ t ∈ Icc (0 : ℝ) T, p (clock t) ∈ Z ↔ ∃ i, times i = t
  normalizer : Fin n → Matrix.SpecialLinearGroup (Fin 2) ℝ
  normalizer_mem : ∀ i, normalizer i ∈ Γ
  crossing : ∀ i, clock (times i) ∈ range (fun r : ℝ => normalizer i • imaginaryAxisParam r)
  trace : ∀ i, p '' range (fun r : ℝ => normalizer i • imaginaryAxisParam r) = Z
  pairwise_disjoint : Pairwise (fun i j =>
    ((HalfPlaneLine.vertical 0).realGLMap
      (Matrix.SpecialLinearGroup.mapGL ℝ (normalizer i))).HDisjoint
    ((HalfPlaneLine.vertical 0).realGLMap
      (Matrix.SpecialLinearGroup.mapGL ℝ (normalizer j))))
  closing_disjoint : ∀ i j,
    ((HalfPlaneLine.vertical 0).realGLMap
      (Matrix.SpecialLinearGroup.mapGL ℝ (normalizer i))).HDisjoint
    (((HalfPlaneLine.vertical 0).realGLMap
      (Matrix.SpecialLinearGroup.mapGL ℝ (normalizer j))).realGLMap
        (Matrix.SpecialLinearGroup.mapGL ℝ deck))

end LowDimensionalTopology.Geometry.Surfaces
