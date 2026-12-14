module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter02.SurfaceMetricLength
public import LowDimensionalTopology.Geometry.Teichmuller.HubbardDecomposition

/-!
# Whole-surface Hubbard length and the actual quotient distance

This generic theorem is moved unchanged from the original Nielsen comparison
layer so construction of the first extension can reuse it without depending on
comparison of already-supplied extensions. It uses the same original-atlas
rectifiable curves and introduces no new distance or extension certificate.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LowDimensionalTopology.Geometry.Surfaces

open Set

/-- On the whole original surface, the prescribed BV infimum is the actual
hyperbolic quotient distance, using the same original-atlas curve lengths. -/
theorem HyperbolicSurfaceModel.hubbardPieceLengthInf_univ_eq_distance
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (P : HyperbolicSurfaceModel R) (x y : X) :
    Unproved.Teichmuller.hubbardPieceLengthInf P univ ⟨x, mem_univ x⟩ ⟨y, mem_univ y⟩ =
      ENNReal.ofReal (P.distance x y) := by
  rw [P.ofReal_distance_eq_iInf_rectifiableCurveLength]
  simp only [Unproved.Teichmuller.hubbardPieceLengthInf, mem_univ, forall_const,
    iInf_true, iInf_and]

end LowDimensionalTopology.Geometry.Surfaces
