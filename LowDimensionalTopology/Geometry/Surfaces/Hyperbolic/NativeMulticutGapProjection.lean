module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.NativeMulticutGapPieces
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicCutLiftConvexity

/-! The actual crossing-gap chamber is the selected lift of its same
original ambient complementary component, with an explicit original seed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces.NativeMulticutCrossingPeriodData
open Hyperbolic

variable {ι : Type*} {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    {Z : ι → Set X} {reference : ι → Matrix.SpecialLinearGroup (Fin 2) ℝ}
    {b : LiZhongQC.Loop X} {T : ℝ} {n : ℕ}

def gapSeed (d : NativeMulticutCrossingPeriodData M.halfPlaneCover Γ Z reference b T n) (i : Fin n) :
    M.halfPlaneCover ⁻¹' d.gapPiece i :=
  ⟨d.clock (d.gapMiddle i), mem_connectedComponentIn (d.gap i _ (d.gapMiddle_mem i))⟩

theorem liftedGapPiece_eq_component_preimage_gapPiece
    (d : NativeMulticutCrossingPeriodData M.halfPlaneCover Γ Z reference b T n) (i : Fin n) :
    d.liftedGapPiece i =
      connectedComponentIn (M.halfPlaneCover ⁻¹' d.gapPiece i) (d.gapSeed i).val := by
  exact (connectedComponentIn_preimage_connectedComponentIn M.halfPlaneCover
    M.halfPlaneCover_covering.continuous (⋃ j, Z j)ᶜ
    (M.halfPlaneCover (d.clock (d.gapMiddle i))) (d.clock (d.gapMiddle i)) (d.gapSeed i).property).symm

end LowDimensionalTopology.Geometry.Surfaces.NativeMulticutCrossingPeriodData
