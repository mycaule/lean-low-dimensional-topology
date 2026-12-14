/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNReferenceContainingGeodesic
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNReferenceExistence
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNoncompactGeodesicCircle
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ProjectedGeodesicIntrinsicMinimum

/-! # Repeated traversal obstructs a literal FN reference cuff

The original closed-geodesic record permits a smaller period than one. An
actual projected geodesic traversed twice still satisfies its full local
rectifiable minimum contract, but its period-circle map is not injective.
It therefore cannot be an equal cuff record of an original FN realization.
The source's simple single-traversal condition is mathematically necessary.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces

/-- Every actual nontrivial loop on a compact original hyperbolic surface
produces an original locally minimizing closed geodesic with half-period.
The full period-circle map is consequently noninjective. -/
theorem HyperbolicSurfaceModel.exists_original_closed_geodesic_with_half_period
    {X : Type} [TopologicalSpace X] [CompactSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (α : LiZhongQC.Loop X)
    (hα : ¬ IsNullHomotopicLoop α) :
    ∃ q : OriginalClosedGeodesic M,
      Function.Periodic q.curve (1 / 2 : ℝ) ∧
        ¬ Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) := by
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨_β, γ, T, hγ, hT, hperiod, _hpoint, _hhom, _hlength⟩ :=
    M.exists_closed_geodesic_of_not_null α hα
  let q : OriginalClosedGeodesic M :=
    { curve := fun t => M.halfPlaneCover (γ ((2 * T) * t))
      locallyMinimizing := by
        simpa only [zero_add] using
          M.original_locallyMinimizingArc_projected_affine_geodesic hγ 0 (2 * T)
            (mul_pos (by norm_num) hT)
      periodic := by
        intro t
        change M.halfPlaneCover (γ ((2 * T) * (t + 1))) =
          M.halfPlaneCover (γ ((2 * T) * t))
        rw [show (2 * T) * (t + 1) = ((2 * T) * t + T) + T by ring,
          hperiod, hperiod] }
  have hhalf : Function.Periodic q.curve (1 / 2 : ℝ) := by
    intro t
    change M.halfPlaneCover (γ ((2 * T) * (t + 1 / 2))) =
      M.halfPlaneCover (γ ((2 * T) * t))
    rw [show (2 * T) * (t + 1 / 2) = (2 * T) * t + T by ring, hperiod]
  refine ⟨q, hhalf, ?_⟩
  intro hinj
  have he : q.periodic.lift ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) =
      q.periodic.lift ((0 : ℝ) : AddCircle (1 : ℝ)) := by
    simpa only [Function.Periodic.lift_coe, zero_add] using hhalf 0
  have hzero : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    simpa only [AddCircle.coe_zero] using hinj he
  have hhalfZero : (1 / 2 : ℝ) = 0 :=
    (AddCircle.coe_eq_zero_iff_of_mem_Ico (by norm_num : (1 / 2 : ℝ) ∈ Ico 0 1)).mp hzero
  norm_num at hhalfZero

end LowDimensionalTopology.Geometry.Surfaces

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces

/-- On every original closed hyperbolic model of genus at least two there
is an actual geodesic record that cannot be a literal FN reference cuff.
This disproves the unrestricted all-geodesics reading while preserving
the proved source-correct simple-geodesic construction. -/
theorem exists_original_geodesic_without_reference_cuff
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    (M : HyperbolicSurfaceModel R.toRiemannSurface) :
    ∃ q : OriginalClosedGeodesic M,
      ¬ Unproved.Teichmuller.OriginalFNReferenceContainingGeodesic R g M q := by
  let := R.compactSpace
  obtain ⟨inc, ⟨D⟩⟩ := exists_original_fn_realization R hg hgenus M
  let j : Fin (3 * g - 3) := ⟨0, by omega⟩
  obtain ⟨q, _hhalf, hnoninjective⟩ :=
    M.exists_original_closed_geodesic_with_half_period (D.cuff j).toLoop
      (D.cuff j).not_isNullHomotopicLoop_general
  refine ⟨q, ?_⟩
  intro href
  exact hnoninjective ((originalFNReferenceContainingGeodesic_iff_simple R hg hgenus q).mp href)

end LowDimensionalTopology.Geometry.Teichmuller
