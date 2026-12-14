/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalClosedGeodesicTraceUniqueness
public import LowDimensionalTopology.Geometry.Fuchsian.Action.SourceHalfPlaneGroup
public import LowDimensionalTopology.Geometry.Fuchsian.Collar.HyperbolicCollarSeparation
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius Fuchsian

/-- Disjoint projected complete axes in one original hyperbolic covering
are genuinely ultraparallel. The actual original discrete group excludes a
shared ideal endpoint, as well as the already excluded interior intersection. -/
theorem HyperbolicSurfaceModel.axes_hDisjoint_of_disjoint_projected_images
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R)
    (A B : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hAdeck : ∀ w : ℍ, M.halfPlaneCover (A • w) = M.halfPlaneCover w)
    (hBdeck : ∀ w : ℍ, M.halfPlaneCover (B • w) = M.halfPlaneCover w)
    (hA : realSLMobius A ≠ 1) (hB : realSLMobius B ≠ 1)
    (htA : 4 < (Matrix.trace A.val) ^ 2) (htB : 4 < (Matrix.trace B.val) ^ 2)
    (hd : Disjoint
      (M.halfPlaneCover '' (hHyperbolicAxis A hA htA).carrier)
      (M.halfPlaneCover '' (hHyperbolicAxis B hB htB).carrier)) :
    (hHyperbolicAxis A hA htA).HDisjoint (hHyperbolicAxis B hB htB) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.t2Space
  obtain ⟨Γ, hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  let F := sourceHalfPlaneFuchsianGroup (LiZhongQC.utm_x2_isFuchsian hp)
  have hAΓ : realSLMobius A ∈ Γ.map realSLMobius :=
    Subgroup.mem_map.mpr ⟨A, (hΓ A).mpr hAdeck, rfl⟩
  have hBΓ : realSLMobius B ∈ Γ.map realSLMobius :=
    Subgroup.mem_map.mpr ⟨B, (hΓ B).mpr hBdeck, rfl⟩
  have hcar : Disjoint (hHyperbolicAxis A hA htA).carrier (hHyperbolicAxis B hB htB).carrier := by
    apply Set.disjoint_left.mpr
    intro w hwA hwB
    exact Set.disjoint_left.mp hd ⟨w, hwA, rfl⟩ ⟨w, hwB, rfl⟩
  have hne : hHyperbolicAxis A hA htA ≠ hHyperbolicAxis B hB htB := by
    intro he
    obtain ⟨w, _v, hw, _hv, _hne⟩ := (hHyperbolicAxis A hA htA).exists_two_points
    exact Set.disjoint_left.mp hcar hw (he ▸ hw)
  refine ⟨hne, Set.disjoint_left.mpr ?_, hcar⟩
  intro p hpA hpB
  exact hne (discrete_realSL_hyperbolic_axes_eq_of_shared_endpoint _ F.discrete
    A B hAΓ hBΓ hA hB htA htB p hpA hpB)

/-- Distinct full frontier components on the original surface have
ultraparallel full covering axes, for the specified actual whole periods. -/
theorem OriginalClosedGeodesic.axes_hDisjoint_of_distinct_frontier_components
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q r : OriginalClosedGeodesic M)
    (K : Set X) (x y : X)
    (hq : range q.curve = connectedComponentIn (frontier K) x)
    (hr : range r.curve = connectedComponentIn (frontier K) y)
    (hne : range q.curve ≠ range r.curve)
    (A B : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hAdeck : ∀ w : ℍ, M.halfPlaneCover (A • w) = M.halfPlaneCover w)
    (hBdeck : ∀ w : ℍ, M.halfPlaneCover (B • w) = M.halfPlaneCover w)
    (hA : realSLMobius A ≠ 1) (hB : realSLMobius B ≠ 1)
    (htA : 4 < (Matrix.trace A.val) ^ 2) (htB : 4 < (Matrix.trace B.val) ^ 2)
    (hcovA : LiZhongQC.Covers M.halfPlaneCover A q.toLoop)
    (hcovB : LiZhongQC.Covers M.halfPlaneCover B r.toLoop) :
    (hHyperbolicAxis A hA htA).HDisjoint (hHyperbolicAxis B hB htB) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.t2Space
  obtain ⟨Γ, hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  have hqAxis := q.trace_eq_axis_image_of_covers hp A ((hΓ A).mpr hAdeck) hA htA hcovA
  have hrAxis := r.trace_eq_axis_image_of_covers hp B ((hΓ B).mpr hBdeck) hB htB hcovB
  apply M.axes_hDisjoint_of_disjoint_projected_images A B hAdeck hBdeck hA hB htA htB
  rw [← hqAxis, ← hrAxis]
  apply Set.disjoint_left.mpr
  intro w hwq hwr
  have he : range q.curve = range r.curve := by
    rw [hq, hr]
    exact (connectedComponentIn_eq (hq ▸ hwq)).trans (connectedComponentIn_eq (hr ▸ hwr)).symm
  exact hne he

end LowDimensionalTopology.Geometry.Surfaces
