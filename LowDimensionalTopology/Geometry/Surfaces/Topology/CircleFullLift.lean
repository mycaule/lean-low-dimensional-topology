/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Topology.SimpleCircleLiftIntersectionCount
public import LowDimensionalTopology.Geometry.DiscreteGroups.Action.EquivariantPath
public import LowDimensionalTopology.External.TauCeti.Topology.Circle.Degree

/-! Extending the given unit-interval lift of a circle without changing its clock. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped unitInterval

namespace LowDimensionalTopology.Geometry.Surfaces
open DiscreteGroups.Action

/-- A given lift extends with its actual period, while retaining every point
of the specified compact original path. -/
theorem exists_full_equivariant_circle_lift
    {G Y X : Type*} [Group G] [TopologicalSpace Y] [MulAction G Y]
    [ContinuousConstSMul G Y] [TopologicalSpace X]
    (p : Y → X) (hp : ∀ (D : G) y, p (D • y) = p y)
    (c : C(Circle, X)) (F : C(I, Y))
    (hF : ∀ t, p (F t) = c (Circle.expLoop t))
    (b : G) (hend : F 1 = b • F 0) :
    ∃ H : ℝ → Y, Continuous H ∧ (∀ t, H (t + 1) = b • H t) ∧
      (∀ t, p (H t) = c (Circle.exp (2 * Real.pi * t))) ∧
      ∀ t : I, H t = F t := by
  let δ : Path (F 0) (b • F 0) := ⟨F, rfl, hend⟩
  let H := equivariantPathExtension b δ
  have hper := equivariantPathExtension_add_one b δ
  have hunit (t : I) : H t = F t := equivariantPathExtension_unitInterval b δ t
  refine ⟨H, continuous_equivariantPathExtension b δ, hper, ?_, hunit⟩
  intro t
  let n : ℤ := ⌊t⌋
  let u : ℝ := t - n
  have hu : u ∈ Icc (0 : ℝ) 1 := by
    dsimp only [u, n]
    exact ⟨sub_nonneg.mpr (Int.floor_le t), by linarith [Int.lt_floor_add_one t]⟩
  have hHu : H t = b ^ n • H u := by
    rw [circleLift_integer_equivariance b H hper]
    congr 1
    dsimp only [u]
    ring
  rw [hHu, hp, ← show (⟨u, hu⟩ : I).val = u from rfl, hunit, hF, Circle.expLoop_apply]
  congr 1
  apply Circle.exp_eq_exp.mpr
  refine ⟨-n, ?_⟩
  dsimp only [u]
  push_cast
  ring

end LowDimensionalTopology.Geometry.Surfaces
