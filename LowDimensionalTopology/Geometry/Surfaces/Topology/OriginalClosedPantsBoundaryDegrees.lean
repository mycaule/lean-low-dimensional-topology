/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Topology.OriginalClosedPantsBoundaryClocks
import all LowDimensionalTopology.Geometry.Surfaces.Topology.OriginalClosedPantsBoundaryClocks
public import LowDimensionalTopology.Geometry.Surfaces.Topology.PairOfPantsOuterPeripheral
import all LowDimensionalTopology.Geometry.Surfaces.Topology.PairOfPantsOuterPeripheral
public import LowDimensionalTopology.Geometry.Surfaces.Topology.PairOfPantsFundamentalGroup
import all LowDimensionalTopology.Geometry.Surfaces.Topology.PairOfPantsFundamentalGroup
public import LowDimensionalTopology.Geometry.Surfaces.Topology.PairOfPantsOpenCover
import all LowDimensionalTopology.Geometry.Surfaces.Topology.PairOfPantsOpenCover
public import LowDimensionalTopology.Geometry.Surfaces.Topology.ConvexAnnulusHomotopy
import all LowDimensionalTopology.Geometry.Surfaces.Topology.ConvexAnnulusHomotopy

/-! The complete original closed planar pants satisfies its genuine
three-boundary winding relation for every continuous map to the circle.
The proof uses the original geometric peripheral loops and annular radial
homotopies, not supplied boundary degrees or a homology certificate.
The credited vendored Tau Ceti and Google DeepMind circle-degree APIs
retain their original notices in the imported modules. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology ContinuousMap
open scoped unitInterval

namespace LowDimensionalTopology.Geometry.Surfaces

private theorem loop_degree_eq_of_homotopic_maps
    {X : Type*} [TopologicalSpace X] {f k : C(X, Circle)} (H : f.Homotopy k)
    {x : X} (γ : Path x x) :
    Circle.degree (γ.map f.continuous) = Circle.degree (γ.map k.continuous) := by
  apply Circle.degree_eq_of_homotopy _ _
    (H.toContinuousMap.comp ⟨fun st : I × I => (st.1, γ st.2), by fun_prop⟩)
  · intro t
    exact H.map_zero_left _
  · intro t
    exact H.map_one_left _
  · intro s
    change H (s, γ 0) = H (s, γ 1)
    rw [γ.source, γ.target]

private theorem loop_degree_of_circle_equiv
    {X : Type*} [TopologicalSpace X] (e : X ≃ₕ Circle) (f : C(X, Circle))
    {x : X} (γ : Path x x) (hγ : Circle.degree (γ.map e.toFun.continuous) = 1) :
    Circle.degree (γ.map f.continuous) = (f.comp e.invFun).circleDegree := by
  obtain ⟨H⟩ := e.left_inv
  have hh := loop_degree_eq_of_homotopic_maps
    ((Homotopy.refl f).comp H) γ
  have hmul := (f.comp e.invFun).degree_map_eq_circleDegree_mul
    (γ.map e.toFun.continuous)
  rw [hγ, mul_one] at hmul
  exact hh.symm.trans hmul

def pantsOpenToClosed : C(pantsPlanarRegion, pantsClosedPlanarRegion) :=
  ⟨fun z => ⟨z.val, pantsPlanarRegion_subset_closed z.property⟩, by fun_prop⟩

def pantsPatchToClosed (i : Fin 2) : C(pantsAnnularPatch i, pantsClosedPlanarRegion) :=
  pantsOpenToClosed.comp (ContinuousMap.subtypeVal _)

private theorem degree_radial_clock
    (f : C(pantsClosedPlanarRegion, Circle)) (i : Fin 3) :
    (f.comp ((pantsRadialClockHomotopy i).comp
      ⟨fun v : Circle => (0, v), by fun_prop⟩)).circleDegree =
      (f.comp (pantsBoundaryClock i)).circleDegree := by
  rw [circleDegree_def, circleDegree_def]
  apply Circle.degree_eq_of_homotopy _ _
    ⟨fun st => f (pantsRadialClockHomotopy i (st.1, Circle.expLoop st.2)), by fun_prop⟩
  · intro t
    rfl
  · intro t
    change f (pantsRadialClockHomotopy i (1, Circle.expLoop t)) =
      f (pantsBoundaryClock i (Circle.expLoop t))
    rw [pantsRadialClockHomotopy_one]
  · intro s
    change f (pantsRadialClockHomotopy i (s, Circle.expLoop 0)) =
      f (pantsRadialClockHomotopy i (s, Circle.expLoop 1))
    rw [Circle.expLoop.source, Circle.expLoop.target]

private theorem pantsPatch_degree_boundary
    (f : C(pantsClosedPlanarRegion, Circle)) (i : Fin 2) :
    ((f.comp (pantsPatchToClosed i)).comp
      (pantsAnnularPatchCircleHomotopyEquiv i).invFun).circleDegree =
      (f.comp (pantsBoundaryClock i.succ)).circleDegree := by
  have hh := degree_radial_clock f i.succ
  have heq : (pantsPatchToClosed i).comp
      (pantsAnnularPatchCircleHomotopyEquiv i).invFun =
      (pantsRadialClockHomotopy i.succ).comp
        ⟨fun v : Circle => (0, v), by fun_prop⟩ := by
    apply ContinuousMap.ext
    intro v
    apply Subtype.ext
    fin_cases i
    · change (-1 : ℂ) + ((3 : ℝ) / 4) • (v : ℂ) = _
      norm_num [pantsRadialClockHomotopy, pantsClockPoint]
    · change -((-1 : ℂ) + ((3 : ℝ) / 4) • (v : ℂ)) = _
      norm_num [pantsRadialClockHomotopy, pantsClockPoint]
      module
  simpa only [ContinuousMap.comp_assoc, heq] using hh

private theorem pantsOuter_degree_boundary
    (f : C(pantsClosedPlanarRegion, Circle)) :
    Circle.degree (pantsOuterBasedLoop.map (f.comp pantsOpenToClosed).continuous) =
      (f.comp (pantsBoundaryClock 0)).circleDegree := by
  let k := f.comp pantsOpenToClosed
  have hb := Circle.degree_symm_trans_trans (pantsOuterLoop.map k.continuous)
    (pantsOuterTopSpoke.map k.continuous).symm
  have hbase : Circle.degree (pantsOuterBasedLoop.map k.continuous) =
      Circle.degree (pantsOuterLoop.map k.continuous) := by
    simpa only [pantsOuterBasedLoop, Path.map_trans, Path.map_symm, Path.symm_symm] using hb
  have heq : f.comp ((pantsRadialClockHomotopy 0).comp
      ⟨fun v : Circle => (0, v), by fun_prop⟩) = k.comp pantsOuterCircle := by
    apply ContinuousMap.ext
    intro v
    apply congrArg f
    apply Subtype.ext
    norm_num [pantsRadialClockHomotopy, pantsClockPoint, pantsOpenToClosed, pantsOuterCircle]
  have hr := degree_radial_clock f 0
  rw [heq, circleDegree_def] at hr
  exact hbase.trans hr

/-- For every actual continuous circle-valued map on the entire closed
planar pants, its original outer clock degree is the sum of the two
original inner clock degrees. No degree or orientation data is assumed. -/
theorem pantsClosed_boundary_degree_relation
    (f : C(pantsClosedPlanarRegion, Circle)) :
    (f.comp (pantsBoundaryClock 0)).circleDegree =
      (f.comp (pantsBoundaryClock 1)).circleDegree +
        (f.comp (pantsBoundaryClock 2)).circleDegree := by
  let k := f.comp pantsOpenToClosed
  have hl := loop_degree_of_circle_equiv (pantsAnnularPatchCircleHomotopyEquiv 0)
    (f.comp (pantsPatchToClosed 0)) pantsLeftPatchPeripheralLoop
    pantsPatchPeripheralLoops_degree_one.1
  have hr := loop_degree_of_circle_equiv (pantsAnnularPatchCircleHomotopyEquiv 1)
    (f.comp (pantsPatchToClosed 1)) pantsRightPatchPeripheralLoop
    pantsPatchPeripheralLoops_degree_one.2
  rw [pantsPatch_degree_boundary] at hl hr
  have hcomp := Circle.degree_eq_of_homotopic (pantsPeripheralLoops_compose_outer.map k)
  rw [Path.map_trans, Circle.degree_trans] at hcomp
  change Circle.degree (pantsLeftBasedLoop.map k.continuous) = _ at hl
  change Circle.degree (pantsRightBasedLoop.map k.continuous) = _ at hr
  rw [hl, hr, pantsOuter_degree_boundary] at hcomp
  exact hcomp.symm

end LowDimensionalTopology.Geometry.Surfaces
