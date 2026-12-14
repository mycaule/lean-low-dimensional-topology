/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Topology.PairOfPantsModel
public import LowDimensionalTopology.External.PaperLib.Topology.Circle.MapDegree

/-! Complex conjugation of the actual standard closed pants preserves all
three literal boundary labels and reverses each original boundary clock.
The circle degree interface is the already vendored Google DeepMind
formal-papers MapDegree API, with its retained Apache 2.0 attribution. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ComplexConjugate

namespace LowDimensionalTopology.Geometry.Surfaces

@[simp]
theorem conj_mem_pantsClosedPlanarRegion (z : ℂ) :
    conj z ∈ pantsClosedPlanarRegion ↔ z ∈ pantsClosedPlanarRegion := by
  simp only [pantsClosedPlanarRegion, mem_ofPred_eq, Complex.norm_conj]
  rw [show conj z + 1 = conj (z + 1) by simp,
    show conj z - 1 = conj (z - 1) by simp, Complex.norm_conj, Complex.norm_conj]

@[simp]
theorem conj_mem_pantsPlanarRegion (z : ℂ) :
    conj z ∈ pantsPlanarRegion ↔ z ∈ pantsPlanarRegion := by
  simp only [pantsPlanarRegion, mem_ofPred_eq, Complex.norm_conj]
  rw [show conj z + 1 = conj (z + 1) by simp,
    show conj z - 1 = conj (z - 1) by simp, Complex.norm_conj, Complex.norm_conj]

@[simp]
theorem conj_mem_pantsModelBoundaryCircle (i : Fin 3) (z : ℂ) :
    conj z ∈ pantsModelBoundaryCircle i ↔ z ∈ pantsModelBoundaryCircle i := by
  fin_cases i
  · change ‖conj z‖ = 2 ↔ ‖z‖ = 2
    rw [Complex.norm_conj]
  · change ‖conj z + 1‖ = (1 : ℝ) / 2 ↔ ‖z + 1‖ = (1 : ℝ) / 2
    rw [show conj z + 1 = conj (z + 1) by simp, Complex.norm_conj]
  · change ‖conj z - 1‖ = (1 : ℝ) / 2 ↔ ‖z - 1‖ = (1 : ℝ) / 2
    rw [show conj z - 1 = conj (z - 1) by simp, Complex.norm_conj]

/-- The actual label-preserving reflection of the closed planar pants. -/
def pantsClosedPlanarReflection : pantsClosedPlanarRegion ≃ₜ pantsClosedPlanarRegion :=
  Complex.conjCLE.toHomeomorph.subtype (fun z => (conj_mem_pantsClosedPlanarRegion z).symm)

@[simp]
theorem pantsClosedPlanarReflection_apply (z : pantsClosedPlanarRegion) :
    (pantsClosedPlanarReflection z).val = conj z.val := rfl

@[simp]
theorem pantsClosedPlanarReflection_boundary (i : Fin 3) (z : pantsClosedPlanarRegion) :
    (pantsClosedPlanarReflection z).val ∈ pantsModelBoundaryCircle i ↔
      z.val ∈ pantsModelBoundaryCircle i := conj_mem_pantsModelBoundaryCircle i z.val

/-- The same literal reflection on the whole open pants interior. -/
def pantsPlanarReflection : pantsPlanarRegion ≃ₜ pantsPlanarRegion :=
  Complex.conjCLE.toHomeomorph.subtype (fun z => (conj_mem_pantsPlanarRegion z).symm)

@[simp]
theorem pantsPlanarReflection_apply (z : pantsPlanarRegion) :
    (pantsPlanarReflection z).val = conj z.val := rfl

/-- Reflection in the original outer clock based on the imaginary axis,
and in the two original inner clocks based on the real axis. -/
def pantsReflectionCircleMap (i : Fin 3) : Circle ≃ₜ Circle :=
  if i = 0 then Circle.conjHomeomorph.trans (Homeomorph.mulLeft (-1 : Circle))
  else Circle.conjHomeomorph

@[simp]
theorem pantsReflectionCircleMap_zero (v : Circle) :
    (pantsReflectionCircleMap 0 v : ℂ) = -conj (v : ℂ) := by
  change (-1 : ℂ) * (Circle.conjHomeomorph v : ℂ) = -conj (v : ℂ)
  rw [Circle.coe_conjHomeomorph_apply, neg_one_mul]

theorem pantsReflectionCircleMap_ne_zero (i : Fin 3) (hi : i ≠ 0) (v : Circle) :
    (pantsReflectionCircleMap i v : ℂ) = conj (v : ℂ) := by
  simp only [pantsReflectionCircleMap, ite_eq_right hi]
  exact Circle.coe_conjHomeomorph_apply v

/-- Each of the three literal clock changes has degree minus one. -/
theorem pantsReflectionCircleMap_orientation (i : Fin 3) :
    Homeomorph.circleOrientationHom (pantsReflectionCircleMap i) = -1 := by
  by_cases hi : i = 0
  · subst i
    apply Units.ext
    rw [Homeomorph.val_circleOrientationHom]
    have he : (pantsReflectionCircleMap 0 : C(Circle, Circle)) =
        -(Circle.conjHomeomorph : C(Circle, Circle)) := by
      ext v
      change (pantsReflectionCircleMap 0 v : ℂ) = -(Circle.conjHomeomorph v : ℂ)
      rw [pantsReflectionCircleMap_zero, Circle.coe_conjHomeomorph_apply]
    rw [he, ContinuousMap.circleDegree_neg, ContinuousMap.circleDegree_conjHomeomorph]
    rfl
  · simp [pantsReflectionCircleMap, hi]

/-- The actual outer clock intertwines the closed-pants reflection. -/
theorem pantsReflectionCircleMap_outer (v : Circle) :
    conj (2 * (Complex.I * (v : ℂ))) = 2 * (Complex.I * (pantsReflectionCircleMap 0 v : ℂ)) := by
  rw [pantsReflectionCircleMap_zero]
  simp only [map_mul, map_ofNat, Complex.conj_I]
  ring

/-- The actual left inner clock intertwines the same reflection. -/
theorem pantsReflectionCircleMap_left (v : Circle) :
    conj (-1 + (1 / 2 : ℂ) * (v : ℂ)) = -1 + (1 / 2 : ℂ) * (pantsReflectionCircleMap 1 v : ℂ) := by
  rw [pantsReflectionCircleMap_ne_zero 1 (by decide)]
  norm_num [map_add, map_neg, map_one, map_mul, map_ofNat]

/-- The actual right inner clock intertwines the same reflection. -/
theorem pantsReflectionCircleMap_right (v : Circle) :
    conj (1 - (1 / 2 : ℂ) * (v : ℂ)) = 1 - (1 / 2 : ℂ) * (pantsReflectionCircleMap 2 v : ℂ) := by
  rw [pantsReflectionCircleMap_ne_zero 2 (by decide)]
  norm_num [map_sub, map_one, map_mul, map_ofNat]

end LowDimensionalTopology.Geometry.Surfaces
