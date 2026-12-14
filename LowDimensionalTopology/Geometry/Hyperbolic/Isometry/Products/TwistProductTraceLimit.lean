/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Fuchsian.CanonicalRegion.PrimitiveCanonicalRegions
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Tactic.FinCases

/-! The leading trace of a finite product of unit-speed diagonal translations. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology

namespace LowDimensionalTopology.Geometry.Hyperbolic
open Fuchsian

/-- The expanding eigenspace projection of the positive diagonal subgroup. -/
def expandingDiagonalProjection : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]

/-- The actual ordered product with fixed transition matrices. Every diagonal
factor has hyperbolic translation distance equal to the absolute parameter. -/
def diagonalTwistWord (Cs : List (Matrix.SpecialLinearGroup (Fin 2) ℝ)) (t : ℝ) :
    Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  (Cs.map fun C => hLogDilationSL (t / 2) * C).prod

private theorem expandingProjection_sandwich (M : Matrix (Fin 2) (Fin 2) ℝ) :
    expandingDiagonalProjection * M * expandingDiagonalProjection =
      M 0 0 • expandingDiagonalProjection := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [expandingDiagonalProjection, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

private theorem trace_projection_product (M : Matrix (Fin 2) (Fin 2) ℝ)
    (Cs : List (Matrix (Fin 2) (Fin 2) ℝ)) :
    Matrix.trace (expandingDiagonalProjection * M *
      (Cs.map fun C => expandingDiagonalProjection * C).prod) =
      M 0 0 * (Cs.map fun C => C 0 0).prod := by
  induction Cs generalizing M with
  | nil => simp [expandingDiagonalProjection, Matrix.trace_fin_two, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  | cons C Cs ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [← mul_assoc, ← mul_assoc, expandingProjection_sandwich, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.trace_smul, ih]
    ring

/-- The leading trace is the product of the actual top-left transition
entries. It is nonzero as soon as every adjacent transition is transverse. -/
theorem trace_expanding_projection_product
    (Cs : List (Matrix.SpecialLinearGroup (Fin 2) ℝ)) (hne : Cs ≠ []) :
    Matrix.trace (Cs.map fun C => expandingDiagonalProjection * C.val).prod =
      (Cs.map fun C => C 0 0).prod := by
  cases Cs with
  | nil => exact (hne rfl).elim
  | cons C Cs =>
    simpa only [List.map_cons, List.prod_cons, List.map_map, Function.comp_def] using
      trace_projection_product C.val (Cs.map fun D => D.val)

private theorem smul_matrix_list_prod (s : ℝ) (Ms : List (Matrix (Fin 2) (Fin 2) ℝ)) :
    (Ms.map fun M => s • M).prod = s ^ Ms.length • Ms.prod := by
  induction Ms with
  | nil => simp
  | cons M Ms ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, ih]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_succ]
    congr 1
    ring

private theorem normalized_diagonal (t : ℝ) :
    Real.exp (-t / 2) • (hLogDilationSL (t / 2)).val =
      (!![1, 0; 0, Real.exp (-t)] : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j
  · change Real.exp (-t / 2) * Real.exp (t / 2) = 1
    rw [← Real.exp_add, show -t / 2 + t / 2 = 0 by ring, Real.exp_zero]
  · change Real.exp (-t / 2) * 0 = 0
    exact mul_zero _
  · change Real.exp (-t / 2) * 0 = 0
    exact mul_zero _
  · change Real.exp (-t / 2) * Real.exp (-(t / 2)) = Real.exp (-t)
    rw [← Real.exp_add]
    congr 1
    ring

/-- One genuinely unit-speed diagonal translation converges, after its
exponential normalization, to its rank-one expanding projection. -/
theorem tendsto_normalized_unitSpeed_diagonal :
    Tendsto (fun t : ℝ => Real.exp (-t / 2) • (hLogDilationSL (t / 2)).val)
      atTop (𝓝 expandingDiagonalProjection) := by
  have hExp : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  simp_rw [normalized_diagonal]
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  fin_cases i <;> fin_cases j
  · change Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1)
    exact tendsto_const_nhds
  · change Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 0)
    exact tendsto_const_nhds
  · change Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 0)
    exact tendsto_const_nhds
  · exact hExp

private theorem normalized_word_eq
    (Cs : List (Matrix.SpecialLinearGroup (Fin 2) ℝ)) (t : ℝ) :
    Real.exp (-(Cs.length : ℝ) * t / 2) • (diagonalTwistWord Cs t).val =
      (Cs.map fun C => (Real.exp (-t / 2) • (hLogDilationSL (t / 2)).val) * C.val).prod := by
  have hcoe : (diagonalTwistWord Cs t).val =
      (Cs.map fun C => (hLogDilationSL (t / 2)).val * C.val).prod := by
    simpa only [diagonalTwistWord, List.map_map, Function.comp_def,
      Matrix.SpecialLinearGroup.coeMonoidHom_apply, Matrix.SpecialLinearGroup.coe_mul] using
      (map_list_prod Matrix.SpecialLinearGroup.coeMonoidHom
        (Cs.map fun C => hLogDilationSL (t / 2) * C))
  have hexp : Real.exp (-(Cs.length : ℝ) * t / 2) = Real.exp (-t / 2) ^ Cs.length := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hcoe, hexp]
  have hm := smul_matrix_list_prod (Real.exp (-t / 2))
    (Cs.map fun C => (hLogDilationSL (t / 2)).val * C.val)
  simpa only [List.map_map, Function.comp_def, List.length_map, Matrix.smul_mul] using hm.symm

/-- The exponentially normalized trace converges to the product of all
transition top-left entries, without any unproved sign or positivity premise. -/
theorem tendsto_normalized_diagonalTwistWord_trace
    (Cs : List (Matrix.SpecialLinearGroup (Fin 2) ℝ)) (hne : Cs ≠ []) :
    Tendsto (fun t : ℝ => Real.exp (-(Cs.length : ℝ) * t / 2) *
      Matrix.trace (diagonalTwistWord Cs t).val) atTop
      (𝓝 (Cs.map fun C => C 0 0).prod) := by
  have hprod := tendsto_list_prod (f := fun C : Matrix.SpecialLinearGroup (Fin 2) ℝ =>
    fun t : ℝ => (Real.exp (-t / 2) • (hLogDilationSL (t / 2)).val) * C.val)
    Cs (fun C _ => tendsto_normalized_unitSpeed_diagonal.mul_const C.val)
  have hcont : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℝ => Matrix.trace M) := by
    simp only [Matrix.trace_fin_two]
    fun_prop
  have htrace := (hcont.tendsto _).comp hprod
  rw [trace_expanding_projection_product Cs hne] at htrace
  convert htrace using 1
  funext t
  dsimp only [Function.comp_def]
  rw [← normalized_word_eq, Matrix.trace_smul, smul_eq_mul]

end LowDimensionalTopology.Geometry.Hyperbolic
