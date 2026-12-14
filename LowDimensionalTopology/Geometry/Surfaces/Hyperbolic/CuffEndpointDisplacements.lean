/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Hyperbolic.Metric.CanonicalBandTwistDistanceLowerBound
public import LowDimensionalTopology.Geometry.Teichmuller.AngularCuffStripAvoidance

/-! Both endpoint displacements across one cuff gap are controlled by the two actual lengths. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Hyperbolic
open Fuchsian


local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

/-- A right-angle detour in the hyperbolic plane costs at most two. -/
theorem HalfPlaneLine.dist_orthogonalFoot_add_le (L : HalfPlaneLine)
    (y x : ℍ) (hx : x ∈ L.carrier) :
    dist y (L.orthogonalFoot y) + dist (L.orthogonalFoot y) x ≤ dist y x + 2 := by
  obtain ⟨M, hy, h⟩ := L.orthogonalFoot_perpendicular y
  have h₁ (a : ℝ) : Real.exp a ≤ 2 * Real.cosh a := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-a)]
  have h₂ : Real.cosh (dist y x) ≤ Real.exp (dist y x) := by
    rw [Real.cosh_eq]
    linarith [Real.exp_le_exp.mpr (neg_le_self (dist_nonneg (x := y) (y := x)))]
  have h₃ : 4 ≤ Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.add_one_le_exp 1]
  rw [← Real.exp_le_exp, Real.exp_add, Real.exp_add]
  apply (mul_le_mul (h₁ _) (h₁ _) (Real.exp_pos _).le
    (mul_nonneg (by norm_num) (Real.cosh_pos _).le)).trans
  have h₄ := mul_le_mul h₂ h₃ (by norm_num) (Real.exp_pos _).le
  rw [L.orthogonal_cosh_dist M _ y x h hy hx] at h₄
  linarith

/-- Compare the two cross-gap distances by projecting the far endpoints
onto the first lift. The error sees only the width of their projections. -/
theorem HalfPlaneLine.endpoint_displacements_le (L : HalfPlaneLine)
    (x y x' y' : ℍ) (hx : x ∈ L.carrier) (hx' : x' ∈ L.carrier)
    (a : ℝ) (ha : dist (L.orthogonalFoot y) (L.orthogonalFoot y') ≤ a) :
    dist x x' + dist y y' ≤ dist x y + dist x' y' + 2 * a + 4 := by
  have h := L.dist_orthogonalFoot_add_le y x hx
  have h' := L.dist_orthogonalFoot_add_le y' x' hx'
  let p := L.orthogonalFoot y
  let q := L.orthogonalFoot y'
  have hx₂ := dist_triangle4 x p q x'
  have hy₂ := dist_triangle4 y p q y'
  rw [dist_comm x p] at hx₂
  rw [dist_comm q y'] at hy₂
  rw [dist_comm y x] at h
  rw [dist_comm y' x'] at h'
  linarith

open Teichmuller.AngularTwist

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    {p : ℍ → X} {Γ : Subgroup Deck}
    (hp : LiZhongQC.IsUniformization Γ p)
    (s : ℝ) (hs : 0 < s)
    (hf : ∀ z ∈ hCanonicalRegion (hLogDilationSL s),
      ∀ w ∈ hCanonicalRegion (hLogDilationSL s),
        p z = p w ↔ ∃ k : ℤ, w = hLogDilationSL (k * s) • z)

include hp hs hf in
set_option backward.isDefEq.respectTransparency false in
/-- Uniform estimate for any two pairs of endpoints on two distinct lifts
of the same cuff of length twice the canonical parameter. -/
theorem cuff_gap_displacements_le
    (A B : Deck) (hA : A ∈ Γ)
    (htrace : p '' range (stripClock B) = p '' (HalfPlaneLine.vertical 0).carrier)
    (hdis : ((HalfPlaneLine.vertical 0).realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ A)).HDisjoint
      ((HalfPlaneLine.vertical 0).realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ B)))
    (u v u' v' : ℝ) :
    |u - u'| + |v - v'| ≤
      dist (stripClock A u) (stripClock B v) + dist (stripClock A u') (stripClock B v') +
        4 * s + 4 := by
  let L := HalfPlaneLine.vertical 0
  let M := L.realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ B)
  let N := M.realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ A⁻¹)
  have hN : L.HDisjoint N := by
    refine HalfPlaneLine.hDisjoint_normalized_vertical _ _ A ?_ hdis
    rw [← translated_imaginaryAxisParam_range, ← range_comp]
    change range (fun r : ℝ => A⁻¹ • (A • imaginaryAxisParam r)) = _
    simp only [inv_smul_smul, imaginaryAxisParam_range]
  have hav : Disjoint N.carrier (hCanonicalRegion (hLogDilationSL s)) := by
    rw [HalfPlaneLine.realGLMap_carrier, ← translated_imaginaryAxisParam_range]
    apply normalized_cuff_line_avoids_canonicalRegion hp s hf A B hA htrace
    have hd := hdis.2.2
    rw [← translated_imaginaryAxisParam_range, ← translated_imaginaryAxisParam_range] at hd
    exact hd
  have hpoint (t : ℝ) : A⁻¹ • stripClock B t ∈ N.carrier := by
    rw [HalfPlaneLine.realGLMap_carrier, ← translated_imaginaryAxisParam_range]
    exact mem_image_of_mem _ (mem_range_self t)
  have hbase (t : ℝ) : A⁻¹ • stripClock A t ∈ L.carrier := by
    rw [stripClock, inv_smul_smul, ← imaginaryAxisParam_range]
    exact mem_range_self t
  have hh := L.endpoint_displacements_le _ (A⁻¹ • stripClock B v) _ (A⁻¹ • stripClock B v')
    (hbase u) (hbase u') (2 * s)
    (by
      rw [verticalAxis_orthogonalFoot_eq, verticalAxis_orthogonalFoot_eq,
        verticalAxisProjectionCoordinate_foot, verticalAxisProjectionCoordinate_foot,
        imaginaryAxisParam_isHGeodesicParam.1.dist_eq]
      exact N.verticalAxisProjectionCoordinate_diameter_le_of_canonicalBand_avoidance
        hN s hs hav _ _ (hpoint v) (hpoint v'))
  simp only [(isometry_smul ℍ A⁻¹).dist_eq, (stripClock_isHGeodesicParam A).1.dist_eq,
    (stripClock_isHGeodesicParam B).1.dist_eq, Real.dist_eq] at hh
  linarith

end LowDimensionalTopology.Geometry.Hyperbolic
