/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.FrontierProjectionBarrier
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.HyperbolicReflectionPencils
public import LowDimensionalTopology.Geometry.Hyperbolic.Trigonometry.TriangleCongruence
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularOriginalChamberSupports
public import LowDimensionalTopology.Geometry.Fuchsian.TriangleGroup.DiscreteTriangleArea

/-! Ordered coordinates for two mirrors and transport of the signed half-space test. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Hyperbolic
open Fuchsian

open scoped MatrixGroups


theorem HalfPlaneLine.reflect_smul (R : HalfPlaneLine) (g : GL (Fin 2) ℝ) (x : ℍ) :
    (R.realGLMap g).reflection (g • x) = g • R.reflection x := by
  rw [← R.reflection_realGL_conjugation, inv_smul_smul]

theorem HalfPlaneLine.normalTimeAt_mul_realGL (R : HalfPlaneLine)
    (g : GL (Fin 2) ℝ) (x y : ℍ) :
    (R.realGLMap g).normalTimeAt (g • x) * (R.realGLMap g).normalTimeAt (g • y) =
      R.normalTimeAt x * R.normalTimeAt y := by
  have h := triangleArea_reflection_cosh (R.realGLMap g) (g • x) (g • y)
  rw [R.reflect_smul, (realGL_isometry g).dist_eq, (realGL_isometry g).dist_eq,
    triangleArea_reflection_cosh] at h
  linarith

local notation "O₁" => HalfPlaneLine.vertical 0

private theorem orthogonal_mirror_eq_circle (R K : HalfPlaneLine)
    (g : GL (Fin 2) ℝ) (hK : K.realGLMap g = O₁)
    {p : ℍ} (hp : R.OrthogonalAt K p)
    {r : ℝ} (hr : 0 < r) (hn : ‖((g • p : ℍ) : ℂ)‖ = r) :
    R.realGLMap g = .circle 0 r hr := by
  have h := R.orthogonalAt_isometry_image K (R.realGLMap g) (K.realGLMap g)
    _ (realGL_isometry g) (R.realGLMap_carrier g).symm (K.realGLMap_carrier g).symm hp
  rw [hK] at h
  obtain ⟨s,hs,he⟩ := (R.realGLMap g).orthogonal_vertical_zero ⟨_, h⟩
  have hm := h.1
  rw [he] at hm
  change ‖((g • p : ℍ) : ℂ) - ((0 : ℝ) : ℂ)‖ = s at hm
  simp only [Complex.ofReal_zero, sub_zero, hn] at hm
  subst s
  exact he

/-- In coordinates starting at the first foot and going towards the
second one, the two reflection circles are ordered by increasing radius. -/
theorem ordered_mirror_coordinates (R S K : HalfPlaneLine)
    {p q : ℍ} (hp : R.OrthogonalAt K p) (hq : S.OrthogonalAt K q) (hpq : p ≠ q) :
    ∃ (g : GL (Fin 2) ℝ) (k : ℝ) (hk : 1 < k),
      0 < g.val.det ∧ K.realGLMap g = O₁ ∧
      R.realGLMap g = .circle 0 1 zero_lt_one ∧
      S.realGLMap g = .circle 0 k (zero_lt_one.trans hk) := by
  obtain ⟨s,k,hk,hp',hq'⟩ := exists_sl2_normalized_pair p q hpq
  let g := Matrix.SpecialLinearGroup.mapGL ℝ s
  change g • p = _ at hp'
  change g • q = _ at hq'
  have hK : K.realGLMap g = O₁ := by
    apply HalfPlaneLine.eq_of_two_points _ _ ((realGL_isometry g).injective.ne hpq)
      ((K.realGLMap_mem_carrier ..).mpr hp.2.1) ((K.realGLMap_mem_carrier ..).mpr hq.2.1)
    · rw [hp']; rfl
    · rw [hq']; rfl
  have hdet : 0 < g.val.det := by
    change 0 < s.val.det
    rw [s.property]
    exact zero_lt_one
  refine ⟨g,k,hk,hdet,hK,orthogonal_mirror_eq_circle R K g hK hp _ ?_,
    orthogonal_mirror_eq_circle S K g hK hq _ ?_⟩
  · rw [hp']
    exact Complex.norm_I
  · rw [hq']
    rw [Complex.norm_def]
    simp [metricProbe, Complex.normSq_apply, Real.sqrt_mul_self (zero_lt_one.trans hk).le]

theorem ordered_mirror_shift (R S : HalfPlaneLine)
    (g : GL (Fin 2) ℝ) {k : ℝ} (hk : 1 < k)
    (hR : R.realGLMap g = .circle 0 1 zero_lt_one)
    (hS : S.realGLMap g = .circle 0 k (zero_lt_one.trans hk)) (z : ℍ) :
    hLogDilationSL (Real.log k) • (g • z) = g • S.reflection (R.reflection z) := by
  have hk' := zero_lt_one.trans hk
  rw [← S.reflect_smul, ← R.reflect_smul, hR, hS, logDilation_smul_eq_verticalDilation]
  have he : Real.exp (2 * Real.log k) = k ^ 2 := by rw [two_mul, Real.exp_add,
    Real.exp_log hk', sq]
  simp only [he]
  have h := congrFun (dilation_reflection_factor (k ^ 2) 1 (by positivity) zero_lt_one) (g • z)
  simpa only [Real.sqrt_sq hk'.le, mul_one, Function.comp_apply] using h

theorem ordered_mirror_barrier_sign (R S : HalfPlaneLine)
    (g : GL (Fin 2) ℝ) {k : ℝ} (hk : 1 < k)
    (hR : R.realGLMap g = .circle 0 1 zero_lt_one)
    (hS : S.realGLMap g = .circle 0 k (zero_lt_one.trans hk))
    {p q : ℍ} (hp : p ∈ R.carrier) (hq : q ∈ S.carrier)
    (y : ℍ) (hlt : verticalAxisProjectionCoordinate (g • y) <
      verticalAxisProjectionCoordinate (g • S.reflection (R.reflection p))) :
    0 < R.normalTimeAt q * R.normalTimeAt (S.reflection y) := by
  have hn (N : HalfPlaneLine) {r : ℝ} {hr : 0 < r}
      (he : N.realGLMap g = .circle 0 r hr) {x : ℍ} (hx : x ∈ N.carrier) :
      ‖((g • x : ℍ) : ℂ)‖ = r := by
    have h := (N.realGLMap_mem_carrier g x).mpr hx
    rw [he] at h
    change ‖((g • x : ℍ) : ℂ) - ((0 : ℝ) : ℂ)‖ = r at h
    simpa only [Complex.ofReal_zero, sub_zero] using h
  have hsh := ordered_mirror_shift R S g hk hR hS (R.reflection (S.reflection y))
  rw [R.reflection_involutive, S.reflection_involutive] at hsh
  rw [← hsh, ← ordered_mirror_shift R S g hk hR hS p,
    verticalAxisProjectionCoordinate_logDilation, verticalAxisProjectionCoordinate_logDilation,
    add_lt_add_iff_left, verticalAxisProjectionCoordinate, verticalAxisProjectionCoordinate,
    hn R hR hp, ← R.reflect_smul, hR, unitCircle_reflection_norm, Real.log_inv, Real.log_one] at hlt
  have ht := Real.one_lt_exp_iff.mpr (neg_neg_iff_pos.mp hlt)
  rw [Real.exp_log (norm_coe_halfPlane_pos _)] at ht
  rw [← R.normalTimeAt_mul_realGL g, hR]
  exact mul_pos_of_neg_of_neg
    (circle_normalTimeAt_neg_of_lt_norm _ _ _ _ (by
      rw [Complex.ofReal_zero, sub_zero, hn S hS hq]
      exact hk))
    (circle_normalTimeAt_neg_of_lt_norm _ _ _ _ (by
      simpa only [Complex.ofReal_zero, sub_zero] using ht))

end LowDimensionalTopology.Geometry.Hyperbolic
