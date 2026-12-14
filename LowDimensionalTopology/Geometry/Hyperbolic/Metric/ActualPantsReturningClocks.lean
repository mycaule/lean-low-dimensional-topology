/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Hyperbolic.Metric.PantsReturnSignedMirrorFrame
public import LowDimensionalTopology.Geometry.Hyperbolic.Metric.CompleteClockOnLine
public import LowDimensionalTopology.Geometry.Hyperbolic.Metric.PantsReturnDistanceBounds
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.CommonPerpendicularInvariance
public import Mathlib.Tactic.LinearCombination

/-! Actual returning clocks from the three original mirror lines, with their
original ordinary seam feet and either orientation of each signed normal. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane InnerProductSpace
namespace LowDimensionalTopology.Geometry.Hyperbolic
open Fuchsian

private theorem point_eq_of_orthogonal_membership (S L : HalfPlaneLine) (p z : ℍ)
    (hp : S.OrthogonalAt L p) (hzS : z ∈ S.carrier) (hzL : z ∈ L.carrier) : z = p := by
  have he := S.pointDist_eq_dist_of_perpendicular L p z hp hzL
  rw [show S.pointDist z = 0 from Metric.infDist_zero_of_mem hzS] at he
  exact dist_eq_zero.mp he.symm

/-- Actual two-mirror normals construct the returning cuff clocks. The three
signs orient normal equations only; they never replace the original lines,
feet, or reflection. The entire reflected line is an actual deck word image. -/
theorem exists_actual_pants_returning_clocks
    (S₀ S₁ N L : HalfPlaneLine) (p q : ℍ) (a b c ε₀ ε₁ εN : ℝ)
    (hp : S₀.OrthogonalAt L p) (hq : S₁.OrthogonalAt L q)
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hε₀ : ε₀ ^ 2 = 1) (hε₁ : ε₁ ^ 2 = 1) (hεN : εN ^ 2 = 1)
    (hpair : ε₁ * ε₀ * S₁.normalPairing S₀ = Real.cosh a)
    (hN₀ : εN * ε₀ * N.normalPairing S₀ = -Real.cosh b)
    (hN₁ : εN * ε₁ * N.normalPairing S₁ = Real.cosh c)
    (htime : 0 < ε₁ * S₁.incenterOffset - Real.cosh a * (ε₀ * S₀.incenterOffset)) :
    ∃ α : ℝ → ℍ, IsHGeodesicParam α ∧ range α = L.carrier ∧ α 0 = p ∧ α a = q ∧
      IsHGeodesicParam (N.reflection ∘ α) ∧
      range (N.reflection ∘ α) = (reflectionProductSL N S₀ • · : ℍ → ℍ) '' L.carrier ∧
      (∀ x y : ℝ, Real.cosh (dist (α x) (N.reflection (α y))) = Real.cosh (x - y) +
        2 * pantsReturnProfile a b c x * pantsReturnProfile a b c y) ∧
      (∀ x y : ℝ, pantsReturnDistanceModel a b c x y ≤ dist (α x) (N.reflection (α y))) ∧
      (∀ ε : ℝ, 0 < ε → ε ≤ a → ∀ x y : ℝ,
        dist (α x) (N.reflection (α y)) ≤ pantsReturnDistanceModel a b c x y + pantsReturnDistanceError ε) := by
  let n₀ := ε₀ • S₀.incenterNormal
  let n₁ := ε₁ • S₁.incenterNormal
  let t₀ := ε₀ * S₀.incenterOffset
  let t₁ := ε₁ * S₁.incenterOffset
  have hu₀ : ‖n₀‖ ^ 2 - t₀ ^ 2 = 1 := by
    dsimp only [n₀, t₀]
    rw [norm_smul, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, hε₀, one_mul, one_mul]
    exact S₀.incenterNormal_lorentz_unit
  have hu₁ : ‖n₁‖ ^ 2 - t₁ ^ 2 = 1 := by
    dsimp only [n₁, t₁]
    rw [norm_smul, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, hε₁, one_mul, one_mul]
    exact S₁.incenterNormal_lorentz_unit
  have hpa : inner ℝ n₁ n₀ - t₁ * t₀ = Real.cosh a := by
    dsimp only [n₀, n₁, t₀, t₁]
    rw [real_inner_smul_left, inner_smul_right]
    calc
      _ = ε₁ * ε₀ * S₁.normalPairing S₀ := by unfold HalfPlaneLine.normalPairing; ring
      _ = _ := hpair
  let V := pantsReturnMirrorFrame n₀ n₁ t₀ t₁ a ha hu₀ hu₁ hpa htime
  let α := V.clock
  have hmem (x : ℝ) : α x ∈ L.carrier := by
    apply pantsReturnMirrorFrame_clock_mem n₀ n₁ t₀ t₁ a ha hu₀ hu₁ hpa htime L
    · have hh := S₀.normalPairing_orthogonal L p hp
      rw [S₀.normalPairing_comm] at hh
      dsimp only [n₀, t₀]
      rw [inner_smul_right]
      unfold HalfPlaneLine.normalPairing at hh
      linear_combination ε₀ * hh
    · have hh := S₁.normalPairing_orthogonal L q hq
      rw [S₁.normalPairing_comm] at hh
      dsimp only [n₁, t₁]
      rw [inner_smul_right]
      unfold HalfPlaneLine.normalPairing at hh
      linear_combination ε₁ * hh
  have hα := L.isHGeodesicParam_of_isometry α V.clock_isometry hmem
  have hrange := L.range_eq_of_isometry α V.clock_isometry hmem
  have hstart : α 0 = p := by
    apply point_eq_of_orthogonal_membership S₀ L p _ hp _ (hmem 0)
    apply (S₀.normalTimeAt_eq_zero_iff _).mp
    have hh := pantsReturnMirrorFrame_first_foot n₀ n₁ t₀ t₁ a ha hu₀ hu₁ hpa htime
    have hne : ε₀ ≠ 0 := by intro he; simp only [he, zero_pow (by norm_num : 2 ≠ 0)] at hε₀; norm_num at hε₀
    dsimp only [n₀, t₀] at hh
    rw [real_inner_smul_left] at hh
    have he : ε₀ * S₀.normalTimeAt (α 0) = 0 := by
      unfold HalfPlaneLine.normalTimeAt
      change ε₀ * (halfPlaneKleinHeight (V.clock 0) * S₀.incenterOffset -
        inner ℝ S₀.incenterNormal (halfPlanePointSpatial (V.clock 0))) = 0
      nlinarith
    exact (mul_eq_zero.mp he).resolve_left hne
  have hend : α a = q := by
    apply point_eq_of_orthogonal_membership S₁ L q _ hq _ (hmem a)
    apply (S₁.normalTimeAt_eq_zero_iff _).mp
    have hh := pantsReturnMirrorFrame_second_foot n₀ n₁ t₀ t₁ a ha hu₀ hu₁ hpa htime
    have hne : ε₁ ≠ 0 := by intro he; simp only [he, zero_pow (by norm_num : 2 ≠ 0)] at hε₁; norm_num at hε₁
    dsimp only [n₁, t₁] at hh
    rw [real_inner_smul_left] at hh
    have he : ε₁ * S₁.normalTimeAt (α a) = 0 := by
      unfold HalfPlaneLine.normalTimeAt
      change ε₁ * (halfPlaneKleinHeight (V.clock a) * S₁.incenterOffset -
        inner ℝ S₁.incenterNormal (halfPlanePointSpatial (V.clock a))) = 0
      nlinarith
    exact (mul_eq_zero.mp he).resolve_left hne
  have hprofile₀ : inner ℝ N.incenterNormal n₀ - N.incenterOffset * t₀ = -εN * Real.cosh b := by
    dsimp only [n₀, t₀]
    rw [inner_smul_right]
    calc
      _ = εN ^ 2 * (ε₀ * N.normalPairing S₀) := by rw [hεN]; unfold HalfPlaneLine.normalPairing; ring
      _ = εN * (εN * ε₀ * N.normalPairing S₀) := by ring
      _ = _ := by rw [hN₀]; ring
  have hprofile₁ : inner ℝ N.incenterNormal n₁ - N.incenterOffset * t₁ = εN * Real.cosh c := by
    dsimp only [n₁, t₁]
    rw [inner_smul_right]
    calc
      _ = εN ^ 2 * (ε₁ * N.normalPairing S₁) := by rw [hεN]; unfold HalfPlaneLine.normalPairing; ring
      _ = εN * (εN * ε₁ * N.normalPairing S₁) := by ring
      _ = _ := by rw [hN₁]
  have hcosh (x y : ℝ) := pantsReturnMirrorFrame_cosh_dist_signed n₀ n₁ t₀ t₁ a ha hu₀ hu₁ hpa htime
    N b c εN hεN hprofile₀ hprofile₁ x y
  have hβrange : range (N.reflection ∘ α) = (reflectionProductSL N S₀ • · : ℍ → ℍ) '' L.carrier := by
    calc
      _ = N.reflection '' L.carrier := by rw [range_comp, hrange]
      _ = N.reflection '' (S₀.reflection '' L.carrier) := by
        rw [S₀.reflection_image_of_orthogonalAt L p hp]
      _ = _ := by
        rw [image_image]
        congr 1
        funext z
        exact (reflectionProductSL_action N S₀ z).symm
  have hβ : IsHGeodesicParam (N.reflection ∘ α) := by
    refine ⟨N.reflection_isometry.comp hα.1, ?_⟩
    rw [range_comp, hrange]
    cases N with
    | vertical u =>
      obtain ⟨J, hJ⟩ := realGL_image_hLine (verticalReflectionMatrix u) L
      exact hJ.symm ▸ J.isHLine
    | circle c r hr =>
      obtain ⟨J, hJ⟩ := realGL_image_hLine (circleReflectionMatrix c r hr) L
      exact hJ.symm ▸ J.isHLine
  refine ⟨α, hα, hrange, hstart, hend, hβ, hβrange, hcosh, ?_, ?_⟩
  · intro x y
    exact pantsReturnDistanceModel_le ha hb hc dist_nonneg (hcosh x y)
  · intro ε hε hεa x y
    exact pantsReturnDistance_le_model_add_error hε hεa hb hc (hcosh x y)

end LowDimensionalTopology.Geometry.Hyperbolic
