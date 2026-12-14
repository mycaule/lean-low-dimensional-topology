/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Hyperbolic.Metric.HalfPlaneLorentzClock
public import LowDimensionalTopology.Geometry.Hyperbolic.Metric.PantsReturnReflectionClocks

/-! Returning clocks from the actual three signed mirror normals. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane InnerProductSpace
namespace LowDimensionalTopology.Geometry.Hyperbolic

/-- The ordinary seam foot and its oriented tangent, constructed from the
actual adjacent mirror normals. Only their genuine positive time is selected. -/
def pantsReturnMirrorFrame (n₀ n₁ : ℂ) (t₀ t₁ a : ℝ) (ha : 0 < a)
    (h₀ : ‖n₀‖ ^ 2 - t₀ ^ 2 = 1) (h₁ : ‖n₁‖ ^ 2 - t₁ ^ 2 = 1)
    (hpair : inner ℝ n₁ n₀ - t₁ * t₀ = Real.cosh a)
    (htime : 0 < t₁ - Real.cosh a * t₀) : HalfPlaneLorentzFrame := by
  have hs := Real.sinh_pos_iff.mpr ha
  have hn₀ : ‖n₀‖ ^ 2 = 1 + t₀ ^ 2 := by linarith
  have hn₁ : ‖n₁‖ ^ 2 = 1 + t₁ ^ 2 := by linarith
  have hi : inner ℝ n₁ n₀ = Real.cosh a + t₁ * t₀ := by linarith
  refine {
    point := ⟨((t₁ - Real.cosh a * t₀) / Real.sinh a,
      (Real.sinh a)⁻¹ • (n₁ - Real.cosh a • n₀)), div_pos htime hs, ?_⟩,
    normal := n₀, offset := t₀, unit := h₀, orthogonal := ?_ }
  · rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sub_sq_real, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right, hi, hn₀, hn₁]
    field_simp [hs.ne']
    nlinarith [Real.cosh_sq_sub_sinh_sq a]
  · change ((t₁ - Real.cosh a * t₀) / Real.sinh a) * t₀ -
      inner ℝ ((Real.sinh a)⁻¹ • (n₁ - Real.cosh a • n₀)) n₀ = 0
    rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hi, hn₀]
    field_simp [hs.ne']
    ring

variable (n₀ n₁ : ℂ) (t₀ t₁ a : ℝ) (ha : 0 < a)
  (h₀ : ‖n₀‖ ^ 2 - t₀ ^ 2 = 1) (h₁ : ‖n₁‖ ^ 2 - t₁ ^ 2 = 1)
  (hpair : inner ℝ n₁ n₀ - t₁ * t₀ = Real.cosh a)
  (htime : 0 < t₁ - Real.cosh a * t₀)
local notation "V" => pantsReturnMirrorFrame n₀ n₁ t₀ t₁ a ha h₀ h₁ hpair htime

/-- The actual third normal gives precisely the original seam-foot return
profile; no normalization of the original half-plane is assumed. -/
theorem pantsReturnMirrorFrame_normal_profile (N : HalfPlaneLine) (b c : ℝ)
    (hN₀ : inner ℝ N.incenterNormal n₀ - N.incenterOffset * t₀ = -Real.cosh b)
    (hN₁ : inner ℝ N.incenterNormal n₁ - N.incenterOffset * t₁ = Real.cosh c)
    (x : ℝ) : N.normalTimeAt ((V).clock x) = -pantsReturnProfile a b c x := by
  rw [(V).normalTimeAt_clock]
  have hA : (V).point.val.1 * N.incenterOffset - inner ℝ N.incenterNormal (V).point.val.2 =
      -(Real.cosh c + Real.cosh a * Real.cosh b) / Real.sinh a := by
    change ((t₁ - Real.cosh a * t₀) / Real.sinh a) * N.incenterOffset -
      inner ℝ N.incenterNormal ((Real.sinh a)⁻¹ • (n₁ - Real.cosh a • n₀)) = _
    rw [inner_smul_right, inner_sub_right, inner_smul_right]
    have hi₀ : inner ℝ N.incenterNormal n₀ = N.incenterOffset * t₀ - Real.cosh b := by linarith
    have hi₁ : inner ℝ N.incenterNormal n₁ = N.incenterOffset * t₁ + Real.cosh c := by linarith
    rw [hi₀, hi₁]
    field_simp [(Real.sinh_pos_iff.mpr ha).ne']
    ring
  have hB : (V).offset * N.incenterOffset - inner ℝ N.incenterNormal (V).normal = Real.cosh b := by
    change t₀ * N.incenterOffset - inner ℝ N.incenterNormal n₀ = _
    nlinarith
  rw [hA, hB, pantsReturnProfile_eq_cosh_sinh ha]
  ring

/-- The signed returning distance formula for arbitrary actual adjacent
mirrors and their actual third reflection. -/
theorem pantsReturnMirrorFrame_cosh_dist (N : HalfPlaneLine) (b c : ℝ)
    (hN₀ : inner ℝ N.incenterNormal n₀ - N.incenterOffset * t₀ = -Real.cosh b)
    (hN₁ : inner ℝ N.incenterNormal n₁ - N.incenterOffset * t₁ = Real.cosh c)
    (x y : ℝ) : Real.cosh (dist ((V).clock x) (N.reflection ((V).clock y))) =
      Real.cosh (x - y) + 2 * pantsReturnProfile a b c x * pantsReturnProfile a b c y := by
  have he := Fuchsian.triangleArea_reflection_cosh N ((V).clock x) ((V).clock y)
  rw [pantsReturnMirrorFrame_normal_profile n₀ n₁ t₀ t₁ a ha h₀ h₁ hpair htime N b c hN₀ hN₁,
    pantsReturnMirrorFrame_normal_profile n₀ n₁ t₀ t₁ a ha h₀ h₁ hpair htime N b c hN₀ hN₁,
    (V).clock_isometry.dist_eq, Real.dist_eq, Real.cosh_abs] at he
  nlinarith

/-- A common perpendicular to the two actual mirrors contains the entire
clock constructed from those same mirror normals. -/
theorem pantsReturnMirrorFrame_clock_mem (L : HalfPlaneLine)
    (hL₀ : inner ℝ L.incenterNormal n₀ - L.incenterOffset * t₀ = 0)
    (hL₁ : inner ℝ L.incenterNormal n₁ - L.incenterOffset * t₁ = 0)
    (x : ℝ) : (V).clock x ∈ L.carrier := by
  apply (L.normalTimeAt_eq_zero_iff _).mp
  rw [(V).normalTimeAt_clock]
  have hA : (V).point.val.1 * L.incenterOffset - inner ℝ L.incenterNormal (V).point.val.2 = 0 := by
    change ((t₁ - Real.cosh a * t₀) / Real.sinh a) * L.incenterOffset -
      inner ℝ L.incenterNormal ((Real.sinh a)⁻¹ • (n₁ - Real.cosh a • n₀)) = 0
    rw [inner_smul_right, inner_sub_right, inner_smul_right]
    have hi₀ : inner ℝ L.incenterNormal n₀ = L.incenterOffset * t₀ := by linarith
    have hi₁ : inner ℝ L.incenterNormal n₁ = L.incenterOffset * t₁ := by linarith
    rw [hi₀, hi₁]
    field_simp [(Real.sinh_pos_iff.mpr ha).ne']
    ring
  have hB : (V).offset * L.incenterOffset - inner ℝ L.incenterNormal (V).normal = 0 := by
    change t₀ * L.incenterOffset - inner ℝ L.incenterNormal n₀ = 0
    nlinarith
  rw [hA, hB]
  ring

end LowDimensionalTopology.Geometry.Hyperbolic
