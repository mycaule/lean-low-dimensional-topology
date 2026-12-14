/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Hyperbolic.Isometry.Products.HyperbolicProducts
public import LowDimensionalTopology.Geometry.Hyperbolic.Geodesic.VerticalCommonPerpendicularFoot
public import LowDimensionalTopology.Geometry.Teichmuller.LogHeightTwistAnalytic

/-!
# The actual common-perpendicular foot as a matrix parameter

The book's positive height is obtained from the actual axis and actual
orthogonality.  It equals `sqrt (-B₀₁ / B₁₀)` for every nonzero scalar raw
representative of the same hyperbolic transformation.  No continuity or
analyticity of the selected feet is an input to the parameter theorem.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped UpperHalfPlane Topology

namespace LowDimensionalTopology.Geometry.Teichmuller

open Hyperbolic Mobius

/-- A hyperbolic transformation whose actual axis is a finite semicircle
has nonzero lower-left entry and the exact endpoint-product entry ratio. -/
theorem hyperbolic_circle_axis_entry_ratio
    (B : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (ht : 4 < (Matrix.trace B.val) ^ 2) (c r : ℝ) (hr : 0 < r)
    (haxis : ∀ z ∈ (HalfPlaneLine.circle c r hr).idealEndpoints,
      (realSLMobius B).val z = z) :
    B 1 0 ≠ 0 ∧ c ^ 2 - r ^ 2 = -B 0 1 / B 1 0 := by
  have hd := hSL_axis_reflection_decomposition B (.circle c r hr) haxis
  have hb : B 0 1 = B 1 0 * (r ^ 2 - c ^ 2) := by
    simpa [hAxisReflectionCoefficient, HalfPlaneLine.reflectionMatrix,
      circleReflectionMatrix] using
      congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 0 1) hd
  have hdiff : B 1 1 - B 0 0 = -2 * c * B 1 0 := by
    have h₀ := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 0 0) hd
    have h₁ := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 1 1) hd
    simp [hAxisReflectionCoefficient, HalfPlaneLine.reflectionMatrix,
      circleReflectionMatrix] at h₀ h₁
    linarith
  have hne : B 1 0 ≠ 0 := by
    intro hzero
    have hbzero : B 0 1 = 0 := by simpa [hzero] using hb
    have heq : B 1 1 = B 0 0 := sub_eq_zero.mp (by simpa [hzero] using hdiff)
    have hdet := B.property
    simp only [Matrix.det_fin_two, hbzero, hzero, mul_zero, sub_zero, heq] at hdet
    rw [Matrix.trace_fin_two, heq] at ht
    nlinarith only [hdet, ht]
  refine ⟨hne, (eq_div_iff hne).mpr ?_⟩
  nlinarith only [hb]

/-- The matrix entry ratio does not depend on the nonzero scalar used for
an actual projective representative. -/
theorem negative_offDiagonal_ratio_smul
    (B : Matrix (Fin 2) (Fin 2) ℝ) (q : ℝ) (hq : q ≠ 0) :
    -(q • B) 0 1 / (q • B) 1 0 = -B 0 1 / B 1 0 := by
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [← mul_neg, mul_div_mul_left _ _ hq]

/-- A genuine common-perpendicular foot on the imaginary axis gives the
positive matrix-entry branch, including positivity and denominator
nonvanishing, for the same raw representative of the other actual axis. -/
theorem vertical_commonFoot_height_eq_raw_matrix
    (B : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (ht : 4 < (Matrix.trace B.val) ^ 2) (c r : ℝ) (hr : 0 < r)
    (haxis : ∀ z ∈ (HalfPlaneLine.circle c r hr).idealEndpoints,
      (realSLMobius B).val z = z)
    (q : ℝ) (hq : q ≠ 0) (N : HalfPlaneLine) (p : ℍ)
    (hp : (HalfPlaneLine.vertical 0).OrthogonalAt N p)
    (horth : (HalfPlaneLine.circle c r hr).Orthogonal N) :
    (q • B.val) 1 0 ≠ 0 ∧ 0 < -(q • B.val) 0 1 / (q • B.val) 1 0 ∧
      p.im = Real.sqrt (-(q • B.val) 0 1 / (q • B.val) 1 0) := by
  obtain ⟨hden, hratio⟩ := hyperbolic_circle_axis_entry_ratio B ht c r hr haxis
  have hs := vertical_common_perpendicular_foot_im_sq c r hr N p hp horth
  have hraw : -(q • B.val) 0 1 / (q • B.val) 1 0 = c ^ 2 - r ^ 2 := by
    rw [negative_offDiagonal_ratio_smul _ q hq, hratio]
  refine ⟨mul_ne_zero hq hden, ?_, ?_⟩
  · rw [hraw, ← hs]
    exact sq_pos_of_pos p.im_pos
  · rw [hraw]
    exact vertical_common_perpendicular_foot_im c r hr N p hp horth

/-- The same formula uses the genuine hyperbolic axis directly.  Its
finite semicircle form is a conclusion of the actual common-perpendicular
geometry and its distinction from the imaginary axis. -/
theorem vertical_commonFoot_height_eq_raw_actual_axis
    (B : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hB : realSLMobius B ≠ 1) (ht : 4 < (Matrix.trace B.val) ^ 2)
    (q : ℝ) (hq : q ≠ 0) (N : HalfPlaneLine) (p : ℍ)
    (hp : (HalfPlaneLine.vertical 0).OrthogonalAt N p)
    (horth : (hHyperbolicAxis B hB ht).Orthogonal N)
    (hne : hHyperbolicAxis B hB ht ≠ HalfPlaneLine.vertical 0) :
    (q • B.val) 1 0 ≠ 0 ∧ 0 < -(q • B.val) 0 1 / (q • B.val) 1 0 ∧
      p.im = Real.sqrt (-(q • B.val) 0 1 / (q • B.val) 1 0) := by
  cases haxis : hHyperbolicAxis B hB ht with
  | vertical d =>
    rw [haxis] at horth
    have h₀ := ((HalfPlaneLine.vertical 0).orthogonal_iff_coefficients N).mp ⟨p, hp⟩
    have hd := ((HalfPlaneLine.vertical d).orthogonal_iff_coefficients N).mp horth
    cases N with
    | vertical e => exact h₀.elim
    | circle e r hr =>
      change (0 : ℝ) = e at h₀
      change d = e at hd
      exact (hne (haxis.trans (congrArg HalfPlaneLine.vertical (hd.trans h₀.symm)))).elim
  | circle c r hr =>
    have hfix : ∀ z ∈ (HalfPlaneLine.circle c r hr).idealEndpoints,
        (realSLMobius B).val z = z := by
      intro z hz
      rw [← haxis, hHyperbolicAxis_idealEndpoints] at hz
      exact hz
    rw [haxis] at horth
    exact vertical_commonFoot_height_eq_raw_matrix B ht c r hr hfix q hq N p hp horth

/-- An arbitrary chosen family of actual feet is analytic whenever its
actual positive entry-ratio formula comes from analytic raw entries.
The equality is required only on a neighborhood of the base parameter. -/
theorem analyticAt_actual_commonFoot_height_of_raw_entries {n : ℕ}
    {A : (Fin n → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    {p : (Fin n → ℝ) → ℍ} {v : Fin n → ℝ}
    (hA : ∀ i j, AnalyticAt ℝ (fun x => A x i j) v)
    (hgeometry : ∀ᶠ x in 𝓝 v,
      ∃ (B : Matrix.SpecialLinearGroup (Fin 2) ℝ) (c r : ℝ) (hr : 0 < r)
        (q : ℝ) (N : HalfPlaneLine),
        4 < (Matrix.trace B.val) ^ 2 ∧ q ≠ 0 ∧ A x = q • B.val ∧
        (∀ z ∈ (HalfPlaneLine.circle c r hr).idealEndpoints, (realSLMobius B).val z = z) ∧
        (HalfPlaneLine.vertical 0).OrthogonalAt N (p x) ∧
        (HalfPlaneLine.circle c r hr).Orthogonal N) :
    AnalyticAt ℝ (fun x => (p x).im) v := by
  have hformula : ∀ᶠ x in 𝓝 v,
      A x 1 0 ≠ 0 ∧ 0 < -A x 0 1 / A x 1 0 ∧
        (p x).im = Real.sqrt (-A x 0 1 / A x 1 0) := by
    filter_upwards [hgeometry] with x hx
    obtain ⟨B, c, r, hr, q, N, ht, hq, hraw, haxis, hp, horth⟩ := hx
    rw [hraw]
    exact vertical_commonFoot_height_eq_raw_matrix B ht c r hr haxis q hq N (p x) hp horth
  have hbase := hformula.self_of_nhds
  have hratio : AnalyticAt ℝ (fun x => -A x 0 1 / A x 1 0) v :=
    (hA 0 1).neg.div (hA 1 0) hbase.1
  have hsqrt : AnalyticAt ℝ (fun x => Real.sqrt (-A x 0 1 / A x 1 0)) v :=
    (hratio.contDiffAt.sqrt hbase.2.1.ne').analyticAt
  exact hsqrt.congr (hformula.mono fun _ hx => hx.2.2.symm)

/-- Actual normalized common-perpendicular feet depend analytically on
analytic raw matrix entries.  The feet and axes may be arbitrarily chosen;
their analyticity and their finite endpoint descriptions are conclusions. -/
theorem analyticAt_actual_normalized_commonFoot_height {n : ℕ}
    {A : (Fin n → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    {p : (Fin n → ℝ) → ℍ} {v : Fin n → ℝ}
    (hA : ∀ i j, AnalyticAt ℝ (fun x => A x i j) v)
    (hgeometry : ∀ᶠ x in 𝓝 v,
      ∃ (B : Matrix.SpecialLinearGroup (Fin 2) ℝ)
        (hB : realSLMobius B ≠ 1) (ht : 4 < (Matrix.trace B.val) ^ 2)
        (q : ℝ) (N : HalfPlaneLine),
        q ≠ 0 ∧ A x = q • B.val ∧
        (HalfPlaneLine.vertical 0).OrthogonalAt N (p x) ∧
        (hHyperbolicAxis B hB ht).Orthogonal N ∧
        hHyperbolicAxis B hB ht ≠ HalfPlaneLine.vertical 0) :
    AnalyticAt ℝ (fun x => (p x).im) v := by
  have hformula : ∀ᶠ x in 𝓝 v,
      A x 1 0 ≠ 0 ∧ 0 < -A x 0 1 / A x 1 0 ∧
        (p x).im = Real.sqrt (-A x 0 1 / A x 1 0) := by
    filter_upwards [hgeometry] with x hx
    obtain ⟨B, hB, ht, q, N, hq, hraw, hp, horth, hne⟩ := hx
    rw [hraw]
    exact vertical_commonFoot_height_eq_raw_actual_axis B hB ht q hq N (p x) hp horth hne
  have hbase := hformula.self_of_nhds
  have hratio : AnalyticAt ℝ (fun x => -A x 0 1 / A x 1 0) v :=
    (hA 0 1).neg.div (hA 1 0) hbase.1
  have hsqrt : AnalyticAt ℝ (fun x => Real.sqrt (-A x 0 1 / A x 1 0)) v :=
    (hratio.contDiffAt.sqrt hbase.2.1.ne').analyticAt
  exact hsqrt.congr (hformula.mono fun _ hx => hx.2.2.symm)

end LowDimensionalTopology.Geometry.Teichmuller
