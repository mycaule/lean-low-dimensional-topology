/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Hyperbolic.Isometry.CanonicalRegion.AxisPeriodPath

/-!
# Full-period connectors at exact distance from their original axis

The same actual positive-dilation interpolation used by `AxisPeriodPath`
keeps the exact native point-to-axis distance, rather than only membership in
one canonical strip. Commutation gives constant full-period displacement;
the genuine displacement formula and injectivity of cosh on nonnegative
axis distances give the metric equality. Axis membership is preserved too.
This stronger output permits arbitrarily thin original cuff-side loops.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Hyperbolic

/-- Every genuine full hyperbolic period has an actual connector keeping its
exact native distance to its same invariant axis. The connector also preserves
whether it lies on that axis. -/
theorem hHyperbolic_axis_distance_period_path
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hA : realSLMobius A ≠ 1) (ht : 4 < (Matrix.trace A.val) ^ 2) (u : ℍ) :
    ∃ γ : Path u (A • u),
      (∀ t, (hHyperbolicAxis A hA ht).pointDist (γ t) = (hHyperbolicAxis A hA ht).pointDist u) ∧
      (∀ t, γ t ∈ (hHyperbolicAxis A hA ht).carrier ↔ u ∈ (hHyperbolicAxis A hA ht).carrier) := by
  obtain ⟨s, k, hk, _hk1, hL, _hT, hact⟩ := hHyperbolicAxis_normalizer A hA ht
  let d (t : I) : ℝ := (1 - (t : ℝ)) + (t : ℝ) * k
  have hd (t : I) : 0 < d t := by
    dsimp only [d]
    have h0 := t.property.1
    have h1 := t.property.2
    by_cases hzero : (t : ℝ) = 0
    · simp [hzero]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr h1)
        (mul_pos (lt_of_le_of_ne h0 (Ne.symm hzero)) hk)
  let W (t : I) : ℍ := verticalDilationSL (d t) (hd t) • (s • u)
  have hW : Continuous W := by
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    change Continuous (fun t : I => ((W t : ℍ) : ℂ))
    simp only [W, verticalDilationSL_coe]
    dsimp only [d]
    fun_prop
  have hW0 : W 0 = s • u := by
    apply UpperHalfPlane.ext
    simp [W, verticalDilationSL_coe, d]
  have hW1 : W 1 = verticalDilationSL k hk • (s • u) := by
    apply UpperHalfPlane.ext
    simp [W, verticalDilationSL_coe, d]
  let γ : Path u (A • u) :=
    { toFun := fun t => s⁻¹ • W t
      continuous_toFun := (isometry_smul ℍ s⁻¹).continuous.comp hW
      source' := by rw [hW0, inv_smul_smul]
      target' := by rw [hW1, ← hact]; simp only [mul_smul, inv_smul_smul] }
  have hsγ (t : I) : s • γ t = W t := smul_inv_smul s (W t)
  have hdist (w : ℍ) : dist w (A • w) =
      dist (s • w) (verticalDilationSL k hk • (s • w)) := by
    rw [← hact]
    simp only [mul_smul, inv_smul_smul]
    exact ((isometry_smul ℍ s).dist_eq w (A • w)).symm
  have hcomm (t : I) : verticalDilationSL k hk • W t =
      verticalDilationSL (d t) (hd t) • (verticalDilationSL k hk • (s • u)) := by
    apply UpperHalfPlane.ext
    simp only [W, verticalDilationSL_coe]
    ring
  have hsame (t : I) : dist (γ t) (A • γ t) = dist u (A • u) := by
    rw [hdist, hsγ, hcomm]
    exact ((isometry_smul ℍ (verticalDilationSL (d t) (hd t))).dist_eq _ _).trans (hdist u).symm
  refine ⟨γ, ?_, ?_⟩
  · intro t
    have he := congrArg (fun r : ℝ => Real.sinh (r / 2)) (hsame t)
    rw [hyperbolic_half_displacement A hA ht, hyperbolic_half_displacement A hA ht] at he
    have hT : Real.sinh (hTranslationLength (hSLIsometry A) / 2) ≠ 0 := by
      apply ne_of_gt
      apply Real.sinh_pos_iff.mpr
      have hp := hHyperbolic_translationLength_pos A hA ht
      linarith
    exact Real.cosh_injOn ((hHyperbolicAxis A hA ht).pointDist_nonneg (γ t))
      ((hHyperbolicAxis A hA ht).pointDist_nonneg u) (mul_right_cancel₀ hT he)
  · intro t
    rw [hL]
    change (s • γ t).re = 0 ↔ (s • u).re = 0
    rw [hsγ, verticalDilationSL_re]
    exact mul_eq_zero.trans (or_iff_right (hd t).ne')

end LowDimensionalTopology.Geometry.Hyperbolic
