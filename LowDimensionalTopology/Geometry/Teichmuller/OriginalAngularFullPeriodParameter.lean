/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularSelectedFootCoordinates
public import LowDimensionalTopology.Geometry.Fuchsian.Displacement.EllipticFree.EllipticFreeSimpleHyperbolicBounds
public import LowDimensionalTopology.Geometry.Hyperbolic.Isometry.Products.CommutatorGeometry

/-! The original full cuff period in the prescribed positive diagonal
normalization is twice its logarithmic half parameter. Consequently the
book's angular coefficient is 2*pi/L, or pi/s in this matrix convention;
the collar width never replaces the complete original period. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian
local notation "Deck" => SL(2, ℝ)

/-- The given original full covering period has length exactly 2*s in
its SAME projective positive diagonal frame. No primitive replacement is used. -/
theorem originalCuff_full_length_eq_twice_log_parameter
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} (q : OriginalClosedGeodesic M)
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hAΓ : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s)) :
    q.length.toReal = 2 * s := by
  have hA := positive_normal_form_projectively_nontrivial A Q s hs hQA
  have ht := q.trace_sq_gt_four_of_actual_covers hp A hAΓ hA hcov
  have hDtr : Matrix.trace (hLogDilationSL s).val = 2 * Real.cosh s := by
    rw [Matrix.trace_fin_two]
    change Real.exp s + Real.exp (-s) = 2 * Real.cosh s
    rw [Real.cosh_eq]
    ring
  have htD : 4 < (Matrix.trace (hLogDilationSL s).val) ^ 2 := by
    rw [hDtr]
    have hc : 1 < Real.cosh s := Real.one_lt_cosh.mpr hs.ne'
    nlinarith
  have hD := realSLMobius_ne_one_of_trace_sq_gt_four (hLogDilationSL s) htD
  have hhalf := Real.sinh_injective (hLogDilationSL_sinh_half_translation s hs hD htD)
  have hconj : hTranslationLength (hSLIsometry A) =
      hTranslationLength (hSLIsometry (hLogDilationSL s)) := by
    rw [← hSL_translationLength_conjugation A Q,
      hSLIsometry_eq_of_realSLMobius_eq _ _ hQA]
  have hlen : q.length.toReal = hTranslationLength (hSLIsometry A) := by
    rw [q.length_eq_translationLength_of_covers hp A hAΓ ht hcov]
    exact ENNReal.toReal_ofReal (hHyperbolic_translationLength_pos A hA ht).le
  rw [hlen, hconj]
  linarith

/-- The exact coefficient in the original signed angular contract uses
L, equivalently pi/s for this diagonal matrix parameter. -/
theorem originalCuff_angular_coefficient_eq_pi_div_log_parameter
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} (q : OriginalClosedGeodesic M)
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hAΓ : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s)) :
    2 * Real.pi / q.length.toReal = Real.pi / s := by
  rw [originalCuff_full_length_eq_twice_log_parameter q hp A Q s hs hAΓ hcov hQA]
  field_simp

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
