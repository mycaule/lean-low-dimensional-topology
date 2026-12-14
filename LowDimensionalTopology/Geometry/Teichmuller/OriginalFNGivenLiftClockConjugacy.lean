/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNFixedWordConjugacy
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularFullPeriodParameter

/-! Positive normalized scaling of the GIVEN covering comparison preserves
the actual full oriented cuff generator. The comparison is not adjusted by
an independently chosen deck transformation. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Mobius LiZhongQC Fuchsian

/-- The same given normalized comparison acts by positive scaling, so it
conjugates the same actual positive full clocks with equal parameters. -/
theorem given_lift_conjugacy_of_normalized_scaling
    (A B Q T V : Matrix.SpecialLinearGroup (Fin 2) ℝ) (s t d : ℝ)
    (hsame : s = t)
    (hQ : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))
    (hT : realSLMobius (T * B * T⁻¹) = realSLMobius (hLogDilationSL t))
    (hV : ∀ z : ℍ, (((T * V * Q⁻¹) • z : ℍ) : ℂ) = (Real.exp d : ℂ) * z) :
    realSLMobius (V * A * V⁻¹) = realSLMobius B := by
  subst t
  let C := T * V * Q⁻¹
  have hcomm : realSLMobius (C * hLogDilationSL s) = realSLMobius (hLogDilationSL s * C) := by
    apply realSLMobius_ext_action
    intro z
    apply UpperHalfPlane.ext
    have hscale (w : ℍ) : ((C • w : ℍ) : ℂ) = (Real.exp d : ℂ) * w := hV w
    rw [mul_smul C (hLogDilationSL s) z, mul_smul (hLogDilationSL s) C z]
    rw [hscale, hLogDilationSL_coe, hLogDilationSL_coe, hscale]
    ring
  have hnorm : realSLMobius (C * (Q * A * Q⁻¹) * C⁻¹) =
      realSLMobius (T * B * T⁻¹) := by
    simp only [map_mul, map_inv] at hQ hT hcomm ⊢
    rw [hQ, hT]
    calc
      _ = realSLMobius (hLogDilationSL s) * realSLMobius C * (realSLMobius C)⁻¹ := by rw [hcomm]
      _ = _ := by group
  have hC : C * (Q * A * Q⁻¹) * C⁻¹ = T * (V * A * V⁻¹) * T⁻¹ := by
    dsimp only [C]
    group
  rw [hC] at hnorm
  have h := congrArg (fun F => (realSLMobius T)⁻¹ * F * realSLMobius T) hnorm
  simpa only [map_mul, map_inv, mul_assoc, inv_mul_cancel_left, inv_mul_cancel_right, inv_mul_cancel, mul_one] using h

/-- Equal actual FULL original BV lengths determine equality of the
positive clock parameters; the SAME given lift then simultaneously retains
the literal cuff generator. No simplicity or primitive replacement is used. -/
theorem originalCuff_given_lift_conjugacy_of_normalized_scaling
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : ClosedRiemannSurface X} {S : ClosedRiemannSurface Y}
    {M : HyperbolicSurfaceModel R.toRiemannSurface}
    {N : HyperbolicSurfaceModel S.toRiemannSurface}
    (q : OriginalClosedGeodesic M) (r : OriginalClosedGeodesic N)
    {Γ Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ M.halfPlaneCover)
    (hp' : let := S.toRiemannAtlas.toChartedSpace; IsUniformization Δ N.halfPlaneCover)
    (A B Q T V : Matrix.SpecialLinearGroup (Fin 2) ℝ) (s t d : ℝ)
    (hs : 0 < s) (ht : 0 < t) (hA : A ∈ Γ) (hB : B ∈ Δ)
    (hcovA : Covers M.halfPlaneCover A q.toLoop)
    (hcovB : Covers N.halfPlaneCover B r.toLoop)
    (hQ : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))
    (hT : realSLMobius (T * B * T⁻¹) = realSLMobius (hLogDilationSL t))
    (hlen : q.length = r.length)
    (hV : ∀ z : ℍ, (((T * V * Q⁻¹) • z : ℍ) : ℂ) = (Real.exp d : ℂ) * z) :
    realSLMobius (V * A * V⁻¹) = realSLMobius B := by
  have hL := AngularTwist.originalCuff_full_length_eq_twice_log_parameter q hp A Q s hs hA hcovA hQ
  have hL' := AngularTwist.originalCuff_full_length_eq_twice_log_parameter r hp' B T t ht hB hcovB hT
  have hreal := congrArg ENNReal.toReal hlen
  have he : s = t := by linarith only [hL, hL', hreal]
  exact given_lift_conjugacy_of_normalized_scaling A B Q T V s t d he hQ hT hV

end LowDimensionalTopology.Geometry.Teichmuller
