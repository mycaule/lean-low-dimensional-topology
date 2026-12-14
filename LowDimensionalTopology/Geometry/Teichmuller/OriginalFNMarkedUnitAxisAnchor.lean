/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNNormalizedMarkedLift

/-! Positive target dilation fixes the imaginary-unit anchor while
retaining the same full-period matrix and positive logarithmic scale.
The constructed actual dilation is `verticalDilationSL (1 / height)`;
thus the logarithmic diagonal convention's factor two is respected. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Fuchsian

/-- A positive full-period frame can send any given point on its axis
to the imaginary unit by an actual positive dilation commuting with that
same full period, without changing its logarithmic translation scale. -/
theorem positive_cuff_frame_unit_anchor
    (A Q : Matrix.SpecialLinearGroup (Fin 2) ℝ) (s : ℝ)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))
    (z : ℍ) (hz : (Q • z).re = 0) :
    ∃ P : Matrix.SpecialLinearGroup (Fin 2) ℝ,
      realSLMobius (P * A * P⁻¹) = realSLMobius (hLogDilationSL s) ∧ P • z = UpperHalfPlane.I := by
  let T := verticalDilationSL (1 / (Q • z).im) (by positivity)
  have hTD : T * hLogDilationSL s = hLogDilationSL s * T := by
    apply Subtype.ext
    change T.val * (hLogDilationSL s).val = (hLogDilationSL s).val * T.val
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [T, verticalDilationSL, hLogDilationSL, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  have hconj : T * hLogDilationSL s * T⁻¹ = hLogDilationSL s := by
    rw [hTD, mul_assoc, mul_inv_cancel, mul_one]
  refine ⟨T * Q, ?_, ?_⟩
  · have he : (T * Q) * A * (T * Q)⁻¹ = T * (Q * A * Q⁻¹) * T⁻¹ := by group
    rw [he]
    calc
      _ = realSLMobius (T * hLogDilationSL s * T⁻¹) := by
        simpa only [map_mul, map_inv] using
          congrArg (fun B => realSLMobius T * B * (realSLMobius T)⁻¹) hQA
      _ = _ := congrArg realSLMobius hconj
  · rw [mul_smul]
    apply UpperHalfPlane.ext_re_im
    · change (T • (Q • z)).re = 0
      rw [verticalDilationSL_re, hz, mul_zero]
    · change (T • (Q • z)).im = 1
      rw [verticalDilationSL_im]
      exact one_div_mul_cancel (Q • z).im_ne_zero

namespace OriginalFNMarkedTransport
variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ}
    {inc : OriginalFNCuffIncidence g} {D₀ : OriginalFNRealization M inc}
    {m : MarkedRiemannSurface.{0, 0} R}
    {N : HyperbolicSurfaceModel m.surface.toRiemannSurface} {D : OriginalFNRealization N inc}

/-- Automatically construct a true positive target full-cuff frame for
which the normalized given marked covering homeomorphism fixes `I`. -/
theorem exists_unit_anchored_positive_target_cuff_frame
    (t : OriginalFNMarkedTransport D₀ m D) (j : Fin (3 * g - 3))
    (F : extendedUnitDisc ≃ₜ extendedUnitDisc)
    (hF : ∀ z, N.discCover (F z) = t.map (M.discCover z))
    {Γ₀ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hp₀ : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ₀ M.halfPlaneCover)
    (A₀ Q₀ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (s₀ : ℝ) (hs₀ : 0 < s₀)
    (hA₀ : A₀ ∈ Γ₀) (hcov₀ : LiZhongQC.Covers M.halfPlaneCover A₀ (D₀.cuff j).toLoop)
    (hQ₀ : realSLMobius (Q₀ * A₀ * Q₀⁻¹) = realSLMobius (hLogDilationSL s₀)) :
    let := m.surface.toRiemannAtlas.toChartedSpace
    ∃ (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ))
      (_hp : LiZhongQC.IsUniformization Γ N.halfPlaneCover)
      (A Q : Matrix.SpecialLinearGroup (Fin 2) ℝ) (s : ℝ),
      0 < s ∧ A ∈ Γ ∧ LiZhongQC.Covers N.halfPlaneCover A (D.cuff j).toLoop ∧
      realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s) ∧
      normalizedOriginalFNDiscLift F Q₀ Q UpperHalfPlane.I = UpperHalfPlane.I := by
  let := m.surface.toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, hp, A, Q, s, hs, hAΓ, hcov, hQA, haxis⟩ :=
    t.exists_anchored_positive_target_cuff_frame j F hF hp₀ A₀ Q₀ s₀ hs₀ hA₀ hcov₀ hQ₀
  obtain ⟨P, hPA, hP⟩ := positive_cuff_frame_unit_anchor A Q s hQA
    (originalSLDiscCoordinate.symm (F (originalSLDiscCoordinate (Q₀⁻¹ • UpperHalfPlane.I)))) haxis
  exact ⟨Γ, hp, A, P, s, hs, hAΓ, hcov, hPA, hP⟩

end OriginalFNMarkedTransport
end LowDimensionalTopology.Geometry.Teichmuller
