/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNSeamHalfPlaneSide

/-! Actual positive full-period normalizations and seam lifts exist for
each prescribed intrinsic copy. Consequently the original universal
book-left predicate determines at most one copy; its quantification over
normalizations and lifts is not vacuous. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane unitInterval

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Fuchsian

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ}
    {inc : OriginalFNCuffIncidence g}

/-- For any specified intrinsic copy, the original full oriented global
cuff has an actual positive normalization and the given original seam has
an actual continuous lift starting on its imaginary axis. -/
theorem OriginalFNRealization.exists_normalized_seam_lift
    (D : OriginalFNRealization M inc) (j : Fin (3 * g - 3)) (c : Fin 2) :
    let := R.toRiemannAtlas.toChartedSpace
    ∃ (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ))
      (_hp : LiZhongQC.IsUniformization Γ M.halfPlaneCover)
      (A Q : Matrix.SpecialLinearGroup (Fin 2) ℝ) (s : ℝ),
      0 < s ∧ A ∈ Γ ∧
      LiZhongQC.Covers M.halfPlaneCover A (D.cuff j).toLoop ∧
      realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s) ∧
      ∃ v : C(I, ℍ),
        (∀ u : I, LiZhongQC.adjustProjection M.halfPlaneCover Q (v u) =
          (D.pants (inc.copy (j, c)).1).projection ((D.seam (j, c)).curve u)) ∧
        (v 0 : ℂ).re = 0 := by
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, _hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  obtain ⟨A, hAΓ, hcov, hA, htA⟩ := (D.cuff j).exists_actual_hyperbolic_cover hp
  obtain ⟨Q, s, hs, hQA⟩ := realSLMobius_hyperbolic_positive_log_normal_form A
    ((realSLMobius_hyperbolic_iff A hA).mpr htA)
  have htrace := (D.cuff j).trace_eq_normalized_vertical_image hp A Q s hs hAΓ hcov hQA
  obtain ⟨z, hz, hpz⟩ := htrace.le (D.foot (j, c)).property
  let p : C(I, X) := (D.pants (inc.copy (j, c)).1).projection.comp (D.seam (j, c)).curve
  have hp0 : p 0 = LiZhongQC.adjustProjection M.halfPlaneCover Q z := hpz.symm
  have hcover := (LiZhongQC.adjustProjection_isUniformization hp Q).1
  let v := hcover.liftPath p z hp0
  have hv (u : I) : LiZhongQC.adjustProjection M.halfPlaneCover Q (v u) = p u :=
    congrFun (hcover.liftPath_lifts p z hp0) u
  have hv0 : v 0 = z := hcover.liftPath_zero p z hp0
  exact ⟨Γ, hp, A, Q, s, hs, hAΓ, hcov, hQA, v, hv, hv0 ▸ hz⟩

/-- The original book-left copy, when it exists, is unique. The proof
constructs a genuine full-period normalization and a lift of the given
seam on the first claimed left copy, retaining the literal negative germ. -/
theorem OriginalFNCopyLeftGerm.unique
    (D : OriginalFNRealization M inc) (j : Fin (3 * g - 3)) (a b : Fin 2)
    (ha : OriginalFNCopyLeftGerm D j a) (hb : OriginalFNCopyLeftGerm D j b) : a = b := by
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, hp, A, Q, s, hs, hAΓ, hcov, hQA, v, hv, h0⟩ :=
    D.exists_normalized_seam_lift j a
  exact (hb Γ hp A Q s hs hAΓ hcov hQA a v hv h0).mp
    ((ha Γ hp A Q s hs hAΓ hcov hQA a v hv h0).mpr rfl)

end LowDimensionalTopology.Geometry.Teichmuller
