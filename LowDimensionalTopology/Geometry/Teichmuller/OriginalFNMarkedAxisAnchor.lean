/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNLeftCopyLiftTransport

/-! Genuine positive target full-cuff frames can be anchored at the
image of the source normalized imaginary unit under any actual marked
covering lift. The target matrix is produced from the whole geodesic
axis through that very point, rather than assuming an arbitrary lift
already preserves a previously chosen axis. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Mobius Fuchsian

/-- A positive logarithmic normalizer sends every point of the actual
axis of its given hyperbolic matrix to the actual imaginary axis. -/
theorem actual_axis_point_positive_normalizer_re_zero
    (A Q : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hA : realSLMobius A ≠ 1) (ht : 4 < (Matrix.trace A.val) ^ 2)
    (s : ℝ) (hs : 0 < s)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))
    (z : ℍ) (hz : z ∈ (hHyperbolicAxis A hA ht).carrier) : (Q • z).re = 0 := by
  let B := Q * A * Q⁻¹
  have hB : realSLMobius B ≠ 1 := hSL_nontrivial_conjugation A Q hA
  have htB : 4 < (Matrix.trace B.val) ^ 2 := by
    dsimp only [B]
    rwa [hSL_trace_conjugation]
  have hDhyper := hQA ▸ (realSLMobius_hyperbolic_iff B hB).mpr htB
  have hD : realSLMobius (hLogDilationSL s) ≠ 1 := hDhyper.1.1
  have htD := (realSLMobius_hyperbolic_iff (hLogDilationSL s) hD).mp hDhyper
  have haxis : hHyperbolicAxis B hB htB = HalfPlaneLine.vertical 0 :=
    (hHyperbolicAxis_eq_of_realSLMobius_eq B (hLogDilationSL s) hB hD htB htD hQA).trans
      (hLogDilationSL_hyperbolic_axis s hs hD htD)
  have hpoint : Q • z ∈ (hHyperbolicAxis B hB htB).carrier := by
    rw [hHyperbolicAxis_conjugation A Q hA ht, HalfPlaneLine.realGLMap_carrier]
    exact ⟨z, hz, rfl⟩
  exact (congrArg HalfPlaneLine.carrier haxis).le hpoint

namespace OriginalFNMarkedTransport
variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ}
    {inc : OriginalFNCuffIncidence g} {D₀ : OriginalFNRealization M inc}
    {m : MarkedRiemannSurface.{0, 0} R}
    {N : HyperbolicSurfaceModel m.surface.toRiemannSurface} {D : OriginalFNRealization N inc}

/-- For any actual whole marked covering lift and given positive source
full-cuff frame, produce an actual positive target full-cuff frame whose
axis contains the image of the source normalized imaginary unit. -/
theorem exists_anchored_positive_target_cuff_frame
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
      (Q • originalSLDiscCoordinate.symm
        (F (originalSLDiscCoordinate (Q₀⁻¹ • UpperHalfPlane.I)))).re = 0 := by
  let := m.surface.toRiemannAtlas.toChartedSpace
  let u := originalSLDiscCoordinate (Q₀⁻¹ • UpperHalfPlane.I)
  let z := originalSLDiscCoordinate.symm (F u)
  have hsrc : M.discCover u ∈ range (D₀.cuff j).curve := by
    have htrace := (D₀.cuff j).trace_eq_normalized_vertical_image hp₀ A₀ Q₀ s₀ hs₀ hA₀ hcov₀ hQ₀
    exact htrace.symm.le ⟨UpperHalfPlane.I, rfl, rfl⟩
  have htarget : N.halfPlaneCover z ∈ range (D.cuff j).curve := by
    have hcover : N.halfPlaneCover z = N.discCover (F u) := by
      change N.discCover (originalSLDiscCoordinate (originalSLDiscCoordinate.symm (F u))) = _
      rw [originalSLDiscCoordinate.apply_symm_apply]
    rw [hcover, hF]
    exact (t.map_image_cuff j).le (mem_image_of_mem t.map hsrc)
  obtain ⟨A, hA, htA, hdeck, hcov, hz, _htrace⟩ := (D.cuff j).exists_actual_axis_through_lift z htarget
  obtain ⟨Q, s, hs, hQA⟩ := realSLMobius_hyperbolic_positive_log_normal_form A
    ((realSLMobius_hyperbolic_iff A hA).mpr htA)
  obtain ⟨Γ, hΓ, hp⟩ := N.exists_halfPlaneCover_uniformization
  exact ⟨Γ, hp, A, Q, s, hs, (hΓ A).mpr hdeck, hcov, hQA,
    actual_axis_point_positive_normalizer_re_zero A Q hA htA s hs hQA z hz⟩

end OriginalFNMarkedTransport
end LowDimensionalTopology.Geometry.Teichmuller
