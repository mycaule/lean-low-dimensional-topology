/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNCopySideRecognition

/-! A genuine marked covering lift preserving the negative physical side
in two positive original full-cuff frames preserves the original universal
left-copy germ label. All original copy and seam identifications have been
proved; the remaining side condition is stated on the actual covering
homeomorphism, without attributing a derivative to the topological map. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Fuchsian

namespace OriginalFNMarkedTransport
variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ}
    {inc : OriginalFNCuffIncidence g} {D₀ : OriginalFNRealization M inc}
    {m : MarkedRiemannSurface.{0, 0} R}
    {N : HyperbolicSurfaceModel m.surface.toRiemannSurface} {D : OriginalFNRealization N inc}

set_option maxHeartbeats 1200000 in
/-- Actual negative-side preservation by the same whole marked lift
transports the original universal left-copy predicate, retaining the same
literal copy label and both original oriented full cuff clocks. -/
theorem copyLeftGerm_of_discLift_negative_side
    (t : OriginalFNMarkedTransport D₀ m D)
    (j : Fin (3 * g - 3)) (left : Fin 2) (hleft : OriginalFNCopyLeftGerm D₀ j left)
    (F : extendedUnitDisc ≃ₜ extendedUnitDisc)
    (hF : ∀ z, N.discCover (F z) = t.map (M.discCover z))
    {Γ₀ Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hp₀ : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ₀ M.halfPlaneCover)
    (hp : let := m.surface.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ N.halfPlaneCover)
    (A₀ Q₀ A Q : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (s₀ s : ℝ) (hs₀ : 0 < s₀) (hs : 0 < s)
    (hA₀ : A₀ ∈ Γ₀) (hA : A ∈ Γ)
    (hcov₀ : LiZhongQC.Covers M.halfPlaneCover A₀ (D₀.cuff j).toLoop)
    (hcov : LiZhongQC.Covers N.halfPlaneCover A (D.cuff j).toLoop)
    (hQ₀ : realSLMobius (Q₀ * A₀ * Q₀⁻¹) = realSLMobius (hLogDilationSL s₀))
    (hQ : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))
    (u : extendedUnitDisc) (hu : M.discCover u = (D₀.foot (j, left)).val)
    (haxis₀ : (Q₀ • originalSLDiscCoordinate.symm u).re = 0)
    (haxis : (Q • originalSLDiscCoordinate.symm (F u)).re = 0)
    (hside : ∀ z : extendedUnitDisc, (Q₀ • originalSLDiscCoordinate.symm z).re < 0 →
      (Q • originalSLDiscCoordinate.symm (F z)).re < 0) :
    OriginalFNCopyLeftGerm D j left := by
  let E₀ : extendedUnitDisc ≃ₜ ℍ :=
    originalSLDiscCoordinate.symm.trans (Homeomorph.smul Q₀)
  let E : extendedUnitDisc ≃ₜ ℍ :=
    originalSLDiscCoordinate.symm.trans (Homeomorph.smul Q)
  have hsrc := (OriginalFNCopyLeftGerm.normalized_chamber_negative_point_iff
    D₀ j left hleft left hp₀ A₀ Q₀ s₀ hs₀ hA₀ hcov₀ hQ₀ (D₀.foot (j, left)) u hu haxis₀).mpr rfl
  obtain ⟨z, ⟨w, hw, hwz⟩, hzn⟩ := hsrc
  have hwn : (Q₀ • originalSLDiscCoordinate.symm w).re < 0 := by
    change (E₀ w).re < 0
    rw [hwz]
    exact hzn
  have htargetn : (E (F w)).re < 0 := hside w hwn
  have htargetmem : F w ∈
      (D.copyChamber j (t.cuffHomeomorph j (D₀.foot (j, left))) (F u)
        ((hF u).trans (congrArg t.map hu)) left).val :=
    (t.discLift_image_copyChamber F hF j left u hu).le (mem_image_of_mem F hw)
  obtain ⟨right, hright, _hunique⟩ := D.existsUnique_copyLeftGerm j
  have heq : left = right :=
    (OriginalFNCopyLeftGerm.normalized_chamber_negative_point_iff
      D j right hright left hp A Q s hs hA hcov hQ
      (t.cuffHomeomorph j (D₀.foot (j, left))) (F u)
      ((hF u).trans (congrArg t.map hu)) haxis).mp
        ⟨E (F w), ⟨F w, htargetmem, rfl⟩, htargetn⟩
  exact heq.symm ▸ hright

end OriginalFNMarkedTransport
end LowDimensionalTopology.Geometry.Teichmuller
