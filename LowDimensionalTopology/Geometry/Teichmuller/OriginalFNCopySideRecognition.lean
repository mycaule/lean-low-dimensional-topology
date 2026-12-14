/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNLeftCopyExistence
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedCopyChambers

/-! A negative point anywhere in the actual normalized whole chamber
recognizes exactly the original left-copy seam germ. This lets genuine
whole-chamber transport compare labels without mapping a selected seam
to a selected target seam. -/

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

set_option maxHeartbeats 1200000 in
/-- A physical-left copy is characterized by the existence of an actual
negative-real point in its entire chamber, measured at any specified point
on the same positively normalized full cuff axis. -/
theorem originalFNCopyLiesLeft_iff_normalized_chamber_negative_point
    (D : OriginalFNRealization M inc) (j : Fin (3 * g - 3)) (c : Fin 2)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Matrix.SpecialLinearGroup (Fin 2) ℝ) (s : ℝ) (hs : 0 < s)
    (hAΓ : A ∈ Γ) (hcov : LiZhongQC.Covers M.halfPlaneCover A (D.cuff j).toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))
    (x : range (D.cuff j).curve) (u : extendedUnitDisc) (hu : M.discCover u = x.val)
    (haxis : (Q • originalSLDiscCoordinate.symm u).re = 0) :
    originalFNCopyLiesLeft D j c ↔
      ∃ z : ℍ, z ∈ (originalSLDiscCoordinate.symm.trans (Homeomorph.smul Q)) ''
        (D.copyChamber j x u hu c).val ∧ z.re < 0 := by
  rcases x with ⟨x, hx⟩
  cases hu
  let E : extendedUnitDisc ≃ₜ ℍ :=
    originalSLDiscCoordinate.symm.trans (Homeomorph.smul Q)
  let y : range (D.cuff j).curve := ⟨M.discCover u, hx⟩
  let C : Fin 2 → Set ℍ := fun c => E '' (D.copyChamber j y u rfl c).val
  obtain ⟨v, hv, h0⟩ := D.exists_seam_lift_in_positive_cuff_frame j hp A Q s hs hAΓ hcov hQA c
  let t : I := ⟨1 / 2, by norm_num⟩
  have ht : t ∈ Ioo (0 : I) 1 := by
    change (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1
    constructor <;> norm_num
  have hm : v t ∈ C c := D.normalized_seam_lift_mem_common_copyChamber
    j hp A Q s hs hAΓ hcov hQA y u rfl haxis c v hv h0 t ht
  have hneg := originalFNCopyLiesLeft_iff_lift_re_neg D j c hp A Q s hs hAΓ hcov hQA v hv h0 t ht
  have hcases := D.normalized_copyChambers_opposite_sides j hp A Q s hs hAΓ hcov hQA u hx haxis
  change (C 0 ⊆ {z : ℍ | z.re < 0} ∧ C 1 ⊆ {z : ℍ | 0 < z.re}) ∨
    (C 0 ⊆ {z : ℍ | 0 < z.re} ∧ C 1 ⊆ {z : ℍ | z.re < 0}) at hcases
  constructor
  · intro h
    exact ⟨v t, hm, hneg.mp h⟩
  · rintro ⟨z, hz, hzn⟩
    apply hneg.mpr
    rcases hcases with ⟨hCn, hDp⟩ | ⟨hCp, hDn⟩ <;> fin_cases c
    · exact hCn hm
    · exact False.elim (lt_asymm hzn (hDp hz))
    · exact False.elim (lt_asymm hzn (hCp hz))
    · exact hDn hm

/-- The original universal left label is detected by any negative point
of the same normalized whole chamber, at an arbitrary common axis point. -/
theorem OriginalFNCopyLeftGerm.normalized_chamber_negative_point_iff
    (D : OriginalFNRealization M inc) (j : Fin (3 * g - 3)) (left : Fin 2)
    (hleft : OriginalFNCopyLeftGerm D j left) (c : Fin 2)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Matrix.SpecialLinearGroup (Fin 2) ℝ) (s : ℝ) (hs : 0 < s)
    (hAΓ : A ∈ Γ) (hcov : LiZhongQC.Covers M.halfPlaneCover A (D.cuff j).toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))
    (x : range (D.cuff j).curve) (u : extendedUnitDisc) (hu : M.discCover u = x.val)
    (haxis : (Q • originalSLDiscCoordinate.symm u).re = 0) :
    (∃ z : ℍ, z ∈ (originalSLDiscCoordinate.symm.trans (Homeomorph.smul Q)) ''
      (D.copyChamber j x u hu c).val ∧ z.re < 0) ↔ c = left :=
  (originalFNCopyLiesLeft_iff_normalized_chamber_negative_point D j c hp A Q s hs hAΓ hcov hQA
    x u hu haxis).symm.trans ((OriginalFNCopyLeftGerm.iff_copyLiesLeft D j left).mp hleft c)

end LowDimensionalTopology.Geometry.Teichmuller
