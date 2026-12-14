/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNCopyAxisContinuation
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNCopyHalfPlaneSide

/-! Every prescribed original FN realization has exactly one actual
left intrinsic copy at each oriented full-period cuff. The original
universal negative seam-germ predicate is proved, retaining all original
normalizations and lifts. Marked-transport naturality is separate. -/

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

/-- Any specified positive full-cuff frame admits an actual lift of
the given seam on each literal copy, starting on that very frame's axis. -/
theorem OriginalFNRealization.exists_seam_lift_in_positive_cuff_frame
    (D : OriginalFNRealization M inc) (j : Fin (3 * g - 3))
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Matrix.SpecialLinearGroup (Fin 2) ℝ) (s : ℝ) (hs : 0 < s)
    (hAΓ : A ∈ Γ) (hcov : LiZhongQC.Covers M.halfPlaneCover A (D.cuff j).toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s)) (c : Fin 2) :
    ∃ v : C(I, ℍ),
      (∀ u : I, LiZhongQC.adjustProjection M.halfPlaneCover Q (v u) =
        (D.pants (inc.copy (j, c)).1).projection ((D.seam (j, c)).curve u)) ∧
      (v 0).re = 0 := by
  let := R.toRiemannAtlas.toChartedSpace
  have htrace := (D.cuff j).trace_eq_normalized_vertical_image hp A Q s hs hAΓ hcov hQA
  obtain ⟨z, hz, hpz⟩ := htrace.le (D.foot (j, c)).property
  let p : C(I, X) := (D.pants (inc.copy (j, c)).1).projection.comp (D.seam (j, c)).curve
  have hp0 : p 0 = LiZhongQC.adjustProjection M.halfPlaneCover Q z := hpz.symm
  have hcover := (LiZhongQC.adjustProjection_isUniformization hp Q).1
  let v := hcover.liftPath p z hp0
  have hv (u : I) : LiZhongQC.adjustProjection M.halfPlaneCover Q (v u) = p u :=
    congrFun (hcover.liftPath_lifts p z hp0) u
  have hv0 : v 0 = z := hcover.liftPath_zero p z hp0
  exact ⟨v, hv, hv0 ▸ hz⟩

set_option maxHeartbeats 1000000 in
/-- The given seam lift lies in its actual whole copy chamber measured
at any common point of the same complete normalized cuff axis. -/
theorem OriginalFNRealization.normalized_seam_lift_mem_common_copyChamber
    (D : OriginalFNRealization M inc) (j : Fin (3 * g - 3))
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Matrix.SpecialLinearGroup (Fin 2) ℝ) (s : ℝ) (hs : 0 < s)
    (hAΓ : A ∈ Γ) (hcov : LiZhongQC.Covers M.halfPlaneCover A (D.cuff j).toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))
    (x : range (D.cuff j).curve) (u : extendedUnitDisc) (hu : M.discCover u = x.val)
    (haxis : (Q • originalSLDiscCoordinate.symm u).re = 0)
    (c : Fin 2) (v : C(I, ℍ))
    (hv : ∀ a : I, LiZhongQC.adjustProjection M.halfPlaneCover Q (v a) =
      (D.pants (inc.copy (j, c)).1).projection ((D.seam (j, c)).curve a))
    (h0 : (v 0).re = 0) (t : I) (ht : t ∈ Ioo (0 : I) 1) :
    let E : extendedUnitDisc ≃ₜ ℍ :=
      originalSLDiscCoordinate.symm.trans (Homeomorph.smul Q)
    v t ∈ E '' (D.copyChamber j x u hu c).val := by
  let E : extendedUnitDisc ≃ₜ ℍ :=
    originalSLDiscCoordinate.symm.trans (Homeomorph.smul Q)
  let w := originalSLDiscCoordinate (Q⁻¹ • v 0)
  have hw : M.discCover w = (D.foot (j, c)).val := hv 0
  have haxisw : (Q • originalSLDiscCoordinate.symm w).re = 0 := by
    change (Q • originalSLDiscCoordinate.symm (originalSLDiscCoordinate (Q⁻¹ • v 0))).re = 0
    rw [originalSLDiscCoordinate.symm_apply_apply, smul_inv_smul]
    exact h0
  have heq := D.copyChamber_eq_on_normalized_axis j c hp A Q s hs hAΓ hcov hQA
    x (D.foot (j, c)) u w hu hw haxis haxisw
  have hm := D.normalized_seam_lift_mem_copyChamber j c Q v hv t ht
  change v t ∈ E '' (D.copyChamber j (D.foot (j, c)) w hw c).val at hm
  rw [← heq] at hm
  exact hm

set_option maxHeartbeats 1400000 in
/-- Every given actual original FN realization has a unique physical
left copy at each cuff, in the original universally quantified negative
inward-germ sense. No genus, side, smoothness or transport hypothesis is
added to the given realization. -/
theorem OriginalFNRealization.existsUnique_copyLeftGerm
    (D : OriginalFNRealization M inc) (j : Fin (3 * g - 3)) :
    ∃! left : Fin 2, OriginalFNCopyLeftGerm D j left := by
  classical
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, hp, A, Q, s, hs, hAΓ, hcov, hQA, w, hw, hw0⟩ :=
    D.exists_normalized_seam_lift j 0
  have hlift (c : Fin 2) := D.exists_seam_lift_in_positive_cuff_frame
    j hp A Q s hs hAΓ hcov hQA c
  choose v hv h0 using hlift
  let E : extendedUnitDisc ≃ₜ ℍ :=
    originalSLDiscCoordinate.symm.trans (Homeomorph.smul Q)
  let u := originalSLDiscCoordinate (Q⁻¹ • w 0)
  have hu : M.discCover u = (D.foot (j, 0)).val := hw 0
  have hqu : M.discCover u ∈ range (D.cuff j).curve := by
    rw [hu]
    exact (D.foot (j, 0)).property
  have haxisu : (Q • originalSLDiscCoordinate.symm u).re = 0 := by
    change (Q • originalSLDiscCoordinate.symm (originalSLDiscCoordinate (Q⁻¹ • w 0))).re = 0
    rw [originalSLDiscCoordinate.symm_apply_apply, smul_inv_smul]
    exact hw0
  let x : range (D.cuff j).curve := ⟨M.discCover u, hqu⟩
  let C : Fin 2 → Set ℍ := fun c => E '' (D.copyChamber j x u rfl c).val
  have hcases := D.normalized_copyChambers_opposite_sides j hp A Q s hs hAΓ hcov hQA u hqu haxisu
  change (C 0 ⊆ {z : ℍ | z.re < 0} ∧ C 1 ⊆ {z : ℍ | 0 < z.re}) ∨
    (C 0 ⊆ {z : ℍ | 0 < z.re} ∧ C 1 ⊆ {z : ℍ | z.re < 0}) at hcases
  let t : I := ⟨1 / 2, by norm_num⟩
  have ht : t ∈ Ioo (0 : I) 1 := by
    change (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1
    constructor <;> norm_num
  have hmem (c : Fin 2) : v c t ∈ C c :=
    D.normalized_seam_lift_mem_common_copyChamber j hp A Q s hs hAΓ hcov hQA
      x u rfl haxisu c (v c) (hv c) (h0 c) t ht
  have hneg (c : Fin 2) : originalFNCopyLiesLeft D j c ↔ (v c t).re < 0 :=
    originalFNCopyLiesLeft_iff_lift_re_neg D j c hp A Q s hs hAΓ hcov hQA (v c) (hv c) (h0 c) t ht
  rcases hcases with ⟨hCn, hDp⟩ | ⟨hCp, hDn⟩
  · have hleft : originalFNCopyLiesLeft D j 0 := (hneg 0).mpr (hCn (hmem 0))
    have hright : ¬ originalFNCopyLiesLeft D j 1 := fun h =>
      lt_asymm ((hneg 1).mp h) (hDp (hmem 1))
    have hbook : OriginalFNCopyLeftGerm D j 0 :=
      (OriginalFNCopyLeftGerm.iff_copyLiesLeft D j 0).mpr (by
        intro c
        fin_cases c <;> simp [hleft, hright])
    exact ⟨0, hbook, fun b hb => OriginalFNCopyLeftGerm.unique D j b 0 hb hbook⟩
  · have hleft : originalFNCopyLiesLeft D j 1 := (hneg 1).mpr (hDn (hmem 1))
    have hright : ¬ originalFNCopyLiesLeft D j 0 := fun h =>
      lt_asymm ((hneg 0).mp h) (hCp (hmem 0))
    have hbook : OriginalFNCopyLeftGerm D j 1 :=
      (OriginalFNCopyLeftGerm.iff_copyLiesLeft D j 1).mpr (by
        intro c
        fin_cases c <;> simp [hleft, hright])
    exact ⟨1, hbook, fun b hb => OriginalFNCopyLeftGerm.unique D j b 1 hb hbook⟩

/-- Actual left-copy labels exist simultaneously for all original cuffs
of the given realization. Their marked-transport coherence is not assumed
or asserted in this theorem. -/
theorem OriginalFNRealization.exists_copyLeftLabels (D : OriginalFNRealization M inc) :
    ∃ left : Fin (3 * g - 3) → Fin 2, ∀ j, OriginalFNCopyLeftGerm D j (left j) := by
  classical
  choose left hleft using fun j => (D.existsUnique_copyLeftGerm j).exists
  exact ⟨left, hleft⟩

end LowDimensionalTopology.Geometry.Teichmuller
