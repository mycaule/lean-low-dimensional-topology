/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNCopyCurveChamber
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNCopySideRecognition

/-! The original book-left label detects the physical side of any genuine
intrinsic curve entering the same kernel at the same cuff copy. No shortest,
geodesic, differentiable, or marked-map condition is imposed on this curve. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Fuchsian

set_option maxHeartbeats 1000000 in
/-- Every actual normalized lift of an inward intrinsic curve has the side
of its literal copy. This applies to the image of an original seam under a
whole analytic pants comparison preserving the kernel and cuff labels. -/
theorem OriginalFNRealization.intrinsic_curve_normalized_lift_side
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ}
    {inc : OriginalFNCuffIncidence g}
    (D : OriginalFNRealization M inc) (j : Fin (3 * g - 3))
    (left : Fin 2) (hleft : OriginalFNCopyLeftGerm D j left) (c : Fin 2)
    (p : C(I, (D.pants (inc.copy (j, c)).1).Extension))
    (hp0 : p 0 ∈ range ((D.pants (inc.copy (j, c)).1).cuff (inc.copy (j, c)).2).curve)
    (hpint : ∀ t ∈ Ioo (0 : I) 1, p t ∈ (D.pants (inc.copy (j, c)).1).kernel)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Matrix.SpecialLinearGroup (Fin 2) ℝ) (s : ℝ) (hs : 0 < s)
    (hA : A ∈ Γ) (hcov : LiZhongQC.Covers M.halfPlaneCover A (D.cuff j).toLoop)
    (hQ : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))
    (v : C(I, ℍ))
    (hv : ∀ t : I, LiZhongQC.adjustProjection M.halfPlaneCover Q (v t) =
      (D.pants (inc.copy (j, c)).1).projection (p t))
    (hv0 : (v 0).re = 0) (t : I) (ht : t ∈ Ioo (0 : I) 1) :
    (v t).re ≠ 0 ∧ ((v t).re < 0 ↔ c = left) := by
  let P := D.pants (inc.copy (j, c)).1
  let e : extendedUnitDisc ≃ₜ ℍ :=
    originalSLDiscCoordinate.symm.trans (Homeomorph.smul Q)
  let d : C(I, extendedUnitDisc) := ⟨fun a => e.symm (v a), e.symm.continuous.comp v.continuous⟩
  have hd (a : I) : M.discCover (d a) = P.projection (p a) := hv a
  let u := d 0
  have hux : M.discCover u ∈ range (D.cuff j).curve := by
    rw [hd]
    have hh := (P.projection_image_cuff (inc.copy (j, c)).2).le ⟨p 0, hp0, rfl⟩
    simpa only [P, Prod.eta, Equiv.symm_apply_apply] using hh
  let x : range (D.cuff j).curve := ⟨M.discCover u, hux⟩
  let C : Fin 2 → Set ℍ := fun b => e '' (D.copyChamber j x u rfl b).val
  have huaxis : (Q • originalSLDiscCoordinate.symm u).re = 0 := by
    change (e u).re = 0
    change (e (e.symm (v 0))).re = 0
    rw [e.apply_symm_apply]
    exact hv0
  have hdt := D.intrinsic_curve_disc_lift_mem_copyChamber j c p hp0 hpint x
    (hd 0).symm d hd t ht
  have hmem : v t ∈ C c := by
    refine ⟨d t, hdt, ?_⟩
    exact e.apply_symm_apply (v t)
  have hcases := D.normalized_copyChambers_opposite_sides j hp A Q s hs hA hcov hQ u hux huaxis
  change (C 0 ⊆ {z : ℍ | z.re < 0} ∧ C 1 ⊆ {z : ℍ | 0 < z.re}) ∨
    (C 0 ⊆ {z : ℍ | 0 < z.re} ∧ C 1 ⊆ {z : ℍ | z.re < 0}) at hcases
  have hproduct (z w : ℍ) (hz : z ∈ C c) (hw : w ∈ C c) : 0 < z.re * w.re := by
    rcases hcases with ⟨hn, hp⟩ | ⟨hp, hn⟩ <;> fin_cases c
    · exact mul_pos_of_neg_of_neg (hn hz) (hn hw)
    · exact mul_pos (hp hz) (hp hw)
    · exact mul_pos (hp hz) (hp hw)
    · exact mul_pos_of_neg_of_neg (hn hz) (hn hw)
  have hrecognize := OriginalFNCopyLeftGerm.normalized_chamber_negative_point_iff
    D j left hleft c hp A Q s hs hA hcov hQ x u rfl huaxis
  refine ⟨?_, ?_⟩
  · intro hz
    have hh := hproduct (v t) (v t) hmem hmem
    simp only [hz, zero_mul, lt_self_iff_false] at hh
  · constructor
    · intro hz
      exact hrecognize.mp ⟨v t, hmem, hz⟩
    · intro hc
      obtain ⟨z, hz, hzn⟩ := hrecognize.mpr hc
      rcases mul_pos_iff.mp (hproduct z (v t) hz hmem) with h | h
      · exact (lt_asymm h.1 hzn).elim
      · exact h.2

end LowDimensionalTopology.Geometry.Teichmuller
