/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularPantsCorrection

/-! The whole completed-source correction retains the literal intrinsic
cuff labels. Every other cuff is fixed pointwise, and the corrected cuff
has its actual full normalized axis clock with the prescribed half shift. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

set_option backward.isDefEq.respectTransparency false in
/-- Every unchanged intrinsic label away from the corrected cuff is fixed
pointwise by the actual whole source correction. -/
theorem completed_angular_correction_fixes_other_cuff
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {C : Set X}
    {global : Fin 3 → OriginalClosedGeodesic M}
    (D : OriginalFNIntrinsicPants M C global) (i : Fin 3)
    {Γ : Subgroup Deck}
    (hp : let := D.riemannSurface.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ D.model.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hAΓ : A ∈ Γ)
    (hcov : LiZhongQC.Covers D.model.halfPlaneCover A (D.cuff i).toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))
    (H : closure D.kernel ≃ₜ closure D.kernel)
    (hHoff : ∀ y, y.val ∉ LiZhongQC.adjustProjection D.model.halfPlaneCover Q ''
      closedCanonicalSlopeBand s → H y = y)
    (k : Fin 3) (hki : k ≠ i) (y : closure D.kernel)
    (hy : y.val ∈ range (D.cuff k).curve) : H y = y := by
  apply hHoff
  rintro ⟨z, hz, hzy⟩
  have hyU : y.val ∈ (D.cuff i).tubularNeighborhood (collarHalfWidth (D.cuff i).length.toReal) := by
    rw [← originalCuff_normalized_strip_image (D.cuff i) hp A Q s hs hAΓ hcov hQA]
    exact ⟨z, closedCanonicalSlopeBand_subset_strip s hz, hzy⟩
  have hyfront : y.val ∈ frontier D.kernel := by
    rw [D.frontier_eq_iUnion_cuff]
    exact mem_iUnion.mpr ⟨k, hy⟩
  have hxi : (D.cuff i).curve 0 ∈ frontier D.kernel := by
    rw [D.frontier_eq_iUnion_cuff]
    exact mem_iUnion.mpr ⟨i, mem_range_self 0⟩
  have hyi : y.val ∈ range (D.cuff i).curve := by
    rw [← D.kernel_isHyperbolicPairOfPants.frontier_inter_cuff_tube (D.cuff i) (D.simple i)
      hxi (D.cuff_connectedComponentIn i (mem_range_self 0)).symm]
    exact ⟨hyfront, hyU⟩
  exact hki (D.cuff_index_eq_of_common_point hy hyi)

set_option backward.isDefEq.respectTransparency false in
/-- On each actual point of the corrected full cuff, the SAME whole
completed source map has exactly its prescribed normalized half clock. -/
theorem completed_angular_correction_axis_clock
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {C : Set X}
    {global : Fin 3 → OriginalClosedGeodesic M}
    (D : OriginalFNIntrinsicPants M C global) (Q : Deck) (s : ℝ) (hs : 0 < s)
    (t : ℝ) (side : Fin 2) (H : closure D.kernel ≃ₜ closure D.kernel)
    (hH : ∀ (z : hCanonicalRegion (hLogDilationSL s)) (hz :
      LiZhongQC.adjustProjection D.model.halfPlaneCover Q z ∈ closure D.kernel),
      (H ⟨LiZhongQC.adjustProjection D.model.halfPlaneCover Q z, hz⟩).val =
        LiZhongQC.adjustProjection D.model.halfPlaneCover Q
          (bookAngularHalfCollarCorrection (canonicalBandWidth s hs) t 0 side z))
    (r : ℝ) (hr : LiZhongQC.adjustProjection D.model.halfPlaneCover Q
      (imaginaryAxisParam r) ∈ closure D.kernel) :
    (H ⟨LiZhongQC.adjustProjection D.model.halfPlaneCover Q (imaginaryAxisParam r), hr⟩).val =
      LiZhongQC.adjustProjection D.model.halfPlaneCover Q
        (imaginaryAxisParam (r + (if side = 0 then -t / 2 else t / 2))) := by
  have hz : imaginaryAxisParam r ∈ hCanonicalRegion (hLogDilationSL s) := by
    rw [hCanonicalRegion_logDilation]
    change |Real.sinh s * (imaginaryAxisParam r).re| < (imaginaryAxisParam r).im
    simpa only [imaginaryAxisParam, UpperHalfPlane.mk_re, Complex.zero_re, mul_zero, abs_zero] using
      (imaginaryAxisParam r).im_pos
  exact (hH ⟨imaginaryAxisParam r, hz⟩ hr).trans
    (congrArg (LiZhongQC.adjustProjection D.model.halfPlaneCover Q)
      (bookAngularHalfCollarCorrection_axis_clock (canonicalBandWidth s hs) t r 0 side))

set_option backward.isDefEq.respectTransparency false in
/-- The actual whole-source construction retains every original intrinsic
cuff label, including when different copies project to one global cuff. -/
theorem OriginalFNIntrinsicPants.exists_labeled_completed_angular_pants_correction
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {C : Set X}
    {global : Fin 3 → OriginalClosedGeodesic M}
    (D : OriginalFNIntrinsicPants M C global) (i : Fin 3)
    {Γ : Subgroup Deck}
    (hp : let := D.riemannSurface.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ D.model.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hAΓ : A ∈ Γ)
    (hcov : LiZhongQC.Covers D.model.halfPlaneCover A (D.cuff i).toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s)) (t : ℝ) :
    let S := hCanonicalRegion (hLogDilationSL s)
    let pQ := LiZhongQC.adjustProjection D.model.halfPlaneCover Q
    ∃ (side : Fin 2) (H : closure D.kernel ≃ₜ closure D.kernel),
      (∀ z, pQ z ∈ D.kernel → if side = 0 then z.re < 0 else 0 < z.re) ∧
      (∀ (z : S) (hz : pQ z ∈ closure D.kernel),
        (H ⟨pQ z, hz⟩).val = pQ
          (bookAngularHalfCollarCorrection (canonicalBandWidth s hs) t 0 side z)) ∧
      (∀ y, y.val ∉ pQ '' closedCanonicalSlopeBand s → H y = y) ∧
      (∀ y, (H y).val ∈ D.kernel ↔ y.val ∈ D.kernel) ∧
      ∀ k : Fin 3, k ≠ i → ∀ y : closure D.kernel,
        y.val ∈ range (D.cuff k).curve → H y = y := by
  obtain ⟨side, H, hside, hcollar, hoff, hopen⟩ :=
    OriginalFNIntrinsicPants.exists_completed_angular_pants_correction D i hp A Q s hs hAΓ hcov hQA t
  exact ⟨side, H, hside, hcollar, hoff, hopen, fun k hki y hy =>
    completed_angular_correction_fixes_other_cuff D i hp A Q s hs hAΓ hcov hQA H hoff k hki y hy⟩

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
