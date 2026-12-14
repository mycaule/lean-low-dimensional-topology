/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularFinitePieceCorrection
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularComponentCoverage

/-! Every original source-kernel point over the angular support lies in an
actual intrinsic collar with the selected global cuff label. The argument
uses the original incidence equivalence and literal projection injectivity,
so two occurrences on the same pants remain separate. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

set_option backward.isDefEq.respectTransparency false in
/-- The actual selected local collars cover every source-kernel point
over the entire global compact angular support. -/
theorem OriginalFNRealization.active_collar_covers_angular_support
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ}
    {inc : OriginalFNCuffIncidence g} (D : OriginalFNRealization M inc)
    (j : Fin (3 * g - 3)) {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hAΓ : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A (D.cuff j).toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))
    (a : Fin (2 * g - 2)) (y : (D.pants a).Extension)
    (hy : y ∈ (D.pants a).kernel)
    (hsupp : (D.pants a).projection y ∈ LiZhongQC.adjustProjection M.halfPlaneCover Q ''
      closedCanonicalSlopeBand s) :
    ∃ i : Fin 3, (inc.copy.symm (a, i)).1 = j ∧
      y ∈ ((D.pants a).cuff i).tubularNeighborhood
        (collarHalfWidth ((D.pants a).cuff i).length.toReal) := by
  obtain ⟨left, _hleft, hgeom⟩ :=
    OriginalFNRealization.exists_book_copy_angular_collar_geometry D j hp A Q s hs hAΓ hcov hQA
  choose S hproject _haxis hU _hfront hfill _hfamily using hgeom
  obtain ⟨z, hz, hzy⟩ := hsupp
  have hzS := closedCanonicalSlopeBand_subset_strip s hz
  have hza : LiZhongQC.adjustProjection M.halfPlaneCover Q z ∈ (D.component a).val := by
    have hm := mem_image_of_mem (D.pants a).projection hy
    have hm' : (D.pants a).projection y ∈ (D.component a).val :=
      Eq.mp (congrArg (fun T : Set X => (D.pants a).projection y ∈ T)
        (D.pants a).projection_kernel_image) hm
    exact hzy.symm ▸ hm'
  have hnonzero : z.re ≠ 0 := by
    intro he
    have hx : LiZhongQC.adjustProjection M.halfPlaneCover Q z ∈ range (D.cuff j).curve := by
      rw [originalCuff_normalized_axis_image (D.cuff j) hp A Q s hs hAΓ hcov hQA]
      exact ⟨z, he, rfl⟩
    exact originalFN_component_not_cuff D a _ hza j hx
  have hex : ∃ c : Fin 2, if c = left then z.re < 0 else 0 < z.re := by
    rcases lt_or_gt_of_ne hnonzero with hn | hp'
    · exact ⟨left, by simpa only [ite_true] using hn⟩
    · fin_cases left
      · exact ⟨1, by simpa using hp'⟩
      · exact ⟨0, by simpa using hp'⟩
  obtain ⟨c, hc⟩ := hex
  have hin := (hfill c z hzS).mpr hc
  have hPc : LiZhongQC.adjustProjection M.halfPlaneCover Q z ∈
      (D.component (inc.copy (j, c)).1).val := by
    rw [← (D.pants (inc.copy (j, c)).1).projection_kernel_image, ← hproject]
    exact mem_image_of_mem _ hin
  have ha := originalFN_component_index_eq_of_common_point D a (inc.copy (j, c)).1 _ hza hPc
  subst a
  refine ⟨(inc.copy (j, c)).2, ?_, ?_⟩
  · simp only [Prod.eta, Equiv.symm_apply_apply]
  · have he : y = LiZhongQC.adjustProjection
        (D.pants (inc.copy (j, c)).1).model.halfPlaneCover (Q * S c) z := by
      apply (D.pants (inc.copy (j, c)).1).projection_injOn_kernel hy hin
      exact hzy.symm.trans (hproject c z).symm
    rw [he, ← hU c]
    exact mem_image_of_mem _ hzS

set_option backward.isDefEq.respectTransparency false in
/-- All original source components carry an actual completed correction
for precisely those local labels belonging to the selected global full cuff.
This specializes the finite construction without assuming any frame or
local occurrence certificate. -/
theorem OriginalFNRealization.exists_actual_piece_corrections
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ}
    {inc : OriginalFNCuffIncidence g} (D : OriginalFNRealization M inc)
    (j : Fin (3 * g - 3)) {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hAΓ : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A (D.cuff j).toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))
    (a : Fin (2 * g - 2)) :
    let P := D.pants a
    let active := fun i : Fin 3 => (inc.copy.symm (a, i)).1 = j
    ∃ S : Fin 3 → Deck,
      (∀ i, active i → ∀ z, P.projection
        (LiZhongQC.adjustProjection P.model.halfPlaneCover (Q * S i) z) =
          LiZhongQC.adjustProjection M.halfPlaneCover Q z) ∧
      (∀ i, active i → range (P.cuff i).curve =
        LiZhongQC.adjustProjection P.model.halfPlaneCover (Q * S i) '' (HalfPlaneLine.vertical 0).carrier) ∧
      (∀ i, active i → LiZhongQC.adjustProjection P.model.halfPlaneCover (Q * S i) ''
        hCanonicalRegion (hLogDilationSL s) =
          (P.cuff i).tubularNeighborhood (collarHalfWidth (P.cuff i).length.toReal)) ∧
      ∀ t : ℝ, ∃ (side : Fin 3 → Fin 2) (H : closure P.kernel ≃ₜ closure P.kernel),
        (∀ i, active i → ∀ z, LiZhongQC.adjustProjection P.model.halfPlaneCover (Q * S i) z ∈ P.kernel →
          if side i = 0 then z.re < 0 else 0 < z.re) ∧
        (∀ i, active i → ∀ (z : hCanonicalRegion (hLogDilationSL s)) (hz :
          LiZhongQC.adjustProjection P.model.halfPlaneCover (Q * S i) z ∈ closure P.kernel),
          (H ⟨LiZhongQC.adjustProjection P.model.halfPlaneCover (Q * S i) z, hz⟩).val =
            LiZhongQC.adjustProjection P.model.halfPlaneCover (Q * S i)
              (bookAngularHalfCollarCorrection (canonicalBandWidth s hs) t 0 (side i) z)) ∧
        (∀ y, P.projection y.val ∉ LiZhongQC.adjustProjection M.halfPlaneCover Q ''
          closedCanonicalSlopeBand s → H y = y) ∧
        ∀ y, (H y).val ∈ P.kernel ↔ y.val ∈ P.kernel := by
  dsimp only
  apply OriginalFNIntrinsicPants.exists_finite_ambient_piece_corrections
    (D.pants a) (fun i => (inc.copy.symm (a, i)).1 = j) ?_ hp A Q s hs hAΓ ?_ hQA
  · intro i hi
    rw [hi]
    exact D.simple j
  · intro i hi
    rw [hi]
    exact hcov

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
