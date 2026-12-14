/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularCopyCollarGeometry

/-! The entire actual book-left half strip is the original open kernel
in the given ambient full frame. Every point of either physical collar
side, rather than only the selected seam, is retained. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian Mobius
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

set_option backward.isDefEq.respectTransparency false in
/-- For every original incidence copy, construct the whole completed
source correction with the ORIGINAL book-left assignment and the GIVEN
ambient raw angular frame. All other intrinsic cuffs are fixed pointwise. -/
theorem OriginalFNRealization.exists_book_copy_angular_collar_geometry
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ}
    {inc : OriginalFNCuffIncidence g} (D : OriginalFNRealization M inc)
    (j : Fin (3 * g - 3))
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hAΓ : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A (D.cuff j).toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s)) :
    ∃ left : Fin 2, OriginalFNCopyLeftGerm D j left ∧ ∀ c : Fin 2,
      let P := D.pants (inc.copy (j, c)).1
      let i := (inc.copy (j, c)).2
      ∃ S : Deck,
        (∀ z, P.projection (LiZhongQC.adjustProjection P.model.halfPlaneCover (Q * S) z) =
          LiZhongQC.adjustProjection M.halfPlaneCover Q z) ∧
        range (P.cuff i).curve = LiZhongQC.adjustProjection P.model.halfPlaneCover (Q * S) ''
          (HalfPlaneLine.vertical 0).carrier ∧
        (LiZhongQC.adjustProjection P.model.halfPlaneCover (Q * S) ''
          hCanonicalRegion (hLogDilationSL s) =
            (P.cuff i).tubularNeighborhood (collarHalfWidth (P.cuff i).length.toReal)) ∧
        (hCanonicalRegion (hLogDilationSL s) ∩
          LiZhongQC.adjustProjection P.model.halfPlaneCover (Q * S) ⁻¹' frontier P.kernel =
            (HalfPlaneLine.vertical 0).carrier) ∧
        (∀ z ∈ hCanonicalRegion (hLogDilationSL s),
          LiZhongQC.adjustProjection P.model.halfPlaneCover (Q * S) z ∈ P.kernel ↔
            if c = left then z.re < 0 else 0 < z.re) ∧
        ∀ t : ℝ, let pOwn := LiZhongQC.adjustProjection P.model.halfPlaneCover (Q * S)
          ∃ H : closure P.kernel ≃ₜ closure P.kernel,
            (∀ (z : hCanonicalRegion (hLogDilationSL s)) (hz : pOwn z ∈ closure P.kernel),
              (H ⟨pOwn z, hz⟩).val = pOwn
                (bookAngularHalfCollarCorrection (canonicalBandWidth s hs) t left c z)) ∧
            (∀ y, y.val ∉ pOwn '' closedCanonicalSlopeBand s → H y = y) ∧
            (∀ y, (H y).val ∈ P.kernel ↔ y.val ∈ P.kernel) ∧
            ∀ k : Fin 3, k ≠ i → ∀ y : closure P.kernel,
              y.val ∈ range (P.cuff k).curve → H y = y := by
  obtain ⟨left, hleft, _hunique⟩ := D.existsUnique_copyLeftGerm j
  refine ⟨left, hleft, fun c => ?_⟩
  let P := D.pants (inc.copy (j, c)).1
  let i := (inc.copy (j, c)).2
  have hq := D.simple j
  have hcovP : LiZhongQC.Covers M.halfPlaneCover A
      (D.cuff (inc.copy.symm ((inc.copy (j, c)).1, i)).1).toLoop := by
    simpa only [i, Prod.eta, Equiv.symm_apply_apply] using hcov
  have hqP : Function.Injective
      ((D.cuff (inc.copy.symm ((inc.copy (j, c)).1, i)).1).periodic.lift : AddCircle (1 : ℝ) → X) := by
    have hi : (inc.copy.symm ((inc.copy (j, c)).1, i)).1 = j := by
      simp only [i, Prod.eta, Equiv.symm_apply_apply]
    rw [hi]
    exact hq
  obtain ⟨S, _hS, hproject, haxis, hU, hfront, hfamily⟩ :=
    OriginalFNIntrinsicPants.exists_ambient_collar_geometry_and_corrections
      P i hqP hp A Q s hs hAΓ hcovP hQA
  have hfill : ∀ z ∈ hCanonicalRegion (hLogDilationSL s),
      LiZhongQC.adjustProjection P.model.halfPlaneCover (Q * S) z ∈ P.kernel ↔
        if c = left then z.re < 0 else 0 < z.re := by
    obtain ⟨side, _H, hside, hfill, _hcollar, _hoff, _hopen, _hother⟩ := hfamily 0
    have hi := intrinsic_side_iff_book_left D j c left hleft hp A Q s hs hAΓ hcov hQA
      S hproject haxis side hside
    intro z hz
    have he := hfill z hz
    by_cases h : side = 0
    · simpa only [h, hi.mp h, ite_true] using he
    · have hc : c ≠ left := fun heq => h (hi.mpr heq)
      simpa only [h, hc, ite_false] using he
  refine ⟨S, hproject, haxis, hU, hfront, hfill, fun t => ?_⟩
  obtain ⟨side, H, hside, _hfill, hcollar, hoff, hopen, hother⟩ := hfamily t
  have hsideiff := intrinsic_side_iff_book_left D j c left hleft hp A Q s hs hAΓ hcov hQA
    S hproject haxis side hside
  have hbook (z : ℍ) : bookAngularHalfCollarCorrection (canonicalBandWidth s hs) t 0 side z =
      bookAngularHalfCollarCorrection (canonicalBandWidth s hs) t left c z := by
    classical
    by_cases h : side = 0
    · simp only [bookAngularHalfCollarCorrection, ite_eq_left h, ite_eq_left (hsideiff.mp h)]
    · have hc : c ≠ left := fun he => h (hsideiff.mpr he)
      simp only [bookAngularHalfCollarCorrection, ite_eq_right h, ite_eq_right hc]
  refine ⟨H, ?_, hoff, hopen, hother⟩
  intro z hz
  exact (hcollar z hz).trans (congrArg _ (hbook z))

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
