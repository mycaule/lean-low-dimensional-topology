/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularPantsHalfStrip

/-! Exact source half-strip coverage and whole corrections in the GIVEN ambient cuff
frame. The intrinsic full clock may have either orientation; an explicit
same-trace/full-BV realization supplies the positive period for descent.
All source component, seed, model and original cuff labels are retained. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian Mobius
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

set_option backward.isDefEq.respectTransparency false in
/-- Every actual intrinsic copy has a whole completed-pants correction in
the exact supplied ambient full-period frame, with no own-frame, collar,
side, gluing or target-foot certificate supplied by the caller. -/
theorem OriginalFNIntrinsicPants.exists_ambient_collar_geometry_and_corrections
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {C : Set X}
    {global : Fin 3 → OriginalClosedGeodesic M}
    (D : OriginalFNIntrinsicPants M C global) (i : Fin 3)
    (hq : Function.Injective ((global i).periodic.lift : AddCircle (1 : ℝ) → X))
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hAΓ : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A (global i).toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s)) :
    ∃ S : Deck,
      (∀ u, D.projection (D.model.halfPlaneCover u) = M.halfPlaneCover (S • u)) ∧
      (∀ z, D.projection (LiZhongQC.adjustProjection D.model.halfPlaneCover (Q * S) z) =
        LiZhongQC.adjustProjection M.halfPlaneCover Q z) ∧
      range (D.cuff i).curve = LiZhongQC.adjustProjection D.model.halfPlaneCover (Q * S) ''
        (HalfPlaneLine.vertical 0).carrier ∧
      (LiZhongQC.adjustProjection D.model.halfPlaneCover (Q * S) ''
        hCanonicalRegion (hLogDilationSL s) =
          (D.cuff i).tubularNeighborhood (collarHalfWidth (D.cuff i).length.toReal)) ∧
      (hCanonicalRegion (hLogDilationSL s) ∩
        LiZhongQC.adjustProjection D.model.halfPlaneCover (Q * S) ⁻¹' frontier D.kernel =
          (HalfPlaneLine.vertical 0).carrier) ∧
      ∀ t : ℝ, let pOwn := LiZhongQC.adjustProjection D.model.halfPlaneCover (Q * S)
        ∃ (side : Fin 2) (H : closure D.kernel ≃ₜ closure D.kernel),
          (∀ z, pOwn z ∈ D.kernel → if side = 0 then z.re < 0 else 0 < z.re) ∧
          (∀ z ∈ hCanonicalRegion (hLogDilationSL s),
            pOwn z ∈ D.kernel ↔ if side = 0 then z.re < 0 else 0 < z.re) ∧
          (∀ (z : hCanonicalRegion (hLogDilationSL s)) (hz : pOwn z ∈ closure D.kernel),
            (H ⟨pOwn z, hz⟩).val = pOwn
              (bookAngularHalfCollarCorrection (canonicalBandWidth s hs) t 0 side z)) ∧
          (∀ y, y.val ∉ pOwn '' closedCanonicalSlopeBand s → H y = y) ∧
          (∀ y, (H y).val ∈ D.kernel ↔ y.val ∈ D.kernel) ∧
          ∀ k : Fin 3, k ≠ i → ∀ y : closure D.kernel,
            y.val ∈ range (D.cuff k).curve → H y = y := by
  let := D.riemannSurface.toRiemannAtlas.toChartedSpace
  obtain ⟨S, B, hS, hdeckB, hcovB, hQB, hproject⟩ :=
    OriginalFNIntrinsicPants.exists_ambient_normalized_copy_frame D i hq hp A Q s hs hAΓ hcov hQA
  obtain ⟨ΓOwn, hΓOwn, hpOwn⟩ := D.model.exists_halfPlaneCover_uniformization
  have hBΓ : B ∈ ΓOwn := (hΓOwn B).mpr hdeckB
  have hB := positive_normal_form_projectively_nontrivial B (Q * S) s hs hQB
  obtain ⟨r, hrcov, hr, hrtrace, _hrlen⟩ :=
    originalCuff_exists_oriented_period_realization (D.cuff i) (D.simple i) hpOwn B hBΓ hB hcovB
  let E := replaceIntrinsicCuffBySameTrace D i r hr hrtrace
  have hEi : E.cuff i = r := by
    change (if i = i then r else D.cuff i) = r
    simp only [ite_true]
  have hEtrace (k : Fin 3) : range (E.cuff k).curve = range (D.cuff k).curve := by
    change range (if k = i then r else D.cuff k).curve = range (D.cuff k).curve
    by_cases hk : k = i
    · simpa only [hk, ite_true] using hrtrace
    · rw [ite_eq_right hk]
  have hEc : LiZhongQC.Covers E.model.halfPlaneCover B (E.cuff i).toLoop := by
    rw [hEi]
    exact hrcov
  have haxis : range (D.cuff i).curve =
      LiZhongQC.adjustProjection D.model.halfPlaneCover (Q * S) '' (HalfPlaneLine.vertical 0).carrier :=
    hrtrace.symm.trans (originalCuff_normalized_axis_image r hpOwn B (Q * S) s hs hBΓ hrcov hQB)
  have hdist (x : D.Extension) : r.distanceToTrace x = (D.cuff i).distanceToTrace x := by
    unfold OriginalClosedGeodesic.distanceToTrace
    rw [hrtrace]
  have htube : r.tubularNeighborhood (collarHalfWidth r.length.toReal) =
      (D.cuff i).tubularNeighborhood (collarHalfWidth (D.cuff i).length.toReal) := by
    rw [_hrlen]
    ext x
    exact (congrArg (fun d => d < ENNReal.ofReal (collarHalfWidth (D.cuff i).length.toReal)) (hdist x)).to_iff
  have hU := (originalCuff_normalized_strip_image r hpOwn B (Q * S) s hs hBΓ hrcov hQB).trans htube
  have hx : (D.cuff i).curve 0 ∈ frontier D.kernel := by
    rw [D.frontier_eq_iUnion_cuff]
    exact mem_iUnion.mpr ⟨i, mem_range_self 0⟩
  have htrace : range r.curve = connectedComponentIn (frontier D.kernel) ((D.cuff i).curve 0) :=
    hrtrace.trans (D.cuff_connectedComponentIn i (mem_range_self 0)).symm
  have hfront := originalPants_normalized_strip_frontier D.kernel_isHyperbolicPairOfPants r hr
    hx htrace hpOwn B (Q * S) s hs hBΓ hrcov hQB
  refine ⟨S, hS, hproject, haxis, hU, hfront, fun t => ?_⟩
  obtain ⟨side, H, hside, hcollar, hoff, hopen, hother⟩ :=
    OriginalFNIntrinsicPants.exists_labeled_completed_angular_pants_correction
      E i hpOwn B (Q * S) s hs hBΓ hEc hQB t
  let pOwn := LiZhongQC.adjustProjection D.model.halfPlaneCover (Q * S)
  have hcover := (LiZhongQC.adjustProjection_isUniformization hpOwn (Q * S)).1
  have hV : IsOpen (pOwn ⁻¹' D.kernel) :=
    D.kernel_isHyperbolicPairOfPants.1.preimage hcover.continuous
  have hf : hCanonicalRegion (hLogDilationSL s) ∩ frontier (pOwn ⁻¹' D.kernel) =
      (HalfPlaneLine.vertical 0).carrier := by
    rw [← hcover.isLocalHomeomorph.isOpenMap.preimage_frontier_eq_frontier_preimage hcover.continuous]
    exact hfront
  have hfill := isolated_canonical_strip_fills_inward_side s hs (pOwn ⁻¹' D.kernel) hV hf side hside
  refine ⟨side, H, hside, hfill, hcollar, hoff, hopen, ?_⟩
  intro k hki y hy
  exact hother k hki y ((hEtrace k).symm ▸ hy)

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
