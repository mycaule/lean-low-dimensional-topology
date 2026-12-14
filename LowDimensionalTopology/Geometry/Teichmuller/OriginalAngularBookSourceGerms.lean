/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularCorrectedSourceGerms
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularWholePieceBookCharts

/-! Retain the same actual whole-pants correction both in its original
book-left collar formula and in every native raw target chart germ. Frames
and local labels are fixed before the real parameter and marking vary;
two local copies of a self-glued global cuff remain distinct. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane MatrixGroups
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian
local notation "Deck" => SL(2, ℝ)

/-- All actual pieces simultaneously retain their complete original
frames, book-left correction formulas, fixed exterior and positive native
source germs for the SAME completed correction. -/
theorem OriginalFNRealization.exists_whole_piece_book_source_germs
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ}
    {inc : OriginalFNCuffIncidence g} (D : OriginalFNRealization M inc)
    (j : Fin (3 * g - 3)) {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hAΓ : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A (D.cuff j).toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s)) :
    ∃ left : Fin 2, OriginalFNCopyLeftGerm D j left ∧ ∀ a : Fin (2 * g - 2),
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
        ∀ t : ℝ, ∃ H : closure P.kernel ≃ₜ closure P.kernel,
          (∀ y, (H y).val ∈ P.kernel ↔ y.val ∈ P.kernel) ∧
          (∀ i, active i → ∀ (z : hCanonicalRegion (hLogDilationSL s)) (hz :
            LiZhongQC.adjustProjection P.model.halfPlaneCover (Q * S i) z ∈ closure P.kernel),
            (H ⟨LiZhongQC.adjustProjection P.model.halfPlaneCover (Q * S i) z, hz⟩).val =
              LiZhongQC.adjustProjection P.model.halfPlaneCover (Q * S i)
                (bookAngularHalfCollarCorrection (canonicalBandWidth s hs) t left
                  (inc.copy.symm (a, i)).2 z)) ∧
          (∀ y, P.projection y.val ∉ LiZhongQC.adjustProjection M.halfPlaneCover Q ''
            closedCanonicalSlopeBand s → H y = y) ∧
          ∀ (m : X ≃ₜ Y) (x : ℍ), P.model.halfPlaneCover x ∈ P.kernel →
            let pQ := LiZhongQC.adjustProjection M.halfPlaneCover Q
            let θ := canonicalBandWidth s hs
            let T := angularRawInverseChart pQ m θ s t
            ∃ i : AngularRawInverseIndex pQ m θ s t,
              correctedPantsCoverMap P H m x ∈ (T i).source ∧
              ∃ B : Deck, (fun z => T i (correctedPantsCoverMap P H m z)) =ᶠ[𝓝 x]
                fun z : ℍ => B • z := by
  let := R.t2Space
  obtain ⟨left, hleft, _hunique⟩ := D.existsUnique_copyLeftGerm j
  refine ⟨left, hleft, fun a => ?_⟩
  let P := D.pants a
  let active := fun i : Fin 3 => (inc.copy.symm (a, i)).1 = j
  obtain ⟨S, hproject, haxis, hUi, hfamily⟩ :=
    OriginalFNRealization.exists_actual_piece_corrections D j hp A Q s hs hAΓ hcov hQA a
  refine ⟨S, hproject, haxis, hUi, fun t => ?_⟩
  obtain ⟨side, H, hside, hH, hoff, hopen⟩ := hfamily t
  have hbook (i : Fin 3) (hi : active i) (z : ℍ) :
      bookAngularHalfCollarCorrection (canonicalBandWidth s hs) t 0 (side i) z =
        bookAngularHalfCollarCorrection (canonicalBandWidth s hs) t left (inc.copy.symm (a, i)).2 z := by
    have he := active_intrinsic_side_iff_book_left D j left hleft hp A Q s hs hAΓ hcov hQA
      a i hi (S i) (hproject i hi) (haxis i hi) (side i) (hside i hi)
    by_cases h : side i = 0
    · simp only [bookAngularHalfCollarCorrection, ite_eq_left h, ite_eq_left (he.mp h)]
    · have hc : (inc.copy.symm (a, i)).2 ≠ left := fun hc => h (he.mpr hc)
      simp only [bookAngularHalfCollarCorrection, ite_eq_right h, ite_eq_right hc]
  refine ⟨H, hopen, ?_, hoff, ?_⟩
  · intro i hi z hz
    exact (hH i hi z hz).trans (congrArg _ (hbook i hi z))
  · intro m x hx
    let pQ := LiZhongQC.adjustProjection M.halfPlaneCover Q
    let θ := canonicalBandWidth s hs
    have hcoverage : ∀ y ∈ P.kernel, P.projection y ∈ pQ '' closedCanonicalSlopeBand s →
        ∃ i, active i ∧ y ∈ (P.cuff i).tubularNeighborhood (collarHalfWidth (P.cuff i).length.toReal) := by
      intro y hy hsupp
      exact OriginalFNRealization.active_collar_covers_angular_support
        D j hp A Q s hs hAΓ hcov hQA a y hy hsupp
    have hC : IsClosed (pQ '' closedCanonicalSlopeBand s) :=
      (originalCuff_projected_slopeBand_isCompact (D.cuff j) (D.simple j)
        hp A Q s hs hAΓ hcov hQA).isClosed
    obtain ⟨b, B, hBx, hraw⟩ := correctedPantsCoverMap_raw_source_germ
      P Q s hs t m active S side H hproject hUi hH hoff hcoverage hC x hx
    have htop := (originalCuff_raw_chart_topology (D.cuff j) (D.simple j)
      hp A Q s hs hAΓ hcov hQA m t).1
    obtain ⟨i, hix, hi⟩ := angularRawInverseChart_germ_of_source_square
      pQ m θ s t htop (correctedPantsCoverMap P H m) x b B hBx hraw
    exact ⟨i, hix, B, hi⟩

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
