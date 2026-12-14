/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularBookSourceGerms
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularWholePantsIsometry

/-! The SAME actual book-left correction on every completed source pants
has one positive real native covering isometry on its entire closed
kernel. Every local chart, source square and continuous lift is produced
from the original data; no local or global isometry certificate is supplied. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane MatrixGroups
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian
local notation "Deck" => SL(2, ℝ)

/-- Actual native isometries of all completed source pants retain the
original unique book-left label and every active collar of the same H,
including both occurrences of a self-glued full ambient cuff. -/
theorem OriginalFNRealization.exists_book_piece_native_isometries
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ}
    {inc : OriginalFNCuffIncidence g} (D : OriginalFNRealization M inc)
    (j : Fin (3 * g - 3)) {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hA : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A (D.cuff j).toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))
    (S : LiZhongQC.ClosedRS) (m : X ≃ₜ S.carrier) (F : ℍ ≃ₜ ℍ) (t : ℝ)
    (hF : ∀ z : ℍ, (F z : ℂ) = LiZhongQC.s27u_fSym (rightCosetCoefficientSum
      (canonicalBandWidth s hs) (Γ.map (MulAut.conj Q).toMonoidHom) s t) z)
    (hU : LiZhongQC.IsUniformization (LiZhongQC.s27u_conjGroup
      (Γ.map (MulAut.conj Q).toMonoidHom) F)
      (LiZhongQC.s27u_proj (LiZhongQC.adjustProjection M.halfPlaneCover Q) m F))
    (N : HyperbolicSurfaceModel S.toNative.toRiemannSurface) :
    ∃ left : Fin 2, OriginalFNCopyLeftGerm D j left ∧ ∀ a : Fin (2 * g - 2),
      let P := D.pants a
      let active := fun i : Fin 3 => (inc.copy.symm (a, i)).1 = j
      ∃ T : Fin 3 → Deck,
        (∀ i, active i → ∀ z, P.projection
          (LiZhongQC.adjustProjection P.model.halfPlaneCover (Q * T i) z) =
            LiZhongQC.adjustProjection M.halfPlaneCover Q z) ∧
        (∀ i, active i → range (P.cuff i).curve =
          LiZhongQC.adjustProjection P.model.halfPlaneCover (Q * T i) '' (HalfPlaneLine.vertical 0).carrier) ∧
        (∀ i, active i → LiZhongQC.adjustProjection P.model.halfPlaneCover (Q * T i) ''
          hCanonicalRegion (hLogDilationSL s) =
            (P.cuff i).tubularNeighborhood (collarHalfWidth (P.cuff i).length.toReal)) ∧
        ∃ H : closure P.kernel ≃ₜ closure P.kernel,
          (∀ y, (H y).val ∈ P.kernel ↔ y.val ∈ P.kernel) ∧
          (∀ i, active i → ∀ (z : hCanonicalRegion (hLogDilationSL s)) (hz :
            LiZhongQC.adjustProjection P.model.halfPlaneCover (Q * T i) z ∈ closure P.kernel),
            (H ⟨LiZhongQC.adjustProjection P.model.halfPlaneCover (Q * T i) z, hz⟩).val =
              LiZhongQC.adjustProjection P.model.halfPlaneCover (Q * T i)
                (bookAngularHalfCollarCorrection (canonicalBandWidth s hs) t left
                  (inc.copy.symm (a, i)).2 z)) ∧
          (∀ y, P.projection y.val ∉ LiZhongQC.adjustProjection M.halfPlaneCover Q ''
            closedCanonicalSlopeBand s → H y = y) ∧
          ∃ B : Deck, ∀ z, P.model.halfPlaneCover z ∈ closure P.kernel →
            N.halfPlaneCover (B • z) = correctedPantsCoverMap P H m z := by
  obtain ⟨left, hleft, hpieces⟩ :=
    OriginalFNRealization.exists_whole_piece_book_source_germs (Y := S.carrier)
      D j hp A Q s hs hA hcov hQA
  refine ⟨left, hleft, fun a => ?_⟩
  obtain ⟨T, hproject, haxis, hUi, hfamily⟩ := hpieces a
  obtain ⟨H, hopen, hbook, hoff, hsource⟩ := hfamily t
  refine ⟨T, hproject, haxis, hUi, H, hopen, hbook, hoff, ?_⟩
  exact corrected_pants_exists_realSL_closed_cover_square (D.pants a) H (D.cuff j) (D.simple j)
    hp A Q s hs hA hcov hQA S m F t hF hU N (hsource m)

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
