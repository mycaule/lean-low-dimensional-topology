/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularSelectedFootCoordinates
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularInactiveFootCoordinates
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularCuffLabelPreservation
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularTargetSelectedFeet
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularRawCuffPhase
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularRawOtherCuffPhase

/-! The actual raw angular deformation satisfies the original circle FN
phase law. Genuine whole-pants isometries identify the actual target
selected feet; the SAME raw global cuff map preserves full BV phase.
Book-left shifts then give the signed 2*pi/L increment, while all other
cuffs retain their original phases. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane MatrixGroups
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian
local notation "Deck" => SL(2, ℝ)

/-- The raw solution and genuine topological pants matching imply the
complete actual native circle-phase law. Every local frame, corrected
source map, native isometry and selected-foot identity is constructed
inside the proof, retaining the fixed original book-left label. -/
theorem OriginalFNRealization.raw_angular_phases_of_topological_pants_matching
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ}
    {inc : OriginalFNCuffIncidence g} (D : OriginalFNRealization M inc)
    (j : Fin (3 * g - 3)) (left : Fin 2) (hleft : OriginalFNCopyLeftGerm D j left)
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hA : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A (D.cuff j).toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))
    (S : LiZhongQC.ClosedRS.{0}) (m : X ≃ₜ S.carrier) (F : ℍ ≃ₜ ℍ) (t : ℝ)
    (hF : ∀ z : ℍ, (F z : ℂ) = LiZhongQC.s27u_fSym (rightCosetCoefficientSum
      (canonicalBandWidth s hs) (Γ.map (MulAut.conj Q).toMonoidHom) s t) z)
    (hU : LiZhongQC.IsUniformization (LiZhongQC.s27u_conjGroup
      (Γ.map (MulAut.conj Q).toMonoidHom) F)
      (LiZhongQC.s27u_proj (LiZhongQC.adjustProjection M.halfPlaneCover Q) m F))
    (N : HyperbolicSurfaceModel S.toNative.toRiemannSurface) (E : OriginalFNRealization N inc)
    (hfree : ∀ k, LiZhongQC.FreelyHomotopic
      ⟨m (D.cuff k).toLoop.1, (D.cuff k).toLoop.2.map m.continuous⟩ (E.cuff k).toLoop)
    (F0 : ∀ a, (D.pants a).Extension ≃ₜ (E.pants a).Extension)
    (hK : ∀ a, F0 a '' (D.pants a).kernel = (E.pants a).kernel)
    (hproj : ∀ a y, (E.pants a).projection (F0 a y) = m ((D.pants a).projection y))
    (hlabel : ∀ a i, F0 a '' range ((D.pants a).cuff i).curve = range ((E.pants a).cuff i).curve) :
    ∀ k, E.phase k = if k = j then D.phase k * Circle.exp
      (((if left = 0 then 1 else -1) * (2 * Real.pi / (D.cuff j).length.toReal)) * t)
      else D.phase k := by
  obtain ⟨b, hb, hpieces⟩ := OriginalFNRealization.exists_book_piece_native_isometries
    D j hp A Q s hs hA hcov hQA S m F t hF hU N
  have hbl : b = left := (D.existsUnique_copyLeftGerm j).unique hb hleft
  subst b
  choose T hproject haxis _hUi H hopen hbook hoff B hB using hpieces
  have hHcuff (a : Fin (2 * g - 2)) (i : Fin 3) (y : closure (D.pants a).kernel) :
      (H a y).val ∈ range ((D.pants a).cuff i).curve ↔
        y.val ∈ range ((D.pants a).cuff i).curve :=
    OriginalFNRealization.corrected_piece_cuff_label_iff D j hp A Q s hs hA hcov hQA
      a (T a) (haxis a) t left (H a) (hbook a) (hoff a) i y
  have hselected := OriginalFNRealization.target_foot_eq_corrected_source_foot
    D E m H hopen hHcuff F0 hK hproj hlabel B hB
  intro k
  by_cases hk : k = j
  · subst k
    rw [ite_eq_left rfl]
    let U : Fin 2 → Deck := fun c => T (inc.copy (j, c)).1 (inc.copy (j, c)).2
    have hinc (c : Fin 2) :
        inc.copy.symm ((inc.copy (j, c)).1, (inc.copy (j, c)).2) = (j, c) := by
      simp only [Prod.eta, Equiv.symm_apply_apply]
    have hactive (c : Fin 2) :
        (inc.copy.symm ((inc.copy (j, c)).1, (inc.copy (j, c)).2)).1 = j :=
      congrArg Prod.fst (hinc c)
    have hpr (c : Fin 2) (z : ℍ) :=
      hproject (inc.copy (j, c)).1 (inc.copy (j, c)).2 (hactive c) z
    have hax (c : Fin 2) := haxis (inc.copy (j, c)).1 (inc.copy (j, c)).2 (hactive c)
    have hbc (c : Fin 2) (z : hCanonicalRegion (hLogDilationSL s)) (hz :
        LiZhongQC.adjustProjection (D.pants (inc.copy (j, c)).1).model.halfPlaneCover (Q * U c) z ∈
          closure (D.pants (inc.copy (j, c)).1).kernel) :=
      hbook (inc.copy (j, c)).1 (inc.copy (j, c)).2 (hactive c) z hz
    have hbc' (c : Fin 2) (z : hCanonicalRegion (hLogDilationSL s)) (hz :
        LiZhongQC.adjustProjection (D.pants (inc.copy (j, c)).1).model.halfPlaneCover (Q * U c) z ∈
          closure (D.pants (inc.copy (j, c)).1).kernel) :
        (H (inc.copy (j, c)).1 ⟨LiZhongQC.adjustProjection
          (D.pants (inc.copy (j, c)).1).model.halfPlaneCover (Q * U c) z, hz⟩).val =
          LiZhongQC.adjustProjection (D.pants (inc.copy (j, c)).1).model.halfPlaneCover (Q * U c)
            (bookAngularHalfCollarCorrection (canonicalBandWidth s hs) t left c z) := by
      simpa only [hinc c] using hbc c z hz
    obtain ⟨c', hc', hphase⟩ := OriginalFNRealization.exists_book_corrected_source_phase_points
      D j hp A Q s hs hA hcov hQA t left U H hpr hax hbc' m
      (fun c => (E.foot (j, c)).val) (fun c => hselected (j, c))
    obtain ⟨_hlen, J, hJ, hJphase⟩ := originalCuff_raw_marking_full_phase (D.cuff j) (D.simple j)
      hp A Q s hs hA hcov hQA S m F t hF hU N (E.cuff j) (E.simple j) (hfree j)
    have he (c : Fin 2) : E.foot (j, c) = J (c' c) :=
      Subtype.ext ((hc' c).trans (hJ (c' c)).symm)
    change originalCuffTwistPhase (E.cuff j) (E.simple j) (E.foot (j, 0)) (E.foot (j, 1)) = _
    rw [he 0, he 1, hJphase]
    exact hphase
  · rw [ite_eq_right hk]
    have hd := OriginalFNRealization.inactive_selected_feet_eq_marked_source
      D j hp A Q s hs hA hcov hQA H hoff m k hk (fun c => (E.foot (k, c)).val)
      (fun c => hselected (k, c))
    have hdis : Disjoint (range (D.cuff j).curve) (range (D.cuff k).curve) :=
      D.decomposing.pairwise_disjoint (mem_range_self j) (mem_range_self k)
        (fun h => hk (D.distinct h).symm)
    obtain ⟨_hlen, J, hJ, hJphase⟩ := originalOtherCuff_raw_marking_full_phase
      (D.cuff j) (D.cuff k) (D.simple j) (D.simple k) hdis
      hp A Q s hs hA hcov hQA S m F t hF hU N (E.cuff k) (E.simple k) (hfree k)
    have he (c : Fin 2) : E.foot (k, c) = J (D.foot (k, c)) :=
      Subtype.ext ((hd c).trans (hJ (D.foot (k, c))).symm)
    change originalCuffTwistPhase (E.cuff k) (E.simple k) (E.foot (k, 0)) (E.foot (k, 1)) = _
    rw [he 0, he 1, hJphase]
    rfl

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
