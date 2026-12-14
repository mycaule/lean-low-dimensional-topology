/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNUniversalDeckWords
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNCommonLiftRealization
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNIntrinsicRelabel
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNGivenLiftPeripheralPeriods
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNGivenPairSelectedFeet
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNPeripheralCuffConjugacy
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNCommonFootConjugation

/-!
# Fixed original words for the two actual selected FN feet

One source full cuff period, the two source coherent pants pairs and their
source joining deck elements are transported through ONE actual marking
lift.  On every target the literal original selected seam feet therefore
lift to common perpendiculars between the same main word and two fixed
neighboring words.  All target pants and shortest seams are constructed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces Surfaces.HandlePresentation Hyperbolic Mobius LiZhongQC

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {g : ℕ} {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}

/-- Each original cuff has one fixed full-period word and TWO fixed
neighboring words whose actual axes realize its two literal selected FN
feet on every actual canonical marked target. All realization, cuff-clock
and shortest-seam geometry is produced from the original reference record. -/
theorem OriginalFNRealization.exists_fixed_selected_foot_words
    (D₀ : OriginalFNRealization M inc) (hg : 1 < g) (hgenus : R.HasGenus g)
    (e : X ≃ₜ PolygonQuotient g) (j : Fin (3 * g - 3)) :
    ∃ (w : FreeGroup (StandardLabels g)) (v : Fin 2 → FreeGroup (StandardLabels g)),
      ∀ (m : MarkedRiemannSurface.{0, 0} R) (P : NormalizedCanonicalFuchsianModel hg e m),
        ∃ (D : OriginalFNRealization P.model inc) (_t : OriginalFNMarkedTransport D₀ m D),
          let A := FreeGroup.lift (fun s => P.matrices ((edgeLabelEquiv g).symm s)) w
          ∃ (hA : realSLMobius A ≠ 1) (htA : 4 < (Matrix.trace A.val) ^ 2),
            Covers P.model.halfPlaneCover A (D.cuff j).toLoop ∧
            ∀ s : Fin 2,
              let B := FreeGroup.lift (fun z => P.matrices ((edgeLabelEquiv g).symm z)) (v s)
              ∃ (hB : realSLMobius B ≠ 1) (htB : 4 < (Matrix.trace B.val) ^ 2)
                (u z : ℍ) (N : HalfPlaneLine),
                P.model.halfPlaneCover u = (D.foot (j, s)).val ∧ u ≠ z ∧
                (hHyperbolicAxis A hA htA).OrthogonalAt N u ∧
                (hHyperbolicAxis B hB htB).OrthogonalAt N z ∧
                hHyperbolicAxis A hA htA ≠ hHyperbolicAxis B hB htB := by
  classical
  let S (s : Fin 2) := D₀.pants (inc.copy (j, s)).1
  have hp (s : Fin 2) := exists_three_cuff_permutation (inc.copy (j, s)).2 (inc.other (j, s))
    (inc.other_ne (j, s)).symm
  choose perm hp₀ hp₁ using hp
  have hpair (s : Fin 2) := (S s).relabel (perm s) |>.exists_canonical_coherent_peripheral_pair
  choose b A₀ A₁ hb₀ hb₁ _htr₀ _htr₁ _hprod q hq using hpair
  let A (s : Fin 2) : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℝ := ![A₀ s, A₁ s]
  have hb (s i : Fin 2) : discCayleyMobius (A s i) = (b s i).val := by
    fin_cases i
    · exact hb₀ s
    · exact hb₁ s
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, hΓ, hpΓ⟩ := M.exists_halfPlaneCover_uniformization
  obtain ⟨Aglobal, hAgΓ, hcovg, hAg, htAg⟩ := (D₀.cuff j).exists_actual_hyperbolic_cover hpΓ
  have hAΓ (s i : Fin 2) : A s i ∈ Γ := by
    apply (hΓ _).mpr
    apply (M.cayley_conjugate_mem_group_iff_deck (A s i)).mp
    change discCayleyMobius (A s i) ∈ M.group
    rw [hb]
    exact (b s i).property.1
  have hindex (s : Fin 2) : (inc.copy.symm ((inc.copy (j, s)).1, perm s 0)).1 = j := by
    rw [hp₀ s]
    exact congrArg Prod.fst (inc.copy.symm_apply_apply (j, s))
  have hK (s : Fin 2) : ∃ K : Matrix.SpecialLinearGroup (Fin 2) ℝ, K ∈ Γ ∧
      (realSLMobius (K * A s 0 * K⁻¹) = realSLMobius Aglobal ∨
        realSLMobius (K * A s 0 * K⁻¹) = realSLMobius Aglobal⁻¹) := by
    apply (S s).exists_canonical_period_global_conjugator (perm s 0) (q s 0) (hq s 0).2.2.1
      (hq s 0).1 (D₀.simple _) hpΓ (A s 0) Aglobal (hAΓ s 0) hAgΓ (hq s 0).2.2.2.2.2
    rw [hindex]
    exact hcovg
  choose K hKΓ hKrel using hK
  obtain ⟨W, hW⟩ := exists_fixed_all_original_deck_words (hg := hg) (e := e) M Γ hΓ
  let aGlobal : Γ := ⟨Aglobal, hAgΓ⟩
  let aPair (s i : Fin 2) : Γ := ⟨A s i, hAΓ s i⟩
  let aJoin (s : Fin 2) : Γ := ⟨K s, hKΓ s⟩
  let w := W aGlobal
  let v (s : Fin 2) := W (aJoin s) * W (aPair s 1) * (W (aJoin s))⁻¹
  refine ⟨w, v, ?_⟩
  intro m P
  obtain ⟨c, f, hsimple, hdistinct, hdecomposing, hmark, himage, hfree⟩ :=
    D₀.exists_marked_cuff_straightening hg hgenus m P.model
  obtain ⟨H, Fd, hH, hFd, _hFC, hword⟩ := hW m P f hmark
  obtain ⟨D, t, hDcuff, htmap, hT⟩ :=
    D₀.exists_marked_realization_with_common_disc_lift m P.model c f hsimple hdistinct
      hdecomposing hmark himage hfree Fd hFd
  let E (a : Γ) := FreeGroup.lift (fun s => P.matrices ((edgeLabelEquiv g).symm s)) (W a)
  let A' := E aGlobal
  have hA' : realSLMobius A' ≠ 1 :=
    original_SL_intertwiner_nontrivial H Aglobal A' hAg (hword aGlobal).1
  have hcov' : Covers P.model.halfPlaneCover A' (c j).toLoop := by
    let := m.surface.toRiemannAtlas.toChartedSpace
    obtain ⟨Δ, hΔ, hpΔ⟩ := P.model.exists_halfPlaneCover_uniformization
    have hA'Γ : A' ∈ Δ := (hΔ A').mpr (canonicalWord_preserves_halfPlaneCover P w)
    have hc := covers_map_of_actual_intertwiner (ContinuousMap.ofClass f) (ContinuousMap.ofClass H)
      hH Aglobal A' (hword aGlobal).1 (D₀.cuff j).toLoop hcovg
    exact covers_of_oriented_free_homotopy hpΔ A' hA'Γ hc
      (s30b_fh_trans (s30b_fh_of_homotopic hmark (D₀.cuff j).toLoop) (hfree j))
  have htA' : 4 < (Matrix.trace A'.val) ^ 2 := by
    let := m.surface.toRiemannAtlas.toChartedSpace
    obtain ⟨Δ, hΔ, hpΔ⟩ := P.model.exists_halfPlaneCover_uniformization
    exact (c j).trace_sq_gt_four_of_actual_covers hpΔ A'
      ((hΔ A').mpr (canonicalWord_preserves_halfPlaneCover P w)) hA' hcov'
  refine ⟨D, t, hA', htA', ?_, ?_⟩
  · rw [hDcuff]
    exact hcov'
  · intro s
    let a := (inc.copy (j, s)).1
    let T := D.pants a
    obtain ⟨F, hseed, hmodel, hquot, _hkernel, _hclosure, _hproj, hcuff⟩ := hT a
    have hCQ : f '' (D₀.component a).val = (D.component a).val := by
      simpa only [htmap] using t.component_image a
    let B : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℝ := fun i => E (aPair s i)
    obtain ⟨bT, hbT, r, hr⟩ := original_intrinsic_peripheral_periods_of_given_lift
      (S s) T hmodel f Fd hFd hCQ hseed F hquot hcuff (perm s) (b s) (A s) B (hb s)
      (fun i => (hword (aPair s i)).2) (q s) (fun i => (hq s i).2.2.1)
      (fun i => (hq s i).1) (fun i => (hq s i).2.2.2.2.1) (fun i => (hq s i).2.2.2.2.2)
    have hstart : (D.seam (j, s)).toRectifiable.curve 0 ∈
        range ((T.relabel (perm s)).cuff 0).curve := by
      change (D.seam (j, s)).curve 0 ∈ range (T.cuff (perm s 0)).curve
      rw [hp₀]
      exact D.seam_start (j, s)
    have hend : (D.seam (j, s)).toRectifiable.curve 1 ∈
        range ((T.relabel (perm s)).cuff 1).curve := by
      change (D.seam (j, s)).curve 1 ∈ range (T.cuff (perm s 1)).curve
      rw [hp₁]
      exact D.seam_end (j, s)
    have hmin : ∀ d : RiemannSurfaceRectifiableCurvePiece (T.relabel (perm s)).riemannSurface,
        range d.curve ⊆ closure (T.relabel (perm s)).kernel →
        d.curve 0 ∈ range ((T.relabel (perm s)).cuff 0).curve →
        d.curve 1 ∈ range ((T.relabel (perm s)).cuff 1).curve →
        (T.relabel (perm s)).model.rectifiableCurveLength (D.seam (j, s)).toRectifiable ≤
          (T.relabel (perm s)).model.rectifiableCurveLength d := by
      intro d hdC hd₀ hd₁
      change (D.pants (inc.copy (j, s)).1).model.rectifiableCurveLength
        (D.seam (j, s)).toRectifiable ≤ (D.pants (inc.copy (j, s)).1).model.rectifiableCurveLength d
      rw [(D.seam (j, s)).toRectifiable_length]
      apply D.seam_minimal (j, s) d hdC
      · change d.curve 0 ∈ range (T.cuff (perm s 0)).curve at hd₀
        rwa [hp₀] at hd₀
      · change d.curve 1 ∈ range (T.cuff (perm s 1)).curve at hd₁
        rwa [hp₁] at hd₁
    obtain ⟨u, z, L, hu, _hz, hne, horth₀, horth₁, haxisne⟩ :=
      (T.relabel (perm s)).shortest_seam_feet_on_given_peripheral_pair hmodel bT (B 0) (B 1)
        (hbT 0) (hbT 1) r (fun i => (hr i).2.2.1) (fun i => (hr i).1)
        (fun i => (hr i).2.2.2.2.1) (fun i => (hr i).2.2.2.2.2)
        (D.seam (j, s)).toRectifiable hstart hend hmin
    let K' := E (aJoin s)
    have hrel : realSLMobius (K' * B 0 * K'⁻¹) = realSLMobius A' ∨
        realSLMobius (K' * B 0 * K'⁻¹) = realSLMobius A'⁻¹ :=
      original_SL_intertwiner_projective_conjugacy H (A s 0) Aglobal (K s) (B 0) A' K'
        (hword (aPair s 0)).1 (hword aGlobal).1 (hword (aJoin s)).1 (hKrel s)
    obtain ⟨hC, htC, hneq, horthA, horthB, haxesne⟩ := actual_common_feet_conjugate_to_main_axis
      (B 0) (B 1) A' K' (original_peripheral_period_nontrivial _ (hr 0).2.2.2.2.1)
      (original_peripheral_period_nontrivial _ (hr 1).2.2.2.2.1) hA'
      (hr 0).2.2.2.2.1 (hr 1).2.2.2.2.1 htA' hrel u z L hne horth₀ horth₁ haxisne
    have hmatrix : FreeGroup.lift (fun z => P.matrices ((edgeLabelEquiv g).symm z)) (v s) =
        K' * B 1 * K'⁻¹ := by
      change FreeGroup.lift _ (W (aJoin s) * W (aPair s 1) * (W (aJoin s))⁻¹) = _
      rw [map_mul, map_mul, map_inv]
    rw [hmatrix]
    refine ⟨hC, htC, K' • u, K' • z, L.realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ K'),
      ?_, hneq, horthA, horthB, haxesne⟩
    change P.model.halfPlaneCover (K' • u) = T.projection ((D.seam (j, s)).curve 0)
    rw [canonicalWord_preserves_halfPlaneCover P (W (aJoin s))]
    have hprojection : T.projection (T.model.halfPlaneCover u) = P.model.halfPlaneCover u := by
      rw [hmodel]
      exact T.projection_eq (originalSLDiscCoordinate u)
    exact hprojection.symm.trans (congrArg T.projection hu)

end LowDimensionalTopology.Geometry.Teichmuller
