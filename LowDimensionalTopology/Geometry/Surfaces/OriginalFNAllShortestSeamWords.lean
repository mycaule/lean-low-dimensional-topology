module

public import LowDimensionalTopology.Geometry.Surfaces.OriginalWordHalfPeriodRigidity
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNFixedSelectedFootWords

/-! One actual main word and any prescribed family of neighboring cuff
labels are retained simultaneously. The same target realization works for
all labels and every actual shortest seam to each specified neighbor. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation Hyperbolic Mobius LiZhongQC
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

/-- Actual fixed-word perpendicular lifts for every shortest seam to each
specified labelled neighbor, on one common marked target realization. -/
def OriginalFNFixedShortestWordGeometry
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {g : ℕ} {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (D₀ : OriginalFNRealization M inc) (hg : 1 < g) (e : X ≃ₜ PolygonQuotient g)
    (j : Fin (3 * g - 3)) {ι : Type*} (κ : ι → Fin 2 → Fin 3)
    (w : FreeGroup (StandardLabels g)) (v : ι → Fin 2 → FreeGroup (StandardLabels g)) : Prop :=
  ∀ (m : MarkedRiemannSurface.{0, 0} R) (P : NormalizedCanonicalFuchsianModel hg e m),
    ∃ (D : OriginalFNRealization P.model inc) (_t : OriginalFNMarkedTransport D₀ m D)
      (hA : realSLMobius (originalFNWordValue P w) ≠ 1)
      (htA : 4 < (Matrix.trace (originalFNWordValue P w).val) ^ 2),
      Covers P.model.halfPlaneCover (originalFNWordValue P w) (D.cuff j).toLoop ∧
      ∀ (i : ι) (s : Fin 2)
        (p : HyperbolicSurfaceC1CurvePiece (D.pants (inc.copy (j, s)).1).model),
        p.curve 0 ∈ range ((D.pants (inc.copy (j, s)).1).cuff (inc.copy (j, s)).2).curve →
        p.curve 1 ∈ range ((D.pants (inc.copy (j, s)).1).cuff (κ i s)).curve →
        (∀ r : RiemannSurfaceRectifiableCurvePiece (D.pants (inc.copy (j, s)).1).riemannSurface,
          range r.curve ⊆ closure (D.pants (inc.copy (j, s)).1).kernel →
          r.curve 0 ∈ range ((D.pants (inc.copy (j, s)).1).cuff (inc.copy (j, s)).2).curve →
          r.curve 1 ∈ range ((D.pants (inc.copy (j, s)).1).cuff (κ i s)).curve →
            ENNReal.ofReal p.length ≤ (D.pants (inc.copy (j, s)).1).model.rectifiableCurveLength r) →
        ∃ (hB : realSLMobius (originalFNWordValue P (v i s)) ≠ 1)
          (htB : 4 < (Matrix.trace (originalFNWordValue P (v i s)).val) ^ 2)
          (u z : ℍ) (N : HalfPlaneLine),
          P.model.halfPlaneCover u = (D.pants (inc.copy (j, s)).1).projection (p.curve 0) ∧ u ≠ z ∧
          (hHyperbolicAxis (originalFNWordValue P w) hA htA).OrthogonalAt N u ∧
          (hHyperbolicAxis (originalFNWordValue P (v i s)) hB htB).OrthogonalAt N z ∧
          hHyperbolicAxis (originalFNWordValue P w) hA htA ≠
            hHyperbolicAxis (originalFNWordValue P (v i s)) hB htB

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- Simultaneously construct all specified original neighbor words. A
single original main period, marking lift and actual target pants realization
serve the whole family. No actual shortest-seam lift is assumed. -/
theorem OriginalFNRealization.exists_fixed_all_shortest_seam_words
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {g : ℕ} {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (D₀ : OriginalFNRealization M inc) (hg : 1 < g) (hR : R.HasGenus g)
    (e : X ≃ₜ PolygonQuotient g) (j : Fin (3 * g - 3))
    {ι : Type*} (κ : ι → Fin 2 → Fin 3)
    (hκ : ∀ i s, (inc.copy (j, s)).2 ≠ κ i s) :
    ∃ (w : FreeGroup (StandardLabels g)) (v : ι → Fin 2 → FreeGroup (StandardLabels g)),
      OriginalFNFixedShortestWordGeometry D₀ hg e j κ w v := by
  classical
  let S (t : ι × Fin 2) := D₀.pants (inc.copy (j, t.2)).1
  have hp (t : ι × Fin 2) := exists_three_cuff_permutation
    (inc.copy (j, t.2)).2 (κ t.1 t.2) (hκ t.1 t.2)
  choose perm hperm₀ hperm₁ using hp
  have hpair (t : ι × Fin 2) := (S t).relabel (perm t) |>.exists_canonical_coherent_peripheral_pair
  choose b A₀ A₁ hb₀ hb₁ _htr₀ _htr₁ _hprod q hq using hpair
  let A (t : ι × Fin 2) : Fin 2 → Deck := ![A₀ t, A₁ t]
  have hb (t : ι × Fin 2) (i : Fin 2) : discCayleyMobius (A t i) = (b t i).val := by
    fin_cases i
    · exact hb₀ t
    · exact hb₁ t
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, hΓ, hpΓ⟩ := M.exists_halfPlaneCover_uniformization
  obtain ⟨Aglobal, hAgΓ, hcovg, hAg, htAg⟩ := (D₀.cuff j).exists_actual_hyperbolic_cover hpΓ
  have hAΓ (t : ι × Fin 2) (i : Fin 2) : A t i ∈ Γ := by
    apply (hΓ _).mpr
    apply (M.cayley_conjugate_mem_group_iff_deck (A t i)).mp
    change discCayleyMobius (A t i) ∈ M.group
    rw [hb]
    exact (b t i).property.1
  have hindex (t : ι × Fin 2) : (inc.copy.symm ((inc.copy (j, t.2)).1, perm t 0)).1 = j := by
    rw [hperm₀ t]
    exact congrArg Prod.fst (inc.copy.symm_apply_apply (j, t.2))
  have hK (t : ι × Fin 2) : ∃ K : Deck, K ∈ Γ ∧
      (realSLMobius (K * A t 0 * K⁻¹) = realSLMobius Aglobal ∨
        realSLMobius (K * A t 0 * K⁻¹) = realSLMobius Aglobal⁻¹) := by
    apply (S t).exists_canonical_period_global_conjugator (perm t 0) (q t 0) (hq t 0).2.2.1
      (hq t 0).1 (D₀.simple _) hpΓ (A t 0) Aglobal (hAΓ t 0) hAgΓ (hq t 0).2.2.2.2.2
    rw [hindex]
    exact hcovg
  choose K hKΓ hKrel using hK
  obtain ⟨W, hW⟩ := exists_fixed_all_original_deck_words (hg := hg) (e := e) M Γ hΓ
  let aGlobal : Γ := ⟨Aglobal, hAgΓ⟩
  let aPair (t : ι × Fin 2) (i : Fin 2) : Γ := ⟨A t i, hAΓ t i⟩
  let aJoin (t : ι × Fin 2) : Γ := ⟨K t, hKΓ t⟩
  let w := W aGlobal
  let v (i : ι) (s : Fin 2) := W (aJoin (i, s)) * W (aPair (i, s) 1) * (W (aJoin (i, s)))⁻¹
  refine ⟨w, v, ?_⟩
  intro m P
  obtain ⟨c, f, hsimple, hdistinct, hdecomposing, hmark, himage, hfree⟩ :=
    D₀.exists_marked_cuff_straightening hg hR m P.model
  obtain ⟨H, Fd, hH, hFd, _hFC, hword⟩ := hW m P f hmark
  obtain ⟨D, transport, hDcuff, htmap, hT⟩ :=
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
  refine ⟨D, transport, hA', htA', ?_, ?_⟩
  · rw [hDcuff]
    exact hcov'
  · intro i s p hp₀ hp₁ hmin
    let t : ι × Fin 2 := (i, s)
    let a := (inc.copy (j, s)).1
    let T := D.pants a
    obtain ⟨F, hseed, hmodel, hquot, _hkernel, _hclosure, _hproj, hcuff⟩ := hT a
    have hCQ : f '' (D₀.component a).val = (D.component a).val := by
      simpa only [htmap] using transport.component_image a
    let B : Fin 2 → Deck := fun k => E (aPair t k)
    obtain ⟨bT, hbT, r, hr⟩ := original_intrinsic_peripheral_periods_of_given_lift
      (S t) T hmodel f Fd hFd hCQ hseed F hquot hcuff (perm t) (b t) (A t) B (hb t)
      (fun k => (hword (aPair t k)).2) (q t) (fun k => (hq t k).2.2.1)
      (fun k => (hq t k).1) (fun k => (hq t k).2.2.2.2.1) (fun k => (hq t k).2.2.2.2.2)
    have hstart : p.toRectifiable.curve 0 ∈ range ((T.relabel (perm t)).cuff 0).curve := by
      change p.curve 0 ∈ range (T.cuff (perm t 0)).curve
      rw [hperm₀ t]
      exact hp₀
    have hend : p.toRectifiable.curve 1 ∈ range ((T.relabel (perm t)).cuff 1).curve := by
      change p.curve 1 ∈ range (T.cuff (perm t 1)).curve
      rw [hperm₁ t]
      exact hp₁
    have hminimum : ∀ d : RiemannSurfaceRectifiableCurvePiece (T.relabel (perm t)).riemannSurface,
        range d.curve ⊆ closure (T.relabel (perm t)).kernel →
        d.curve 0 ∈ range ((T.relabel (perm t)).cuff 0).curve →
        d.curve 1 ∈ range ((T.relabel (perm t)).cuff 1).curve →
        (T.relabel (perm t)).model.rectifiableCurveLength p.toRectifiable ≤
          (T.relabel (perm t)).model.rectifiableCurveLength d := by
      intro d hdC hd₀ hd₁
      change T.model.rectifiableCurveLength p.toRectifiable ≤ T.model.rectifiableCurveLength d
      rw [p.toRectifiable_length]
      apply hmin d hdC
      · change d.curve 0 ∈ range (T.cuff (perm t 0)).curve at hd₀
        rwa [hperm₀ t] at hd₀
      · change d.curve 1 ∈ range (T.cuff (perm t 1)).curve at hd₁
        rwa [hperm₁ t] at hd₁
    obtain ⟨u, z, L, hu, _hz, hne, horth₀, horth₁, haxisne⟩ :=
      (T.relabel (perm t)).shortest_seam_feet_on_given_peripheral_pair hmodel bT (B 0) (B 1)
        (hbT 0) (hbT 1) r (fun k => (hr k).2.2.1) (fun k => (hr k).1)
        (fun k => (hr k).2.2.2.2.1) (fun k => (hr k).2.2.2.2.2)
        p.toRectifiable hstart hend hminimum
    let K' := E (aJoin t)
    have hrel : realSLMobius (K' * B 0 * K'⁻¹) = realSLMobius A' ∨
        realSLMobius (K' * B 0 * K'⁻¹) = realSLMobius A'⁻¹ :=
      original_SL_intertwiner_projective_conjugacy H (A t 0) Aglobal (K t) (B 0) A' K'
        (hword (aPair t 0)).1 (hword aGlobal).1 (hword (aJoin t)).1 (hKrel t)
    obtain ⟨hC, htC, hneq, horthA, horthB, haxesne⟩ := actual_common_feet_conjugate_to_main_axis
      (B 0) (B 1) A' K' (original_peripheral_period_nontrivial _ (hr 0).2.2.2.2.1)
      (original_peripheral_period_nontrivial _ (hr 1).2.2.2.2.1) hA'
      (hr 0).2.2.2.2.1 (hr 1).2.2.2.2.1 htA' hrel u z L hne horth₀ horth₁ haxisne
    have hmatrix : originalFNWordValue P (v i s) = K' * B 1 * K'⁻¹ := by
      change FreeGroup.lift _ (W (aJoin t) * W (aPair t 1) * (W (aJoin t))⁻¹) = _
      rw [map_mul, map_mul, map_inv]
    rw [hmatrix]
    refine ⟨hC, htC, K' • u, K' • z, L.realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ K'),
      ?_, hneq, horthA, horthB, haxesne⟩
    rw [canonicalWord_preserves_halfPlaneCover P (W (aJoin t))]
    have hprojection : T.projection (T.model.halfPlaneCover u) = P.model.halfPlaneCover u := by
      rw [hmodel]
      exact T.projection_eq (originalSLDiscCoordinate u)
    exact hprojection.symm.trans (congrArg T.projection hu)

end LowDimensionalTopology.Geometry.Teichmuller
