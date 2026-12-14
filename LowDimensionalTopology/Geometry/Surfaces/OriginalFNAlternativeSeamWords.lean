module

public import LowDimensionalTopology.Geometry.Surfaces.OriginalFNAllShortestSeamWords
public import LowDimensionalTopology.Geometry.Surfaces.OriginalFNSelectedFootLinearDistance

/-! Actual other labelled seam feet on the same fixed main word, with
their original neighboring words and one globally constant half-period. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation Hyperbolic Mobius LiZhongQC

/-- The other specified genuine shortest seam on the same intrinsic copy. -/
structure OriginalFNLabelledShortestSeam
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {g : ℕ} {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (D : OriginalFNRealization M inc) (s : Fin (3 * g - 3) × Fin 2) (k : Fin 3) where
  seam : HyperbolicSurfaceC1CurvePiece (D.pants (inc.copy s).1).model
  geodesic : IsOriginalGeodesicArc (D.pants (inc.copy s).1).model seam.curve
  closed : range seam.curve ⊆ closure (D.pants (inc.copy s).1).kernel
  interior : ∀ a ∈ Ioo (0 : I) 1, seam.curve a ∈ (D.pants (inc.copy s).1).kernel
  start : seam.curve 0 ∈ range ((D.pants (inc.copy s).1).cuff (inc.copy s).2).curve
  finish : seam.curve 1 ∈ range ((D.pants (inc.copy s).1).cuff k).curve
  start_orthogonal : HasRegularOrthogonalInwardGerms (D.pants (inc.copy s).1).riemannSurface
    (range seam.curve ∩ (D.pants (inc.copy s).1).kernel)
    (range ((D.pants (inc.copy s).1).cuff (inc.copy s).2).curve) (seam.curve 0)
  finish_orthogonal : HasRegularOrthogonalInwardGerms (D.pants (inc.copy s).1).riemannSurface
    (range seam.curve ∩ (D.pants (inc.copy s).1).kernel)
    (range ((D.pants (inc.copy s).1).cuff k).curve) (seam.curve 1)
  minimal : ∀ r : RiemannSurfaceRectifiableCurvePiece (D.pants (inc.copy s).1).riemannSurface,
    range r.curve ⊆ closure (D.pants (inc.copy s).1).kernel →
    r.curve 0 ∈ range ((D.pants (inc.copy s).1).cuff (inc.copy s).2).curve →
    r.curve 1 ∈ range ((D.pants (inc.copy s).1).cuff k).curve →
      ENNReal.ofReal seam.length ≤ (D.pants (inc.copy s).1).model.rectifiableCurveLength r
  foot : range (D.cuff s.1).curve
  foot_projection : foot.val = (D.pants (inc.copy s).1).projection (seam.curve 0)

theorem OriginalFNRealization.nonempty_labelled_shortest_seam
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {g : ℕ} {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (D : OriginalFNRealization M inc) (s : Fin (3 * g - 3) × Fin 2)
    (k : Fin 3) (hk : (inc.copy s).2 ≠ k) : Nonempty (OriginalFNLabelledShortestSeam D s k) := by
  obtain ⟨p, hg, hc, hi, h₀, h₁, ho₀, ho₁, hm⟩ :=
    (D.pants (inc.copy s).1).exists_shortest_orthogonal_c1_seam (inc.copy s).2 k hk
  let c : range (D.cuff s.1).curve := by
    refine ⟨(D.pants (inc.copy s).1).projection (p.curve 0), ?_⟩
    let z : range ((D.pants (inc.copy s).1).cuff (inc.copy s).2).curve := ⟨p.curve 0, h₀⟩
    have hz := ((D.pants (inc.copy s).1).cuffMap (inc.copy s).2 z).property
    rw [(D.pants (inc.copy s).1).cuffMap_val (inc.copy s).2 z] at hz
    simpa only [z, Prod.eta, Equiv.symm_apply_apply] using hz
  exact ⟨⟨p, hg, hc, hi, h₀, h₁, ho₀, ho₁, hm, c, rfl⟩⟩

/-- Both kinds of seam on both sides use one actual target and main word.
The selected old feet are the literal feet of the original FN record. -/
structure OriginalFNAlternativeWordFootLift
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {g : ℕ} {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (D₀ : OriginalFNRealization M inc) (hg : 1 < g) (e : X ≃ₜ PolygonQuotient g)
    (j : Fin (3 * g - 3)) (κ : Fin 2 → Fin 3)
    (w : FreeGroup (StandardLabels g)) (v : Fin 2 → Fin 2 → FreeGroup (StandardLabels g))
    (m : MarkedRiemannSurface.{0, 0} R) (P : NormalizedCanonicalFuchsianModel hg e m) where
  selected : OriginalFNWordFootLift D₀ hg e j w (v 0) m P
  alternative : ∀ s : Fin 2, OriginalFNLabelledShortestSeam selected.target (j, s) (κ s)
  pair : ∀ s : Fin 2, OriginalWordHalfPeriodLift P w (fun i => v i s)
  pair_cuff : ∀ s, (pair s).cuff = selected.target.cuff j
  pair_selected_lift : ∀ s, (pair s).lift 0 = selected.foot s
  pair_alternative_projection : ∀ s,
    P.model.halfPlaneCover ((pair s).lift 1) = (alternative s).foot.val

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- The fixed all-shortest-word construction supplies the actual two-foot
records with the original selected feet as their literal first endpoints. -/
theorem OriginalFNFixedShortestWordGeometry.nonempty_alternative_wordFootLift
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {g : ℕ} {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    {D₀ : OriginalFNRealization M inc} {hg : 1 < g} {e : X ≃ₜ PolygonQuotient g}
    {j : Fin (3 * g - 3)} {κ : Fin 2 → Fin 3}
    (hκ : ∀ s, (inc.copy (j, s)).2 ≠ κ s)
    {w : FreeGroup (StandardLabels g)} {v : Fin 2 → Fin 2 → FreeGroup (StandardLabels g)}
    (h : OriginalFNFixedShortestWordGeometry D₀ hg e j
      (fun i s => if i = 0 then inc.other (j, s) else κ s) w v)
    (m : MarkedRiemannSurface.{0, 0} R) (P : NormalizedCanonicalFuchsianModel hg e m) :
    Nonempty (OriginalFNAlternativeWordFootLift D₀ hg e j κ w v m P) := by
  classical
  obtain ⟨D, t, hA, htA, hcov, hfeet⟩ := h m P
  have hselected (s : Fin 2) := hfeet 0 s (D.seam (j, s))
    (D.seam_start (j, s)) (by simpa only [ite_true] using D.seam_end (j, s))
    (by simpa only [ite_true] using D.seam_minimal (j, s))
  choose hB htB u z N hu hne ho hbo haxes using hselected
  let T : OriginalFNWordFootLift D₀ hg e j w (v 0) m P :=
    ⟨D, t, hA, htA, hcov, hB, htB, u, z, N, hu, hne, ho, hbo, haxes⟩
  have hnew (s : Fin 2) := D.nonempty_labelled_shortest_seam (j, s) (κ s) (hκ s)
  let a (s : Fin 2) := Classical.choice (hnew s)
  have hsecond (s : Fin 2) := hfeet 1 s (a s).seam (a s).start
    (by simpa only [show ¬(1 : Fin 2) = 0 from by decide, ite_false] using (a s).finish)
    (by simpa only [show ¬(1 : Fin 2) = 0 from by decide, ite_false] using (a s).minimal)
  choose hC htC u' z' N' hu' hne' ho' hco' haxes' using hsecond
  let pair (s : Fin 2) : OriginalWordHalfPeriodLift P w (fun i => v i s) :=
    { cuff := D.cuff j
      simple := D.simple j
      main_nontrivial := hA
      main_trace := htA
      main_covers := hcov
      foot := ![D.foot (j, s), (a s).foot]
      lift := ![u s, u' s]
      projection := by intro i; fin_cases i; exact hu s; exact (hu' s).trans (a s).foot_projection.symm
      neighbor_nontrivial := by intro i; fin_cases i; exact hB s; exact hC s
      neighbor_trace := by intro i; fin_cases i; exact htB s; exact htC s
      perpendicular := ![N s, N' s]
      main_orthogonal := by intro i; fin_cases i; exact ho s; exact ho' s
      neighbor_orthogonal := by intro i; fin_cases i; exact ⟨z s, hbo s⟩; exact ⟨z' s, hco' s⟩
      axes_ne := by intro i; fin_cases i; exact haxes s; exact haxes' s
      phase_sq := D.foot_phase_sq_eq_one_of_shortest_seam (j, s) (κ s) (hκ s)
        (a s).seam (a s).start (a s).finish (a s).minimal (a s).foot (a s).foot_projection }
  refine ⟨⟨T, a, pair, fun _ => rfl, fun _ => rfl, ?_⟩⟩
  intro s
  exact (hu' s).trans (a s).foot_projection.symm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- Simultaneously produce the other labelled seam and both fixed neighbor
words on each side, with one fixed half-period integer across every target. -/
theorem OriginalFNRealization.exists_fixed_alternative_seam_word_indices
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {g : ℕ} {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (D₀ : OriginalFNRealization M inc) (hg : 1 < g) (hR : R.HasGenus g)
    {e : X ≃ₜ PolygonQuotient g}
    (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R hg e)
    (hAlt : ∀ m : MarkedRiemannSurface.{0, 0} R,
      Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA m))
    (j : Fin (3 * g - 3)) :
    ∃ (κ : Fin 2 → Fin 3) (w : FreeGroup (StandardLabels g))
      (v : Fin 2 → Fin 2 → FreeGroup (StandardLabels g)) (k : Fin 2 → ℤ),
      (∀ s, (inc.copy (j, s)).2 ≠ κ s ∧ inc.other (j, s) ≠ κ s) ∧
      (∀ (m : MarkedRiemannSurface.{0, 0} R) (P : NormalizedCanonicalFuchsianModel hg e m),
        Nonempty (OriginalFNAlternativeWordFootLift D₀ hg e j κ w v m P)) ∧
      ∀ (m : MarkedRiemannSurface.{0, 0} R) (P : NormalizedCanonicalFuchsianModel hg e m)
        (T : OriginalFNAlternativeWordFootLift D₀ hg e j κ w v m P)
        (E : OriginalFNPositiveWordFrame (originalFNWordValue P w)) (s : Fin 2),
        Real.log (E.frame⁻¹ • (T.pair s).lift 1).im -
          Real.log (E.frame⁻¹ • T.selected.foot s).im =
            (k s : ℝ) / 2 * (T.selected.target.cuff j).length.toReal := by
  classical
  have hp (s : Fin 2) := exists_three_cuff_permutation (inc.copy (j, s)).2 (inc.other (j, s))
    (inc.other_ne (j, s)).symm
  choose perm hp₀ hp₁ using hp
  let κ (s : Fin 2) := perm s 2
  have hκ (s : Fin 2) : (inc.copy (j, s)).2 ≠ κ s ∧ inc.other (j, s) ≠ κ s := by
    constructor
    · rw [← hp₀ s]
      exact (perm s).injective.ne (by decide)
    · rw [← hp₁ s]
      exact (perm s).injective.ne (by decide)
  let K (i : Fin 2) (s : Fin 2) := if i = 0 then inc.other (j, s) else κ s
  have hK (i : Fin 2) (s : Fin 2) : (inc.copy (j, s)).2 ≠ K i s := by
    dsimp only [K]
    split_ifs
    · exact (inc.other_ne (j, s)).symm
    · exact (hκ s).1
  obtain ⟨w, v, hwords⟩ := D₀.exists_fixed_all_shortest_seam_words hg hR e j K hK
  have hdata (m : MarkedRiemannSurface.{0, 0} R) (P : NormalizedCanonicalFuchsianModel hg e m) :=
    OriginalFNFixedShortestWordGeometry.nonempty_alternative_wordFootLift (fun s => (hκ s).1) hwords m P
  have hgeom (s : Fin 2) : OriginalWordHalfPeriodGeometry R hg e w (fun i => v i s) := by
    intro m P
    obtain ⟨T⟩ := hdata m P
    exact ⟨T.pair s⟩
  have hindex (s : Fin 2) := exists_fixed_word_half_period_index hR hA hAlt (hgeom s)
  choose k hk using hindex
  refine ⟨κ, w, v, k, hκ, hdata, ?_⟩
  intro m P T E s
  have h := hk s m P (T.pair s) E
  change Real.log (E.frame⁻¹ • (T.pair s).lift 1).im -
    Real.log (E.frame⁻¹ • (T.pair s).lift 0).im = _ at h
  rw [T.pair_cuff s, T.pair_selected_lift s] at h
  exact h

end LowDimensionalTopology.Geometry.Teichmuller
