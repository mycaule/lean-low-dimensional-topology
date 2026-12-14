module

public import LowDimensionalTopology.Geometry.Surfaces.OriginalFNSelectedWordFootData
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNGivenWordRealBranch
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNRescaledRealTwistCoordinate

/-! The two actual fixed-word selected feet have signed distance equal to
the full original real twist plus one fixed integral cuff-length correction.
The same words, lifts, and correction work across all marked targets. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation Hyperbolic Mobius LiZhongQC

/-- The literal Fricke point of any actual normalized canonical target model. -/
def originalFNModelFrickePoint
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {g : ℕ} {hg : 1 < g} {e : X ≃ₜ PolygonQuotient g}
    (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R hg e)
    {m : MarkedRiemannSurface.{0, 0} R} (P : NormalizedCanonicalFuchsianModel hg e m) :
    nativeFrickeImage hA :=
  ⟨flattenFirstBookData P.firstBookCoordinates, ⟨TeichmullerSpace.mk m, finiteFrickeCoordinates_eq_model hA P⟩⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- The same already selected original words give an actual linear signed
foot separation, for every positive main frame and every genuine target
realization carrying those words. No target foot choice changes the integer. -/
theorem OriginalFNRealization.exists_selected_foot_linear_distance_of_geometry
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {g : ℕ} (hg : 1 < g) (hR : R.HasGenus g) {e : X ≃ₜ PolygonQuotient g}
    (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R hg e)
    (hAlt : ∀ m : MarkedRiemannSurface.{0, 0} R,
      Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA m))
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (D₀ : OriginalFNRealization M inc)
    (Θ : C(nativeFrickeImage hA, Fin (3 * g - 3) → ℝ))
    (hphase : ∀ (m : MarkedRiemannSurface.{0, 0} R)
      (N : HyperbolicSurfaceModel m.surface.toRiemannSurface) (D : OriginalFNRealization N inc)
      (_transport : OriginalFNMarkedTransport D₀ m D) (j : Fin (3 * g - 3)),
      Circle.exp (Θ ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
        ⟨TeichmullerSpace.mk m, rfl⟩⟩ j) = D.phase j)
    (j : Fin (3 * g - 3))
    (w : FreeGroup (StandardLabels g)) (v : Fin 2 → FreeGroup (StandardLabels g))
    (hgeometry : OriginalFNFixedFootWordGeometry D₀ hg e j w v) :
    ∃ k : ℤ, ∀ (m : MarkedRiemannSurface.{0, 0} R) (P : NormalizedCanonicalFuchsianModel hg e m)
      (T : OriginalFNWordFootLift D₀ hg e j w v m P)
      (E : OriginalFNPositiveWordFrame (originalFNWordValue P w)),
      originalFNFootLogSeparation E.frame T.foot =
        originalFNRescaledRealTwistCoordinate R hg hR hA hAlt D₀ Θ (originalFNModelFrickePoint hA P) j -
          (k : ℝ) * (T.target.cuff j).length.toReal ∧
      dist (T.foot 0) (T.foot 1) =
        |originalFNRescaledRealTwistCoordinate R hg hR hA hAlt D₀ Θ (originalFNModelFrickePoint hA P) j -
          (k : ℝ) * (T.target.cuff j).length.toReal| := by
  let φ : C(nativeFrickeImage hA, Fin (3 * g - 3) → Circle) :=
    ⟨fun x s => Circle.exp (Θ x s), continuous_pi fun s =>
      Circle.exp.continuous.comp ((continuous_apply s).comp Θ.continuous)⟩
  obtain ⟨ψ, k, _ha, _hexp, hshift, _hinj, hformula⟩ :=
    D₀.exists_fixed_word_real_twist_compatible_branch_of_geometry hR hA hAlt φ Θ hphase (fun _ => rfl)
      j w v hgeometry
  refine ⟨k, ?_⟩
  intro m P T E
  let x := originalFNModelFrickePoint hA P
  let A := originalFNWordValue P w
  let B := fun s => originalFNWordValue P (v s)
  have hheight (s : Fin 2) := raw_parameter_commonFoot_height A (B s) E.frame
    T.main_nontrivial T.main_trace (T.neighbor_nontrivial s) (T.neighbor_trace s)
    (T.foot s) (T.perpendicular s) (T.main_orthogonal s) ⟨_, T.neighbor_orthogonal s⟩ (T.axes_ne s)
    (E.scalar • A.val) (B s).val E.scalar 1 E.plus E.minus E.scalar_ne_zero rfl one_ne_zero
    (by simp) E.minus_pos E.gap E.diagonal
  have hψ : ψ x.val = (2 * Real.pi / Real.log (E.plus / E.minus)) *
      originalFNFootLogSeparation E.frame T.foot := by
    change ψ (flattenFirstBookData P.firstBookCoordinates) = _
    rw [hformula m P E.frame E.scalar E.plus E.minus E.scalar_ne_zero E.minus_pos E.gap E.diagonal]
    unfold originalFNFootLogSeparation
    rw [(hheight 1).2.2, (hheight 0).2.2]
    rfl
  let := m.surface.toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, hΓ, hp⟩ := P.model.exists_halfPlaneCover_uniformization
  have hAΓ : A ∈ Γ := (hΓ A).mpr (canonicalWord_preserves_halfPlaneCover P w)
  have hperiod := ((T.target.cuff j).full_period_of_raw_parameter_frame hp A E.frame hAΓ
    T.main_nontrivial T.main_trace T.main_covers (E.scalar • A.val) E.scalar E.plus E.minus
    E.scalar_ne_zero rfl E.minus_pos E.gap E.diagonal).1
  rw [hperiod] at hψ
  have hpoint : (⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
      ⟨TeichmullerSpace.mk m, rfl⟩⟩ : nativeFrickeImage hA) = x :=
    Subtype.ext (finiteFrickeCoordinates_eq_model hA P)
  have hlen : frickeGeodesicLength R hg hR hA hAlt (D₀.cuff j).toLoop x =
      (T.target.cuff j).length.toReal := by
    rw [← hpoint]
    exact frickeGeodesicLength_coordinates_eq R hg hR hA hAlt (D₀.cuff j).toLoop
      m P.model (T.target.cuff j) (T.transport.cuff_orientation j)
  have hsep : originalFNFootLogSeparation E.frame T.foot =
      originalFNRescaledRealTwistCoordinate R hg hR hA hAlt D₀ Θ x j -
        (k : ℝ) * (T.target.cuff j).length.toReal := by
    change originalFNFootLogSeparation E.frame T.foot =
      frickeGeodesicLength R hg hR hA hAlt (D₀.cuff j).toLoop x / (2 * Real.pi) * Θ x j - _
    rw [hlen, hshift x, hψ]
    field_simp [Real.pi_ne_zero, (T.target.cuff j).length_toReal_pos.ne']
    ring
  exact ⟨hsep, (originalFNFootLogSeparation_abs_eq_dist A T.main_nontrivial T.main_trace
    E T.foot T.perpendicular T.main_orthogonal).symm.trans (congrArg (fun t : ℝ => |t|) hsep)⟩

/-- Construct the fixed main and adjacent words and all actual foot lifts;
their full signed separation is the same real twist minus one globally
fixed integer multiple of the actual complete cuff length. -/
theorem OriginalFNRealization.exists_fixed_selected_foot_linear_distance
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {g : ℕ} (hg : 1 < g) (hR : R.HasGenus g) {e : X ≃ₜ PolygonQuotient g}
    (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R hg e)
    (hAlt : ∀ m : MarkedRiemannSurface.{0, 0} R,
      Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA m))
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (D₀ : OriginalFNRealization M inc)
    (Θ : C(nativeFrickeImage hA, Fin (3 * g - 3) → ℝ))
    (hphase : ∀ (m : MarkedRiemannSurface.{0, 0} R)
      (N : HyperbolicSurfaceModel m.surface.toRiemannSurface) (D : OriginalFNRealization N inc)
      (_transport : OriginalFNMarkedTransport D₀ m D) (j : Fin (3 * g - 3)),
      Circle.exp (Θ ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
        ⟨TeichmullerSpace.mk m, rfl⟩⟩ j) = D.phase j)
    (j : Fin (3 * g - 3)) :
    ∃ (w : FreeGroup (StandardLabels g)) (v : Fin 2 → FreeGroup (StandardLabels g)) (k : ℤ),
      (∀ (m : MarkedRiemannSurface.{0, 0} R) (P : NormalizedCanonicalFuchsianModel hg e m),
        Nonempty (OriginalFNWordFootLift D₀ hg e j w v m P)) ∧
      ∀ (m : MarkedRiemannSurface.{0, 0} R) (P : NormalizedCanonicalFuchsianModel hg e m)
        (T : OriginalFNWordFootLift D₀ hg e j w v m P)
        (E : OriginalFNPositiveWordFrame (originalFNWordValue P w)),
        originalFNFootLogSeparation E.frame T.foot =
          originalFNRescaledRealTwistCoordinate R hg hR hA hAlt D₀ Θ (originalFNModelFrickePoint hA P) j -
            (k : ℝ) * (T.target.cuff j).length.toReal ∧
        dist (T.foot 0) (T.foot 1) =
          |originalFNRescaledRealTwistCoordinate R hg hR hA hAlt D₀ Θ (originalFNModelFrickePoint hA P) j -
            (k : ℝ) * (T.target.cuff j).length.toReal| := by
  obtain ⟨w, v, hgeometry⟩ := D₀.exists_fixed_selected_foot_words hg hR e j
  obtain ⟨k, hk⟩ := D₀.exists_selected_foot_linear_distance_of_geometry hg hR hA hAlt Θ hphase j w v hgeometry
  exact ⟨w, v, k, OriginalFNFixedFootWordGeometry.nonempty_wordFootLift hgeometry, hk⟩

end LowDimensionalTopology.Geometry.Teichmuller
