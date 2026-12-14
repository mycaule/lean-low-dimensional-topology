module

public import LowDimensionalTopology.Geometry.Surfaces.OriginalFNAlternativeSeamWords

/-! Both actual other seam feet give the same full real FN twist, with
one globally fixed integral half-length correction on the whole domain. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation Hyperbolic Mobius LiZhongQC

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- The other actual shortest-seam feet, with their fixed original words,
have genuine signed separation `τ + (n/2)ℓ`, for one integer on the whole
Fricke image. The feet, covering axes and two actual labelled seams are all
retained in the target record. -/
theorem OriginalFNRealization.exists_alternative_foot_linear_distance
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
    ∃ (κ : Fin 2 → Fin 3) (w : FreeGroup (StandardLabels g))
      (v : Fin 2 → Fin 2 → FreeGroup (StandardLabels g)) (n : ℤ),
      (∀ s, (inc.copy (j, s)).2 ≠ κ s ∧ inc.other (j, s) ≠ κ s) ∧
      (∀ (m : MarkedRiemannSurface.{0, 0} R) (P : NormalizedCanonicalFuchsianModel hg e m),
        Nonempty (OriginalFNAlternativeWordFootLift D₀ hg e j κ w v m P)) ∧
      ∀ (m : MarkedRiemannSurface.{0, 0} R) (P : NormalizedCanonicalFuchsianModel hg e m)
        (T : OriginalFNAlternativeWordFootLift D₀ hg e j κ w v m P)
        (E : OriginalFNPositiveWordFrame (originalFNWordValue P w)),
        originalFNFootLogSeparation E.frame (fun s => (T.pair s).lift 1) =
          originalFNRescaledRealTwistCoordinate R hg hR hA hAlt D₀ Θ (originalFNModelFrickePoint hA P) j +
            (n : ℝ) / 2 * (T.selected.target.cuff j).length.toReal ∧
        dist ((T.pair 0).lift 1) ((T.pair 1).lift 1) =
          |originalFNRescaledRealTwistCoordinate R hg hR hA hAlt D₀ Θ (originalFNModelFrickePoint hA P) j +
            (n : ℝ) / 2 * (T.selected.target.cuff j).length.toReal| := by
  obtain ⟨κ, w, v, k, hκ, hdata, hindex⟩ :=
    D₀.exists_fixed_alternative_seam_word_indices hg hR hA hAlt j
  have hgeom : OriginalFNFixedFootWordGeometry D₀ hg e j w (v 0) := by
    intro m P
    obtain ⟨T⟩ := hdata m P
    refine ⟨T.selected.target, T.selected.transport, T.selected.main_nontrivial,
      T.selected.main_trace, T.selected.main_covers, ?_⟩
    intro s
    exact ⟨T.selected.neighbor_nontrivial s, T.selected.neighbor_trace s,
      T.selected.foot s, T.selected.neighborFoot s, T.selected.perpendicular s,
      T.selected.foot_projection s, T.selected.foot_ne_neighbor s,
      T.selected.main_orthogonal s, T.selected.neighbor_orthogonal s, T.selected.axes_ne s⟩
  obtain ⟨a, hold⟩ := D₀.exists_selected_foot_linear_distance_of_geometry
    hg hR hA hAlt Θ hphase j w (v 0) hgeom
  refine ⟨κ, w, v, k 1 - k 0 - 2 * a, hκ, hdata, ?_⟩
  intro m P T E
  have h₀ := hindex m P T E 0
  have h₁ := hindex m P T E 1
  have hselected := (hold m P T.selected E).1
  have hsep : originalFNFootLogSeparation E.frame (fun s => (T.pair s).lift 1) =
      originalFNRescaledRealTwistCoordinate R hg hR hA hAlt D₀ Θ (originalFNModelFrickePoint hA P) j +
        ((k 1 - k 0 - 2 * a : ℤ) : ℝ) / 2 * (T.selected.target.cuff j).length.toReal := by
    unfold originalFNFootLogSeparation at hselected ⊢
    push_cast
    nlinarith only [h₀, h₁, hselected]
  refine ⟨hsep, ?_⟩
  have habs := originalFNFootLogSeparation_abs_eq_dist (originalFNWordValue P w)
    T.selected.main_nontrivial T.selected.main_trace E (fun s => (T.pair s).lift 1)
    (fun s => (T.pair s).perpendicular 1) (fun s => (T.pair s).main_orthogonal 1)
  exact habs.symm.trans (congrArg (fun r : ℝ => |r|) hsep)

end LowDimensionalTopology.Geometry.Teichmuller
