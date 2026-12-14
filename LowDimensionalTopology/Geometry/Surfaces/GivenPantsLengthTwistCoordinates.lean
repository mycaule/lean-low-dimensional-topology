module

public import LowDimensionalTopology.Geometry.Surfaces.GivenGeodesicPantsReference
public import LowDimensionalTopology.Geometry.Surfaces.PositiveLengthAngleTwist
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNFullCoordinates
public import LowDimensionalTopology.Geometry.Teichmuller.NativePantsInteriorCoordinates
public import LowDimensionalTopology.Geometry.Surfaces.EssentialSimpleCircleRangeClassUnconditional

/-! Full original FN length-unit twist coordinates for a prescribed labelled
geodesic pants system. The continuous real branch and its genuine original
BV phases are retained, rather than replacing twists by circle coordinates. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation

set_option backward.isDefEq.respectTransparency false in
/-- The actual simple geodesic loop and any original simple circle with
the same trace determine the same full marked spectral coordinate. -/
theorem frickeMarkedLengthSpectrum_geodesic_circle_eq
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g) {e : X ≃ₜ PolygonQuotient g}
    (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R (Nat.lt_of_succ_le hg) e)
    (hAlt : ∀ m : MarkedRiemannSurface.{0, 0} R,
      Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA m))
    {M : HyperbolicSurfaceModel R.toRiemannSurface}
    (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (c : EssentialSimpleCircle X) (hc : range c.val = range q.curve)
    (t : nativeFrickeImage hA) :
    (frickeMarkedLengthSpectrum R hg hR hA hAlt t c.freeClass : ℝ) =
      frickeGeodesicLength R (Nat.lt_of_succ_le hg) hR hA hAlt q.toLoop t := by
  let := R.compactSpace
  let := R.t2Space
  obtain ⟨d, hd, hdfree⟩ := q.exists_essentialSimpleCircle hq
  have hclass : c.freeClass = d.freeClass := c.freeClass_eq_of_range_eq d (hc.trans hd.symm)
  rw [hclass]
  let := nativeFrickeTopology hA
  let s := (nativeFrickeHomeomorph hA hAlt).symm t
  change markedGeodesicLength R hg hR (circleRepresentativeLoop d.val) s =
    markedGeodesicLength R hg hR q.toLoop s
  refine Quotient.inductionOn s ?_
  intro m
  exact congrArg ENNReal.toReal (LiZhongQC.s30b_fhl_congr _
    (LiZhongQC.s30b_fh_map m.markingMap.continuous hdfree))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- For the specified original geodesic pants system the full actual
length-spectrum image is the product of its labelled positive cuff lengths
and all real twists in length units. Reference data and the full angle
branch are constructed, and their original BV phase formula is retained. -/
theorem exists_givenPants_length_twist_spectral_coordinates
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g) {e : X ≃ₜ PolygonQuotient g}
    (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R (Nat.lt_of_succ_le hg) e)
    (hAlt : ∀ m : MarkedRiemannSurface.{0, 0} R,
      Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA m))
    (M : HyperbolicSurfaceModel R.toRiemannSurface)
    (L : Fin (3 * g - 3) → EssentialSimpleCircle X)
    (hinj : Function.Injective (fun j => range (L j).val))
    (hsys : IsGeodesicDecomposingSystem M (range (fun j => range (L j).val))) :
    ∃ (inc : OriginalFNCuffIncidence g) (D₀ : OriginalFNRealization M inc)
      (Θ : C(nativeFrickeImage hA, Fin (3 * g - 3) → ℝ))
      (H : nativeNonnegativeLengthImage R hg hR hA hAlt ≃ₜ
        ((Fin (3 * g - 3) → Ioi (0 : ℝ)) × (Fin (3 * g - 3) → ℝ))),
      (∀ j, range (D₀.cuff j).curve = range (L j).val) ∧
      (∀ x j, ((H x).1 j : ℝ) = (x.val (L j).freeClass : ℝ)) ∧
      (∀ x j, (H x).2 j = (x.val (L j).freeClass : ℝ) / (2 * Real.pi) *
        Θ ((nativeNonnegativeLengthHomeomorph R hg hR hA hAlt).symm x) j) ∧
      ∀ (m : MarkedRiemannSurface.{0, 0} R)
        (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
        (D : OriginalFNRealization N inc) (_transport : OriginalFNMarkedTransport D₀ m D)
        (j : Fin (3 * g - 3)),
        Circle.exp (Θ ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
          ⟨TeichmullerSpace.mk m, rfl⟩⟩ j) = D.phase j := by
  obtain ⟨inc, D₀, htrace⟩ := exists_original_fn_reference_with_given_geodesic_circles R hg hR M L hinj hsys
  let t₀ : nativeFrickeImage hA :=
    ⟨finiteFrickeCoordinates hA (TeichmullerSpace.basePoint R), ⟨TeichmullerSpace.basePoint R, rfl⟩⟩
  obtain ⟨φ, Θ, _hzero, hΘ, _ha, he⟩ := exists_originalFNAnalyticRealCoordinates_from_reference
    R (Nat.lt_of_succ_le hg) hR hA hAlt D₀ t₀
  have hφ (m : MarkedRiemannSurface.{0, 0} R)
      (N : HyperbolicSurfaceModel m.surface.toRiemannSurface) (D : OriginalFNRealization N inc)
      (u : OriginalFNMarkedTransport D₀ m D) (j : Fin (3 * g - 3)) :
      φ ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m), ⟨TeichmullerSpace.mk m, rfl⟩⟩ j =
        D.phase j :=
    (congrFun (hΘ j) _).symm.trans (he m N D u j).2
  let F := originalFNRealCoordinateMap R (Nat.lt_of_succ_le hg) hR hA hAlt D₀ Θ
  have hF := originalFNRealCoordinateMap_isHomeomorph_proved
    R (Nat.lt_of_succ_le hg) hR hA hAlt D₀ φ Θ hφ hΘ
  let S := nativeNonnegativeLengthHomeomorph R hg hR hA hAlt
  let H := S.symm.trans ((hF.homeomorph F).trans
    (positiveLengthAngleTwistHomeomorph (Fin (3 * g - 3))))
  have hlen (x : nativeNonnegativeLengthImage R hg hR hA hAlt) (j : Fin (3 * g - 3)) :
      ((F (S.symm x)).1 j : ℝ) = (x.val (L j).freeClass : ℝ) := by
    change frickeGeodesicLength R (Nat.lt_of_succ_le hg) hR hA hAlt (D₀.cuff j).toLoop
      (S.symm x) = (x.val (L j).freeClass : ℝ)
    rw [← frickeMarkedLengthSpectrum_geodesic_circle_eq R hg hR hA hAlt
      (D₀.cuff j) (D₀.simple j) (L j) (htrace j).symm]
    exact congrArg (fun y : nativeNonnegativeLengthImage R hg hR hA hAlt =>
      (y.val (L j).freeClass : ℝ)) (S.apply_symm_apply x)
  refine ⟨inc, D₀, Θ, H, htrace, hlen, ?_, ?_⟩
  · intro x j
    change ((F (S.symm x)).1 j : ℝ) / (2 * Real.pi) * Θ (S.symm x) j = _
    rw [hlen]
  · intro m N D u j
    exact (he m N D u j).2

end LowDimensionalTopology.Geometry.Teichmuller
