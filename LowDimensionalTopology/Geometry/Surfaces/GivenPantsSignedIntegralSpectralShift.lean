module

public import LowDimensionalTopology.Geometry.Surfaces.GivenPantsLengthTwistCoordinates
public import LowDimensionalTopology.Geometry.Surfaces.OriginalFNIntegralSelfMarking

/-! A fixed actual original smooth Dehn class acts on the complete given
pants spectral coordinates by one signed cuff-length translation. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- Each cuff has one fixed actual positive smooth mapping class whose
full spectral action is a signed unit translation in the real twist,
measured in that cuff's length. The permutation is independent of both
the lengths and all twists. -/
theorem givenPants_signed_integral_spectral_shift
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g) {e : X ≃ₜ PolygonQuotient g}
    (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R (Nat.lt_of_succ_le hg) e)
    (hAlt : ∀ m : MarkedRiemannSurface.{0, 0} R,
      Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA m))
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (D₀ : OriginalFNRealization M inc) (L : Fin (3 * g - 3) → EssentialSimpleCircle X)
    (htrace : ∀ j, range (D₀.cuff j).curve = range (L j).val)
    (Θ : C(nativeFrickeImage hA, Fin (3 * g - 3) → ℝ))
    (H : nativeNonnegativeLengthImage R hg hR hA hAlt ≃ₜ
      ((Fin (3 * g - 3) → Ioi (0 : ℝ)) × (Fin (3 * g - 3) → ℝ)))
    (hlen : ∀ x j, ((H x).1 j : ℝ) = (x.val (L j).freeClass : ℝ))
    (htwist : ∀ x j, (H x).2 j = (x.val (L j).freeClass : ℝ) / (2 * Real.pi) *
      Θ ((nativeNonnegativeLengthHomeomorph R hg hR hA hAlt).symm x) j)
    (hphase : ∀ (m : MarkedRiemannSurface.{0, 0} R)
      (N : HyperbolicSurfaceModel m.surface.toRiemannSurface) (D : OriginalFNRealization N inc)
      (_transport : OriginalFNMarkedTransport D₀ m D) (j : Fin (3 * g - 3)),
      Circle.exp (Θ ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
        ⟨TeichmullerSpace.mk m, rfl⟩⟩ j) = D.phase j)
    (j : Fin (3 * g - 3)) :
    ∃ (f : OrientedSurfaceAut R) (ε : ℝ), (ε = 1 ∨ ε = -1) ∧
      ∀ (ℓ : Fin (3 * g - 3) → Ioi (0 : ℝ)) (τ : Fin (3 * g - 3) → ℝ)
        (b : EssentialSimpleFreeClass X),
        (H.symm (ℓ, Function.update τ j (τ j + ε * (ℓ j : ℝ)))).val b =
          (H.symm (ℓ, τ)).val (essentialSimpleFreeClassEquiv f.toHomeomorph b) := by
  classical
  let := nativeFrickeTopology hA
  let φ : C(nativeFrickeImage hA, Fin (3 * g - 3) → Circle) :=
    ⟨fun x k => Circle.exp (Θ x k), continuous_pi fun k =>
      Circle.exp.continuous.comp ((continuous_apply k).comp Θ.continuous)⟩
  have hφ (m : MarkedRiemannSurface.{0, 0} R)
      (N : HyperbolicSurfaceModel m.surface.toRiemannSurface) (D : OriginalFNRealization N inc)
      (u : OriginalFNMarkedTransport D₀ m D) (k : Fin (3 * g - 3)) :
      φ ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m), ⟨TeichmullerSpace.mk m, rfl⟩⟩ k =
        D.phase k := hphase m N D u k
  have hΘ (k : Fin (3 * g - 3)) : Circle.exp ∘ (fun t => Θ t k) = fun t => φ t k := rfl
  obtain ⟨f, ε, hε, hglobal⟩ := D₀.exists_signed_integral_self_marking
    R (Nat.lt_of_succ_le hg) hR hA hAlt φ Θ hφ hΘ j
  let P := originalFNSelfMarkingAction R (Nat.lt_of_succ_le hg) hR f.smooth f.orientation_preserving
  let A := nativeFrickeHomeomorph hA hAlt
  let S := nativeNonnegativeLengthHomeomorph R hg hR hA hAlt
  let E := A.trans S
  let F := originalFNRealCoordinateMap R (Nat.lt_of_succ_le hg) hR hA hAlt D₀ Θ
  have hlenF (q : TeichmullerSpace.{0, 0} R) : (H (E q)).1 = (F (A q)).1 := by
    funext k
    apply Subtype.ext
    rw [hlen]
    exact frickeMarkedLengthSpectrum_geodesic_circle_eq R hg hR hA hAlt
      (D₀.cuff k) (D₀.simple k) (L k) (htrace k).symm (A q)
  have hT (q : TeichmullerSpace.{0, 0} R) (k : Fin (3 * g - 3)) :
      (H (E q)).2 k = ((H (E q)).1 k : ℝ) / (2 * Real.pi) * Θ (A q) k := by
    have h := htwist (E q) k
    rw [← hlen (E q) k] at h
    change (H (E q)).2 k = ((H (E q)).1 k : ℝ) / (2 * Real.pi) * Θ (S.symm (S (A q))) k at h
    rwa [S.symm_apply_apply] at h
  have hcoord (q : TeichmullerSpace.{0, 0} R) :
      H (E (P q)) = ((H (E q)).1,
        Function.update (H (E q)).2 j ((H (E q)).2 j + ε * ((H (E q)).1 j : ℝ))) := by
    have hfirst : (H (E (P q))).1 = (H (E q)).1 :=
      (hlenF (P q)).trans ((hglobal q).1.trans (hlenF q).symm)
    apply Prod.ext
    · exact hfirst
    · funext k
      change (H (E (P q))).2 k =
        Function.update (H (E q)).2 j ((H (E q)).2 j + ε * ((H (E q)).1 j : ℝ)) k
      rw [hT, hfirst, (hglobal q).2 k]
      by_cases hk : k = j
      · subst k
        rw [Function.update_self, hT]
        simp only [ite_true]
        field_simp [Real.pi_ne_zero]
        ring
      · rw [Function.update_of_ne hk, hT]
        simp only [hk, ite_false, add_zero]
        rfl
  have hcov (q : TeichmullerSpace.{0, 0} R) (b : EssentialSimpleFreeClass X) :
      (E (P q)).val b = (E q).val (essentialSimpleFreeClassEquiv f.toHomeomorph b) := by
    apply NNReal.eq
    change (markedLengthSpectrum R hg hR (A.symm (A (P q))) b : ℝ) =
      (markedLengthSpectrum R hg hR (A.symm (A q))
        (essentialSimpleFreeClassEquiv f.toHomeomorph b) : ℝ)
    rw [Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]
    exact congrArg (fun z : Ioi (0 : ℝ) => (z : ℝ))
      (markedLengthSpectrum_originalFNSelfMarkingAction R hg hR f.smooth f.orientation_preserving q b)
  refine ⟨f, ε, hε, ?_⟩
  intro ℓ τ b
  let q := E.symm (H.symm (ℓ, τ))
  have hEq : E q = H.symm (ℓ, τ) := E.apply_symm_apply _
  have hHq : H (E q) = (ℓ, τ) := by rw [hEq, H.apply_symm_apply]
  have hs := hcoord q
  rw [hHq] at hs
  have hy : H.symm (ℓ, Function.update τ j (τ j + ε * (ℓ j : ℝ))) = E (P q) :=
    H.symm_apply_eq.mpr hs.symm
  rw [hy, ← hEq]
  exact hcov q b

end LowDimensionalTopology.Geometry.Teichmuller
