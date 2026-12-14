module

public import LowDimensionalTopology.Geometry.Surfaces.GivenPantsSignedIntegralSpectralShift
public import LowDimensionalTopology.Geometry.Surfaces.IntegralTwistSpectralReindexing

/-! The same actual given-pants FN spectral homeomorphism is equivariant
under every integer length-unit twist vector by one fixed permutation of
the original simple free classes. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g) {e : X ≃ₜ PolygonQuotient g}
    (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R (Nat.lt_of_succ_le hg) e)
    (hAlt : ∀ m : MarkedRiemannSurface.{0, 0} R,
      Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA m))

set_option backward.isDefEq.respectTransparency false in
/-- Every integer vector acts by one fixed original class permutation on
the whole original spectrum. The same permutation works for all lengths,
all full real twists, and every testing curve class simultaneously. -/
theorem givenPants_integral_spectral_reindexing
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
    (v : Fin (3 * g - 3) → ℤ) :
    ∃ σ : Equiv.Perm (EssentialSimpleFreeClass X),
      ∀ (ℓ : Fin (3 * g - 3) → Ioi (0 : ℝ)) (τ : Fin (3 * g - 3) → ℝ)
        (b : EssentialSimpleFreeClass X),
        (H.symm (ℓ, fun j => τ j + (v j : ℝ) * (ℓ j : ℝ))).val b =
          (H.symm (ℓ, τ)).val (σ b) := by
  let F := fun x b => (H.symm x).val b
  have hunits (j : Fin (3 * g - 3)) : HasIntegralTwistReindexing F (Pi.single j 1) := by
    obtain ⟨f, ε, hε, hshift⟩ := givenPants_signed_integral_spectral_shift
      R hg hR hA hAlt D₀ L htrace Θ H hlen htwist hphase j
    exact hasIntegralTwistReindexing_unit_of_signed F j ε hε
      (essentialSimpleFreeClassEquiv f.toHomeomorph) hshift
  obtain ⟨σ, hσ⟩ := hasIntegralTwistReindexing_of_units F hunits v
  exact ⟨σ, fun ℓ τ b => hσ (ℓ, τ) b⟩

/-- All original FN data are constructed for the prescribed labelled
pants system, and the resulting same length-unit spectral coordinates
simultaneously retain their genuine phases and full integer equivariance. -/
theorem exists_givenPants_length_twist_coordinates_with_integer_shifts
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
      (∀ (m : MarkedRiemannSurface.{0, 0} R)
        (N : HyperbolicSurfaceModel m.surface.toRiemannSurface) (D : OriginalFNRealization N inc)
        (_transport : OriginalFNMarkedTransport D₀ m D) (j : Fin (3 * g - 3)),
        Circle.exp (Θ ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
          ⟨TeichmullerSpace.mk m, rfl⟩⟩ j) = D.phase j) ∧
      ∀ v : Fin (3 * g - 3) → ℤ, ∃ σ : Equiv.Perm (EssentialSimpleFreeClass X),
        ∀ (ℓ : Fin (3 * g - 3) → Ioi (0 : ℝ)) (τ : Fin (3 * g - 3) → ℝ)
          (b : EssentialSimpleFreeClass X),
          (H.symm (ℓ, fun j => τ j + (v j : ℝ) * (ℓ j : ℝ))).val b =
            (H.symm (ℓ, τ)).val (σ b) := by
  obtain ⟨inc, D₀, Θ, H, htrace, hlen, htwist, hphase⟩ :=
    exists_givenPants_length_twist_spectral_coordinates R hg hR hA hAlt M L hinj hsys
  exact ⟨inc, D₀, Θ, H, htrace, hlen, htwist, hphase,
    givenPants_integral_spectral_reindexing R hg hR hA hAlt D₀ L htrace Θ H hlen htwist hphase⟩

end LowDimensionalTopology.Geometry.Teichmuller
