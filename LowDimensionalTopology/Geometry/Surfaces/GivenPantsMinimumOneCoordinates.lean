module

public import LowDimensionalTopology.Geometry.Surfaces.GivenPantsLengthTwistCoordinates
public import LowDimensionalTopology.Geometry.Surfaces.MinimumOneLengthTwists
public import LowDimensionalTopology.Geometry.Surfaces.FiniteSpectrumMinSlice

/-! The actual full marked-length image, restricted by minimum prescribed
pants length one, has its genuine Euclidean FN coordinates in dimension 6g-7. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Surfaces

/-- A finite nonempty real vector has minimum one precisely when all
coordinates are at least one and one of them attains one. -/
theorem univ_inf'_eq_one_iff {κ : Type*} [Fintype κ] [Nonempty κ] (v : κ → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty v = 1 ↔
      (∀ j, 1 ≤ v j) ∧ ∃ j, v j = 1 := by
  constructor
  · intro h
    constructor
    · intro j
      exact h.symm.trans_le (Finset.inf'_le _ (Finset.mem_univ j))
    · obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty v
      exact ⟨j, hj.symm.trans h⟩
  · rintro ⟨hge, j, hj⟩
    apply le_antisymm
    · exact (Finset.inf'_le _ (Finset.mem_univ j)).trans hj.le
    · apply Finset.le_inf'
      intro i _
      exact hge i

end LowDimensionalTopology.Geometry.Surfaces

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation

set_option backward.isDefEq.respectTransparency false in
/-- The minimum-one section of the original full length-spectrum image
has dimension 6g-7, with no supplied FN branch, reference or phase input. -/
theorem givenPants_minimumOneSlice_homeomorphic_euclidean
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g) {e : X ≃ₜ PolygonQuotient g}
    (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R (Nat.lt_of_succ_le hg) e)
    (hAlt : ∀ m : MarkedRiemannSurface.{0, 0} R,
      Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA m))
    (M : HyperbolicSurfaceModel R.toRiemannSurface)
    (L : Fin (3 * g - 3) → EssentialSimpleCircle X)
    (hinj : Function.Injective (fun j => range (L j).val))
    (hsys : IsGeodesicDecomposingSystem M (range (fun j => range (L j).val))) :
    letI : Nonempty (Fin (3 * g - 3)) := ⟨⟨0, by omega⟩⟩
    Nonempty ({x : nativeNonnegativeLengthImage R hg hR hA hAlt //
      testMin Finset.univ Finset.univ_nonempty (fun j => (L j).freeClass) x.val = 1} ≃ₜ
        (Fin (6 * g - 7) → ℝ)) := by
  let : Nonempty (Fin (3 * g - 3)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨inc, D₀, Θ, H, _htrace, hlen, _htwist, _hphase⟩ :=
    exists_givenPants_length_twist_spectral_coordinates R hg hR hA hAlt M L hinj hsys
  have hiff (x : nativeNonnegativeLengthImage R hg hR hA hAlt) :
      testMin Finset.univ Finset.univ_nonempty (fun j => (L j).freeClass) x.val = 1 ↔
        HasMinimumOneLength (H x).1 := by
    dsimp only [testMin, HasMinimumOneLength]
    rw [univ_inf'_eq_one_iff]
    simp only [hlen]
  let E := H.subtype
    (p := fun x => testMin Finset.univ Finset.univ_nonempty (fun j => (L j).freeClass) x.val = 1)
    (q := fun x => HasMinimumOneLength x.1) hiff
  let F := minimumOneLengthTwistHomeomorph (3 * g - 3) (by omega)
  let G : (Fin (2 * (3 * g - 3) - 1) → ℝ) ≃ₜ (Fin (6 * g - 7) → ℝ) :=
    Homeomorph.piCongrLeft (Y := fun _ : Fin (6 * g - 7) => ℝ) (finCongr (by omega))
  exact ⟨(E.trans F).trans G⟩

end LowDimensionalTopology.Geometry.Teichmuller
