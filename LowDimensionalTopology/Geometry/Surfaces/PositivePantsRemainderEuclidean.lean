module

public import LowDimensionalTopology.Geometry.Surfaces.PantsRemainderMinimumOneSection
public import LowDimensionalTopology.Geometry.Surfaces.GivenPantsMinimumOneCoordinates

/-! Unconditional Euclidean coordinates on every actual positive-pants
region of the full marked remainder, and local Euclidean neighborhoods
throughout that remainder, without an intersection-chart hypothesis. -/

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

local notation "K" => (fun a₀ => frickeMarkedLengthSpectrumProjectiveClosure R hg hR hA hAlt a₀ \
  range (frickeProjectiveMarkedLengthSpectrum R hg hR hA hAlt a₀))

set_option backward.isDefEq.respectTransparency false in
/-- Every specified original geodesic pants system gives a full Euclidean
chart on its positive region in the actual marked Fricke remainder. -/
theorem positivePantsRemainder_homeomorphic_euclidean
    (a₀ : EssentialSimpleFreeClass X)
    (L : Fin (3 * g - 3) → EssentialSimpleCircle X)
    (hi : Function.Injective (fun j => range (L j).val))
    (hs : IsGeodesicDecomposingSystem (R.hyperbolicOfGenusGeTwo hg hR).model
      (range (fun j => range (L j).val))) :
    Nonempty (↥(K a₀ ∩ finiteSpectrumProjectiveDomain Finset.univ (fun j => (L j).freeClass)) ≃ₜ
      (Fin (6 * g - 7) → ℝ)) := by
  let : Nonempty (Fin (3 * g - 3)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨q, hq, _hbound⟩ := actual_pants_remainder_chart R hg hR hA hAlt a₀ L hi hs
  let q' : nativeNonnegativeLengthImage R hg hR hA hAlt ≃ₜ positivePantsRayCone L (K a₀) := q
  have hmin (x : nativeNonnegativeLengthImage R hg hR hA hAlt) :
      testMin Finset.univ Finset.univ_nonempty (fun j => (L j).freeClass) (q' x).val =
        testMin Finset.univ Finset.univ_nonempty (fun j => (L j).freeClass) x.val := by
    apply congrArg (Finset.univ.inf' Finset.univ_nonempty)
    funext j
    exact hq x j
  let E := q'.subtype
    (p := fun x => testMin Finset.univ Finset.univ_nonempty (fun j => (L j).freeClass) x.val = 1)
    (q := fun x => testMin Finset.univ Finset.univ_nonempty (fun j => (L j).freeClass) x.val = 1)
    (fun x => by rw [hmin])
  obtain ⟨G⟩ := givenPants_minimumOneSlice_homeomorphic_euclidean
    R hg hR hA hAlt (R.hyperbolicOfGenusGeTwo hg hR).model L hi hs
  exact ⟨(pantsRemainderMinimumOneHomeomorph L (K a₀)).trans (E.symm.trans G)⟩

set_option backward.isDefEq.respectTransparency false in
/-- Every point of the full actual marked remainder has an open Euclidean
neighborhood of the expected dimension. The reference pants are constructed
from the actual limit and no boundary-identification premise is assumed. -/
theorem frickeRemainder_locally_euclidean
    (hGeom : Unproved.Surfaces.ClosedCurveIntersectionGeometry R hg hR)
    (a₀ : EssentialSimpleFreeClass X) (w : K a₀) :
    ∃ U : TopologicalSpace.Opens (K a₀),
      w ∈ U ∧ Nonempty (U ≃ₜ (Fin (6 * g - 7) → ℝ)) := by
  let : Nonempty (Fin (3 * g - 3)) := ⟨⟨0, by omega⟩⟩
  have hw : w.val ∈ markedLengthSpectrumProjectiveClosure R hg hR a₀ := by
    rw [← frickeMarkedLengthSpectrumProjectiveClosure_eq R hg hR hA hAlt a₀]
    exact w.property.1
  obtain ⟨L, hL, hp⟩ := markedLengthClosure_positive_pants R hg hR hGeom a₀ w.val hw
  let V := finiteSpectrumProjectiveDomain Finset.univ (fun j => (L j).freeClass)
  let U : TopologicalSpace.Opens (K a₀) :=
    ⟨Subtype.val ⁻¹' V, (isOpen_finiteSpectrumProjectiveDomain
      Finset.univ Finset.univ_nonempty (fun j => (L j).freeClass)).preimage continuous_subtype_val⟩
  let E : U ≃ₜ ↥(K a₀ ∩ finiteSpectrumProjectiveDomain Finset.univ (fun j => (L j).freeClass)) :=
    { toFun := fun x => ⟨x.val.val, x.val.property, x.property⟩
      invFun := fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  obtain ⟨G⟩ := positivePantsRemainder_homeomorphic_euclidean R hg hR hA hAlt a₀ L hL.1 hL.2
  exact ⟨U, hp, ⟨E.trans G⟩⟩

end LowDimensionalTopology.Geometry.Teichmuller
