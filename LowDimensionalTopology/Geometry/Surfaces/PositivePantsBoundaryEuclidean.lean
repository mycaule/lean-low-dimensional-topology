module

public import LowDimensionalTopology.Geometry.Surfaces.GivenPantsMinimumOneCoordinates
public import LowDimensionalTopology.Geometry.Surfaces.PantsBoundaryMinimumOneSection
public import LowDimensionalTopology.Geometry.Surfaces.PositivePantsBoundaryCoverProof

/-! Assuming the original pants-spectrum chart, each positive-pants
boundary domain has its exact Euclidean dimension, and these genuine
original open domains provide local Euclidean coordinates everywhere. -/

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
    (hGeom : Unproved.Surfaces.ClosedCurveIntersectionGeometry R hg hR)

set_option backward.isDefEq.respectTransparency false in
/-- The original pants chart sends the actual minimum-one length slice
to the unique minimum-one intersection slice. Their common quotient is
the actual positive-pants boundary domain, of dimension 6g-7. -/
theorem nativePantsBoundaryDomain_homeomorphic_euclidean_of_pants_chart
    (L : Fin (3 * g - 3) → EssentialSimpleCircle X)
    (hinj : Function.Injective (fun j => range (L j).val))
    (hsys : IsGeodesicDecomposingSystem (R.hyperbolicOfGenusGeTwo hg hR).model
      (range (fun j => range (L j).val)))
    (H : Unproved.Teichmuller.NativePantsIntersectionChart R hg hR hA hAlt hGeom) :
    Nonempty (nativePantsBoundaryDomain R hg hR L hGeom ≃ₜ (Fin (6 * g - 7) → ℝ)) := by
  let : Nonempty (Fin (3 * g - 3)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨q, hq, _hbound⟩ := H L hinj hsys
  let q' : nativeNonnegativeLengthImage R hg hR hA hAlt ≃ₜ
      pantsIntersectionSpectrumDomain R hg hR hGeom L := q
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
    R hg hR hA hAlt (R.hyperbolicOfGenusGeTwo hg hR).model L hinj hsys
  exact ⟨(pantsBoundaryMinimumOneHomeomorph R hg hR hGeom L).trans (E.symm.trans G)⟩

set_option backward.isDefEq.respectTransparency false in
/-- The genuine original boundary has Euclidean open neighborhoods of
dimension 6g-7 everywhere, conditional only on the original pants chart. -/
theorem originalThurstonBoundary_locally_euclidean_of_pants_chart
    (H : Unproved.Teichmuller.NativePantsIntersectionChart R hg hR hA hAlt hGeom)
    (w : originalThurstonBoundary R hg hR hGeom) :
    ∃ U : TopologicalSpace.Opens (originalThurstonBoundary R hg hR hGeom),
      w ∈ U ∧ Nonempty (U ≃ₜ (Fin (6 * g - 7) → ℝ)) := by
  let : Nonempty (Fin (3 * g - 3)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨L, hinj, hsys, hw⟩ := originalThurstonBoundary_positive_pants_cover
    R hg hR hGeom w.val w.property
  let V := finiteSpectrumProjectiveDomain Finset.univ (fun j => (L j).freeClass)
  let U : TopologicalSpace.Opens (originalThurstonBoundary R hg hR hGeom) :=
    ⟨Subtype.val ⁻¹' V, (isOpen_finiteSpectrumProjectiveDomain
      Finset.univ Finset.univ_nonempty (fun j => (L j).freeClass)).preimage continuous_subtype_val⟩
  let E : U ≃ₜ nativePantsBoundaryDomain R hg hR L hGeom :=
    { toFun := fun x => ⟨x.val.val, x.val.property, x.property⟩
      invFun := fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  obtain ⟨G⟩ := nativePantsBoundaryDomain_homeomorphic_euclidean_of_pants_chart
    R hg hR hA hAlt hGeom L hinj hsys H
  exact ⟨U, hw, ⟨E.trans G⟩⟩

end LowDimensionalTopology.Geometry.Teichmuller
