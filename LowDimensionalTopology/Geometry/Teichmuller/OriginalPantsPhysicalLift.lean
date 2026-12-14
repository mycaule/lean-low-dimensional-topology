module
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalPantsProjectedCuffPeriods
/-!
# The actual physical component of an independent intrinsic pants model

The same-atlas SL comparison identifies the entire intrinsic kernel preimage
with the chosen component in the original ambient half-plane. An actual
ambient deck preserving that component descends to the identity on the same
intrinsic quotient. This is the copy interpretation needed before applying
the genuine component/clock-direction dichotomy for reflected cuffs.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Mobius
variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
  {M : HyperbolicSurfaceModel R.toRiemannSurface} {C : Set X}
  {globalCuff : Fin 3 → OriginalClosedGeodesic M}

theorem OriginalFNIntrinsicPants.canonical_halfPlane_kernel_component
    (D : OriginalFNIntrinsicPants M C globalCuff)
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hA : ∀ u : ℍ, (pantsNielsenExtensionModel M C D.seed).halfPlaneCover (A • u) =
      D.model.halfPlaneCover u) :
    (A • · : ℍ → ℍ) '' (D.model.halfPlaneCover ⁻¹' D.kernel) =
      connectedComponentIn (M.halfPlaneCover ⁻¹' C)
        ((cayleyHomeomorph.trans discFiniteHomeomorph.symm).symm D.seed.val) := by
  let B : HyperbolicSurfaceModel D.riemannSurface := pantsNielsenExtensionModel M C D.seed
  let E : ℍ ≃ₜ extendedUnitDisc := cayleyHomeomorph.trans discFiniteHomeomorph.symm
  let u₀ : ℍ := E.symm D.seed.val
  have hu : u₀ ∈ M.halfPlaneCover ⁻¹' C := by
    change M.discCover (E (E.symm D.seed.val)) ∈ C
    rw [E.apply_symm_apply]
    exact D.seed.property
  have himage : E '' (M.halfPlaneCover ⁻¹' C) = M.discCover ⁻¹' C := by
    change E '' (E ⁻¹' (M.discCover ⁻¹' C)) = _
    exact E.image_preimage _
  have hcomponent : E '' connectedComponentIn (M.halfPlaneCover ⁻¹' C) u₀ =
      connectedComponentIn (M.discCover ⁻¹' C) D.seed.val := by
    rw [E.image_connectedComponentIn hu, himage]
    change connectedComponentIn (M.discCover ⁻¹' C) (E (E.symm D.seed.val)) = _
    rw [E.apply_symm_apply]
  have hpre : B.halfPlaneCover ⁻¹' D.kernel =
      connectedComponentIn (M.halfPlaneCover ⁻¹' C) u₀ := by
    have hd := pantsNielsenExtensionModel_preimage_kernel M C D.seed
    ext u
    change E u ∈ B.discCover ⁻¹' D.kernel ↔ _
    rw [hd, ← hcomponent]
    exact E.injective.mem_set_image
  rw [← hpre]
  ext u
  constructor
  · rintro ⟨v, hv, rfl⟩
    change B.halfPlaneCover (A • v) ∈ D.kernel
    rw [hA]
    exact hv
  · intro hu
    refine ⟨A⁻¹ • u, ?_, smul_inv_smul A u⟩
    change D.model.halfPlaneCover (A⁻¹ • u) ∈ D.kernel
    rw [← hA, smul_inv_smul]
    exact hu
/-- An actual original deck transformation preserving the selected physical
component is invisible on the original intrinsic quotient, in the same clock. -/
theorem OriginalFNIntrinsicPants.canonical_component_preserving_deck
    (D : OriginalFNIntrinsicPants M C globalCuff)
    (S : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hS : ∀ u : ℍ, (pantsNielsenExtensionModel M C D.seed).halfPlaneCover (S • u) =
      D.model.halfPlaneCover u)
    (B : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hB : ∀ u, M.halfPlaneCover (B • u) = M.halfPlaneCover u)
    (hBC : (B • · : ℍ → ℍ) '' connectedComponentIn (M.halfPlaneCover ⁻¹' C)
      ((cayleyHomeomorph.trans discFiniteHomeomorph.symm).symm D.seed.val) =
        connectedComponentIn (M.halfPlaneCover ⁻¹' C)
          ((cayleyHomeomorph.trans discFiniteHomeomorph.symm).symm D.seed.val)) :
    ∀ u : ℍ, D.model.halfPlaneCover ((S⁻¹ * B * S) • u) = D.model.halfPlaneCover u := by
  let E : ℍ ≃ₜ extendedUnitDisc := cayleyHomeomorph.trans discFiniteHomeomorph.symm
  let V := connectedComponentIn (M.halfPlaneCover ⁻¹' C) (E.symm D.seed.val)
  let W := connectedComponentIn (M.discCover ⁻¹' C) D.seed.val
  let f : extendedUnitDisc ≃ₜ extendedUnitDisc :=
    E.symm.trans ((hSLIsometry B).toHomeomorph.trans E)
  have hu : E.symm D.seed.val ∈ M.halfPlaneCover ⁻¹' C := by
    change M.discCover (E (E.symm D.seed.val)) ∈ C
    rw [E.apply_symm_apply]
    exact D.seed.property
  have himage : E '' (M.halfPlaneCover ⁻¹' C) = M.discCover ⁻¹' C := by
    change E '' (E ⁻¹' (M.discCover ⁻¹' C)) = _
    exact E.image_preimage _
  have hVW : E '' V = W := by
    dsimp only [V, W]
    rw [E.image_connectedComponentIn hu, himage]
    rw [E.apply_symm_apply]
  have hfW : f '' W = W := by
    rw [← hVW, image_image]
    have hcomp : (fun u => f (E u)) = fun u : ℍ => E (B • u) := by
      funext u
      change E (B • E.symm (E u)) = _
      rw [E.symm_apply_apply]
    rw [hcomp, ← image_image, hBC]
  have hfg (v : extendedUnitDisc) : M.discCover (f v) = M.discCover v := by
    change M.discCover (E (B • E.symm v)) = _
    change M.halfPlaneCover (B • E.symm v) = _
    rw [hB]
    change M.discCover (E (E.symm v)) = _
    rw [E.apply_symm_apply]
  intro u
  have hq := M.pants_component_lift_quotient_eq C D.seed f (Homeomorph.refl extendedUnitDisc)
    hfg hfW (image_id W) (E (S • u))
  have hq' : (pantsNielsenExtensionModel M C D.seed).halfPlaneCover (B • (S • u)) =
      (pantsNielsenExtensionModel M C D.seed).halfPlaneCover (S • u) := by
    change (pantsNielsenExtensionModel M C D.seed).discCover (f (E (S • u))) =
      (pantsNielsenExtensionModel M C D.seed).discCover (E (S • u)) at hq
    change (pantsNielsenExtensionModel M C D.seed).discCover (E (B • (S • u))) =
      (pantsNielsenExtensionModel M C D.seed).discCover (E (S • u))
    have he : f (E (S • u)) = E (B • (S • u)) := by
      change E (B • E.symm (E (S • u))) = E (B • (S • u))
      rw [E.symm_apply_apply]
    rw [← he]
    exact hq
  rw [← hS, ← hS]
  simpa only [mul_smul, smul_inv_smul] using hq'

end LowDimensionalTopology.Geometry.Teichmuller
