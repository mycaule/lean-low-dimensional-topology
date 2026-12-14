/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedRealizationExistence
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNIntrinsicHomeomorphicLiftTransport

/-! Complete marked FN realizations retaining ONE specified global disc
lift on EVERY intrinsic pants component.  The genuine shortest seams are
constructed by the actual original realization assembler. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces Surfaces.HandlePresentation Hyperbolic Mobius

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {g : ℕ} {M : HyperbolicSurfaceModel R.toRiemannSurface}
    {inc : OriginalFNCuffIncidence g}

/-- A given actual straightening and ONE whole-disc covering lift produce
the complete original target realization, while retaining that SAME lift
and the complete quotient square on every intrinsic component. -/
theorem OriginalFNRealization.exists_marked_realization_with_common_disc_lift
    (D₀ : OriginalFNRealization M inc) (m : MarkedRiemannSurface.{0, 0} R)
    (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
    (q : Fin (3 * g - 3) → OriginalClosedGeodesic N) (f : X ≃ₜ m.carrier)
    (hsimple : ∀ j, Function.Injective ((q j).periodic.lift : AddCircle (1 : ℝ) → m.carrier))
    (hdistinct : Function.Injective (fun j => range (q j).curve))
    (hdecomposing : IsGeodesicDecomposingSystem N (range (fun j => range (q j).curve)))
    (hmark : ContinuousMap.Homotopic (ContinuousMap.ofClass f) m.markingMap)
    (himage : ∀ j, f '' range (D₀.cuff j).curve = range (q j).curve)
    (hfree : ∀ j, LiZhongQC.FreelyHomotopic
      ⟨m.markingMap (D₀.cuff j).toLoop.1, (D₀.cuff j).toLoop.2.map m.markingMap.continuous⟩
      (q j).toLoop)
    (Fd : extendedUnitDisc ≃ₜ extendedUnitDisc)
    (hFd : ∀ u, N.discCover (Fd u) = f (M.discCover u)) :
    ∃ (D : OriginalFNRealization N inc) (t : OriginalFNMarkedTransport D₀ m D),
      D.cuff = q ∧ t.map = f ∧
      ∀ a : Fin (2 * g - 2),
        ∃ F : (D₀.pants a).Extension ≃ₜ (D.pants a).Extension,
          (D.pants a).seed.val = Fd (D₀.pants a).seed.val ∧
          (D.pants a).model = pantsNielsenExtensionModel N (D.component a).val (D.pants a).seed ∧
          (∀ u : extendedUnitDisc,
            F (mobiusDomainProjection (pantsNielsenExtensionDomain M (D₀.component a).val
              (D₀.pants a).seed) u) =
            mobiusDomainProjection (pantsNielsenExtensionDomain N (D.component a).val
              (D.pants a).seed) (Fd u)) ∧
          F '' (D₀.pants a).kernel = (D.pants a).kernel ∧
          F '' closure (D₀.pants a).kernel = closure (D.pants a).kernel ∧
          (∀ x, (D.pants a).projection (F x) = f ((D₀.pants a).projection x)) ∧
          ∀ i, F '' range ((D₀.pants a).cuff i).curve = range ((D.pants a).cuff i).curve := by
  classical
  let component := D₀.componentEquivOfCuffImages m q f himage
  let w (a : Fin (2 * g - 2)) : N.discCover ⁻¹' (component a).val :=
    ⟨Fd (D₀.pants a).seed.val, by
      change N.discCover (Fd (D₀.pants a).seed.val) ∈ (component a).val
      rw [hFd]
      exact mem_image_of_mem f (D₀.pants a).seed.property⟩
  have hT (a : Fin (2 * g - 2)) :=
    (D₀.pants a).exists_actual_homeomorphic_target_transport_of_disc_lift f Fd hFd rfl
      (D₀.pants_image_isHyperbolicPairOfPants m q f hsimple hdecomposing.1 himage a)
      (w a) rfl (fun i => q (inc.copy.symm (a, i)).1) (fun i => (himage _).symm)
  choose T F hseed hmodel hquot hK hcl hproj hcuff using hT
  let D := ofIntrinsicPants inc q hsimple hdistinct hdecomposing component T
  let K (a : Fin (2 * g - 2)) : closure (D₀.pants a).kernel ≃ₜ closure (T a).kernel :=
    ((F a).image _).trans (Homeomorph.setCongr (hcl a))
  let t : OriginalFNMarkedTransport D₀ m D :=
    { map := f
      marking_homotopy := hmark
      cuff_orientation := hfree
      component_image := fun _ => rfl
      closureMap := K
      closure_projection := fun a x => hproj a x.val
      closure_cuff := fun a i =>
        homeomorph_restricted_set_image (F a) _ _ (hcl a) _ _ (hcuff a i) }
  refine ⟨D, t, rfl, rfl, ?_⟩
  intro a
  exact ⟨F a, congrArg Subtype.val (hseed a), hmodel a, hquot a, hK a, hcl a,
    hproj a, hcuff a⟩

end LowDimensionalTopology.Geometry.Teichmuller
