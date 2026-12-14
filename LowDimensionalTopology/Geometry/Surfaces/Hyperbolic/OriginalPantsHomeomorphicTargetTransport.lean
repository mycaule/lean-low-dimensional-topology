/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsCoveringModelTransport

/-! Transport the actual chosen-component Nielsen extension through an
ambient homeomorphism. Ordinary universal-cover lifting produces an actual
disc homeomorphism; the existing exact-stabilizer descent then transports
the whole extension, its open and closed kernels and every projection point.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {S : RiemannSurface Y}

/-- A homeomorphism of the original surfaces lifts to an actual
homeomorphism of their genuine simply connected disc covers. -/
theorem HyperbolicSurfaceModel.exists_homeomorphic_disc_lift
    (M : HyperbolicSurfaceModel R) (N : HyperbolicSurfaceModel S) (E : X ≃ₜ Y)
    (a : extendedUnitDisc) :
    ∃ f : extendedUnitDisc ≃ₜ extendedUnitDisc,
      ∀ u, N.discCover (f u) = E (M.discCover u) := by
  let : SimplyConnectedSpace extendedUnitDisc := discRiemannSurface_simplyConnected
  let : LocallyPathConnectedSpace extendedUnitDisc :=
    discRiemannSurface.toRiemannAtlas.locallyPathConnectedSpace
  let h : C(extendedUnitDisc, Y) :=
    ⟨E ∘ M.discCover, E.continuous.comp M.discCover_covering.continuous⟩
  obtain ⟨b, hb⟩ := N.discCover_surjective (h a)
  obtain ⟨F, ⟨hFa, hF⟩, _hFu⟩ := N.discCover_covering.existsUnique_continuousMap_lifts h a b hb
  let k : C(extendedUnitDisc, X) :=
    ⟨E.symm ∘ N.discCover, E.symm.continuous.comp N.discCover_covering.continuous⟩
  have hab : M.discCover a = k b := by
    change M.discCover a = E.symm (N.discCover b)
    rw [hb]
    exact (E.symm_apply_apply _).symm
  obtain ⟨G, ⟨hGb, hG⟩, _hGu⟩ := M.discCover_covering.existsUnique_continuousMap_lifts k b a hab
  have hFp (u : extendedUnitDisc) : N.discCover (F u) = E (M.discCover u) := congrFun hF u
  have hGp (v : extendedUnitDisc) : M.discCover (G v) = E.symm (N.discCover v) := congrFun hG v
  have hGF : (G ∘ F : extendedUnitDisc → extendedUnitDisc) = id := by
    apply M.discCover_covering.eq_of_comp_eq (G.continuous.comp F.continuous) continuous_id
      ?_ a (by change G (F a) = a; rw [hFa, hGb])
    funext u
    change M.discCover (G (F u)) = M.discCover u
    rw [hGp, hFp, E.symm_apply_apply]
  have hFG : (F ∘ G : extendedUnitDisc → extendedUnitDisc) = id := by
    apply N.discCover_covering.eq_of_comp_eq (F.continuous.comp G.continuous) continuous_id
      ?_ b (by change F (G b) = b; rw [hGb, hFa])
    funext v
    change N.discCover (F (G v)) = N.discCover v
    rw [hFp, hGp, E.apply_symm_apply]
  let f : extendedUnitDisc ≃ₜ extendedUnitDisc :=
    { toFun := F
      invFun := G
      left_inv := fun u => congrFun hGF u
      right_inv := fun v => congrFun hFG v
      continuous_toFun := F.continuous
      continuous_invFun := G.continuous }
  exact ⟨f, hFp⟩

/-- The original chosen-lift extension transports under a genuine
ambient homeomorphism, preserving the entire original projection square.
No analytic, smooth, metric or separately supplied lift hypothesis is used. -/
theorem HyperbolicSurfaceModel.exists_homeomorphic_pantsExtension_transport
    (M : HyperbolicSurfaceModel R) (N : HyperbolicSurfaceModel S)
    (P : Set X) (z : M.discCover ⁻¹' P) (E : X ≃ₜ Y) :
    ∃ (w : N.discCover ⁻¹' (E '' P))
      (F : PantsNielsenExtension M P z ≃ₜ PantsNielsenExtension N (E '' P) w),
      F '' pantsNielsenKernel M P z = pantsNielsenKernel N (E '' P) w ∧
      F '' closure (pantsNielsenKernel M P z) = closure (pantsNielsenKernel N (E '' P) w) ∧
      ∀ p, pantsNielsenExtensionProjection N (E '' P) w (F p) =
        E (pantsNielsenExtensionProjection M P z p) := by
  obtain ⟨f, hf⟩ := M.exists_homeomorphic_disc_lift N E z.val
  obtain ⟨w, F, _hw, _hF, hK, hcl, hproj⟩ :=
    M.exists_crossModel_pantsExtension_transport N P (E '' P) z E f hf rfl
  exact ⟨w, F, hK, hcl, hproj⟩

end LowDimensionalTopology.Geometry.Surfaces
