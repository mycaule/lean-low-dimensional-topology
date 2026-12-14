/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNIntrinsicProjectionUniqueness
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.AnalyticIdentity

/-! Whole analytic identity comparisons between actual intrinsic pants are
unique. The original projection is injective on the actual open kernel,
even when different intrinsic boundary copies project to one ambient cuff.
The original connected complex atlas then determines the whole map from
that nonempty open kernel. No cuff-label matching is assumed or asserted. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic
variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M N : HyperbolicSurfaceModel R} {C : Set X}
    {cuffM : Fin 3 → OriginalClosedGeodesic M} {cuffN : Fin 3 → OriginalClosedGeodesic N}

/-- Two whole analytic intrinsic identity comparisons over the same
physical component coincide, independently of their ambient models and
seeds. The original open kernel determines the entire comparison. -/
theorem OriginalFNIntrinsicPants.identity_comparison_unique
    (D : OriginalFNIntrinsicPants M C cuffM) (E : OriginalFNIntrinsicPants N C cuffN)
    (F G : D.Extension ≃ₜ E.Extension)
    (hF : RiemannAnalyticMap D.riemannSurface.toRiemannAtlas E.riemannSurface.toRiemannAtlas F)
    (hG : RiemannAnalyticMap D.riemannSurface.toRiemannAtlas E.riemannSurface.toRiemannAtlas G)
    (hFp : ∀ x, E.projection (F x) = D.projection x)
    (hGp : ∀ x, E.projection (G x) = D.projection x)
    (hFK : F '' D.kernel = E.kernel) (hGK : G '' D.kernel = E.kernel) : F = G := by
  let := D.riemannSurface.connectedSpace
  let := E.riemannSurface.t2Space
  have heq : EqOn F G D.kernel := by
    intro x hx
    apply E.projection_injOn_kernel
      (hFK ▸ mem_image_of_mem F hx) (hGK ▸ mem_image_of_mem G hx)
    exact (hFp x).trans (hGp x).symm
  have hne : D.kernel.Nonempty := by
    let p : C := ⟨M.discCover D.seed.val, D.seed.property⟩
    let x := pantsNielsenKernelHomeomorph M C D.seed D.pants p
    exact ⟨x.val, x.property⟩
  have hfg := hF.eq_of_eqOn_open hG (isOpen_pantsNielsenKernel M C D.seed D.pants) hne heq
  exact Homeomorph.ext (fun x => congrFun hfg x)

/-- There is a unique whole analytic identity comparison of the two
actual intrinsic pants records. The same physical component is retained;
prescribed cuff-copy labels remain a separate geometric question. -/
theorem OriginalFNIntrinsicPants.existsUnique_same_component_identity_comparison
    (D : OriginalFNIntrinsicPants M C cuffM) (E : OriginalFNIntrinsicPants N C cuffN) :
    ∃! F : D.Extension ≃ₜ E.Extension,
      RiemannAnalyticMap D.riemannSurface.toRiemannAtlas E.riemannSurface.toRiemannAtlas F ∧
      (∀ x, E.projection (F x) = D.projection x) ∧ F '' D.kernel = E.kernel := by
  obtain ⟨F, hF, hp, hK, _hcl, _A, _hcover, _hmetric⟩ :=
    D.exists_same_component_identity_comparison E
  refine ⟨F, ⟨hF, hp, hK⟩, ?_⟩
  intro G hG
  exact D.identity_comparison_unique E G F hG.1 hF hG.2.1 hp hG.2.2 hK

end LowDimensionalTopology.Geometry.Teichmuller
