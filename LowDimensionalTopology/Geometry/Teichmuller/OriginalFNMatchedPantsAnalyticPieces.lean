/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMatchedPantsHomeomorph
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNIntrinsicIdentityComparison

/-! A map satisfying the actual closed-kernel projection squares is
analytic on every original open pants component. The original inherited
component atlas and the specified intrinsic projections are retained. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces

section Intrinsic
variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} {C : Set X}
    {global : Fin 3 → OriginalClosedGeodesic M}

/-- The literal projection recorded in the intrinsic pants is analytic
on its whole unchanged original extension. -/
theorem OriginalFNIntrinsicPants.projection_analytic
    (D : OriginalFNIntrinsicPants M C global) :
    RiemannAnalyticMap D.riemannSurface.toRiemannAtlas R.toRiemannAtlas D.projection := by
  have he : (D.projection : D.Extension → X) = pantsNielsenExtensionProjection M C D.seed :=
    funext D.projection_eq_canonical
  rw [he]
  exact pantsNielsenExtensionProjection_analytic M C D.seed

/-- Embed the actual original component into its specified own kernel. -/
def OriginalFNIntrinsicPants.kernelEmbedding (D : OriginalFNIntrinsicPants M C global) :
    C(C, D.Extension) where
  toFun x := (pantsNielsenKernelHomeomorph M C D.seed D.pants x).val
  continuous_toFun := continuous_subtype_val.comp
    (pantsNielsenKernelHomeomorph M C D.seed D.pants).continuous

theorem OriginalFNIntrinsicPants.kernelEmbedding_mem
    (D : OriginalFNIntrinsicPants M C global) (x : C) : D.kernelEmbedding x ∈ D.kernel :=
  (pantsNielsenKernelHomeomorph M C D.seed D.pants x).property

theorem OriginalFNIntrinsicPants.projection_kernelEmbedding
    (D : OriginalFNIntrinsicPants M C global) (x : C) :
    D.projection (D.kernelEmbedding x) = x.val :=
  (D.projection_eq_canonical _).trans
    (pantsNielsenExtensionProjection_kernelHomeomorph M C D.seed D.pants x)

/-- The kernel embedding is analytic in the same actual inherited
component atlas, with no normalization or new hyperbolic model chosen. -/
theorem OriginalFNIntrinsicPants.kernelEmbedding_analytic
    (D : OriginalFNIntrinsicPants M C global) :
    RiemannAnalyticMap (pantsOriginalRiemannSurface M C D.pants).toRiemannAtlas
      D.riemannSurface.toRiemannAtlas D.kernelEmbedding := by
  have hi := D.riemannSurface.toRiemannAtlas.liftLocalHomeomorph_projection_analytic
    (Subtype.val : D.kernel → D.Extension)
    (isOpen_pantsNielsenKernel M C D.seed D.pants).isOpenEmbedding_subtypeVal.isLocalHomeomorph
  exact hi.comp (pantsNielsenKernelHomeomorph_analytic M C D.seed D.pants)

end Intrinsic

section Realization
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : ClosedRiemannSurface X} {S : ClosedRiemannSurface Y}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {N : HyperbolicSurfaceModel S.toRiemannSurface}
    {g : ℕ} {inc : OriginalFNCuffIncidence g}

/-- The descended original map is analytic on every actual original
open component because its restriction is the genuine given comparison
between the same intrinsic extensions. -/
theorem OriginalFNRealization.matchedMap_component_analytic
    (D : OriginalFNRealization M inc) (E : OriginalFNRealization N inc)
    (F : ∀ a, (D.pants a).Extension ≃ₜ (E.pants a).Extension)
    (hF : ∀ a, RiemannAnalyticMap (D.pants a).riemannSurface.toRiemannAtlas
      (E.pants a).riemannSurface.toRiemannAtlas (F a))
    (G : X → Y)
    (hsquare : ∀ a (x : closure (D.pants a).kernel),
      G ((D.pants a).projection x.val) = (E.pants a).projection (F a x.val))
    (a : Fin (2 * g - 2)) :
    RiemannAnalyticMap (pantsOriginalRiemannSurface M (D.component a).val (D.pants a).pants).toRiemannAtlas
      S.toRiemannAtlas (fun x : (D.component a).val => G x.val) := by
  have ha := ((E.pants a).projection_analytic.comp (hF a)).comp
    (D.pants a).kernelEmbedding_analytic
  have he : (fun x : (D.component a).val => G x.val) =
      (E.pants a).projection ∘ F a ∘ (D.pants a).kernelEmbedding := by
    funext x
    change G x.val = (E.pants a).projection (F a ((D.pants a).kernelEmbedding x))
    rw [← (D.pants a).projection_kernelEmbedding x]
    exact hsquare a ⟨(D.pants a).kernelEmbedding x,
      subset_closure ((D.pants a).kernelEmbedding_mem x)⟩
  rw [he]
  exact ha

end Realization
end LowDimensionalTopology.Geometry.Teichmuller
