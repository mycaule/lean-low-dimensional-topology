/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNIntrinsicIdentityComparison

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces
variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M N : HyperbolicSurfaceModel R} {C Q : Set X}
    {cuffM : Fin 3 → OriginalClosedGeodesic M} {cuffN : Fin 3 → OriginalClosedGeodesic N}

/-- The specified intrinsic projection is injective on the original open
kernel, via its actual original-pants homeomorphism. -/
theorem OriginalFNIntrinsicPants.projection_injOn_kernel
    (D : OriginalFNIntrinsicPants M C cuffM) : Set.InjOn D.projection D.kernel := by
  let H := pantsNielsenKernelHomeomorph M C D.seed D.pants
  have hH (x : C) : D.projection (H x).val = x.val :=
    (D.projection_eq_canonical _).trans
      (pantsNielsenExtensionProjection_kernelHomeomorph M C D.seed D.pants x)
  intro x hx y hy hxy
  obtain ⟨a, ha⟩ := H.surjective ⟨x, hx⟩
  obtain ⟨b, hb⟩ := H.surjective ⟨y, hy⟩
  have hab : a = b := Subtype.ext (by
    calc
      a.val = D.projection (H a).val := (hH a).symm
      _ = D.projection x := congrArg D.projection (congrArg Subtype.val ha)
      _ = D.projection y := hxy
      _ = D.projection (H b).val := congrArg D.projection (congrArg Subtype.val hb).symm
      _ = b.val := hH b)
  exact (congrArg Subtype.val ha).symm.trans
    ((congrArg (fun p => (H p).val) hab).trans (congrArg Subtype.val hb))

/-- Actual continuous closed-kernel maps with the same original projection
agree everywhere once both send the dense open kernel into the target kernel.
No injectivity of the projection on the frontier is assumed. -/
theorem OriginalFNIntrinsicPants.closedKernel_maps_eq_of_projection
    (D : OriginalFNIntrinsicPants M C cuffM) (E : OriginalFNIntrinsicPants N Q cuffN)
    (f g : C(closure D.kernel, E.Extension))
    (hf : ∀ x : closure D.kernel, x.val ∈ D.kernel → f x ∈ E.kernel)
    (hg : ∀ x : closure D.kernel, x.val ∈ D.kernel → g x ∈ E.kernel)
    (hproj : ∀ x : closure D.kernel, x.val ∈ D.kernel →
      E.projection (f x) = E.projection (g x)) : f = g := by
  let : T2Space E.Extension := E.riemannSurface.t2Space
  let S : Set (closure D.kernel) := {x | x.val ∈ D.kernel}
  have him : Subtype.val '' S = D.kernel := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, subset_closure hx⟩, hx, rfl⟩
  have hdense : Dense S := Subtype.dense_iff.mpr (by rw [him])
  apply ContinuousMap.coe_injective
  apply f.continuous.ext_on hdense g.continuous
  intro x hx
  exact E.projection_injOn_kernel (hf x hx) (hg x hx) (hproj x hx)

end LowDimensionalTopology.Geometry.Teichmuller
