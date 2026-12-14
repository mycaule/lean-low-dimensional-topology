/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularConvexLift
public import LowDimensionalTopology.Geometry.Hyperbolic.Isometry.Displacement.DisplacementFunctions

/-! A native isometry square on a genuine closed pants kernel has an
inverse square on the entire target kernel. The actual kernel-preserving
homeomorphism and connected convex target lift force surjectivity of the
open lifted region; no target-lift coverage certificate is assumed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : ClosedRiemannSurface X} {T : ClosedRiemannSurface Y}
    {M : HyperbolicSurfaceModel R.toRiemannSurface}
    {N : HyperbolicSurfaceModel T.toRiemannSurface}
    {C : Set X} {V : Set Y}
    {cq : Fin 3 → OriginalClosedGeodesic M} {cr : Fin 3 → OriginalClosedGeodesic N}
    (P : OriginalFNIntrinsicPants M C cq) (E : OriginalFNIntrinsicPants N V cr)
    (F : closure P.kernel ≃ₜ closure E.kernel)
    (hopen : ∀ y, (F y).val ∈ E.kernel ↔ y.val ∈ P.kernel)
    (B : Deck)
    (hB : ∀ z (hz : P.model.halfPlaneCover z ∈ closure P.kernel),
      E.model.halfPlaneCover (B • z) = (F ⟨P.model.halfPlaneCover z, hz⟩).val)

include hopen hB in
/-- The actual isometry maps the whole convex source lift onto the whole
convex target lift, rather than merely into it or onto the same base set. -/
theorem realSL_image_native_kernel_of_closed_square :
    (fun z : ℍ => B • z) '' (P.model.halfPlaneCover ⁻¹' P.kernel) =
      E.model.halfPlaneCover ⁻¹' E.kernel := by
  let U := P.model.halfPlaneCover ⁻¹' P.kernel
  let W := E.model.halfPlaneCover ⁻¹' E.kernel
  let e : ℍ ≃ₜ ℍ := (hSLIsometry B).toHomeomorph
  obtain ⟨hoU, _hcU, hnU⟩ := OriginalFNIntrinsicPants.native_kernel_lift_geometry P
  obtain ⟨_hoW, hcW, _hnW⟩ := OriginalFNIntrinsicPants.native_kernel_lift_geometry E
  have hclU : closure U = P.model.halfPlaneCover ⁻¹' closure P.kernel :=
    (P.model.halfPlaneCover_covering.isOpenMap.preimage_closure_eq_closure_preimage
      P.model.halfPlaneCover_covering.continuous P.kernel).symm
  have hsub : e '' U ⊆ W := by
    rintro _ ⟨z, hz, rfl⟩
    have hzcl : P.model.halfPlaneCover z ∈ closure P.kernel := subset_closure hz
    change E.model.halfPlaneCover (B • z) ∈ E.kernel
    rw [hB z hzcl]
    exact (hopen _).mpr hz
  have hclosed (y : ℍ) (hy : y ∈ W) (hycl : y ∈ closure (e '' U)) : y ∈ e '' U := by
    rw [← e.image_closure] at hycl
    obtain ⟨z, hzcl, rfl⟩ := hycl
    have hzp : P.model.halfPlaneCover z ∈ closure P.kernel := by
      change z ∈ P.model.halfPlaneCover ⁻¹' closure P.kernel
      rw [← hclU]
      exact hzcl
    have hy' : E.model.halfPlaneCover (B • z) ∈ E.kernel := hy
    rw [hB z hzp] at hy'
    exact ⟨z, (hopen _).mp hy', rfl⟩
  have hsplit : W ⊆ (e '' U) ∪ (closure (e '' U))ᶜ := by
    intro y hy
    by_cases h : y ∈ e '' U
    · exact Or.inl h
    · exact Or.inr (fun hc => h (hclosed y hy hc))
  have hdis : Disjoint (e '' U) (closure (e '' U))ᶜ :=
    disjoint_left.mpr (fun _ hy hn => hn (subset_closure hy))
  rcases hcW.isPreconnected.subset_or_subset (e.isOpenMap U hoU)
    isClosed_closure.isOpen_compl hdis hsplit with h | h
  · exact subset_antisymm hsub h
  · obtain ⟨z, hz⟩ := hnU
    have hez : e z ∈ e '' U := mem_image_of_mem e hz
    exact False.elim (h (hsub hez) (subset_closure hez))

include hopen hB in
/-- Every target closed-kernel lift has the literal inverse native
isometry square for the same actual closed-kernel homeomorphism. -/
theorem realSL_inverse_native_closed_square :
    ∀ z (hz : E.model.halfPlaneCover z ∈ closure E.kernel),
      P.model.halfPlaneCover (B⁻¹ • z) = (F.symm ⟨E.model.halfPlaneCover z, hz⟩).val := by
  let U := P.model.halfPlaneCover ⁻¹' P.kernel
  let W := E.model.halfPlaneCover ⁻¹' E.kernel
  let e : ℍ ≃ₜ ℍ := (hSLIsometry B).toHomeomorph
  have himage : e '' U = W := realSL_image_native_kernel_of_closed_square P E F hopen B hB
  have hclU : closure U = P.model.halfPlaneCover ⁻¹' closure P.kernel :=
    (P.model.halfPlaneCover_covering.isOpenMap.preimage_closure_eq_closure_preimage
      P.model.halfPlaneCover_covering.continuous P.kernel).symm
  have hclW : closure W = E.model.halfPlaneCover ⁻¹' closure E.kernel :=
    (E.model.halfPlaneCover_covering.isOpenMap.preimage_closure_eq_closure_preimage
      E.model.halfPlaneCover_covering.continuous E.kernel).symm
  have hclimage : e '' closure U = closure W := by rw [e.image_closure, himage]
  intro z hz
  have hzW : z ∈ closure W := by rw [hclW]; exact hz
  obtain ⟨w, hw, hwz⟩ := hclimage.symm ▸ hzW
  have hwp : P.model.halfPlaneCover w ∈ closure P.kernel := by
    change w ∈ P.model.halfPlaneCover ⁻¹' closure P.kernel
    rw [← hclU]
    exact hw
  have hinv : B⁻¹ • z = w := by
    have h : B • w = z := hwz
    rw [← h, inv_smul_smul]
  have hF : F ⟨P.model.halfPlaneCover w, hwp⟩ = ⟨E.model.halfPlaneCover z, hz⟩ := by
    apply Subtype.ext
    exact (hB w hwp).symm.trans (congrArg E.model.halfPlaneCover hwz)
  rw [hinv, ← hF, F.symm_apply_apply]

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
