/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicCutKernel
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalHyperbolicLoopEssentiality
public import LowDimensionalTopology.Geometry.Teichmuller.CircleNullHomotopyDescent

/-! # Intrinsic essential circles remain essential on the original surface

The actual kernel projection is injective, and the full projective covering
element is unchanged by that projection. Thus an essential embedded circle
in the intrinsic kernel is an essential embedded circle in the original cut
component; no ambient incompressibility certificate is assumed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane unitInterval

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius Teichmuller
open LowDimensionalTopology.Unproved.Teichmuller

variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R) (P : Set X) (s : M.discCover ⁻¹' P)
  (W : HubbardCutCompletion M P s)

include W

/-- The projection is injective on the whole actual open kernel, before
any pants topology is known. -/
theorem HubbardCutCompletion.projection_kernel_injOn :
    InjOn (pantsNielsenExtensionProjection M P s) (pantsNielsenKernel M P s) := by
  let E := HubbardCutCompletion.originalKernelHomeomorph M P s W
  intro x hx y hy he
  obtain ⟨a, ha⟩ := E.surjective ⟨x, hx⟩
  obtain ⟨b, hb⟩ := E.surjective ⟨y, hy⟩
  have hpa := HubbardCutCompletion.originalKernelHomeomorph_projection M P s W a
  have hpb := HubbardCutCompletion.originalKernelHomeomorph_projection M P s W b
  change pantsNielsenExtensionProjection M P s (E a).val = a.val at hpa
  change pantsNielsenExtensionProjection M P s (E b).val = b.val at hpb
  rw [ha] at hpa
  rw [hb] at hpb
  have hab : a = b := Subtype.ext (hpa.symm.trans (he.trans hpb))
  exact congrArg Subtype.val (ha.symm.trans ((congrArg E hab).trans hb))

/-- The whole kernel projects onto precisely the actual original component. -/
theorem HubbardCutCompletion.projection_kernel_image :
    pantsNielsenExtensionProjection M P s '' pantsNielsenKernel M P s = P := by
  let E := HubbardCutCompletion.originalKernelHomeomorph M P s W
  apply subset_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, ha⟩ := E.surjective ⟨x, hx⟩
    have hpa := HubbardCutCompletion.originalKernelHomeomorph_projection M P s W a
    change pantsNielsenExtensionProjection M P s (E a).val = a.val at hpa
    rw [ha] at hpa
    exact hpa.symm ▸ a.property
  · intro x hx
    exact ⟨(E ⟨x, hx⟩).val, (E ⟨x, hx⟩).property,
      HubbardCutCompletion.originalKernelHomeomorph_projection M P s W ⟨x, hx⟩⟩

/-- A circle essential in the noncompact intrinsic extension projects to
an actual essential embedded circle on the original surface. The map is
the literal original projection on every point. -/
theorem HubbardCutCompletion.exists_projected_essentialSimpleCircle
    (c : EssentialSimpleCircle (PantsNielsenExtension M P s))
    (hc : range c.val ⊆ pantsNielsenKernel M P s) :
    ∃ d : EssentialSimpleCircle X,
      d.val = (pantsNielsenExtensionProjection M P s).comp c.val ∧ range d.val ⊆ P := by
  let N := pantsNielsenExtensionModel M P s
  let π := pantsNielsenExtensionProjection M P s
  let d : C(Circle, X) := π.comp c.val
  have hinj : Function.Injective d := by
    intro u v h
    exact c.property.1 (HubbardCutCompletion.projection_kernel_injOn M P s W
      (hc (mem_range_self u)) (hc (mem_range_self v)) h)
  have hnon : ¬ d.Nullhomotopic := by
    intro hn
    let := (pantsNielsenExtensionRiemannSurface M P s).toRiemannAtlas.toChartedSpace
    obtain ⟨ΓN, _hΓN, hpN⟩ := N.exists_halfPlaneCover_uniformization
    obtain ⟨A, hAΓN, hcovN⟩ := LiZhongQC.s30a_exists_covers hpN (circleRepresentativeLoop c.val)
    have hA : realSLMobius A ≠ 1 := fun he =>
      essentialSimpleCircle_loop_not_null c
        ((isNullHomotopicLoop_iff_cover_eq_one hpN hAΓN hcovN).mpr he)
    have hdeck (u : ℍ) : M.halfPlaneCover (A • u) = M.halfPlaneCover u := by
      exact congrArg π (LiZhongQC.s30a_p_smul hpN hAΓN u)
    have hcovM : LiZhongQC.Covers M.halfPlaneCover A (circleRepresentativeLoop d) := by
      obtain ⟨γ, hγ, hproj, hend⟩ := hcovN
      refine ⟨γ, hγ, ?_, hend⟩
      intro t ht
      have hh := congrArg π (hproj t ht)
      rw [Path.extend_apply _ ht]
      rw [Path.extend_apply _ ht] at hh
      exact hh
    let := R.toRiemannAtlas.toChartedSpace
    obtain ⟨ΓM, hΓM, hpM⟩ := M.exists_halfPlaneCover_uniformization
    exact hA ((isNullHomotopicLoop_iff_cover_eq_one hpM ((hΓM A).mpr hdeck) hcovM).mp
      (circleRepresentativeLoop_null_of_null hn))
  refine ⟨⟨d, hinj, hnon⟩, rfl, ?_⟩
  rintro _ ⟨u, rfl⟩
  let E := HubbardCutCompletion.originalKernelHomeomorph M P s W
  obtain ⟨a, ha⟩ := E.surjective ⟨c.val u, hc (mem_range_self u)⟩
  have hpa := HubbardCutCompletion.originalKernelHomeomorph_projection M P s W a
  change π (E a).val = a.val at hpa
  rw [ha] at hpa
  exact hpa.symm ▸ a.property

end LowDimensionalTopology.Geometry.Surfaces
