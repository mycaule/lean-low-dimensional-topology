/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedPantsIntrinsicBoundary

/-! # The original cut interior in its exact stabilizer quotient

The actual completed-cut inclusion identifies the original open component
with the whole intrinsic kernel. This does not assume that the component
has pants topology. Its inverse is precisely the original projection.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic
open LowDimensionalTopology.Unproved.Teichmuller

variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R) (P : Set X) (s : M.discCover ⁻¹' P)
  (W : HubbardCutCompletion M P s)

/-- The closed-kernel realization commutes with the actual original
projection at every point, including both retained sides of a cut. -/
theorem HubbardCutCompletion.projection_eq_extension_projection (a : HubbardCut M P s) :
    W.projection a = pantsNielsenExtensionProjection M P s
      (hubbardCutClosedKernelHomeomorph M P s a).val := by
  obtain ⟨u, rfl⟩ := hubbardCutProjection_surjective M P s a
  rw [W.projection_lift, hubbardCutClosedKernelHomeomorph_projection,
    pantsNielsenExtensionProjection_discCover]

/-- The literal original component is homeomorphic to the whole open
kernel of its own exact-stabilizer extension, before pants recognition. -/
def HubbardCutCompletion.originalKernelHomeomorph : P ≃ₜ pantsNielsenKernel M P s := by
  let e := hubbardCutClosedKernelHomeomorph M P s
  let f : P → pantsNielsenKernel M P s := fun x =>
    ⟨(e (W.inclusion x)).val,
      (HubbardCutCompletion.mem_inclusion_range_iff_kernel M P s W
        (W.inclusion x)).mp ⟨x, rfl⟩⟩
  have hf : Continuous f :=
    (continuous_subtype_val.comp (e.continuous.comp W.inclusion_open.continuous)).subtype_mk _
  have hfi : Function.Injective f := by
    intro x y h
    apply W.inclusion_open.injective
    apply e.injective
    have hv := congrArg (fun v : pantsNielsenKernel M P s => v.val) h
    exact Subtype.ext hv
  have hfs : Function.Surjective f := by
    intro y
    let a := e.symm ⟨y.val, subset_closure y.property⟩
    have ha : a ∈ range W.inclusion :=
      (HubbardCutCompletion.mem_inclusion_range_iff_kernel M P s W a).mpr (by
        change (e (e.symm ⟨y.val, subset_closure y.property⟩)).val ∈ _
        rw [e.apply_symm_apply]
        exact y.property)
    obtain ⟨x, hx⟩ := ha
    refine ⟨x, Subtype.ext ?_⟩
    change (e (W.inclusion x)).val = y.val
    rw [hx]
    exact congrArg Subtype.val (e.apply_symm_apply _)
  let E := Equiv.ofBijective f ⟨hfi, hfs⟩
  have hproj (x : P) : pantsNielsenExtensionProjection M P s (f x).val = x.val := by
    change pantsNielsenExtensionProjection M P s (e (W.inclusion x)).val = x.val
    rw [← HubbardCutCompletion.projection_eq_extension_projection M P s W,
      W.projection_inclusion]
  have hinv : (fun y => (E.symm y).val) =
      fun y : pantsNielsenKernel M P s => pantsNielsenExtensionProjection M P s y.val := by
    funext y
    have h := hproj (E.symm y)
    change pantsNielsenExtensionProjection M P s (E (E.symm y)).val = _ at h
    rw [E.apply_symm_apply] at h
    exact h.symm
  exact { E with
    continuous_toFun := hf
    continuous_invFun := by
      change Continuous (fun y => E.symm y)
      apply Continuous.subtype_mk
      change Continuous (fun y => (E.symm y).val)
      rw [hinv]
      exact (pantsNielsenExtensionProjection M P s).continuous.comp continuous_subtype_val }

theorem HubbardCutCompletion.originalKernelHomeomorph_projection (x : P) :
    pantsNielsenExtensionProjection M P s
      (HubbardCutCompletion.originalKernelHomeomorph M P s W x).val = x.val := by
  change pantsNielsenExtensionProjection M P s
    (hubbardCutClosedKernelHomeomorph M P s (W.inclusion x)).val = x.val
  rw [← HubbardCutCompletion.projection_eq_extension_projection M P s W,
    W.projection_inclusion]

end LowDimensionalTopology.Geometry.Surfaces
