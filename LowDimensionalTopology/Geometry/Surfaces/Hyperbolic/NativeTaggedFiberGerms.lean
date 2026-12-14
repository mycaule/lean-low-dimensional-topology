/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.NativeHalfPlaneFiberTransport
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.FinitePantsAmbientCore

/-! Native real matrix transport at an actual tagged seam and its exact
inverse. Both copy labels are retained, including self-gluing. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane MatrixGroups
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces OAI.Yamabe.Manifolds

variable {I : Type} {X : I → Type} [∀ i, TopologicalSpace (X i)]
    [∀ i, Nonempty (X i)] {R : ∀ i, RiemannSurface (X i)}
    (M : ∀ i, HyperbolicSurfaceModel (R i)) {Y : Type} (p : (Σ i, X i) → Y)

/-- The actual off-axis covering square of a seam supplies native real
SL transport throughout its whole tagged source neighborhood. -/
theorem nativeHalfPlaneFiberGerm_eventually_sigma_seam
    (a b : I) (e : OpenPartialHomeomorph (X a) (X b)) (u : ℍ)
    (A : SL(2, ℝ))
    (hsquare : (fun w : ℍ => e ((M a).halfPlaneCover w)) =ᶠ[𝓝 u]
      (fun w : ℍ => (M b).halfPlaneCover (A • w)))
    (hstep : (fun z => p (sigmaAmbientPartialChange a b e z)) =ᶠ[𝓝 (⟨a, (M a).halfPlaneCover u⟩)] p) :
    ∀ᶠ z in 𝓝 (⟨a, (M a).halfPlaneCover u⟩ : Σ i, X i),
      NativeHalfPlaneFiberGerm M p z (sigmaAmbientPartialChange a b e z) := by
  have hs : (fun z : X a => p ⟨b, e z⟩) =ᶠ[𝓝 ((M a).halfPlaneCover u)]
      (fun z : X a => p ⟨a, z⟩) := by
    filter_upwards [continuous_sigmaMk.continuousAt.eventually hstep] with z hz
    simpa only [sigmaAmbientPartialChange_apply] using hz
  have h := nativeHalfPlaneFiberGerm_eventually_of_covering_square M p a b e u A hsquare hs
  apply (LocalHomeomorphismAt.eventually_iff
    (IsOpenEmbedding.sigmaMk.isLocalHomeomorph ((M a).halfPlaneCover u))).mpr
  filter_upwards [h] with z hz
  simpa only [sigmaAmbientPartialChange_apply] using hz

omit [∀ i, Nonempty (X i)] in
/-- Reversing the actual partial homeomorphism reverses the same native
fiber transports on its opposite neighborhood. -/
theorem nativeHalfPlaneFiberGerm_eventually_inverse
    (E : OpenPartialHomeomorph (Σ i, X i) (Σ i, X i))
    (x : Σ i, X i) (hx : x ∈ E.source)
    (h : ∀ᶠ z in 𝓝 x, NativeHalfPlaneFiberGerm M p z (E z)) :
    ∀ᶠ z in 𝓝 (E x), NativeHalfPlaneFiberGerm M p z (E.symm z) := by
  apply (LocalHomeomorphismAt.eventually_iff (show LocalHomeomorphismAt E x from ⟨E, hx, rfl⟩)).mpr
  filter_upwards [h, E.open_source.mem_nhds hx] with z hz hzs
  rw [E.left_inv hzs]
  exact NativeHalfPlaneFiberGerm.symm M p hz

end LowDimensionalTopology.Geometry.Teichmuller
