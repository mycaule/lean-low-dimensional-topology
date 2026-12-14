/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNShortestSeams
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedPantsTopology
public import LowDimensionalTopology.Geometry.Hyperbolic.Convexity.Contractible
public import Mathlib.Topology.Homotopy.Lifting

/-! Continuous maps on the actual convex preimage of an intrinsic pants
kernel lift through the target's given native universal cover. The lift
is constructed using genuine simple connectedness, not supplied as a
geometric certificate. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic

/-- A continuous map on a genuine nonempty open hyperbolically convex
region has a continuous lift through the specified target native cover. -/
theorem exists_native_cover_lift_on_hConvex
    {Y : Type} [TopologicalSpace Y] {R : RiemannSurface Y}
    (N : HyperbolicSurfaceModel R) {U : Set ℍ}
    (hU : IsOpen U) (hconv : HConvex U) (hne : U.Nonempty)
    (f : ℍ → Y) (hf : ContinuousOn f U) :
    ∃ G : ℍ → ℍ, ContinuousOn G U ∧
      ∀ z ∈ U, N.halfPlaneCover (G z) = f z := by
  classical
  let : SimplyConnectedSpace U := hconv.isSimplyConnected hne
  let : LocallyPathConnectedSpace U := hU.locallyPathConnectedSpace
  let a : U := ⟨hne.choose, hne.choose_spec⟩
  let fU : C(U, Y) := ⟨fun z => f z, continuousOn_iff_continuous_domRestrict.mp hf⟩
  obtain ⟨b, hb⟩ := N.halfPlaneCover_surjective (fU a)
  obtain ⟨g, ⟨_hga, hproj⟩, _hunique⟩ :=
    N.halfPlaneCover_covering.existsUnique_continuousMap_lifts fU a b hb
  let G : ℍ → ℍ := fun z => if hz : z ∈ U then g ⟨z, hz⟩ else b
  have hG (z : U) : G z = g z := dite_eq_left z.property
  refine ⟨G, ?_, ?_⟩
  · apply continuousOn_iff_continuous_domRestrict.mpr
    exact g.continuous.congr (fun z => (hG z).symm)
  · intro z hz
    rw [show G z = g ⟨z, hz⟩ from dite_eq_left hz]
    exact congrFun hproj ⟨z, hz⟩

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {R : ClosedRiemannSurface X} {T : RiemannSurface Y}
  {M : HyperbolicSurfaceModel R.toRiemannSurface} {C : Set X}
  {cuff : Fin 3 → OriginalClosedGeodesic M}

/-- The actual completed source correction, followed by the original
projection and actual marking. Its values outside the completed kernel
only provide a total function for neighbourhood statements. -/
def correctedPantsCoverMap (P : OriginalFNIntrinsicPants M C cuff)
    (H : closure P.kernel ≃ₜ closure P.kernel) (m : X ≃ₜ Y) : ℍ → Y := by
  classical
  exact fun z => if hz : P.model.halfPlaneCover z ∈ closure P.kernel then
    m (P.projection (H ⟨P.model.halfPlaneCover z, hz⟩).val)
  else m (P.projection (P.model.halfPlaneCover z))

theorem correctedPantsCoverMap_apply (P : OriginalFNIntrinsicPants M C cuff)
    (H : closure P.kernel ≃ₜ closure P.kernel) (m : X ≃ₜ Y)
    (z : ℍ) (hz : P.model.halfPlaneCover z ∈ closure P.kernel) :
    correctedPantsCoverMap P H m z =
      m (P.projection (H ⟨P.model.halfPlaneCover z, hz⟩).val) := by
  classical
  exact dite_eq_left hz

/-- The actual corrected map is continuous up to every original cuff. -/
theorem correctedPantsCoverMap_continuousOn_closed
    (P : OriginalFNIntrinsicPants M C cuff)
    (H : closure P.kernel ≃ₜ closure P.kernel) (m : X ≃ₜ Y) :
    ContinuousOn (correctedPantsCoverMap P H m)
      (P.model.halfPlaneCover ⁻¹' closure P.kernel) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  let lift : (P.model.halfPlaneCover ⁻¹' closure P.kernel) → closure P.kernel :=
    fun z => ⟨P.model.halfPlaneCover z, z.property⟩
  have hlift : Continuous lift :=
    (P.model.halfPlaneCover_covering.continuous.comp continuous_subtype_val).subtype_mk _
  have hcont := m.continuous.comp (P.projection.continuous.comp
    (continuous_subtype_val.comp (H.continuous.comp hlift)))
  exact hcont.congr (fun z => (correctedPantsCoverMap_apply P H m z z.property).symm)

/-- The same actual open kernel has a nonempty, open, simply connected
native preimage. These properties are derived from the original pants. -/
theorem OriginalFNIntrinsicPants.native_kernel_lift_geometry
    (P : OriginalFNIntrinsicPants M C cuff) :
    IsOpen (P.model.halfPlaneCover ⁻¹' P.kernel) ∧
      HConvex (P.model.halfPlaneCover ⁻¹' P.kernel) ∧
      (P.model.halfPlaneCover ⁻¹' P.kernel).Nonempty := by
  refine ⟨(isOpen_pantsNielsenKernel _ _ _ P.pants).preimage
    P.model.halfPlaneCover_covering.continuous, P.kernel_preimage_hConvex, ?_⟩
  have hx : M.discCover P.seed.val ∈ P.projection '' P.kernel := by
    rw [P.projection_kernel_image]
    exact P.seed.property
  obtain ⟨x, hx, _hproj⟩ := hx
  obtain ⟨z, hz⟩ := P.model.halfPlaneCover_surjective x
  refine ⟨z, ?_⟩
  change P.model.halfPlaneCover z ∈ P.kernel
  rw [hz]
  exact hx

/-- Construct the continuous target lift of the actual corrected pants
map. No lift, convexity, anchor or covering-square certificate is an input. -/
theorem OriginalFNIntrinsicPants.exists_corrected_native_cover_lift
    (P : OriginalFNIntrinsicPants M C cuff)
    (H : closure P.kernel ≃ₜ closure P.kernel) (m : X ≃ₜ Y)
    (N : HyperbolicSurfaceModel T) :
    ∃ G : ℍ → ℍ, ContinuousOn G (P.model.halfPlaneCover ⁻¹' P.kernel) ∧
      ∀ z ∈ P.model.halfPlaneCover ⁻¹' P.kernel,
        N.halfPlaneCover (G z) = correctedPantsCoverMap P H m z := by
  obtain ⟨ho, hc, hn⟩ := OriginalFNIntrinsicPants.native_kernel_lift_geometry P
  exact exists_native_cover_lift_on_hConvex N ho hc hn (correctedPantsCoverMap P H m)
    ((correctedPantsCoverMap_continuousOn_closed P H m).mono
      fun _ hz => subset_closure hz)

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
