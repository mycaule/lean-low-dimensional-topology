module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalMulticutLiftGeometry
public import LowDimensionalTopology.Geometry.Hyperbolic.Geodesic.ClosedLocalLines
public import Mathlib.Topology.Homeomorph.Lemmas

/-! Actual simple-cuff lift lines are whole connected components of their
trace inverse images, and an actual covering homeomorphism transports them. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

theorem OriginalClosedGeodesic.complete_lift_line_component
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (L : HalfPlaneLine) (hL : M.halfPlaneCover '' L.carrier ⊆ range q.curve)
    (u : ℍ) (hu : u ∈ L.carrier) :
    connectedComponentIn (M.halfPlaneCover ⁻¹' range q.curve) u = L.carrier := by
  have hlocal : ∀ z ∈ M.halfPlaneCover ⁻¹' range q.curve,
      ∃ K : HalfPlaneLine, z ∈ K.carrier ∧
        ∃ W : Set ℍ, IsOpen W ∧ z ∈ W ∧
          (M.halfPlaneCover ⁻¹' range q.curve) ∩ W = K.carrier ∩ W := by
    intro z hz
    obtain ⟨K, W, hW, hzW, hKW, he⟩ := q.trace_preimage_isolated_line hq z hz
    refine ⟨K, he ▸ And.intro hzW hz, W, hW, hzW, ?_⟩
    rw [inter_comm, he]
    exact (inter_eq_left.mpr hKW).symm
  exact HalfPlaneLine.connectedComponentIn_eq_of_locally_lines hlocal L
    (fun z hz => hL ⟨z, hz, rfl⟩) u hu

theorem OriginalClosedGeodesic.image_complete_lift_line_of_homeomorphic_transport
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {S : RiemannSurface Y}
    {M : HyperbolicSurfaceModel R} {N : HyperbolicSurfaceModel S}
    (q : OriginalClosedGeodesic M) (r : OriginalClosedGeodesic N)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (hr : Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → Y))
    (f : X ≃ₜ Y) (F : ℍ ≃ₜ ℍ)
    (hF : ∀ z, N.halfPlaneCover (F z) = f (M.halfPlaneCover z))
    (htrace : f '' range q.curve = range r.curve)
    (L : HalfPlaneLine) (hL : M.halfPlaneCover '' L.carrier ⊆ range q.curve) :
    ∃ K : HalfPlaneLine, F '' L.carrier = K.carrier ∧
      N.halfPlaneCover '' K.carrier = range r.curve := by
  obtain ⟨u, _v, hu, _hv, _hne⟩ := L.exists_two_points
  have huq : M.halfPlaneCover u ∈ range q.curve := hL ⟨u, hu, rfl⟩
  have hur : N.halfPlaneCover (F u) ∈ range r.curve := by
    rw [hF, ← htrace]
    exact mem_image_of_mem f huq
  obtain ⟨A, hA, htA, _hdeckA, _hcovA, huA, hAtrace⟩ := r.exists_actual_axis_through_lift (F u) hur
  let K := hHyperbolicAxis A hA htA
  have himage : F '' (M.halfPlaneCover ⁻¹' range q.curve) =
      N.halfPlaneCover ⁻¹' range r.curve := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [mem_preimage, hF, ← htrace]
      exact mem_image_of_mem f hw
    · intro hz
      refine ⟨F.symm z, ?_, F.apply_symm_apply z⟩
      have hz' : f (M.halfPlaneCover (F.symm z)) ∈ f '' range q.curve := by
        rw [htrace, ← hF, F.apply_symm_apply]
        exact hz
      obtain ⟨w, hw, he⟩ := hz'
      change M.halfPlaneCover (F.symm z) ∈ range q.curve
      exact f.injective he ▸ hw
  refine ⟨K, ?_, hAtrace.symm⟩
  rw [← q.complete_lift_line_component hq L hL u hu,
    F.image_connectedComponentIn huq, himage]
  exact r.complete_lift_line_component hr K (by rw [← hAtrace]) (F u) huA

end LowDimensionalTopology.Geometry.Surfaces
