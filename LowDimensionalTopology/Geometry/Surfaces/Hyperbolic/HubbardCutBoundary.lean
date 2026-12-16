module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.HubbardCutInclusion

/-! Every actual completion of the literal cut retains exactly the entire
original selected lift's frontier, including all identified boundary points. -/

public section
noncomputable section
set_option autoImplicit false
open Set
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius
open LowDimensionalTopology.Geometry.Teichmuller

variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R) (P : Set X) (s : M.discCover ⁻¹' P)

/-- Every point of the literal cut has an actual relative closed-lift representative. -/
theorem hubbardCutProjection_surjective : Function.Surjective (hubbardCutProjection M P s) := by
  intro a
  obtain ⟨v, rfl⟩ := Quotient.mk_surjective a
  obtain ⟨u, rfl⟩ := (hubbardClosedLiftSphereHomeomorph M P s).surjective v
  exact ⟨u, rfl⟩

/-- Equality in the actual cut cannot identify a retained frontier point
with an open lifted point of the same component. -/
theorem hubbardCutProjection_mem_open_range_iff (u : hubbardClosedLift M P s) :
    hubbardCutProjection M P s u ∈ range (hubbardOpenCutProjection M P s) ↔
      u.val ∈ connectedComponentIn (M.discCover ⁻¹' P) s.val := by
  constructor
  · rintro ⟨v, hv⟩
    have he := congrArg (fun a : HubbardCut M P s =>
      ((hubbardCutClosedKernelHomeomorph M P s) a).val) hv
    change ((hubbardCutClosedKernelHomeomorph M P s)
      (hubbardCutProjection M P s ⟨v.val, subset_closure v.property⟩)).val = _ at he
    rw [hubbardCutClosedKernelHomeomorph_projection,
      hubbardCutClosedKernelHomeomorph_projection] at he
    have hvK : (pantsNielsenExtensionModel M P s).discCover v.val ∈ pantsNielsenKernel M P s := by
      change v.val ∈ (pantsNielsenExtensionModel M P s).discCover ⁻¹' pantsNielsenKernel M P s
      rw [pantsNielsenExtensionModel_preimage_kernel]
      exact v.property
    rw [← pantsNielsenExtensionModel_preimage_kernel M P s]
    change (pantsNielsenExtensionModel M P s).discCover u.val ∈ pantsNielsenKernel M P s
    exact he ▸ hvK
  · intro hu
    exact ⟨⟨u.val, hu⟩, rfl⟩

/-- The entire retained boundary of any actual completion projects onto
the entire original selected lift's frontier. This uses only the existing
completion's original projection and inclusion clauses. -/
theorem HubbardCutCompletion.boundary_projection
    (hP : IsOpen P) (W : HubbardCutCompletion M P s) :
    W.projection '' (range W.inclusion)ᶜ =
      M.discCover '' frontier (connectedComponentIn (M.discCover ⁻¹' P) s.val) := by
  let := discRiemannSurface.toRiemannAtlas.locallyPathConnectedSpace
  have hC : IsOpen (connectedComponentIn (M.discCover ⁻¹' P) s.val) :=
    (hP.preimage M.discCover_covering.continuous).connectedComponentIn
  rw [W.inclusion_range, frontier, hC.interior_eq]
  apply subset_antisymm
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨u, rfl⟩ := hubbardCutProjection_surjective M P s a
    have hu : u.val ∉ connectedComponentIn (M.discCover ⁻¹' P) s.val := by
      intro hu
      exact ha ((hubbardCutProjection_mem_open_range_iff M P s u).mpr hu)
    exact ⟨u.val, ⟨u.property, hu⟩, (W.projection_lift u).symm⟩
  · rintro _ ⟨u, hu, rfl⟩
    let v : hubbardClosedLift M P s := ⟨u, hu.1⟩
    refine ⟨hubbardCutProjection M P s v, ?_, W.projection_lift v⟩
    intro hv
    exact hu.2 ((hubbardCutProjection_mem_open_range_iff M P s v).mp hv)

end LowDimensionalTopology.Geometry.Surfaces
