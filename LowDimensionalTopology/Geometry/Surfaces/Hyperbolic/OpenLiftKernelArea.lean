/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OpenLiftKernelIdentification
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsKernelArea

/-! Area of an open component on the exact stabilizer quotient, before classifying its ends. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

open MeasureTheory

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  {R : RiemannSurface X} (M : HyperbolicSurfaceModel R)
  (P : Set X) (z : M.discCover ⁻¹' P)

local instance : MeasurableSpace (PantsNielsenExtension M P z) := borel _
local instance : BorelSpace (PantsNielsenExtension M P z) := ⟨rfl⟩

/-- The inverse to the covering projection preserves area on any open connected region. -/
theorem openLiftKernel_area_eq (hP : IsOpen P) (hconn : IsPathConnected P) :
    (pantsNielsenExtensionModel M P z).areaMeasure (pantsNielsenKernel M P z) =
      M.areaMeasure P := by
  let C := connectedComponentIn (M.discCover ⁻¹' P) z.val
  let E := openLiftKernelHomeomorph M P z hP hconn
  let f : P → PantsNielsenExtension M P z := fun x => (E x).val
  let := discRiemannSurface.toRiemannAtlas.locallyPathConnectedSpace
  have hC : IsOpen C := (hP.preimage M.discCover_covering.continuous).connectedComponentIn
  have hCP : ∀ u ∈ C, M.discCover u ∈ P :=
    fun _ hu => connectedComponentIn_subset (M.discCover ⁻¹' P) z.val hu
  have hsurj : P ⊆ M.discCover '' C :=
    by
      intro x hx
      have hκ := (pantsNielsenExtensionModel_component_image M P z).symm.subset
        (E ⟨x, hx⟩).property
      obtain ⟨u, hu, he⟩ := hκ
      refine ⟨u, hu, ?_⟩
      rw [← pantsNielsenExtensionProjection_discCover M P z, he]
      exact openLiftKernelHomeomorph_original_projection M P z hP hconn ⟨x, hx⟩
  have hsq (u : C) : f ⟨M.discCover u.val, hCP u.val u.property⟩ =
      (pantsNielsenExtensionModel M P z).discCover u.val :=
    openLiftKernelHomeomorph_projection M P z hP hconn u
  have hfe : IsOpenEmbedding f := (isOpen_openLiftKernel M P z hP).isOpenEmbedding_subtypeVal.comp E.isOpenEmbedding
  have hmeasure := M.areaMeasure_comap_eq_of_discCover (pantsNielsenExtensionModel M P z)
    P hP f hfe C hC hCP hsurj hsq
  have he := hP.isOpenEmbedding_subtypeVal.measurableEmbedding
  have hrange : range f = pantsNielsenKernel M P z := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact (E x).property
    · intro hy
      exact ⟨E.symm ⟨y, hy⟩, congrArg Subtype.val (E.apply_symm_apply ⟨y, hy⟩)⟩
  have htotal := congrArg (fun μ : Measure P => μ univ) hmeasure
  rw [Measure.comap_apply _ he.injective (fun _ => he.measurableSet_image.mpr) _ MeasurableSet.univ,
    Measure.comap_apply _ hfe.injective (fun _ => hfe.measurableEmbedding.measurableSet_image.mpr)
      _ MeasurableSet.univ] at htotal
  have htotal' : (pantsNielsenExtensionModel M P z).areaMeasure (range f) = M.areaMeasure P := by
    simpa only [image_univ, Subtype.range_val] using htotal.symm
  rwa [hrange] at htotal'

end LowDimensionalTopology.Geometry.Surfaces
