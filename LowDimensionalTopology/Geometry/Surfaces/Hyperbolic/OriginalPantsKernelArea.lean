module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCoverAreaTransport
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSurfaceAreaLocalFiniteness
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsExtensionModel
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.PantsNielsenExtension
import all LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.PantsNielsenExtension

/-! The actual original chosen-lift kernel has exactly the area of the given
original pants, through the same covering-coordinate square. In particular
its true area is finite. No complete uniformization of the open pants is
substituted for its original ambient metric. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped ENNReal

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  {R : RiemannSurface X} (M : HyperbolicSurfaceModel R)
  (P : Set X) (z : M.discCover ⁻¹' P)

local instance : MeasurableSpace (PantsNielsenExtension M P z) := borel _
local instance : BorelSpace (PantsNielsenExtension M P z) := ⟨rfl⟩

omit [MeasurableSpace X] [BorelSpace X] in
/-- The kernel is the image of the same actual disk component under the
literal whole-disk quotient by its exact stabilizer. -/
theorem pantsNielsenExtensionModel_component_image :
    (pantsNielsenExtensionModel M P z).discCover ''
      connectedComponentIn (M.discCover ⁻¹' P) z.val = pantsNielsenKernel M P z := by
  apply Set.Subset.antisymm
  · rintro y ⟨w, hw, rfl⟩
    exact ⟨⟨w.val, ⟨w, hw, rfl⟩⟩, rfl⟩
  · rintro y ⟨⟨_, ⟨w, hw, rfl⟩⟩, rfl⟩
    exact ⟨w, hw, rfl⟩

/-- The genuine original kernel identification preserves the same original
area, by its actual square on the selected connected covering component. -/
theorem pantsNielsenKernel_area_eq_original (hP : IsHyperbolicPairOfPants M P) :
    (pantsNielsenExtensionModel M P z).areaMeasure (pantsNielsenKernel M P z) =
      M.areaMeasure P := by
  let C := connectedComponentIn (M.discCover ⁻¹' P) z.val
  let E := pantsNielsenKernelHomeomorph M P z hP
  let f : P → PantsNielsenExtension M P z := fun x => (E x).val
  let := discRiemannSurface.toRiemannAtlas.locallyPathConnectedSpace
  have hC : IsOpen C := (hP.1.preimage M.discCover_covering.continuous).connectedComponentIn
  have hCP : ∀ u ∈ C, M.discCover u ∈ P :=
    fun _ hu => connectedComponentIn_subset (M.discCover ⁻¹' P) z.val hu
  have hsurj : P ⊆ M.discCover '' C :=
    (discCover_component_image M P hP.isPathConnected z).symm.subset
  have hsq (u : C) : f ⟨M.discCover u.val, hCP u.val u.property⟩ =
      (pantsNielsenExtensionModel M P z).discCover u.val :=
    pantsNielsenExtensionModel_kernel_projection M P z hP u
  have hfe := pantsNielsenKernelHomeomorph_isOpenEmbedding M P z hP
  have hmeasure := M.areaMeasure_comap_eq_of_discCover (pantsNielsenExtensionModel M P z)
    P hP.1 f hfe C hC hCP hsurj hsq
  have he := hP.1.isOpenEmbedding_subtypeVal.measurableEmbedding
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

/-- The genuine projected chosen-lift kernel has finite original area. -/
theorem pantsNielsenKernel_area_lt_top (hP : IsHyperbolicPairOfPants M P) :
    (pantsNielsenExtensionModel M P z).areaMeasure (pantsNielsenKernel M P z) < ⊤ := by
  rw [pantsNielsenKernel_area_eq_original M P z hP]
  exact hP.areaMeasure_lt_top.1

end LowDimensionalTopology.Geometry.Surfaces
