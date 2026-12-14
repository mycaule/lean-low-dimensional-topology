/-
Uses Wu Xiaobin's surface identity theorem from Li-Zhong-QC-formalization,
commit 1c0d5473c020b66ed5106331a38a61536760b9b2 (Apache-2.0), through its
retained public API. See THIRD_PARTY_NOTICES.md.
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenExtensionConstruction
public import LowDimensionalTopology.External.LiZhongQC.Lemmas.HurwitzSurfaceIdentity

/-!
# Uniqueness of a given original Nielsen extension comparison

Two analytic comparisons agree on the nonempty open original interior.
The surface identity theorem propagates this equality to the whole extension.
Existence of a comparison between two supplied extensions remains separate.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter Topology
open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Surfaces

variable {S Y Z : Type} [TopologicalSpace S] [TopologicalSpace Y] [TopologicalSpace Z]
variable {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
variable {input : OriginalBorderedHyperbolicInput U A}
variable {RY : RiemannSurface Y} {RZ : RiemannSurface Z}
variable {M : HyperbolicSurfaceModel RY} {N : HyperbolicSurfaceModel RZ}
variable {D : OriginalNielsenExtension input M} {E : OriginalNielsenExtension input N}

/-- Analytic comparisons over the same original embedded surface are equal. -/
theorem OriginalNielsenExtensionComparison.eq {J K : Y ≃ₜ Z}
    (hJ : OriginalNielsenExtensionComparison D E J)
    (hK : OriginalNielsenExtensionComparison D E K) : J = K := by
  let := RY.toRiemannAtlas.toChartedSpace
  let := RZ.toRiemannAtlas.toChartedSpace
  let := RY.connectedSpace
  let := RZ.t2Space
  obtain ⟨z, hz⟩ := D.interior_nonempty
  have hz' : M.discCover z ∈ D.interiorOpen := by
    change M.discCover z ∈ (D.interiorOpen : Set Y)
    rw [D.interiorOpen_eq]
    exact ⟨z, hz, rfl⟩
  have heq (y : Y) (hy : y ∈ D.interiorOpen) : J y = K y := by
    let u : U := D.originalInterior.symm ⟨y, hy⟩
    have hu : D.inclusion u.val = y :=
      (D.inclusion_eq u.val).trans ((D.originalInterior_eq u).trans
        (congrArg Subtype.val (D.originalInterior.apply_symm_apply ⟨y, hy⟩)))
    rw [← hu, hJ.2.2.2, hK.2.2.2]
  have hseed : (J : Y → Z) =ᶠ[𝓝 (M.discCover z)] K :=
    Filter.eventually_of_mem (D.interiorOpen.isOpen.mem_nhds hz') heq
  have hwhole : (J : Y → Z) = K :=
    LiZhongQC.h84s_contMDiff_eq_of_germ hJ.2.1.contMDiff hK.2.1.contMDiff hseed
  exact Homeomorph.ext (fun y => congrFun hwhole y)

/-- For the supplied extensions, comparison existence is the remaining part
of the exact unique-comparison conclusion. -/
theorem originalNielsenExtension_existsUnique_comparison_iff_exists
    (D : OriginalNielsenExtension input M) (E : OriginalNielsenExtension input N) :
    (∃! J : Y ≃ₜ Z, OriginalNielsenExtensionComparison D E J) ↔
      ∃ J : Y ≃ₜ Z, OriginalNielsenExtensionComparison D E J := by
  constructor
  · rintro ⟨J, hJ, _⟩
    exact ⟨J, hJ⟩
  · rintro ⟨J, hJ⟩
    exact ⟨J, hJ, fun K hK => hK.eq hJ⟩

/-- A supplied comparison is the unique comparison of the actual closed cores,
using the separate region-to-core identity for those same extensions. -/
theorem OriginalNielsenExtensionComparison.existsUnique_core_comparison
    (hCore : Unproved.Teichmuller.OriginalFiniteAreaGeodesicRegionCore)
    {J : Y ≃ₜ Z} (hJ : OriginalNielsenExtensionComparison D E J) :
    ∃! K : Y ≃ₜ Z, OriginalNielsenExtensionComparison D E K ∧
      K '' originalModelConvexCore M D.non_elementary =
        originalModelConvexCore N E.non_elementary := by
  refine ⟨J, ⟨hJ, ?_⟩, fun K hK => hK.1.eq hJ⟩
  rw [← originalNielsenExtension_image_eq_modelConvexCore hCore D,
    ← originalNielsenExtension_image_eq_modelConvexCore hCore E, ← Set.range_comp]
  exact congrArg Set.range (funext hJ.2.2.2)

end LowDimensionalTopology.Geometry.Surfaces
