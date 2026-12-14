module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenExtension
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.AnalyticIdentity

/-!
# Uniqueness of comparison maps of original Nielsen extensions

The original inclusion contains the given extension's nonempty open interior.
Two analytic comparisons fixing every original point consequently agree on
the entire connected extension. Existence of a comparison between distinct
extensions remains a separate geometric obligation.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LowDimensionalTopology.Geometry.Surfaces

open Set

variable {S Y Z : Type} [TopologicalSpace S] [TopologicalSpace Y] [TopologicalSpace Z]
  {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
  {input : OriginalBorderedHyperbolicInput U A}
  {RY : RiemannSurface Y} {RZ : RiemannSurface Z}
  {M : HyperbolicSurfaceModel RY} {N : HyperbolicSurfaceModel RZ}
  (D : OriginalNielsenExtension input M) (E : OriginalNielsenExtension input N)

/-- The same original interior gives a nonempty open subset of its actual extension. -/
theorem OriginalNielsenExtension.interiorOpen_nonempty : (D.interiorOpen : Set Y).Nonempty := by
  obtain ⟨z, hz⟩ := D.interior_nonempty
  refine ⟨M.discCover z, ?_⟩
  rw [D.interiorOpen_eq]
  exact ⟨z, hz, rfl⟩

/-- Two actual analytic comparisons fixing all original points are equal. -/
theorem OriginalNielsenExtensionComparison.unique {J K : Y ≃ₜ Z}
    (hJ : OriginalNielsenExtensionComparison D E J)
    (hK : OriginalNielsenExtensionComparison D E K) : J = K := by
  let := RY.connectedSpace
  let := RZ.t2Space
  have heq : EqOn J K (D.interiorOpen : Set Y) := by
    intro y hy
    obtain ⟨u, hu⟩ := D.originalInterior.surjective ⟨y, hy⟩
    have hinc : D.inclusion u.val = y := by
      rw [D.inclusion_eq u.val, D.originalInterior_eq u]
      exact congrArg Subtype.val hu
    rw [← hinc, hJ.2.2.2 u.val, hK.2.2.2 u.val]
  have hfun := hJ.2.1.eq_of_eqOn_open hK.2.1 D.interiorOpen.isOpen
    D.interiorOpen_nonempty heq
  exact Homeomorph.ext (congrFun hfun)

/-- For two given original extensions, only existence remains in the unique-comparison claim. -/
theorem OriginalNielsenExtension.existsUnique_comparison_iff_exists :
    (∃! J : Y ≃ₜ Z, OriginalNielsenExtensionComparison D E J) ↔
      ∃ J : Y ≃ₜ Z, OriginalNielsenExtensionComparison D E J := by
  constructor
  · exact ExistsUnique.exists
  · rintro ⟨J, hJ⟩
    exact ⟨J, hJ, fun K hK => OriginalNielsenExtensionComparison.unique D E hK hJ⟩

end LowDimensionalTopology.Geometry.Surfaces
