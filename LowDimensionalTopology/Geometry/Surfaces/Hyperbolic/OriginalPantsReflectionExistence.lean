module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsAnnularEquivalence
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsReflectionTransport

/-! The full original pants reflection exists in its own unchanged
chosen-lift Nielsen extension, without additional geometric certificates. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace LowDimensionalTopology.Geometry.Surfaces

/-- Every original hyperbolic pants has the complete original coupled
reflection and three-seam structure in its own actual extension. -/
theorem originalPantsReflection_proved
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (P : Set X)
    (hP : IsHyperbolicPairOfPants M P) (z : M.discCover ⁻¹' P) :
    LowDimensionalTopology.Unproved.Surfaces.OriginalPantsReflection M P hP z := by
  obtain ⟨E, r, x, hE, hr, hin, hout, f, hf, hfk⟩ :=
    originalPants_exists_annular_whole_equivalence M P hP z
  exact originalPantsReflection_of_annular_whole_equivalence M P hP z
    E r x hE hr hin hout f hf hfk

end LowDimensionalTopology.Geometry.Surfaces
