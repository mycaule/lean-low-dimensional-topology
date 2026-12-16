module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsAnnularEquivalence
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsReflectionTransport

/-! The full original pants reflection exists in its own unchanged
chosen-lift Nielsen extension, without additional geometric certificates. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace LowDimensionalTopology.Geometry.Surfaces
open Set
open scoped unitInterval

/-- Every original hyperbolic pants has the complete original coupled
reflection and three-seam structure in its own actual extension. -/
theorem originalPantsReflection_proved
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (P : Set X)
    (hP : IsHyperbolicPairOfPants M P) (z : M.discCover ⁻¹' P) :
    let E := PantsNielsenExtension M P z
    let R_E := pantsNielsenExtensionRiemannSurface M P z
    let C := pantsNielsenKernel M P z
    let Φ := pantsNielsenKernelHomeomorph M P z hP
    let : ChartedSpace ℂ ↥P :=
      (pantsOriginalRiemannSurface M P hP).toRiemannAtlas.toChartedSpace
    ∃ (B : HyperbolicSurfaceModel R_E) (J : ↥P ≃ₜ ↥P)
      (Jbar : ↥(closure C) ≃ₜ ↥(closure C))
      (q : Fin 3 → OriginalClosedGeodesic B) (s t : Fin 3 → E)
      (D : ∀ i : Fin 3, Path (s i) (t i)),
      IsCompact (closure C) ∧
      LiZhongQC.IsAnticonformalInvolution J ∧ orderOf J = 2 ∧ orderOf Jbar = 2 ∧
      (∀ i : Fin 3,
        Function.Injective ((q i).periodic.lift : AddCircle (1 : ℝ) → E)) ∧
      Function.Injective (fun i => range (q i).curve) ∧
      range (fun i => range (q i).curve) =
        {T : Set E | ∃ x ∈ frontier C, connectedComponentIn (frontier C) x = T} ∧
      (∀ p : ↥P,
        (Jbar ⟨(Φ p).val, subset_closure (Φ p).property⟩).val = (Φ (J p)).val) ∧
      Pairwise (fun i j : Fin 3 => Disjoint (range (D i)) (range (D j))) ∧
      (∀ i : Fin 3,
        IsOriginalGeodesicArc B (D i) ∧ range (D i) ⊆ closure C ∧
        (∀ u ∈ Ioo (0 : I) 1, D i u ∈ C) ∧
        s i ∈ range (q i).curve ∧ t i ∈ range (q (i + 1)).curve ∧
        HasRegularOrthogonalInwardGerms R_E (range (D i) ∩ C) (range (q i).curve) (s i) ∧
        HasRegularOrthogonalInwardGerms R_E
          (range (D i) ∩ C) (range (q (i + 1)).curve) (t i)) ∧
      ((Subtype.val : ↥(closure C) → E) '' {u | Jbar u = u} =
        ⋃ i : Fin 3, range (D i)) ∧
      (fun p : ↥P => (Φ p).val) '' {p | J p = p} = C ∩ ⋃ i : Fin 3, range (D i) := by
  obtain ⟨E, r, x, hE, hr, hin, hout, f, hf, hfk⟩ :=
    originalPants_exists_annular_whole_equivalence M P hP z
  exact originalPantsReflection_of_annular_whole_equivalence M P hP z
    E r x hE hr hin hout f hf hfk

end LowDimensionalTopology.Geometry.Surfaces
