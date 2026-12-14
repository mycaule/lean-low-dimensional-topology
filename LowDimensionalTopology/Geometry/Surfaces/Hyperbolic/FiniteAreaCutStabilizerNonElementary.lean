module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalFiniteAreaAbelianGeodesicFrontier
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCutStabilizerNonElementary
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OpenLiftKernelArea

/-! Finite original area and the actual geodesic census exclude every
elementary exact stabilizer of a finite cut component. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ENNReal

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius Fuchsian DiscreteGroups

set_option backward.isDefEq.respectTransparency false in
theorem HyperbolicSurfaceModel.finiteCut_stabilizer_nonElementary_of_finite_area
    {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {R : RiemannSurface X} (M : HyperbolicSurfaceModel R)
    (hM : IsNonElementary M.group)
    (L : Set (Set X)) (hL : L.Finite) (hdis : L.Pairwise Disjoint)
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
    (P : Set X) (hP : P ∈ geodesicComplementComponents L) (s : M.discCover ⁻¹' P)
    (ha : M.areaMeasure P < ⊤) : IsNonElementary (pantsNielsenStabilizer M P s) := by
  intro he
  by_cases hempty : frontier (pantsNielsenKernel M P s) = ∅
  · rw [pantsNielsenStabilizer_eq_group_of_kernel_frontier_empty M P s hempty] at he
    exact hM he
  · let N := pantsNielsenExtensionModel M P s
    let K := pantsNielsenKernel M P s
    let : MeasurableSpace (PantsNielsenExtension M P s) := borel _
    let : BorelSpace (PantsNielsenExtension M P s) := ⟨rfl⟩
    have hgeo' : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M, range q.curve = C := by
      intro C hC
      obtain ⟨q, _, htrace⟩ := hgeo C hC
      exact ⟨q, htrace⟩
    let W := M.geodesicComplementCutCompletion L hL hgeo' P hP s
    obtain ⟨n, q, _, _, _, hfront⟩ :=
      M.finiteCut_kernel_simple_geodesic_census L hL hdis hgeo P hP s W
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hempty
    rw [← hfront] at hx
    obtain ⟨i, _⟩ := mem_iUnion.mp hx
    let F : FuchsianDisc N.group :=
      ⟨extendedUnitDisc, extendedUnitDisc_isComplexOpenDisc, N.invariant, N.discontinuous⟩
    let : IsCyclic N.group := F.elementary_noElliptic_isCyclic he
      (fun f hf hell => N.no_elliptic f hf hell.1 hell)
    let : CommGroup N.group := IsCyclic.commGroup
    have hKo : IsOpen K := isOpen_openLiftKernel M P s
      (M.geodesicComplement_open_pathConnected L hL hgeo' P hP).1
    have hKne : K.Nonempty := by
      refine ⟨N.discCover s.val, ?_⟩
      change N.discCover s.val ∈ pantsNielsenKernel M P s
      rw [← pantsNielsenExtensionModel_component_image M P s]
      exact ⟨s.val, mem_connectedComponentIn s.property, rfl⟩
    obtain ⟨ho, hc⟩ := M.geodesicComplement_open_pathConnected L hL hgeo' P hP
    have hKa : N.areaMeasure K < ⊤ := (openLiftKernel_area_eq M P s ho hc).trans_lt ha
    apply N.not_abelian_of_finite_area_geodesic_frontier K hKo hKne hKa (q i)
    · intro y hy
      rw [← hfront] at hy
      obtain ⟨j, hj⟩ := mem_iUnion.mp hy
      exact ⟨q j, hj⟩
    · intro f g
      exact mul_comm f g

end LowDimensionalTopology.Geometry.Surfaces
