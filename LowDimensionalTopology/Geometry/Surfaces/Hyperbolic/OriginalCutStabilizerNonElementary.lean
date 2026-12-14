/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalAbelianGeodesicCoordinate
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedPantsBoundaryGeodesics
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedPantsOriginalEuler
public import LowDimensionalTopology.Geometry.Fuchsian.Elementary.CyclicOrbitCircles

/-! Every actual compact finite geodesic-cut component of a non-elementary
original quotient has non-elementary exact lift stabilizer. In particular,
the original closed genus assumptions supply all required hypotheses. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius Fuchsian DiscreteGroups

/-- If an actual kernel has empty frontier, its exact original lift
stabilizer is the whole original group. No pants topology is assumed. -/
theorem pantsNielsenStabilizer_eq_group_of_kernel_frontier_empty
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (P : Set X) (s : M.discCover ⁻¹' P)
    (hempty : frontier (pantsNielsenKernel M P s) = ∅) :
    pantsNielsenStabilizer M P s = M.group := by
  let N := pantsNielsenExtensionModel M P s
  let K := pantsNielsenKernel M P s
  let := (pantsNielsenExtensionRiemannSurface M P s).connectedSpace
  have hne : K.Nonempty := by
    refine ⟨N.discCover s.val, ?_⟩
    change N.discCover s.val ∈ pantsNielsenKernel M P s
    rw [← pantsNielsenExtensionModel_component_image M P s]
    exact ⟨s.val, mem_connectedComponentIn s.property, rfl⟩
  have hK : K = univ := (isClopen_iff_frontier_eq_empty.mpr hempty).eq_univ hne
  have hC : connectedComponentIn (M.discCover ⁻¹' P) s.val = univ := by
    rw [← pantsNielsenExtensionModel_preimage_kernel M P s]
    change N.discCover ⁻¹' K = univ
    rw [hK, preimage_univ]
  have hS : pantsNielsenLiftCarrier M P s = extendedUnitDisc := by
    ext x
    constructor
    · rintro ⟨u, _hu, rfl⟩
      exact u.property
    · intro hx
      refine ⟨⟨x, hx⟩, ?_, rfl⟩
      rw [hC]
      exact mem_univ _
  let F : FuchsianDisc M.group :=
    ⟨extendedUnitDisc, extendedUnitDisc_isComplexOpenDisc, M.invariant, M.discontinuous⟩
  ext g
  constructor
  · exact fun hg => hg.1
  · intro hg
    change g ∈ M.group ∧ g.val '' pantsNielsenLiftCarrier M P s = pantsNielsenLiftCarrier M P s
    refine ⟨hg, ?_⟩
    rw [hS]
    exact F.image_eq ⟨g, hg⟩

/-- Non-elementarity of a genuine compact finite-cut stabilizer follows
from its actual compact kernel and actual geodesic boundary. The empty
frontier case retains the whole unchanged original group. -/
theorem HyperbolicSurfaceModel.geodesicComplement_stabilizer_nonElementary_of_ambient_nonElementary
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (hM : IsNonElementary M.group)
    (L : Set (Set X)) (hL : L.Finite) (hdis : L.Pairwise Disjoint)
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
    (P : Set X) (hP : P ∈ geodesicComplementComponents L) (s : M.discCover ⁻¹' P)
    (hcompact : IsCompact (closure P)) : IsNonElementary (pantsNielsenStabilizer M P s) := by
  intro he
  by_cases hempty : frontier (pantsNielsenKernel M P s) = ∅
  · rw [pantsNielsenStabilizer_eq_group_of_kernel_frontier_empty M P s hempty] at he
    exact hM he
  · let N := pantsNielsenExtensionModel M P s
    let K := pantsNielsenKernel M P s
    have hgeo' : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M, range q.curve = C := by
      intro C hC
      obtain ⟨q, _hq, htrace⟩ := hgeo C hC
      exact ⟨q, htrace⟩
    let W := M.geodesicComplementCutCompletion L hL hgeo' P hP s
    obtain ⟨n, q, _hq, _hinj, _hpair, hfront⟩ :=
      M.geodesicComplement_kernel_simple_geodesic_census L hL hdis hgeo P hP s hcompact W
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hempty
    rw [← hfront] at hx
    obtain ⟨i, _hxi⟩ := mem_iUnion.mp hx
    let F : FuchsianDisc N.group :=
      ⟨extendedUnitDisc, extendedUnitDisc_isComplexOpenDisc, N.invariant, N.discontinuous⟩
    let : IsCyclic N.group := F.elementary_noElliptic_isCyclic he
      (fun f hf hell => N.no_elliptic f hf hell.1 hell)
    let : CommGroup N.group := IsCyclic.commGroup
    have hKo : IsOpen K := by
      change IsOpen (pantsNielsenKernel M P s)
      rw [← M.geodesicComplement_kernel_regular L hL hgeo' P hP s]
      exact isOpen_interior
    have hKne : K.Nonempty := by
      refine ⟨N.discCover s.val, ?_⟩
      change N.discCover s.val ∈ pantsNielsenKernel M P s
      rw [← pantsNielsenExtensionModel_component_image M P s]
      exact ⟨s.val, mem_connectedComponentIn s.property, rfl⟩
    apply N.not_abelian_of_compact_geodesic_frontier K hKo hKne
      (M.geodesicComplement_kernel_closure_isCompact P s L hL hdis hgeo hP hcompact) (q i)
    · intro y hy
      rw [← hfront] at hy
      obtain ⟨j, hj⟩ := mem_iUnion.mp hy
      exact ⟨q j, hj⟩
    · intro f g
      exact mul_comm f g

/-- The actual original closed genus hypotheses already give every finite
simple geodesic cut a non-elementary exact component stabilizer. -/
theorem HyperbolicSurfaceModel.geodesicComplement_stabilizer_nonElementary
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    (M : HyperbolicSurfaceModel R.toRiemannSurface) {g : ℕ}
    (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    (L : Set (Set X)) (hL : L.Finite) (hdis : L.Pairwise Disjoint)
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
    (P : Set X) (hP : P ∈ geodesicComplementComponents L) (s : M.discCover ⁻¹' P) :
    IsNonElementary (pantsNielsenStabilizer M P s) := by
  let := R.compactSpace
  exact M.geodesicComplement_stabilizer_nonElementary_of_ambient_nonElementary
    (R.model_nonElementary_of_genus_ge_two hg hgenus M) L hL hdis hgeo P hP s
    isClosed_closure.isCompact

end LowDimensionalTopology.Geometry.Surfaces
