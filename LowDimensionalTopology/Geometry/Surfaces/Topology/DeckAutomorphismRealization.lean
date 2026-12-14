/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors

Uses google-deepmind/formal-papers, pinned commit
e40841e338ca701766205118b02a9f4339ceef94, original files
PaperLib/Topology/SurfaceMappingClass/HyperbolicPants.lean,
PaperLib/Topology/SurfaceMappingClass/HexagonRealization.lean, and
PaperLib/Topology/SurfaceMappingClass/DeckMappingClass.lean.
The standard equivariant realization is transported through actual
homeomorphisms of the original surface and its actual universal cover.
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Topology.Genus.PaperLibHyperbolicSurface
public import LowDimensionalTopology.Geometry.Surfaces.Covering.DeckTransport
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.HalfPlaneUniformization
public import LowDimensionalTopology.Geometry.Hyperbolic.Covering.UniformCharts
public import LowDimensionalTopology.External.TauCeti.AlgebraicTopology.UniversalCover.Classification.Pointed
public import LowDimensionalTopology.External.PaperLib.Topology.SurfaceMappingClass.HyperbolicPants
public import LowDimensionalTopology.External.PaperLib.Topology.SurfaceMappingClass.HexagonRealization
public import LowDimensionalTopology.External.PaperLib.Topology.SurfaceMappingClass.DeckMappingClass

/-!
# Exact topological realization of an original deck-group automorphism

The actual standard pants realization handles both boundary orientations.
Universal-cover uniqueness transfers it to the supplied original model.
Conjugation of the full actual deck groups retains the specified
automorphism, rather than only its outer class.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace LowDimensionalTopology.Geometry.Surfaces
open TauCeti.UpperHalfPlane

set_option maxHeartbeats 1000000 in
/-- Every automorphism of the actual original covering deck group is
realized by a homeomorphism of the same original closed surface and an
exactly equivariant homeomorphism of its actual universal cover. -/
theorem exists_homeomorph_realizing_deck_automorphism
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    (M : HyperbolicSurfaceModel R.toRiemannSurface) (e : MulAut (deck M.halfPlaneCover)) :
    ∃ (f : X ≃ₜ X) (L : ℍ ≃ₜ ℍ),
      (∀ z, M.halfPlaneCover (L z) = f (M.halfPlaneCover z)) ∧
        ∀ a z, L (a • z) = e a • L z := by
  let : SimplyConnectedSpace ℍ := Hyperbolic.hyperbolicPlane_simplyConnectedSpace
  obtain ⟨H⟩ := R.nonempty_homeomorph_paperLibHyperbolicSurface hg hgenus
  let q := hyperbolicSurfaceProj hg
  have hqc := hyperbolicSurfaceProj_isQuotientCoveringMap hg
  obtain ⟨w, hw⟩ := Quotient.mk_surjective (H (M.halfPlaneCover UpperHalfPlane.I))
  have hw' : q w = H (M.halfPlaneCover UpperHalfPlane.I) := hw
  obtain ⟨A, _hAI, hAeq⟩ :=
    IsCoveringMap.exists_homeomorph_comp_eq_of_simplyConnectedSpace
      (M.halfPlaneCover_covering.homeomorph_comp H) hqc.isCoveringMap rfl hw'
  have hA (z : ℍ) : q (A z) = H (M.halfPlaneCover z) := congrFun hAeq z
  obtain ⟨ρ, hρ⟩ := exists_deck_transport_of_lift M.halfPlaneCover q H A hA
  let C : deck M.halfPlaneCover ≃* hyperbolicSurfaceGroup hg :=
    ρ.trans hqc.deckMulEquiv.symm
  have hC (a : deck M.halfPlaneCover) (z : ℍ) : C a • A z = A (a • z) := by
    change hqc.deckMulEquiv.symm (ρ a) • A z = _
    rw [hqc.deckMulEquiv_symm_apply]
    exact hρ a z
  let φ : MulAut (hyperbolicSurfaceGroup hg) := C.symm.trans (e.trans C)
  have hφC (a : deck M.halfPlaneCover) : φ (C a) = C (e a) := by
    simp only [φ, MulEquiv.trans_apply, C.symm_apply_apply]
  obtain ⟨T, hT⟩ := exists_equivariant_homeomorph_of_pantsDecomposition
    (standardPantsDecomposition hg) φ
  let fstd := descendEquivariantHomeomorph hg φ T hT
  let f : X ≃ₜ X := H.trans (fstd.trans H.symm)
  let L : ℍ ≃ₜ ℍ := A.trans (T.trans A.symm)
  have hAL (z : ℍ) : A (L z) = T (A z) := A.apply_symm_apply _
  refine ⟨f, L, ?_, ?_⟩
  · intro z
    apply H.injective
    calc
      H (M.halfPlaneCover (L z)) = q (A (L z)) := (hA _).symm
      _ = q (T (A z)) := congrArg q (hAL z)
      _ = fstd (q (A z)) := (descendEquivariantHomeomorph_apply hg φ T hT (A z)).symm
      _ = fstd (H (M.halfPlaneCover z)) := congrArg fstd (hA z)
      _ = H (f (M.halfPlaneCover z)) := by
        simp only [f, Homeomorph.trans_apply, H.apply_symm_apply]
  · intro a z
    apply A.injective
    calc
      A (L (a • z)) = T (A (a • z)) := hAL _
      _ = T (C a • A z) := congrArg T (hC a z).symm
      _ = φ (C a) • T (A z) := hT (C a) (A z)
      _ = C (e a) • A (L z) := by rw [hφC, hAL]
      _ = A (e a • L z) := hC (e a) (L z)

end LowDimensionalTopology.Geometry.Surfaces
