/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicCutChamberCover

/-! Distinct actual native chambers whose closures meet share a complete
original cut line in both frontiers. The original intersection point and
all actual chamber indices are retained. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Hyperbolic

theorem NativeCutChamber.isOpen {K : Set ℍ} (C : NativeCutChamber K) (hK : IsClosed K) :
    IsOpen C.val := by
  obtain ⟨u, _hu, huC⟩ := C.property
  rw [← huC]
  exact hK.isOpen_compl.connectedComponentIn

/-- The actual frontier of a complementary chamber lies on the same
original closed cut. -/
theorem NativeCutChamber.frontier_subset {K : Set ℍ} (C : NativeCutChamber K)
    (hK : IsClosed K) : frontier C.val ⊆ K := by
  obtain ⟨u, _hu, huC⟩ := C.property
  have hsub : frontier C.val ⊆ frontier Kᶜ := by
    rw [← huC]
    exact LowDimensionalTopology.Geometry.Surfaces.frontier_connectedComponentIn_open_subset hK.isOpen_compl u
  rw [frontier_compl] at hsub
  exact hsub.trans hK.frontier_subset

/-- At an intersection of distinct chamber closures, the original point
belongs to both genuine frontiers rather than to either open chamber. -/
theorem NativeCutChamber.intersection_mem_frontiers {K : Set ℍ}
    (C D : NativeCutChamber K) (hK : IsClosed K) (hne : C ≠ D)
    (u : ℍ) (huC : u ∈ closure C.val) (huD : u ∈ closure D.val) :
    u ∈ frontier C.val ∧ u ∈ frontier D.val := by
  have hnot (A B : NativeCutChamber K) (hneAB : A ≠ B) (huB : u ∈ closure B.val) :
      u ∉ A.val := by
    intro huA
    obtain ⟨v, hvA, hvB⟩ := mem_closure_iff.mp huB A.val (A.isOpen hK) huA
    obtain ⟨a, _ha, haA⟩ := A.property
    obtain ⟨b, _hb, hbB⟩ := B.property
    have he : A.val = B.val :=
      haA.symm.trans ((connectedComponentIn_eq (haA.symm ▸ hvA)).trans
        ((connectedComponentIn_eq (hbB.symm ▸ hvB)).symm.trans hbB))
    exact hneAB (Subtype.ext he)
  rw [(C.isOpen hK).frontier_eq, (D.isOpen hK).frontier_eq]
  exact ⟨⟨huC, hnot C D hne huD⟩, ⟨huD, hnot D C hne.symm huC⟩⟩

end LowDimensionalTopology.Geometry.Hyperbolic

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

/-- Any actual intersection of two distinct closed native chambers
extends to one complete cut line in both of their actual frontiers. -/
theorem HyperbolicSurfaceModel.nativeGeodesicCutChambers_common_frontier_line
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (L : Set (Set X)) (hL : L.Finite)
    (hdis : L.Pairwise Disjoint)
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
    (C D : nativeGeodesicCutChamber M L) (hne : C ≠ D)
    (u : ℍ) (huC : u ∈ closure C.val) (huD : u ∈ closure D.val) :
    ∃ l : HalfPlaneLine, u ∈ l.carrier ∧
      l.carrier ⊆ frontier C.val ∧ l.carrier ⊆ frontier D.val ∧
      l.carrier ⊆ M.halfPlaneCover ⁻¹' ⋃₀ L := by
  let := R.t2Space
  let K := M.halfPlaneCover ⁻¹' ⋃₀ L
  have hK : IsClosed K :=
    (hL.isCompact_sUnion (fun A hA => by
      obtain ⟨q, _hq, rfl⟩ := hgeo A hA
      exact q.isCompact_trace)).isClosed.preimage M.halfPlaneCover_covering.continuous
  obtain ⟨huFC, huFD⟩ := C.intersection_mem_frontiers D hK hne u huC huD
  have hloc (A : nativeGeodesicCutChamber M L) :
      ∀ z ∈ frontier A.val, ∃ l : HalfPlaneLine, z ∈ l.carrier ∧
        ∃ W : Set ℍ, IsOpen W ∧ z ∈ W ∧ frontier A.val ∩ W = l.carrier ∩ W := by
    obtain ⟨v, _hv, hvA⟩ := A.property
    intro z hz
    rw [← hvA] at hz ⊢
    exact M.halfPlane_geodesicCut_frontier_line_germ L hL hdis hgeo v z hz
  obtain ⟨lC, huLC, hClC⟩ := exists_line_component_of_closed_locally_lines isClosed_frontier (hloc C) u huFC
  obtain ⟨lD, huLD, hDlD⟩ := exists_line_component_of_closed_locally_lines isClosed_frontier (hloc D) u huFD
  have hlC : lC.carrier ⊆ frontier C.val := hClC ▸ connectedComponentIn_subset _ _
  have hlD : lD.carrier ⊆ frontier D.val := hDlD ▸ connectedComponentIn_subset _ _
  have hlCK : lC.carrier ⊆ K := hlC.trans (C.frontier_subset hK)
  have hlDK : lD.carrier ⊆ K := hlD.trans (D.frontier_subset hK)
  have huK : u ∈ K := C.frontier_subset hK huFC
  obtain ⟨l, O, hO, huO, _hlO, hOK⟩ := M.halfPlane_geodesicCut_isolated_line L hL hdis hgeo u huK
  have heC : lC = l := halfPlaneLine_eq_of_open_segment l lC O hO ⟨u, huLC, huO⟩ (by
    intro w hw
    exact hOK ▸ And.intro hw.2 (hlCK hw.1))
  have heD : lD = l := halfPlaneLine_eq_of_open_segment l lD O hO ⟨u, huLD, huO⟩ (by
    intro w hw
    exact hOK ▸ And.intro hw.2 (hlDK hw.1))
  refine ⟨l, heC ▸ huLC, ?_, ?_, ?_⟩
  · exact heC ▸ hlC
  · exact heD ▸ hlD
  · exact heC ▸ hlCK

end LowDimensionalTopology.Geometry.Surfaces
