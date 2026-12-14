/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Fuchsian.NielsenSingleClassSignature
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalClosedPantsCompletion
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicCutGeodesicFrontier
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ThreeEndCoreIsPants

/-! A cut component with at most one nonperipheral unoriented simple
class is itself a pair of pants. The cut family need not be maximal. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Surfaces


open Fuchsian Hyperbolic Teichmuller

set_option backward.isDefEq.respectTransparency false in
theorem isHyperbolicPairOfPants_of_atMostOneInteriorSimpleClass
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    (M : HyperbolicSurfaceModel R.toRiemannSurface) (L : Set (Set X))
    (hfinite : L.Finite) (hL : IsSimpleGeodesicFamily M L)
    (P : Set X) (hP : P ∈ geodesicComplementComponents L) (s : M.discCover ⁻¹' P)
    (hone : AtMostOneInteriorSimpleClass (pantsNielsenKernel M P s)) :
    IsHyperbolicPairOfPants M P := by
  let := R.compactSpace
  obtain ⟨hNE, hFG, k, t, hSig, hcore⟩ := M.geodesicComplement_exists_nielsenSignature
    hg hgenus L hfinite hL.2 hL.1 P hP s
  rw [hcore] at hone
  obtain ⟨hk, ht⟩ := hSig.genus_boundary_of_atMostOneInteriorSimpleClass hone
  subst k
  have ht' := le_antisymm ht hSig.boundary_ge_three_of_genus_zero
  subst t
  have hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M, range q.curve = C := by
    intro C hC
    obtain ⟨q, _, hq⟩ := hL.1 C hC
    exact ⟨q, hq⟩
  obtain ⟨hopen, hconn⟩ := M.geodesicComplement_open_pathConnected L hfinite hgeo P hP
  obtain ⟨e⟩ := threeBoundaryOpenCore_homeomorphic_pantsPlanarRegion hSig
  refine ⟨hopen, isClosed_closure.isCompact, ⟨(openLiftKernelHomeomorph M P s hopen hconn).trans
    ((Homeomorph.setCongr hcore).trans e)⟩, ?_⟩
  intro x hx
  obtain ⟨C, hC, hxc⟩ := M.geodesicComplement_frontier_subset_cut L hfinite hgeo P hP hx
  rw [M.geodesicComplement_frontier_component_eq_trace L hfinite hL.2 hL.1 P hP C hC x hxc hx]
  exact hL.1 C hC

end LowDimensionalTopology.Geometry.Surfaces
