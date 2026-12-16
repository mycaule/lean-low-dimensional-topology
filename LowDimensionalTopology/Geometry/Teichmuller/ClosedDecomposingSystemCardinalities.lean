/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalMaximalCutPeripheralCircles
public import LowDimensionalTopology.Geometry.Fuchsian.NielsenPeripheralGenusZero
public import LowDimensionalTopology.Geometry.Fuchsian.NielsenSphericalPeripheralCapCount
public import LowDimensionalTopology.Geometry.Fuchsian.PantsCoreClassification
public import LowDimensionalTopology.Geometry.Teichmuller.ClosedPantsCardinalitiesOfPants
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.GeodesicPantsDecomposition
public import LowDimensionalTopology.Geometry.Surfaces.Topology.Genus.Closed
public import Mathlib.Data.Set.Card

/-! Every component of every actual maximal original geodesic cut is
a hyperbolic pair of pants. The exact original curve and component counts
then follow from the already constructed original Euler and two-sided cut
boundary identities. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius Fuchsian Teichmuller

/-- Every actual complement component of an arbitrary original maximal
simple geodesic family is a hyperbolic pair of pants, with its same original
frontier geodesics. No reference decomposition or pants premise is supplied. -/
theorem IsGeodesicDecomposingSystem.isHyperbolicPairOfPants_of_mem
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X) {g : ℕ}
    (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {L : Set (Set X)}
    (hL : IsGeodesicDecomposingSystem M L)
    (P : Set X) (hP : P ∈ hL.pantsDecomposition) : IsHyperbolicPairOfPants M P := by
  let := R.compactSpace
  have hfinite := original_simpleGeodesicFamily_finite R hg hgenus hL.1
  have hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M, range q.curve = C := by
    intro C hC
    obtain ⟨q, _hq, htrace⟩ := hL.exists_geodesic hC
    exact ⟨q, htrace⟩
  obtain ⟨p, hp⟩ := (isConnected_of_mem_geodesicComplementComponents L hP).nonempty
  obtain ⟨u, hu⟩ := M.discCover_surjective p
  let s : M.discCover ⁻¹' P := ⟨u, by change M.discCover u ∈ P; rw [hu]; exact hp⟩
  obtain ⟨hNE, hFG, k, t, hSig, hcore⟩ := M.geodesicComplement_exists_nielsenSignature
    hg hgenus L hfinite hL.pairwise_disjoint (fun _ hC => hL.exists_geodesic hC) P hP s
  have hper := hL.nielsenCore_simple_circles_peripheral R hfinite P hP s hNE hcore
  have hk : k = 0 := hSig.genus_eq_zero_of_peripheral_simple_circles hper
  subst k
  have htLow : 3 ≤ t := hSig.boundary_ge_three_of_genus_zero
  have htHigh : t ≤ 3 := hSig.boundary_count_le_three_of_peripheral_simple_circles hper
  have ht : t = 3 := by omega
  subst t
  obtain ⟨eCore⟩ := threeBoundaryOpenCore_homeomorphic_pantsPlanarRegion hSig
  obtain ⟨hopen, hconn⟩ := M.geodesicComplement_open_pathConnected L hfinite hgeo P hP
  let e : P ≃ₜ pantsPlanarRegion :=
    (openLiftKernelHomeomorph M P s hopen hconn).trans
      ((Homeomorph.setCongr hcore).trans eCore)
  refine ⟨hopen, isClosed_closure.isCompact, ⟨e⟩, ?_⟩
  exact M.geodesicComplement_geodesicFrontier L hfinite hL.pairwise_disjoint
    (fun _ hC => hL.exists_geodesic hC) P hP

end LowDimensionalTopology.Geometry.Surfaces

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces

/-- The complete original registered cardinality proposition, for every
actual maximal family and its entire unchanged complement-component family. -/
theorem closedDecomposingSystemCardinalities_proved
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X) {g : ℕ}
    (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    (M : HyperbolicSurfaceModel R.toRiemannSurface) :
    ∀ L : Set (Set X), IsGeodesicDecomposingSystem M L →
      L.Finite ∧ (geodesicComplementComponents L).Finite ∧
        L.ncard = 3 * g - 3 ∧ (geodesicComplementComponents L).ncard = 2 * g - 2 := by
  intro L hL
  exact original_closed_geodesicCut_cardinalities_of_pants R hg hgenus hL.1
    (fun P hP => hL.isHyperbolicPairOfPants_of_mem R hg hgenus P hP)

end LowDimensionalTopology.Geometry.Teichmuller
