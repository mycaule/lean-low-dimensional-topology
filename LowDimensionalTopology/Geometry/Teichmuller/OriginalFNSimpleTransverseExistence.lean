/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNTransverseSupport
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCutAtMostOneInteriorClass
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCutSingleClassPants
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsNoInteriorGeodesic

/-! Every cuff of the unchanged original finite pants realization admits
an actual simple transverse closed geodesic with the exact adjacent-pants
support. Removing that cuff leaves a cut component containing it in its
interior. If there were no transverse geodesic, this component would have
at most one nonperipheral simple class and hence would be a pants, contrary
to the original cuff's presence in its interior. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic

set_option backward.isDefEq.respectTransparency false in
/-- An actual simple full-period transverse geodesic exists for every
specified original cuff, with precisely the support used in the three-block
data. Both distinct adjacent pants and a self-glued pants are included. -/
theorem OriginalFNRealization.exists_simple_transverse_cuff
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    {M : HyperbolicSurfaceModel R.toRiemannSurface}
    {inc : OriginalFNCuffIncidence g} (D₀ : OriginalFNRealization M inc)
    (j : Fin (3 * g - 3)) :
    ∃ τ : OriginalClosedGeodesic M,
      Function.Injective (τ.periodic.lift : AddCircle (1 : ℝ) → X) ∧
      range τ.curve ⊆ (D₀.component (inc.copy (j, 0)).1).val ∪
        range (D₀.cuff j).curve ∪ (D₀.component (inc.copy (j, 1)).1).val ∧
      range τ.curve ≠ range (D₀.cuff j).curve ∧
      (range τ.curve ∩ range (D₀.cuff j).curve).Nonempty := by
  classical
  by_contra hno
  let L := range (fun k => range (D₀.cuff k).curve) \ {range (D₀.cuff j).curve}
  have hfinite : L.Finite := (finite_range _).sdiff
  have hL : IsSimpleGeodesicFamily M L := by
    refine ⟨?_, D₀.decomposing.pairwise_disjoint.mono sdiff_subset⟩
    intro C hC
    exact D₀.decomposing.exists_geodesic hC.1
  have hotherMem (k : Fin (3 * g - 3)) (hk : k ≠ j) : range (D₀.cuff k).curve ∈ L := by
    refine ⟨mem_range_self k, ?_⟩
    simpa only [mem_singleton_iff] using fun h => hk (D₀.distinct h)
  have hqoff : range (D₀.cuff j).curve ⊆ (⋃₀ L)ᶜ := by
    intro x hx
    rintro ⟨C, hC, hxC⟩
    have hne : range (D₀.cuff j).curve ≠ C := by
      intro he
      exact hC.2 (mem_singleton_iff.mpr he.symm)
    exact disjoint_left.mp (D₀.decomposing.pairwise_disjoint (mem_range_self j) hC.1 hne) hx hxC
  let x₀ := (D₀.cuff j).curve 0
  let P := connectedComponentIn (⋃₀ L)ᶜ x₀
  have hx₀ : x₀ ∈ (⋃₀ L)ᶜ := hqoff (mem_range_self 0)
  have hP : P ∈ geodesicComplementComponents L := ⟨x₀, hx₀, rfl⟩
  have hqP : range (D₀.cuff j).curve ⊆ P :=
    (isPreconnected_range (D₀.cuff j).continuous).subset_connectedComponentIn (mem_range_self 0) hqoff
  have hPoff : P ⊆ (⋃₀ L)ᶜ := connectedComponentIn_subset _ _
  have honly (r : OriginalClosedGeodesic M)
      (hr : Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → X))
      (hrP : range r.curve ⊆ P) : range r.curve = range (D₀.cuff j).curve := by
    by_contra hne
    have hother (k : Fin (3 * g - 3)) (hk : k ≠ j) :
        Disjoint (range r.curve) (range (D₀.cuff k).curve) := by
      apply disjoint_left.mpr
      intro x hxr hxk
      exact hPoff (hrP hxr) (mem_sUnion.mpr ⟨_, hotherMem k hk, hxk⟩)
    have hmeet : (range r.curve ∩ range (D₀.cuff j).curve).Nonempty := by
      by_contra hn
      apply D₀.decomposing.not_simple_closed_geodesic_subset_complement r hr
      intro x hxr
      rintro ⟨C, ⟨k, rfl⟩, hxk⟩
      by_cases hk : k = j
      · exact hn ⟨x, hxr, hk ▸ hxk⟩
      · exact disjoint_left.mp (hother k hk) hxr hxk
    exact hno ⟨r, hr, D₀.transverse_trace_subset_adjacent j r hother hmeet, hne, hmeet⟩
  have hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M, range q.curve = C := by
    intro C hC
    obtain ⟨q, _hq, htrace⟩ := hL.1 C hC
    exact ⟨q, htrace⟩
  obtain ⟨u, hu⟩ := M.discCover_surjective x₀
  let s : M.discCover ⁻¹' P := ⟨u, by
    change M.discCover u ∈ P
    rw [hu]
    exact hqP (mem_range_self 0)⟩
  let W := M.geodesicComplementCutCompletion L hfinite hgeo P hP s
  have hone := atMostOneInteriorSimpleClass_of_unique_interior_geodesic
    R M L hfinite hL P hP s W (D₀.cuff j) honly
  have hPants := isHyperbolicPairOfPants_of_atMostOneInteriorSimpleClass
    R (by omega : 2 ≤ g) hgenus M L hfinite hL P hP s hone
  exact IsHyperbolicPairOfPants.not_simple_closed_geodesic_subset M P hPants
    (D₀.cuff j) (D₀.simple j) hqP

end LowDimensionalTopology.Geometry.Teichmuller
