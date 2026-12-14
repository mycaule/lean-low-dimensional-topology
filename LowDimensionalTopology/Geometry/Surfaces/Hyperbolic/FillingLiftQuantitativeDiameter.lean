/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.FrontierCoordinateVolume
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.FiniteFillingClosureFiber
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.FiniteFillingLiftCompactness
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.BoundedLiftComplementLength
public import LowDimensionalTopology.Geometry.Hyperbolic.Models.HalfPlane.HorocycleLipschitzCoordinates

/-! The diameter of every lifted complementary chamber is at most twice the total cutting length. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R}
open MeasureTheory

theorem frontier_component_compl_subset {S : Set ℍ} (hS : IsClosed S)
    {z : ℍ} (hz : z ∈ Sᶜ) : frontier (connectedComponentIn Sᶜ z) ⊆ S := by
  let U := connectedComponentIn Sᶜ z
  have hu : IsOpen U := hS.isOpen_compl.connectedComponentIn
  have hs : U ⊆ Sᶜ := connectedComponentIn_subset _ _
  have h : IsPreconnected (closure U ∩ Sᶜ) :=
    isPreconnected_connectedComponentIn.subset_closure (subset_inter subset_closure hs) inter_subset_left
  have h' : closure U ∩ Sᶜ ⊆ U :=
    h.subset_connectedComponentIn ⟨subset_closure (mem_connectedComponentIn hz), hz⟩ inter_subset_right
  intro x hx
  by_contra hnx
  exact hx.2 (hu.interior_eq.symm ▸ h' ⟨hx.1, hnx⟩)

open scoped Classical

theorem HyperbolicSurfaceModel.uniform_lift_bound_by_total_length
    {Y : Type} [TopologicalSpace Y] (S : ClosedRiemannSurface Y)
    (N : HyperbolicSurfaceModel S.toRiemannSurface) {ι : Type*}
    (s : Finset ι) (r : ι → OriginalClosedGeodesic N)
    (L : Finset (Set Y)) (hL : L = s.image (fun i => range (r i).curve))
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic N,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → Y) ∧ range q.curve = C)
    (hno : ∀ c : EssentialSimpleCircle Y, ¬ range c.val ⊆ (⋃₀ (L : Set (Set Y)))ᶜ) :
    UniformLiftComplementBound N (⋃₀ (L : Set (Set Y))) (2 * ∑ i ∈ s, (r i).length.toReal) := by
  classical
  let := S.compactSpace
  let := S.t2Space
  let Z := ⋃₀ (L : Set (Set Y))
  have hZ : IsClosed Z := (L.finite_toSet.isCompact_sUnion (by
    intro C hC
    obtain ⟨q, _, rfl⟩ := hgeo C hC
    exact q.isCompact_trace)).isClosed
  intro z hz u hu v hv
  let U := connectedComponentIn (N.halfPlaneCover ⁻¹' Z)ᶜ z
  have hk : IsCompact (closure U) := N.isCompact_closure_filling_lift_component S L hgeo hno ⟨z, hz⟩
  obtain ⟨f, hf, heq, hsub⟩ := exists_distance_realizing_frontier_coordinate u v U
    isPreconnected_connectedComponentIn hk hu hv
  have hfr : ∀ x ∈ frontier U, N.halfPlaneCover x ∈ Z :=
    fun _ hx => frontier_component_compl_subset (hZ.preimage N.halfPlaneCover_covering.continuous) hz hx
  have hm := N.encard_filling_lift_closure_fiber_le_two L hgeo hno ⟨z,hz⟩
  have h := (measure_mono hsub).trans (frontier_coordinate_volume_le s r L hL U hk hfr hm f hf)
  rw [Real.volume_Icc, heq, ← Finset.mul_sum] at h
  have hn (i : ι) (_ : i ∈ s) := (r i).length_pos_and_ne_top.2
  have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (ENNReal.sum_ne_top.mpr hn)) h
  simpa only [ENNReal.toReal_ofReal dist_nonneg, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.toReal_sum hn] using hle

end LowDimensionalTopology.Geometry.Surfaces
