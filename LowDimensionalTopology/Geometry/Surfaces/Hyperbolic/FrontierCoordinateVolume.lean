/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.LiftedTraceMultiplicity

/-! Uniform boundary length in every contracting coordinate, allowing all finite crossing vertices. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Teichmuller Mobius

variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R}
open MeasureTheory

open scoped Classical

variable {ι : Type*} (s : Finset ι) (r : ι → OriginalClosedGeodesic M)
    (L : Finset (Set X)) (hL : L = s.image (fun i => range (r i).curve))


include hL in
theorem frontier_coordinate_volume_le (U : Set ℍ) (hk : IsCompact (closure U))
    (hfront : ∀ z ∈ frontier U, M.halfPlaneCover z ∈ ⋃₀ (L : Set (Set X)))
    (hm : ∀ x, (∃! C : Set X, C ∈ L ∧ x ∈ C) →
      (closure U ∩ M.halfPlaneCover ⁻¹' {x}).encard ≤ 2)
    (f : ℍ → ℝ) (hf : LipschitzWith 1 f) :
    volume (f '' frontier U) ≤ ∑ i ∈ s, 2 * (r i).length := by
  classical
  let := R.t2Space
  let p := M.halfPlaneCover
  let E := geodesicCrossingVertices L
  have hE : E.Finite := by
    apply finite_geodesicCrossingVertices M L
    intro C hC
    rw [hL] at hC
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC
    exact ⟨r i, rfl⟩
  let V := frontier U \ p ⁻¹' E
  have hV : MeasurableSet V :=
    isClosed_frontier.measurableSet.diff
      (hE.isClosed.preimage M.halfPlaneCover_covering.continuous).measurableSet
  have hVK : V ⊆ closure U := fun _ h => frontier_subset_closure h.1
  have hs (x : X) : (V ∩ p ⁻¹' {x}).encard ≤ 2 := by
    by_cases h : (V ∩ p ⁻¹' {x}).Nonempty
    · obtain ⟨z, hz, he⟩ := h
      have hx : p z = x := he
      subst x
      have hz' := hfront z hz.1
      have hu := unique_geodesicTrace_off_crossingVertices L
        (x := p z) (by rwa [← sUnion_eq_biUnion]) hz.2
      exact (encard_mono (inter_subset_inter hVK (Subset.refl _))).trans (hm _ hu)
    · rw [not_nonempty_iff_eq_empty.mp h, encard_empty]
      exact zero_le
  have he : (closure U ∩ p ⁻¹' E).Finite := by
    apply (hE.biUnion fun x _ => M.finite_compact_lift_fiber (closure U) hk x).subset
    rintro z ⟨hz, hx⟩
    exact mem_biUnion hx ⟨hz, rfl⟩
  have hcov : f '' frontier U ⊆ f '' (closure U ∩ p ⁻¹' E) ∪
      ⋃ i ∈ s, f '' (V ∩ p ⁻¹' range (r i).curve) := by
    rintro _ ⟨z, hz, rfl⟩
    by_cases hze : p z ∈ E
    · exact Or.inl ⟨z, ⟨frontier_subset_closure hz, hze⟩, rfl⟩
    obtain ⟨C, hC, hx⟩ := mem_sUnion.mp (hfront z hz)
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hL ▸ (show C ∈ L from hC))
    exact Or.inr (mem_biUnion hi ⟨z, ⟨⟨hz, hze⟩, hx⟩, rfl⟩)
  apply (measure_mono hcov).trans
  apply (measure_union_le _ _).trans
  rw [(he.image f).measure_zero, zero_add]
  exact (measure_biUnion_finset_le s _).trans
    (Finset.sum_le_sum fun i _ => (r i).lifted_trace_volume_le _ _ hk hV hVK hs f hf)

end LowDimensionalTopology.Geometry.Surfaces
