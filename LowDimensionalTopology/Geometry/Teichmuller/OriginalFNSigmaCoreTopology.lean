/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNActualPantsQuotientEuler
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic

/-- Native regular-open geometry descends through the same actual cover. -/
theorem original_region_regular_of_native_regular
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (U : Set X)
    (hreg : interior (closure (M.halfPlaneCover ⁻¹' U)) = M.halfPlaneCover ⁻¹' U) :
    interior (closure U) = U := by
  apply M.halfPlaneCover_surjective.preimage_injective
  rw [M.halfPlaneCover_covering.isOpenMap.preimage_interior_eq_interior_preimage
    M.halfPlaneCover_covering.continuous,
    M.halfPlaneCover_covering.isOpenMap.preimage_closure_eq_closure_preimage
      M.halfPlaneCover_covering.continuous]
  exact hreg

/-- Interior is computed separately on the original topological summands. -/
theorem sigma_region_interior {A : Type*} {X : A → Type*}
    [∀ a, TopologicalSpace (X a)] (K : ∀ a, Set (X a)) :
    interior (univ.sigma K) = univ.sigma (fun a => interior (K a)) := by
  ext p
  have h := (isOpenMap_sigmaMk (i := p.1)).preimage_interior_eq_interior_preimage
    continuous_sigmaMk (univ.sigma K)
  have he : (Sigma.mk p.1) ⁻¹' (univ.sigma K) = K p.1 := by ext x; simp
  rw [he] at h
  simpa only [mem_preimage, mem_sigma_iff, mem_univ, true_and] using Set.ext_iff.mp h p.2

/-- Actual regular open cores are exactly the ambient interior of their
disjoint closed-core union. -/
theorem sigma_closedCore_mem_interior_iff {A : Type*} {X : A → Type*}
    [∀ a, TopologicalSpace (X a)] (U : ∀ a, Set (X a))
    (hreg : ∀ a, interior (closure (U a)) = U a) (p : Σ a, X a) :
    p ∈ interior (univ.sigma (fun a => closure (U a))) ↔ p.2 ∈ U p.1 := by
  rw [sigma_region_interior]
  change p.1 ∈ univ ∧ p.2 ∈ interior (closure (U p.1)) ↔ p.2 ∈ U p.1
  rw [hreg]
  simp only [mem_univ, true_and]

/-- Every literal closed-core point is interior or on its SAME original
ambient frontier. -/
theorem sigma_closedCore_interior_or_frontier {A : Type*} {X : A → Type*}
    [∀ a, TopologicalSpace (X a)] (U : ∀ a, Set (X a))
    (hopen : ∀ a, IsOpen (U a)) (hreg : ∀ a, interior (closure (U a)) = U a)
    (p : Σ a, X a) (hp : p.2 ∈ closure (U p.1)) :
    p ∈ interior (univ.sigma (fun a => closure (U a))) ∨ p.2 ∈ frontier (U p.1) := by
  by_cases h : p.2 ∈ U p.1
  · exact Or.inl ((sigma_closedCore_mem_interior_iff U hreg p).mpr h)
  · exact Or.inr (by rw [(hopen p.1).frontier_eq]; exact ⟨hp, h⟩)

/-- A literal original cuff point on its actual frontier is never in the
ambient interior of the disjoint closed-core union. -/
theorem sigma_frontier_not_mem_closedCore_interior {A : Type*} {X : A → Type*}
    [∀ a, TopologicalSpace (X a)] (U : ∀ a, Set (X a))
    (hopen : ∀ a, IsOpen (U a)) (hreg : ∀ a, interior (closure (U a)) = U a)
    (p : Σ a, X a) (hp : p.2 ∈ frontier (U p.1)) :
    p ∉ interior (univ.sigma (fun a => closure (U a))) := by
  intro hi
  rw [(hopen p.1).frontier_eq] at hp
  exact hp.2 ((sigma_closedCore_mem_interior_iff U hreg p).mp hi)

end LowDimensionalTopology.Geometry.Teichmuller
