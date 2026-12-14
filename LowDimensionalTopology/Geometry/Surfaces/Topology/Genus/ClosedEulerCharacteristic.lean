/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Topology.Genus.ClosedExistence
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedPantsOriginalEuler
public import LowDimensionalTopology.External.TauCeti.Topology.CWComplex.Classical.Sphere.Basic
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Surfaces

private theorem unitSphereTwo_euler :
    ∃ hCW : TauCeti.FiniteCWType (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      @TauCeti.eulerChar (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) _ hCW = 2 := by
  let h : Fintype.card (Fin 3) = 2 + 1 := by decide
  let := TauCeti.sphereCWComplex h
  let := TauCeti.finite_sphereCWComplex h
  refine ⟨inferInstance, ?_⟩
  rw [TauCeti.eulerChar_cwComplex]
  have hN (n : ℕ) (hn : 3 ≤ n) :
      IsEmpty (RelCWComplex.cell (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) n) :=
    TauCeti.isEmpty_cell_sphereCWComplex h hn
  rw [TauCeti.cwEulerChar_eq_sum_range _ hN]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [TauCeti.nat_card_cell_sphereCWComplex h 0,
    TauCeti.nat_card_cell_sphereCWComplex h 1, TauCeti.nat_card_cell_sphereCWComplex h 2]
  norm_num

/-- Every closed complex surface has genuine finite CW type, including
the spherical case, through the actual native genus classification. -/
theorem ClosedRiemannSurface.finiteCWType_all_genus
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X) : TauCeti.FiniteCWType X := by
  obtain ⟨g, hg⟩ := R.exists_hasGenus
  by_cases h0 : g = 0
  · subst g
    obtain ⟨E⟩ := hasTopologicalGenus_zero_iff.mp hg
    obtain ⟨hCW, _⟩ := unitSphereTwo_euler
    let := hCW
    exact E.finiteCWType
  · exact R.positiveGenus_finiteCWType (Nat.pos_of_ne_zero h0) hg

/-- The actual topological genus has Euler characteristic `2 - 2g`,
including genus zero; the genus premise is not an analytic-genus axiom. -/
theorem ClosedRiemannSurface.eulerChar_of_hasGenus
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X) {g : ℕ}
    (hg : R.HasGenus g) [TauCeti.FiniteCWType X] : TauCeti.eulerChar X = 2 - 2 * (g : ℤ) := by
  by_cases h0 : g = 0
  · subst g
    obtain ⟨E⟩ := hasTopologicalGenus_zero_iff.mp hg
    obtain ⟨hCW, hχ⟩ := unitSphereTwo_euler
    let := hCW
    simpa only [Nat.cast_zero, mul_zero, sub_zero] using E.eulerChar_eq.trans hχ
  · exact R.positiveGenus_eulerChar (Nat.pos_of_ne_zero h0) hg

/-- Euler characteristic identifies the original native handle genus of
any actual closed complex surface, with no supplied target-genus witness. -/
theorem ClosedRiemannSurface.hasGenus_of_eulerChar
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X) (g : ℕ)
    [TauCeti.FiniteCWType X] (hχ : TauCeti.eulerChar X = 2 - 2 * (g : ℤ)) : R.HasGenus g := by
  obtain ⟨k, hk⟩ := R.exists_hasGenus
  have hχk := R.eulerChar_of_hasGenus hk
  have hkg : k = g := by omega
  exact hkg ▸ hk

end LowDimensionalTopology.Geometry.Surfaces
