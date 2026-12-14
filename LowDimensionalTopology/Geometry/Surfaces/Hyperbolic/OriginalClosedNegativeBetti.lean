/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedPantsOriginalEuler
public import LowDimensionalTopology.Geometry.Surfaces.Topology.OriginalFiniteTypeEuler
public import LowDimensionalTopology.Geometry.Surfaces.Topology.ClosedRetainedConformalPresentation

/-! The actual rational Betti ranks of a closed original carrier satisfy
the original negative-Euler condition. Finite conformal presentation gives
the exact Euler formula and finite homology; the original topological
genus gives its value. No Betti or homology vanishing certificate is added.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open CategoryTheory Limits Module

namespace LowDimensionalTopology.Geometry.Surfaces

/-- Finite actual rational homology and the proved vanishing range make
the original cardinal inequality equivalent to the actual Euler sign. -/
theorem originalNegativeEulerBetti_iff_eulerChar_negative
    (S : Type) [TopologicalSpace S] [TauCeti.FiniteCWType S]
    (hhigh : ∀ n, 2 < n → IsZero (originalRationalHomology S n)) :
    OriginalNegativeEulerBetti S ↔ TauCeti.eulerChar S < 0 := by
  refine ⟨originalEulerChar_negative_of_betti S hhigh, ?_⟩
  intro hnegative
  have hfinite (n : ℕ) : Module.Finite ℚ (originalRationalHomology S n) :=
    TauCeti.finite_singularHomology_of_finiteCWType S (ModuleCat.of ℚ ℚ) n
  let homologyZeroFinite := hfinite 0
  let homologyOneFinite := hfinite 1
  let homologyTwoFinite := hfinite 2
  rw [originalEulerChar_eq_betti_of_higherHomology_zero S hhigh] at hnegative
  have hn : finrank ℚ (originalRationalHomology S 0) +
      finrank ℚ (originalRationalHomology S 2) < finrank ℚ (originalRationalHomology S 1) := by
    omega
  unfold OriginalNegativeEulerBetti
  rw [← Module.finrank_eq_rank, ← Module.finrank_eq_rank, ← Module.finrank_eq_rank]
  exact_mod_cast hn

/-- The same compact boundaryless original metric and its genuine genus
witness supply the original cardinal negative-Betti hypothesis. -/
theorem OriginalCompleteGeodesicBoundaryMetric.negativeEulerBetti_of_closed_genus
    {X : Type} [TopologicalSpace X] {U : TopologicalSpace.Opens X} {A : RiemannAtlas U}
    (G : OriginalCompleteGeodesicBoundaryMetric U A) (hB : (U : Set X)ᶜ = ∅)
    (R : ClosedRiemannSurface X) {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g) :
    OriginalNegativeEulerBetti X := by
  let := R.compactSpace
  let := R.positiveGenus_finiteCWType (by omega) hgenus
  have hfinite := G.hasFiniteRetainedConformalPresentation_of_compact hB
  apply (originalNegativeEulerBetti_iff_eulerChar_negative X
    (fun n hn => hfinite.higherRationalHomology_isZero n hn)).mpr
  rw [R.positiveGenus_eulerChar (by omega) hgenus]
  omega

end LowDimensionalTopology.Geometry.Surfaces
