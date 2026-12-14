/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Topology.FiniteRetainedHalfSpaceCharts
public import LowDimensionalTopology.Geometry.Surfaces.Topology.FiniteTriangulationEuler

/-! The actual retained conformal presentation supplies a compact surface
with its genuine half-space atlas and a homotopy equivalence from the
original carrier. Its actual two-dimensional triangulation supplies all
higher homology vanishing and the Euler formula on that same carrier.
The original cardinal Betti inequality thus gives the required negative
Euler characteristic without an additional finite-CW certificate. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open CategoryTheory Limits Module

namespace LowDimensionalTopology.Geometry.Surfaces

variable {S : Type} [TopologicalSpace S] {U : TopologicalSpace.Opens S}
  {A : RiemannAtlas U}

/-- All rational homology above degree two vanishes on the original carrier. -/
theorem HasFiniteRetainedConformalPresentation.higherRationalHomology_isZero
    (h : HasFiniteRetainedConformalPresentation U A) (n : ℕ) (hn : 2 < n) :
    IsZero (originalRationalHomology S n) := by
  obtain ⟨X, tX, R, D, hD, ⟨e⟩⟩ := h.exists_compactRetained_homotopyEquiv
  let originalClosedTopology := tX
  let originalClosedHausdorff := R.t2Space
  let actualRetainedCompact := D.compactSpace_of_no_punctures hD
  let actualRetainedCharts := RetainedHalfSpace.retainedChartedSpace D
  let actualRetainedPathConnected := RetainedHalfSpace.retained_pathConnected D
  obtain ⟨T⟩ := LeanEval.Topology.ClassificationOfSurfaces.moise_triangulation D.Carrier
  exact homotopyEquiv_triangulation_higherRationalHomology_isZero T e n hn

/-- The exact Euler characteristic formula uses the original carrier's rational homology. -/
theorem HasFiniteRetainedConformalPresentation.eulerChar_eq_betti
    (h : HasFiniteRetainedConformalPresentation U A) :
    letI _actualOriginalFiniteCW := h.finiteCWType
    TauCeti.eulerChar S = (finrank ℚ (originalRationalHomology S 0) : ℤ) -
      finrank ℚ (originalRationalHomology S 1) + finrank ℚ (originalRationalHomology S 2) := by
  let actualOriginalFiniteCW := h.finiteCWType
  exact originalEulerChar_eq_betti_of_higherHomology_zero S
    (fun n hn => h.higherRationalHomology_isZero n hn)

/-- The original finite conformal type and original cardinal Betti inequality
produce the exact negative-Euler field of the bordered hyperbolic input. -/
theorem HasFiniteRetainedConformalPresentation.exists_negative_euler
    (h : HasFiniteRetainedConformalPresentation U A)
    (hnegative : OriginalNegativeEulerBetti S) :
    ∃ hCW : TauCeti.FiniteCWType S, @TauCeti.eulerChar S inferInstance hCW < 0 := by
  let actualOriginalFiniteCW := h.finiteCWType
  exact ⟨actualOriginalFiniteCW, originalEulerChar_negative_of_betti S
    (fun n hn => h.higherRationalHomology_isZero n hn) hnegative⟩

end LowDimensionalTopology.Geometry.Surfaces
