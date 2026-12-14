/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.FiniteSimplexCells
public import LowDimensionalTopology.External.TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
public import LowDimensionalTopology.Statements.Teichmuller.OriginalFiniteTypePantsEquivalence

/-! A genuine finite surface triangulation has no cells above dimension two.
The existing cellular-to-singular comparison therefore gives the exact Euler
formula on the original carrier, without importing a general local homology
theory or assuming any higher homology vanishing certificate. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set CategoryTheory Limits Module Topology AlgebraicTopology

namespace LowDimensionalTopology.Geometry.Surfaces
open SimplexCW

/-- The actual finite triangulation supplies vanishing above degree two. -/
theorem geometricTriangulation_higherRationalHomology_isZero
    {S : Type} [TopologicalSpace S]
    (T : LeanEval.Topology.ClassificationOfSurfaces.GeometricTriangulation S)
    (n : ℕ) (hn : 2 < n) : IsZero (originalRationalHomology S n) := by
  let surfaceGeometricCW := finiteGeometricCW T.faces
  let surfaceGeometricFiniteCW := finiteGeometricCW_finite T.faces
  let surfaceCellEmpty : IsEmpty (RelCWComplex.cell (complexRealization T.faces) n) := by
    change IsEmpty (ComplexCell T.faces n)
    refine ⟨fun c => ?_⟩
    obtain ⟨t, ht, hct⟩ := c.property.1
    have hcard := Finset.card_le_card hct
    rw [c.property.2, T.faces_card t ht] at hcard
    omega
  have hrel := TauCeti.isZero_singularHomology_complexBasePair_of_isEmpty_cell
    (complexRealization T.faces) (ModuleCat.of ℚ ℚ) n
  have habs := hrel.of_iso (asIso ((TauCeti.complexBasePair
    (complexRealization T.faces)).singularHomologyπ (ModuleCat.of ℚ ℚ) n))
  exact habs.of_iso (T.homeo.symm.toHomotopyEquiv.singularHomologyIso (ModuleCat.of ℚ ℚ) n)

/-- An actual homotopy equivalence transports that vanishing to the same source carrier. -/
theorem homotopyEquiv_triangulation_higherRationalHomology_isZero
    {S K : Type} [TopologicalSpace S] [TopologicalSpace K]
    (T : LeanEval.Topology.ClassificationOfSurfaces.GeometricTriangulation K)
    (e : ContinuousMap.HomotopyEquiv S K) (n : ℕ) (hn : 2 < n) :
    IsZero (originalRationalHomology S n) :=
  (geometricTriangulation_higherRationalHomology_isZero T n hn).of_iso
    (e.singularHomologyIso (ModuleCat.of ℚ ℚ) n)

/-- Euler--Poincaré truncated at the actual vanishing range. -/
theorem originalEulerChar_eq_betti_of_higherHomology_zero
    (S : Type) [TopologicalSpace S] [TauCeti.FiniteCWType S]
    (hhigh : ∀ n, 2 < n → IsZero (originalRationalHomology S n)) :
    TauCeti.eulerChar S = (finrank ℚ (originalRationalHomology S 0) : ℤ) -
      finrank ℚ (originalRationalHomology S 1) + finrank ℚ (originalRationalHomology S 2) := by
  rw [TauCeti.eulerChar_eq_finsum_finrank_singularHomology S ℚ]
  change (∑ᶠ n : ℕ, (-1 : ℤ) ^ n * finrank ℚ (originalRationalHomology S n)) = _
  have hs : Function.support (fun n : ℕ =>
      (-1 : ℤ) ^ n * finrank ℚ (originalRationalHomology S n)) ⊆ (Finset.range 3 : Set ℕ) := by
    intro n hn
    by_contra hnot
    have hgt : 2 < n := by
      simp only [Finset.mem_coe, Finset.mem_range, not_lt] at hnot
      omega
    have hz := hhigh n hgt
    have homologySubsingleton : Subsingleton (originalRationalHomology S n) :=
      ModuleCat.subsingleton_of_isZero hz
    have hzero : finrank ℚ (originalRationalHomology S n) = 0 := Module.finrank_zero_of_subsingleton
    exact hn (by simp [hzero])
  rw [finsum_eq_sum_of_support_subset _ hs]
  simp [Finset.sum_range_succ]
  ring

/-- The original cardinal Betti inequality implies negative Euler characteristic
once the actual finite CW structure and high-degree vanishing are proved. -/
theorem originalEulerChar_negative_of_betti
    (S : Type) [TopologicalSpace S] [TauCeti.FiniteCWType S]
    (hhigh : ∀ n, 2 < n → IsZero (originalRationalHomology S n))
    (hnegative : OriginalNegativeEulerBetti S) : TauCeti.eulerChar S < 0 := by
  have hfinite (n : ℕ) : Module.Finite ℚ (originalRationalHomology S n) :=
    TauCeti.finite_singularHomology_of_finiteCWType S (ModuleCat.of ℚ ℚ) n
  let homologyZeroFinite := hfinite 0
  let homologyOneFinite := hfinite 1
  let homologyTwoFinite := hfinite 2
  unfold OriginalNegativeEulerBetti at hnegative
  rw [← Module.finrank_eq_rank, ← Module.finrank_eq_rank, ← Module.finrank_eq_rank] at hnegative
  have hn : finrank ℚ (originalRationalHomology S 0) +
      finrank ℚ (originalRationalHomology S 2) < finrank ℚ (originalRationalHomology S 1) := by
    exact_mod_cast hnegative
  rw [originalEulerChar_eq_betti_of_higherHomology_zero S hhigh]
  omega

end LowDimensionalTopology.Geometry.Surfaces
