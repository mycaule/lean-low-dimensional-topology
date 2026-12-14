/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.External.TauCeti.Topology.CWComplex.Classical.Sigma
public import LowDimensionalTopology.External.TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Finite disjoint unions and the actual Euler sum

The genuine CW structure on the disjoint union retains every summand and
every cell. Its finiteness and alternating cell count give finite CW type and
Euler additivity for arbitrary finite families. The results can therefore
assemble the actual open and completed cut families.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap

namespace LowDimensionalTopology.Geometry.Surfaces

universe u

/-- Componentwise homotopy equivalences assemble on the unchanged
topological disjoint unions. -/
def sigmaHomotopyEquiv {ι : Type u} {X Y : ι → Type u}
    [∀ i, TopologicalSpace (X i)] [∀ i, TopologicalSpace (Y i)] (E : ∀ i, X i ≃ₕ Y i) :
    (Σ i, X i) ≃ₕ (Σ i, Y i) where
  toFun := ⟨fun p => ⟨p.1, E p.1 p.2⟩,
    continuous_sigma fun i => continuous_sigmaMk.comp (E i).toFun.continuous⟩
  invFun := ⟨fun p => ⟨p.1, (E p.1).symm p.2⟩,
    continuous_sigma fun i => continuous_sigmaMk.comp (E i).invFun.continuous⟩
  left_inv := ⟨{
    toFun := fun p => ⟨p.2.1, (E p.2.1).left_inv.some (p.1, p.2.2)⟩
    continuous_toFun := by
      have hc : Continuous (fun p : Σ i, X i × unitInterval =>
          (⟨p.1, (E p.1).left_inv.some (p.2.2, p.2.1)⟩ : Σ i, X i)) :=
        continuous_sigma fun i => continuous_sigmaMk.comp
          ((E i).left_inv.some.continuous.comp continuous_swap)
      exact hc.comp (Homeomorph.sigmaProdDistrib.continuous.comp continuous_swap)
    map_zero_left p := congrArg (Sigma.mk p.1) ((E p.1).left_inv.some.apply_zero p.2)
    map_one_left p := congrArg (Sigma.mk p.1) ((E p.1).left_inv.some.apply_one p.2) }⟩
  right_inv := ⟨{
    toFun := fun p => ⟨p.2.1, (E p.2.1).right_inv.some (p.1, p.2.2)⟩
    continuous_toFun := by
      have hc : Continuous (fun p : Σ i, Y i × unitInterval =>
          (⟨p.1, (E p.1).right_inv.some (p.2.2, p.2.1)⟩ : Σ i, Y i)) :=
        continuous_sigma fun i => continuous_sigmaMk.comp
          ((E i).right_inv.some.continuous.comp continuous_swap)
      exact hc.comp (Homeomorph.sigmaProdDistrib.continuous.comp continuous_swap)
    map_zero_left p := congrArg (Sigma.mk p.1) ((E p.1).right_inv.some.apply_zero p.2)
    map_one_left p := congrArg (Sigma.mk p.1) ((E p.1).right_inv.some.apply_one p.2) }⟩

/-- Disjoint unions of subset carriers agree with the corresponding
subset of the disjoint union, with the actual subspace topology. -/
def sigmaSubsetHomeomorph {ι : Type u} {X : ι → Type u}
    [∀ i, TopologicalSpace (X i)] (C : ∀ i, Set (X i)) :
    (Σ i, C i) ≃ₜ (univ.sigma C) := by
  let f : (Σ i, C i) → Σ i, X i := fun p => ⟨p.1, p.2.val⟩
  have he : IsEmbedding f :=
    (Topology.isEmbedding_sigmaMap (f₁ := id) Function.injective_id).mpr fun _i => .subtypeVal
  have hr : range f = univ.sigma C := by
    ext p
    constructor
    · rintro ⟨⟨i, x⟩, rfl⟩
      exact ⟨mem_univ _, x.property⟩
    · intro hp
      exact ⟨⟨p.1, p.2, hp.2⟩, rfl⟩
  exact he.toHomeomorph.trans (Homeomorph.setCongr hr)

/-- A finite family of finite genuine CW complexes has a finite genuine
CW structure on its disjoint union. -/
theorem finite_sigmaCW {ι : Type u} [Finite ι] {X : ι → Type u}
    [∀ i, TopologicalSpace (X i)] (C : ∀ i, Set (X i))
    [∀ i, CWComplex (C i)] [∀ i, RelCWComplex.Finite (C i)] :
    RelCWComplex.Finite (univ.sigma C) := by
  apply RelCWComplex.finite_of_finite_cells
  let (i : ι) : Finite (Σ n, RelCWComplex.cell (C i) n) := RelCWComplex.finite_cells_of_finite
  let F : (Σ n, Σ i, RelCWComplex.cell (C i) n) ≃ Σ i, Σ n, RelCWComplex.cell (C i) n :=
    { toFun := fun p => ⟨p.2.1, p.1, p.2.2⟩
      invFun := fun p => ⟨p.2.1, p.1, p.2.2⟩
      left_inv := fun _p => rfl
      right_inv := fun _p => rfl }
  let E : (Σ n, RelCWComplex.cell (univ.sigma C) n) ≃ Σ i, Σ n, RelCWComplex.cell (C i) n :=
    (Equiv.sigmaCongrRight fun n => CWComplex.sigmaCellEquiv C n).trans F
  exact Finite.of_equiv _ E.symm

/-- The alternating cell count of the genuine finite disjoint-union CW
structure is the sum of the actual alternating cell counts. -/
theorem cwEulerChar_sigma {ι : Type u} [Fintype ι] {X : ι → Type u}
    [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)]
    (C : ∀ i, Set (X i)) [∀ i, CWComplex (C i)] [∀ i, RelCWComplex.Finite (C i)] :
    TauCeti.cwEulerChar (univ.sigma C) = ∑ i, TauCeti.cwEulerChar (C i) := by
  classical
  let := finite_sigmaCW C
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (RelCWComplex.FiniteDimensional.eventually_isEmpty_cell (C := univ.sigma C) (D := ∅))
  have hNi (i : ι) (n : ℕ) (hn : N ≤ n) : IsEmpty (RelCWComplex.cell (C i) n) :=
    ⟨fun c => (hN n hn).false ((CWComplex.sigmaCellEquiv C n).symm ⟨i, c⟩)⟩
  let (i : ι) (n : ℕ) : Finite (RelCWComplex.cell (C i) n) := RelCWComplex.FiniteType.finite_cell n
  rw [TauCeti.cwEulerChar_eq_sum_range (univ.sigma C) hN]
  calc
    _ = ∑ n ∈ Finset.range N, ∑ i, (-1 : ℤ) ^ n * Nat.card (RelCWComplex.cell (C i) n) := by
      apply Finset.sum_congr rfl
      intro n _hn
      rw [Nat.card_congr (CWComplex.sigmaCellEquiv C n), Nat.card_sigma, Nat.cast_sum, Finset.mul_sum]
    _ = ∑ i, ∑ n ∈ Finset.range N, (-1 : ℤ) ^ n * Nat.card (RelCWComplex.cell (C i) n) :=
      Finset.sum_comm
    _ = ∑ i, TauCeti.cwEulerChar (C i) := by
      apply Finset.sum_congr rfl
      intro i _hi
      exact (TauCeti.cwEulerChar_eq_sum_range (C i) (hNi i)).symm

/-- Finite CW type is preserved by an arbitrary finite topological
disjoint union, with no connectedness premise on that union. -/
theorem finiteCWType_sigma {ι : Type u} [Finite ι] (X : ι → Type u)
    [∀ i, TopologicalSpace (X i)] [∀ i, TauCeti.FiniteCWType (X i)] :
    TauCeti.FiniteCWType (Σ i, X i) := by
  choose Y tY hT2 C hCW hfin hE using fun i => TauCeti.FiniteCWType.exists_homotopyEquiv (X := X i)
  let (i : ι) : TopologicalSpace (Y i) := tY i
  let (i : ι) : T2Space (Y i) := hT2 i
  let (i : ι) : CWComplex (C i) := hCW i
  let (i : ι) : RelCWComplex.Finite (C i) := hfin i
  let := finite_sigmaCW C
  refine ⟨Σ i, Y i, inferInstance, inferInstance, univ.sigma C, inferInstance, inferInstance, ?_⟩
  exact ⟨(sigmaHomotopyEquiv fun i => (hE i).some).trans (sigmaSubsetHomeomorph C).toHomotopyEquiv⟩

/-- Euler characteristic is additive for the complete finite disjoint
union of the given spaces, using their genuine finite CW types. -/
theorem eulerChar_sigma {ι : Type u} [Fintype ι] (X : ι → Type u)
    [∀ i, TopologicalSpace (X i)] [∀ i, TauCeti.FiniteCWType (X i)] :
    let _ := finiteCWType_sigma X
    TauCeti.eulerChar (Σ i, X i) = ∑ i, TauCeti.eulerChar (X i) := by
  let := finiteCWType_sigma X
  choose Y tY hT2 C hCW hfin hE using fun i => TauCeti.FiniteCWType.exists_homotopyEquiv (X := X i)
  let (i : ι) : TopologicalSpace (Y i) := tY i
  let (i : ι) : T2Space (Y i) := hT2 i
  let (i : ι) : CWComplex (C i) := hCW i
  let (i : ι) : RelCWComplex.Finite (C i) := hfin i
  let := finite_sigmaCW C
  let E := (sigmaHomotopyEquiv fun i => (hE i).some).trans (sigmaSubsetHomeomorph C).toHomotopyEquiv
  change TauCeti.eulerChar (Σ i, X i) = ∑ i, TauCeti.eulerChar (X i)
  rw [TauCeti.eulerChar_eq_cwEulerChar E, cwEulerChar_sigma C]
  apply Finset.sum_congr rfl
  intro i _hi
  exact (TauCeti.eulerChar_eq_cwEulerChar (hE i).some).symm

end LowDimensionalTopology.Geometry.Surfaces
