module
public import LowDimensionalTopology.Geometry.Auxiliary.Measure.CompatibleMeasure

/-! Local inequalities of Borel measures on a second countable space
globalize by a genuine countable open cover and its measurable disjointification. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Topology

namespace LowDimensionalTopology.Geometry.Auxiliary.Measure

/-- A pointwise inequality between genuine local Borel measures globalizes
through a countable open cover and its measurable disjointification. -/
theorem measure_le_of_locally_le {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] (μ ν : Measure X)
    (hloc : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ A : Set X, MeasurableSet A → A ⊆ U → μ A ≤ ν A) : μ ≤ ν := by
  classical
  by_cases hx : Nonempty X
  · let := hx
    choose U hUo hxU hUle using hloc
    have hcover : univ ⊆ ⋃ x : X, U x := fun x _ => mem_iUnion.mpr ⟨x, hxU x⟩
    obtain ⟨c, hc⟩ := isLindelof_univ.indexed_countable_subcover U hUo hcover
    have hcov : ⋃ n, U (c n) = univ := eq_univ_of_univ_subset hc
    let D := disjointed (fun n => U (c n))
    have hD : ∀ n, MeasurableSet (D n) := MeasurableSet.disjointed (fun n => (hUo (c n)).measurableSet)
    have hDcov : ⋃ n, D n = univ := (iUnion_disjointed : (⋃ n, D n) = ⋃ n, U (c n)).trans hcov
    have heμ : μ = Measure.sum (fun n => μ.restrict (D n)) := by
      have h := Measure.restrict_iUnion (μ := μ) (disjoint_disjointed _) hD
      rwa [hDcov, Measure.restrict_univ] at h
    have heν : ν = Measure.sum (fun n => ν.restrict (D n)) := by
      have h := Measure.restrict_iUnion (μ := ν) (disjoint_disjointed _) hD
      rwa [hDcov, Measure.restrict_univ] at h
    apply Measure.le_iff.mpr
    intro A hA
    rw [heμ, heν, Measure.sum_apply _ hA, Measure.sum_apply _ hA]
    apply tsum_le_tsum
    intro n
    change (μ.restrict (D n)) A ≤ (ν.restrict (D n)) A
    rw [Measure.restrict_apply hA, Measure.restrict_apply hA]
    exact hUle (c n) (A ∩ D n) (hA.inter (hD n))
      (fun _ h => disjointed_subset _ n h.2)
  · let : IsEmpty X := not_nonempty_iff.mp hx
    exact le_of_eq (Subsingleton.elim _ _)

end LowDimensionalTopology.Geometry.Auxiliary.Measure
