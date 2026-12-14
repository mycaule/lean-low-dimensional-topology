module

public import Mathlib.MeasureTheory.Measure.CompleteLattice
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! Compatible local measures glue by their supremum in the lattice of measures. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory

namespace LowDimensionalTopology.Geometry.Auxiliary
universe u v
variable {T : Type u} [MeasurableSpace T] {ι : Type v}

/-- The least measure dominating all the specified local restrictions. -/
def localMeasureSupremum (U : ι → Set T) (μ : ι → Measure T) : Measure T :=
  ⨆ i, (μ i).restrict (U i)

/-- Compatible local restrictions are retained exactly by the measure supremum. -/
theorem localMeasureSupremum_restrict (U : ι → Set T) (μ : ι → Measure T)
    (hU : ∀ i, MeasurableSet (U i))
    (hcompat : ∀ i j, (μ i).restrict (U i ∩ U j) = (μ j).restrict (U i ∩ U j))
    (i : ι) : (localMeasureSupremum U μ).restrict (U i) = (μ i).restrict (U i) := by
  apply le_antisymm
  · have hupper : localMeasureSupremum U μ ≤
        (μ i).restrict (U i) + (⊤ : Measure T).restrict (U i)ᶜ := by
      apply iSup_le
      intro j
      have hfirst : ((μ j).restrict (U j)).restrict (U i) ≤ (μ i).restrict (U i) := by
        rw [Measure.restrict_restrict (hU i), ← hcompat i j]
        exact Measure.restrict_mono_set _ inter_subset_left
      calc
        _ = ((μ j).restrict (U j)).restrict (U i) +
            ((μ j).restrict (U j)).restrict (U i)ᶜ :=
          (Measure.restrict_add_restrict_compl (hU i)).symm
        _ ≤ (μ i).restrict (U i) + (⊤ : Measure T).restrict (U i)ᶜ :=
          add_le_add hfirst (Measure.restrict_mono_measure le_top _)
    have hr := Measure.restrict_mono_measure hupper (U i)
    simpa only [Measure.restrict_add, Measure.restrict_restrict (hU i),
      inter_self, inter_compl_self, Measure.restrict_empty, add_zero] using hr
  · have hr := Measure.restrict_mono_measure
      (le_iSup (fun j => (μ j).restrict (U j)) i) (U i)
    simpa only [localMeasureSupremum, Measure.restrict_restrict (hU i), inter_self] using hr

section Topological
variable [TopologicalSpace T] [SecondCountableTopology T]

/-- Equality of measure germs on an open cover determines the restriction on a set. -/
theorem measure_restrict_eq_of_local (μ ν : Measure T) (S : Set T)
    (hloc : ∀ x ∈ S, ∃ U : Set T, IsOpen U ∧ x ∈ U ∧ U ⊆ S ∧
      μ.restrict U = ν.restrict U) : μ.restrict S = ν.restrict S := by
  classical
  choose U hUo hxU hUS hEq using fun x : S => hloc x x.property
  have hcover : S ⊆ ⋃ x : S, U x := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩
  obtain ⟨C, hCcount, hCcover⟩ := (HereditarilyLindelofSpace.isLindelof S).elim_countable_subcover U hUo hcover
  have hCS : (⋃ x ∈ C, U x) = S := by
    apply Subset.antisymm
    · exact iUnion_subset fun x => iUnion_subset fun _ => hUS x
    · exact hCcover
  rw [← hCS]
  exact (Measure.restrict_biUnion_congr hCcount).mpr fun x _ => hEq x

theorem measure_eq_of_local (μ ν : Measure T)
    (hloc : ∀ x : T, ∃ U : Set T, IsOpen U ∧ x ∈ U ∧ μ.restrict U = ν.restrict U) : μ = ν := by
  have heq := measure_restrict_eq_of_local μ ν univ fun x _ => by
    obtain ⟨U, hUo, hxU, hU⟩ := hloc x
    exact ⟨U, hUo, hxU, subset_univ _, hU⟩
  simpa only [Measure.restrict_univ] using heq

end Topological
end LowDimensionalTopology.Geometry.Auxiliary
