module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter04.CountableBranches
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Tactic.LinearCombination

public section

namespace LowDimensionalTopology.Geometry.GeodesicRigidity

theorem exists_countable_range_sub_mul_of_countable_affine_cover
    {ι : Type*} [Countable ι] (B : ℝ →+ ℝ) (slope intercept : ι → ℝ)
    (hne : ∀ i, slope i ≠ 0)
    (hcover : ∀ x : ℝ, ∃ i, B x = slope i * x + intercept i) :
    ∃ c : ℝ, c ≠ 0 ∧ (Set.range fun x : ℝ ↦ B x - c * x).Countable := by
  let hits (i : ι) : Set ℝ := {x | B x = slope i * x + intercept i}
  have hwhole : (Set.univ : Set ℝ) ⊆ ⋃ i, hits i := by
    intro x _
    exact Set.mem_iUnion.mpr (hcover x)
  obtain ⟨i, hi⟩ := exists_not_countable_inter_of_subset_iUnion Set.not_countable_univ hwhole
  rw [Set.univ_inter] at hi
  refine ⟨slope i, hne i, (Set.countable_range (fun j : ι ↦ intercept j - intercept i)).mono ?_⟩
  rintro _ ⟨s, rfl⟩
  let translated (j : ι) : Set ℝ := {x | x + s ∈ hits j}
  have htranslate : hits i ⊆ ⋃ j, translated j := by
    intro x _
    exact Set.mem_iUnion.mpr (hcover (x + s))
  obtain ⟨j, hj⟩ := exists_not_countable_inter_of_subset_iUnion hi htranslate
  have hinf : (hits i ∩ translated j).Infinite := fun hfin ↦ hj hfin.countable
  obtain ⟨x, hx, y, hy, hxy⟩ := hinf.nontrivial
  have hline (z : ℝ) (hz : z ∈ hits i ∩ translated j) :
      slope i * z + intercept i + B s = slope j * (z + s) + intercept j := by
    have hbase : B z = slope i * z + intercept i := hz.1
    have hshift : B (z + s) = slope j * (z + s) + intercept j := hz.2
    simpa only [map_add, hbase] using hshift
  have hxline := hline x hx
  have hproduct : (slope i - slope j) * (x - y) = 0 := by
    linear_combination hxline - hline y hy
  have hslope : slope i = slope j :=
    sub_eq_zero.mp ((mul_eq_zero.mp hproduct).resolve_right (sub_ne_zero.mpr hxy))
  rw [← hslope] at hxline
  exact ⟨j, by linear_combination -hxline⟩

end LowDimensionalTopology.Geometry.GeodesicRigidity
