/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import Mathlib.MeasureTheory.Measure.Hausdorff

/-! Length of the images of a finite family of contractions with bounded domain multiplicity. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal
namespace LowDimensionalTopology.Geometry.Surfaces

open MeasureTheory

theorem volume_contraction_le {u : ℝ → ℝ} (hu : LipschitzWith 1 u) (S : Set ℝ) :
    volume (u '' S) ≤ volume S := by
  simpa only [hausdorffMeasure_real, ENNReal.coe_one, ENNReal.one_rpow, one_mul]
    using hu.hausdorffMeasure_image_le (d := 1) zero_le_one S

theorem volume_of_twofold_coverage {ι : Type*} (F : Finset ι)
    (S : ι → Set ℝ) (T : Set ℝ) (hT : MeasurableSet T)
    (hm : ∀ i ∈ F, MeasurableSet (S i)) (hs : ∀ i ∈ F, S i ⊆ T)
    (hc : ∀ t : ℝ, {i | i ∈ F ∧ t ∈ S i}.encard ≤ 2) :
    ∑ i ∈ F, volume (S i) ≤ 2 * volume T := by
  classical
  let f := fun i => (S i).indicator (fun _ : ℝ => (1 : ℝ≥0∞))
  have he (i : ι) (hi : i ∈ F) : volume (S i) = ∫⁻ x, f i x := by
    dsimp [f]
    rw [lintegral_indicator (hm i hi)]
    simp
  rw [Finset.sum_congr rfl he, ← lintegral_finsetSum F
    (fun i hi => measurable_const.indicator (hm i hi))]
  have he' : 2 * volume T = ∫⁻ x, T.indicator (fun _ => (2 : ℝ≥0∞)) x := by
    rw [lintegral_indicator hT, setLIntegral_const]
  rw [he']
  apply lintegral_mono
  intro t
  by_cases ht : t ∈ T
  · have heq : {i | i ∈ F ∧ t ∈ S i} = ↑(F.filter fun i => t ∈ S i) := by ext; simp
    have h := hc t
    rw [heq, encard_coe_eq_coe_finsetCard] at h
    simp only [indicator_apply, ite_eq_left ht, Finset.sum_boole]
    exact_mod_cast h
  · rw [indicator_of_notMem ht]
    exact le_of_eq (Finset.sum_eq_zero fun i hi =>
      indicator_of_notMem (fun h => ht (hs i hi h)) _)

theorem volume_union_contractions_le {ι : Type*} (F : Finset ι)
    (u : ι → ℝ → ℝ) (hu : ∀ i, LipschitzWith 1 (u i))
    (S : ι → Set ℝ) (T : Set ℝ) (hT : MeasurableSet T)
    (hm : ∀ i ∈ F, MeasurableSet (S i)) (hs : ∀ i ∈ F, S i ⊆ T)
    (hc : ∀ t : ℝ, {i | i ∈ F ∧ t ∈ S i}.encard ≤ 2) :
    volume (⋃ i ∈ F, u i '' S i) ≤ 2 * volume T :=
  (measure_biUnion_finset_le F _).trans
    ((Finset.sum_le_sum (fun i _ => volume_contraction_le (hu i) (S i))).trans
      (volume_of_twofold_coverage F S T hT hm hs hc))

end LowDimensionalTopology.Geometry.Surfaces
