/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularAllReturningSeamClocks
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularFullMirrorQuotientAction

/-! Every product of two original mirrors is in the original actual deck
group and leaves the original half-plane covering projection unchanged. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Hyperbolic
open Fuchsian Surfaces

/-- Every actual two-mirror product belongs to the original pair-product
group, with no strict-placement or discreteness hypothesis needed. -/
theorem annularMirrorProduct_native_mem (E r x : ℝ) (hE : 0 < E) (hr : 0 < r) (i j : Fin 3) :
    hSLIsometry (reflectionProductSL
      (annularPairReflectionMirrors E r x hE hr i) (annularPairReflectionMirrors E r x hE hr j)) ∈
        annularPairReflectionGroup E r x hE hr := by
  let S := annularPairReflectionMirrors E r x hE hr
  let σ : Fin 3 → (ℍ ≃ᵢ ℍ) := fun k => halfPlaneLineReflectionIsometry (S k)
  let G := annularPairReflectionGroup E r x hE hr
  have hsq (k : Fin 3) : σ k * σ k = 1 := by
    simpa only [pow_two] using nativeLineReflection_square (S k)
  have hi (k : Fin 3) : (σ k)⁻¹ = σ k := inv_eq_of_mul_eq_one_left (hsq k)
  have h01 : σ 0 * σ 1 ∈ G := Subgroup.subset_closure (by
    change σ 0 * σ 1 ∈ ({σ 0 * σ 1, σ 2 * σ 0} : Set (ℍ ≃ᵢ ℍ))
    simp)
  have h20 : σ 2 * σ 0 ∈ G := Subgroup.subset_closure (by
    change σ 2 * σ 0 ∈ ({σ 0 * σ 1, σ 2 * σ 0} : Set (ℍ ≃ᵢ ℍ))
    simp)
  have h10 : σ 1 * σ 0 ∈ G := by simpa only [mul_inv_rev, hi] using G.inv_mem h01
  have h02 : σ 0 * σ 2 ∈ G := by simpa only [mul_inv_rev, hi] using G.inv_mem h20
  have hcancel (k l m : Fin 3) : (σ k * σ l) * (σ l * σ m) = σ k * σ m := by
    rw [mul_assoc, ← mul_assoc (σ l) (σ l), hsq, one_mul]
  have h12 : σ 1 * σ 2 ∈ G := by simpa only [hcancel] using G.mul_mem h10 h02
  have h21 : σ 2 * σ 1 ∈ G := by simpa only [hcancel] using G.mul_mem h20 h01
  rw [← reflectionProductSL_native]
  change σ i * σ j ∈ G
  fin_cases i <;> fin_cases j
  · simpa only [hsq] using G.one_mem
  · exact h01
  · exact h02
  · exact h10
  · simpa only [hsq] using G.one_mem
  · exact h12
  · exact h20
  · exact h21
  · simpa only [hsq] using G.one_mem

variable (E r x : ℝ) (hE : 1 < E) (hr : 0 < r)
  (hin : 1 + r < x) (hout : x + r < E)
local notation "D" => HalfPlaneFuchsianGroup.cayleyData (annularPairReflectionHalfPlaneData E r x hE hr hin hout)
local notation "M" => threeBoundaryQuotientModel D
  (annularPairReflectionDiscGroup_noElliptic E r x hE hr hin hout)
local notation "S" => annularPairReflectionMirrors E r x (zero_lt_one.trans hE) hr

/-- Every literal original two-mirror matrix leaves the unchanged original
annular covering projection invariant. -/
theorem annularMirrorProduct_original_cover_invariant (i j : Fin 3) (z : ℍ) :
    (M).halfPlaneCover (reflectionProductSL (S i) (S j) • z) = (M).halfPlaneCover z := by
  have h01 (w : ℍ) : (M).halfPlaneCover ((S 0).reflection ((S 1).reflection w)) = (M).halfPlaneCover w := by
    have hh := annularPeripheralMatrix_original_cover_invariant E r x hE hr hin hout 0 w
    change (M).halfPlaneCover (reflectionProductSL (S 0) (S 1) • w) = _ at hh
    rwa [reflectionProductSL_action] at hh
  have h20 (w : ℍ) : (M).halfPlaneCover ((S 2).reflection ((S 0).reflection w)) = (M).halfPlaneCover w := by
    have hh := annularPeripheralMatrix_original_cover_invariant E r x hE hr hin hout 1 w
    change (M).halfPlaneCover (reflectionProductSL (S 2) (S 0) • w) = _ at hh
    rwa [reflectionProductSL_action] at hh
  have h12 (w : ℍ) : (M).halfPlaneCover ((S 1).reflection ((S 2).reflection w)) = (M).halfPlaneCover w := by
    have hh := annularPeripheralMatrix_original_cover_invariant E r x hE hr hin hout 2 w
    change (M).halfPlaneCover (reflectionProductSL (S 1) (S 2) • w) = _ at hh
    rwa [reflectionProductSL_action] at hh
  have h10 (w : ℍ) : (M).halfPlaneCover ((S 1).reflection ((S 0).reflection w)) = (M).halfPlaneCover w := by
    have hh := h01 ((S 1).reflection ((S 0).reflection w))
    rw [(S 1).reflection_involutive, (S 0).reflection_involutive] at hh
    exact hh.symm
  have h02 (w : ℍ) : (M).halfPlaneCover ((S 0).reflection ((S 2).reflection w)) = (M).halfPlaneCover w := by
    have hh := h20 ((S 0).reflection ((S 2).reflection w))
    rw [(S 0).reflection_involutive, (S 2).reflection_involutive] at hh
    exact hh.symm
  have h21 (w : ℍ) : (M).halfPlaneCover ((S 2).reflection ((S 1).reflection w)) = (M).halfPlaneCover w := by
    have hh := h12 ((S 2).reflection ((S 1).reflection w))
    rw [(S 2).reflection_involutive, (S 1).reflection_involutive] at hh
    exact hh.symm
  rw [reflectionProductSL_action]
  fin_cases i <;> fin_cases j
  · exact congrArg (M).halfPlaneCover ((S 0).reflection_involutive z)
  · exact h01 z
  · exact h02 z
  · exact h10 z
  · exact congrArg (M).halfPlaneCover ((S 1).reflection_involutive z)
  · exact h12 z
  · exact h20 z
  · exact h21 z
  · exact congrArg (M).halfPlaneCover ((S 2).reflection_involutive z)

/-- Reflecting an entire actual cuff lift in any third mirror gives the same
original projected cuff whenever the first mirror is perpendicular to it. -/
theorem annularMirror_reflected_cuff_projected_image (i j : Fin 3) (L : HalfPlaneLine) (p : ℍ)
    (hp : (S j).OrthogonalAt L p) :
    (M).halfPlaneCover '' ((S i).reflection '' L.carrier) = (M).halfPlaneCover '' L.carrier := by
  have hline : (S i).reflection '' ((S j).reflection '' L.carrier) =
      (reflectionProductSL (S i) (S j) • · : ℍ → ℍ) '' L.carrier := by
    rw [image_image]
    congr 1
    funext z
    exact (reflectionProductSL_action (S i) (S j) z).symm
  calc
    _ = (M).halfPlaneCover '' ((S i).reflection '' ((S j).reflection '' L.carrier)) := by
      rw [(S j).reflection_image_of_orthogonalAt L p hp]
    _ = (M).halfPlaneCover '' ((reflectionProductSL (S i) (S j) • · : ℍ → ℍ) '' L.carrier) :=
      congrArg (Set.image (M).halfPlaneCover) hline
    _ = _ := by
      rw [image_image]
      congr 1
      funext z
      exact annularMirrorProduct_original_cover_invariant E r x hE hr hin hout i j z

end LowDimensionalTopology.Geometry.Hyperbolic
