/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Topology.StandardPantsSphereCapComplement
public import LowDimensionalTopology.Geometry.Surfaces.Topology.PairOfPantsEndNeighborhoods
public import LowDimensionalTopology.External.LeanPool.GraphMinor.Surface.SphereDisc

/-! The literal closed spherical caps are genuine closed discs. Slightly
enlarging their given charts gives open neighbourhoods whose pants portions
lie in the actual peripheral patches. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped OnePoint

namespace LowDimensionalTopology.Geometry.Surfaces
open GraphMinor.Surface Mobius

/-- An open enlargement in the same actual cap chart. -/
def pantsStandardCapNeighborhood (i : Fin 3) :
    Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  pantsComplexSphereHomeomorph ''
    (pantsStandardCapChart i '' ((↑) '' ball (0 : ℂ) ((5 : ℝ) / 4)))

theorem pantsStandardCapNeighborhood_isOpen (i : Fin 3) :
    IsOpen (pantsStandardCapNeighborhood i) :=
  pantsComplexSphereHomeomorph.isOpenMap _
    ((pantsStandardCapChart i).isOpenMap _ (OnePoint.isOpen_image_coe.mpr isOpen_ball))

theorem pantsStandardSphereCap_isClosedDisc (i : Fin 3) :
    IsClosedDisc (range (pantsStandardSphereCap i)) := by
  obtain ⟨e⟩ := isClosedDisc_closedBall.1
  exact ⟨e.trans (pantsStandardSphereCap_isClosedEmbedding i).isEmbedding.toHomeomorph⟩

theorem pantsStandardSphereCap_subset_neighborhood (i : Fin 3) :
    range (pantsStandardSphereCap i) ⊆ pantsStandardCapNeighborhood i := by
  rintro _ ⟨z, rfl⟩
  refine ⟨pantsStandardCapChart i ((z : ℂ) : Mobius.ExtendedComplex), ?_, rfl⟩
  refine ⟨((z : ℂ) : Mobius.ExtendedComplex), ?_, rfl⟩
  refine ⟨(z : ℂ), mem_ball_zero_iff.mpr ?_, rfl⟩
  linarith [z.norm_le_one]

/-- The part of the enlarged cap chart in the literal open pants lies in the
same labelled actual end patch used by peripheral monodromy. -/
theorem pantsStandardCapNeighborhood_mem_patch (i : Fin 3) (z : pantsPlanarRegion)
    (hz : pantsComplexSphereHomeomorph ((z.val : ℂ) : Mobius.ExtendedComplex) ∈
      pantsStandardCapNeighborhood i) :
    z ∈ ![pantsOuterPatch, pantsLeftPatch, pantsRightPatch] i := by
  obtain ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, he⟩ := hz
  have he' : pantsStandardCapChart i (w : Mobius.ExtendedComplex) =
      (z.val : Mobius.ExtendedComplex) := pantsComplexSphereHomeomorph.injective he
  have hwn : ‖w‖ < (5 : ℝ) / 4 := mem_ball_zero_iff.mp hw
  fin_cases i
  · have hzero : pantsStandardCapChart 0 (0 : ℂ) = ∞ := by
      change affineHomeomorph 2 0 _ (reciprocal (0 : ℂ)) = ∞
      rw [reciprocal_zero, affineHomeomorph_infty]
    have hw0 : w ≠ 0 := by
      intro h
      rw [h] at he'
      change pantsStandardCapChart 0 (0 : ℂ) = (z.val : Mobius.ExtendedComplex) at he'
      rw [hzero] at he'
      exact OnePoint.coe_ne_infty z.val he'.symm
    have hcoef : pantsStandardCapChart 0 (w : Mobius.ExtendedComplex) =
        ((2 * w⁻¹ : ℂ) : Mobius.ExtendedComplex) := by
      change affineHomeomorph 2 0 _ (reciprocal w) = _
      rw [reciprocal_coe w hw0, affineHomeomorph_coe, add_zero]
    have hez : 2 * w⁻¹ = z.val := OnePoint.coe_injective (hcoef.symm.trans he')
    have hprod : ‖z.val‖ * ‖w‖ = 2 := by
      rw [← hez, ← norm_mul, mul_assoc, inv_mul_cancel₀ hw0, mul_one]
      norm_num
    change (3 : ℝ) / 2 < ‖z.val‖
    by_contra hn
    have hle : ‖z.val‖ ≤ (3 : ℝ) / 2 := le_of_not_gt hn
    have hmul := mul_le_mul hle hwn.le (norm_nonneg w) (by norm_num : (0 : ℝ) ≤ 3 / 2)
    nlinarith
  · apply pantsModelEndNeighborhood_mem_patch 1 z
    change ‖z.val + 1‖ < (3 : ℝ) / 4
    have hcoef : pantsStandardCapChart 1 (w : Mobius.ExtendedComplex) =
        (((1 / 2 : ℂ) * w - 1 : ℂ) : Mobius.ExtendedComplex) := by
      change Mobius.affineHomeomorph (1 / 2) (-1) _ (w : Mobius.ExtendedComplex) = _
      rw [affineHomeomorph_coe]
      rfl
    have hez : (1 / 2 : ℂ) * w - 1 = z.val := OnePoint.coe_injective (hcoef.symm.trans he')
    rw [← hez, sub_add_cancel, norm_mul]
    norm_num
    linarith
  · apply pantsModelEndNeighborhood_mem_patch 2 z
    change ‖z.val - 1‖ < (3 : ℝ) / 4
    have hcoef : pantsStandardCapChart 2 (w : Mobius.ExtendedComplex) =
        (((1 / 2 : ℂ) * w + 1 : ℂ) : Mobius.ExtendedComplex) := by
      change Mobius.affineHomeomorph (1 / 2) 1 _ (w : Mobius.ExtendedComplex) = _
      rw [affineHomeomorph_coe]
    have hez : (1 / 2 : ℂ) * w + 1 = z.val := OnePoint.coe_injective (hcoef.symm.trans he')
    rw [← hez, add_sub_cancel_right, norm_mul]
    norm_num
    linarith

end LowDimensionalTopology.Geometry.Surfaces
