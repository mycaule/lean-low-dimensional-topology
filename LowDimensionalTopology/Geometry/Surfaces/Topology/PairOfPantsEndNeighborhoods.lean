module

public import LowDimensionalTopology.Geometry.Surfaces.Topology.PairOfPantsOuterAnnulus
public import LowDimensionalTopology.Geometry.Surfaces.Topology.PairOfPantsBoundaryComponents

/-! Explicit neighbourhoods of the three actual planar pants ends, in the
original boundary-circle order: outer, left inner, right inner. Their inner
frontiers lie in the same pants, and their interior portions lie in the
actual annular patches already used by monodromy. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace LowDimensionalTopology.Geometry.Surfaces

def pantsModelEndNeighborhood (i : Fin 3) : Set ℂ :=
  ![{z | (7 : ℝ) / 4 < ‖z‖}, {z | ‖z + 1‖ < (3 : ℝ) / 4},
    {z | ‖z - 1‖ < (3 : ℝ) / 4}] i

theorem pantsModelEndNeighborhood_isOpen (i : Fin 3) : IsOpen (pantsModelEndNeighborhood i) := by
  fin_cases i
  · exact isOpen_lt continuous_const continuous_norm
  · exact isOpen_lt (by fun_prop) continuous_const
  · exact isOpen_lt (by fun_prop) continuous_const

theorem pantsModelBoundaryCircle_subset_endNeighborhood (i : Fin 3) :
    pantsModelBoundaryCircle i ⊆ pantsModelEndNeighborhood i := by
  intro z hz
  fin_cases i
  · change (7 : ℝ) / 4 < ‖z‖
    have he : ‖z‖ = 2 := by simpa [pantsModelBoundaryCircle] using hz
    rw [he]
    norm_num
  · change ‖z + 1‖ < (3 : ℝ) / 4
    have he : ‖z + 1‖ = (1 : ℝ) / 2 := by simpa [pantsModelBoundaryCircle] using hz
    rw [he]
    norm_num
  · change ‖z - 1‖ < (3 : ℝ) / 4
    have he : ‖z - 1‖ = (1 : ℝ) / 2 := by simpa [pantsModelBoundaryCircle] using hz
    rw [he]
    norm_num

/-- Each cross-section separating a real end from the rest of the pants
is wholly inside the original open region. -/
theorem pantsModelEndNeighborhood_frontier_inside (i : Fin 3) :
    closure pantsPlanarRegion ∩ frontier (pantsModelEndNeighborhood i) ⊆ pantsPlanarRegion := by
  rintro z ⟨_hz, hzF⟩
  obtain ⟨h₀, h₁, h₂⟩ := pantsModel_norm_separation z
  fin_cases i
  · have he : (7 : ℝ) / 4 = ‖z‖ := frontier_lt_subset_eq continuous_const continuous_norm hzF
    exact ⟨by linarith, by linarith, by linarith⟩
  · have he : ‖z + 1‖ = (3 : ℝ) / 4 :=
      frontier_lt_subset_eq (show Continuous (fun w : ℂ => ‖w + 1‖) by fun_prop) continuous_const hzF
    exact ⟨by linarith, by linarith, by linarith⟩
  · have he : ‖z - 1‖ = (3 : ℝ) / 4 :=
      frontier_lt_subset_eq (show Continuous (fun w : ℂ => ‖w - 1‖) by fun_prop) continuous_const hzF
    exact ⟨by linarith, by linarith, by linarith⟩

/-- The three actual end neighbourhoods sit in the already identified
annular patches, in the boundary-circle order outer/left/right. -/
theorem pantsModelEndNeighborhood_mem_patch (i : Fin 3) (z : pantsPlanarRegion)
    (hz : z.val ∈ pantsModelEndNeighborhood i) :
    z ∈ ![pantsOuterPatch, pantsLeftPatch, pantsRightPatch] i := by
  fin_cases i
  · change (3 : ℝ) / 2 < ‖z.val‖
    change (7 : ℝ) / 4 < ‖z.val‖ at hz
    linarith
  · change z.val.re < (1 : ℝ) / 4
    change ‖z.val + 1‖ < (3 : ℝ) / 4 at hz
    have hh := Complex.re_le_norm (z.val + 1)
    simp only [Complex.add_re, Complex.one_re] at hh
    linarith
  · change -(1 : ℝ) / 4 < z.val.re
    change ‖z.val - 1‖ < (3 : ℝ) / 4 at hz
    have hh := Complex.re_le_norm (-(z.val - 1))
    simp only [norm_neg, Complex.neg_re, Complex.sub_re, Complex.one_re] at hh
    linarith

end LowDimensionalTopology.Geometry.Surfaces
