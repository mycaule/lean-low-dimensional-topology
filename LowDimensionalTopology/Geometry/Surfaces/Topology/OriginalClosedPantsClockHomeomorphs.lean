/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Topology.OriginalClosedPantsCommonBoundaryDegree

/-! Each original labelled boundary clock is a homeomorphism onto its
literal closed-pants boundary trace. A given labelled whole homeomorphism
therefore automatically induces all three actual circle maps, with their
pointwise squares and one proved common orientation sign. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology ContinuousMap

namespace LowDimensionalTopology.Geometry.Surfaces

def pantsBoundaryTrace (i : Fin 3) : Set pantsClosedPlanarRegion :=
  {z | z.val ∈ pantsModelBoundaryCircle i}

theorem pantsBoundaryClock_mem (i : Fin 3) (v : Circle) :
    pantsBoundaryClock i v ∈ pantsBoundaryTrace i := by
  fin_cases i
  · change ‖(2 : ℝ) • (Complex.I * (v : ℂ))‖ = 2
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      norm_mul, Complex.norm_I, v.norm_coe, one_mul, mul_one]
  · change ‖(-1 : ℂ) + ((1 : ℝ) / 2) • (v : ℂ) + 1‖ = 1 / 2
    have he : (-1 : ℂ) + ((1 : ℝ) / 2) • (v : ℂ) + 1 = ((1 : ℝ) / 2) • (v : ℂ) := by abel
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      v.norm_coe, mul_one]
  · change ‖(1 : ℂ) - ((1 : ℝ) / 2) • (v : ℂ) - 1‖ = 1 / 2
    have he : (1 : ℂ) - ((1 : ℝ) / 2) • (v : ℂ) - 1 = -(((1 : ℝ) / 2) • (v : ℂ)) := by abel
    rw [he, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      v.norm_coe, mul_one]

def pantsBoundaryCoordinate (i : Fin 3) (z : pantsBoundaryTrace i) : Circle :=
  ⟨if i = 0 then -Complex.I * z.val.val / 2
    else if i = 1 then 2 * (z.val.val + 1) else 2 * (1 - z.val.val), by
    apply mem_sphere_zero_iff_norm.mpr
    fin_cases i
    · change ‖-Complex.I * z.val.val / 2‖ = 1
      have hz : ‖z.val.val‖ = 2 := z.property
      rw [norm_div, norm_mul, norm_neg, Complex.norm_I, hz]
      norm_num
    · change ‖2 * (z.val.val + 1)‖ = 1
      have hz : ‖z.val.val + 1‖ = (1 : ℝ) / 2 := z.property
      rw [norm_mul, hz]
      norm_num
    · change ‖2 * (1 - z.val.val)‖ = 1
      have hz : ‖z.val.val - 1‖ = (1 : ℝ) / 2 := z.property
      rw [norm_mul, norm_sub_rev, hz]
      norm_num⟩

def pantsBoundaryClockHomeomorph (i : Fin 3) : Circle ≃ₜ pantsBoundaryTrace i where
  toFun v := ⟨pantsBoundaryClock i v, pantsBoundaryClock_mem i v⟩
  invFun := pantsBoundaryCoordinate i
  left_inv v := by
    apply Subtype.ext
    fin_cases i
    · change -Complex.I * ((2 : ℝ) • (Complex.I * (v : ℂ))) / 2 = (v : ℂ)
      norm_num only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
      ring_nf
      simp
    · change 2 * ((-1 : ℂ) + ((1 : ℝ) / 2) • (v : ℂ) + 1) = (v : ℂ)
      norm_num only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
      ring
    · change 2 * (1 - ((1 : ℂ) - ((1 : ℝ) / 2) • (v : ℂ))) = (v : ℂ)
      norm_num only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
      ring
  right_inv z := by
    apply Subtype.ext
    apply Subtype.ext
    fin_cases i
    · change (2 : ℝ) • (Complex.I * (-Complex.I * z.val.val / 2)) = z.val.val
      norm_num only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
      ring_nf
      simp
    · change (-1 : ℂ) + ((1 : ℝ) / 2) • (2 * (z.val.val + 1)) = z.val.val
      norm_num only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
      ring
    · change (1 : ℂ) - ((1 : ℝ) / 2) • (2 * (1 - z.val.val)) = z.val.val
      norm_num only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
      ring
  continuous_toFun := (pantsBoundaryClock i).continuous.subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    split_ifs <;> fun_prop

@[simp] theorem pantsBoundaryClockHomeomorph_apply (i : Fin 3) (v : Circle) :
    (pantsBoundaryClockHomeomorph i v).val = pantsBoundaryClock i v := rfl

/-- The three actual circle maps induced by a given labelled whole
closed-pants homeomorphism. No boundary-square data is supplied. -/
def pantsLabelledBoundarySelfMap
    (F : pantsClosedPlanarRegion ≃ₜ pantsClosedPlanarRegion)
    (hF : ∀ i z, (F z).val ∈ pantsModelBoundaryCircle i ↔ z.val ∈ pantsModelBoundaryCircle i)
    (i : Fin 3) : Circle ≃ₜ Circle :=
  (pantsBoundaryClockHomeomorph i).trans
    ((F.subtype (fun z => (hF i z).symm)).trans (pantsBoundaryClockHomeomorph i).symm)

/-- These are the same actual original boundary clocks, pointwise. -/
theorem pantsLabelledBoundarySelfMap_square
    (F : pantsClosedPlanarRegion ≃ₜ pantsClosedPlanarRegion)
    (hF : ∀ i z, (F z).val ∈ pantsModelBoundaryCircle i ↔ z.val ∈ pantsModelBoundaryCircle i)
    (i : Fin 3) (v : Circle) :
    F (pantsBoundaryClock i v) = pantsBoundaryClock i (pantsLabelledBoundarySelfMap F hF i v) := by
  let E : pantsBoundaryTrace i ≃ₜ pantsBoundaryTrace i :=
    F.subtype (fun z => (hF i z).symm)
  have he := congrArg Subtype.val ((pantsBoundaryClockHomeomorph i).apply_symm_apply
    (E (pantsBoundaryClockHomeomorph i v)))
  have hvalue : (E (pantsBoundaryClockHomeomorph i v)).val = F (pantsBoundaryClock i v) := by
    change F ((pantsBoundaryClockHomeomorph i v).val) = F (pantsBoundaryClock i v)
    rw [pantsBoundaryClockHomeomorph_apply]
  rw [pantsBoundaryClockHomeomorph_apply, hvalue] at he
  exact he.symm

/-- A genuine labelled closed-pants homeomorphism automatically induces
one common boundary orientation sign on its three actual clocks. -/
theorem pantsLabelledBoundarySelfMap_orientation_equal
    (F : pantsClosedPlanarRegion ≃ₜ pantsClosedPlanarRegion)
    (hF : ∀ i z, (F z).val ∈ pantsModelBoundaryCircle i ↔ z.val ∈ pantsModelBoundaryCircle i) :
    ∀ i, Homeomorph.circleOrientationHom (pantsLabelledBoundarySelfMap F hF i) =
      Homeomorph.circleOrientationHom (pantsLabelledBoundarySelfMap F hF 0) :=
  pantsClosed_labelled_boundary_orientation_equal F (pantsLabelledBoundarySelfMap F hF)
    (pantsLabelledBoundarySelfMap_square F hF)

end LowDimensionalTopology.Geometry.Surfaces
