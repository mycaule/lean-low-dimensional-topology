module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.December2026.DiskCover
public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter07.LocalProjectiveCarriers
public import Mathlib.LinearAlgebra.Matrix.Dual

/-! # The dual chart and Baire argument for the deck inclusion -/

@[expose] public section
noncomputable section

open Set Function Filter Matrix
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.December2026

open Hyperbolic Envelope Collapse

def graphNormalChart : Matrix3 :=
  GeneralLinearGroup.mkOfDetNeZero !![-1, 0, 0; 0, 0, 1; 0, -1, 0] (by norm_num [det_fin_three])

def dualMatrix (A : Matrix3) : Matrix3 :=
  (GeneralLinearGroup.transposeMulEquiv (Fin 3) A⁻¹).unop * graphNormalChart

theorem dualMatrix_dot (A : Matrix3) (p : Point) (v : Column) :
    imageColumn (dualMatrix A) p ⬝ᵥ v =
      incidentForm (.inr p) (A⁻¹.val.mulVec v) := by
  change (dualMatrix A).val.mulVec (lift p) ⬝ᵥ v = _
  rw [dualMatrix, column_mul, dotProduct_comm]
  change v ⬝ᵥ A⁻¹.val.transpose.mulVec (graphNormalChart.val.mulVec (lift p)) = _
  rw [dotProduct_transpose_mulVec]
  simp [graphNormalChart, lift,
    ZeroCurvature.affineLift, StraightRestrictions.coords, mulVec, dotProduct, Fin.sum_univ_succ,
    incidentForm]
  ring

theorem proportional_of_same_kernel {u v : Column} (hu : u ≠ 0) (hv : v ≠ 0)
    (hker : ∀ w : Column, u ⬝ᵥ w = 0 ↔ v ⬝ᵥ w = 0) : Proportional u v := by
  apply proportional_of_minors hu hv
  intro i j
  let w : Column := Pi.single i (u j) - Pi.single j (u i)
  have hu0 : u ⬝ᵥ w = 0 := by
    simp only [w, dotProduct_sub, dotProduct_single]
    ring
  have hv0 := (hker w).mp hu0
  simp only [w, dotProduct_sub, dotProduct_single] at hv0
  linear_combination -hv0

theorem countable_open_proportional {ι : Type*} [Countable ι] (A : Matrix3) (B : ι → Matrix3)
    {U : Set Point} (hU : IsOpen U) (hn : U.Nonempty)
    (hc : ∀ p ∈ U, ∃ i, Proportional (imageColumn A p) (imageColumn (B i) p)) :
    ∃ i, GloballyProportional A (B i) := by
  by_contra! hnone
  apply not_isMeagre_of_isOpen hU hn
  apply (isMeagre_iUnion fun i => meagre_coincidences (hnone i)).mono
  intro p hp
  obtain ⟨i, hi⟩ := hc p hp
  exact mem_iUnion.mpr ⟨i, hi⟩

theorem globallyProportional_of_dual {A B : Matrix3}
    (h : GloballyProportional (dualMatrix A) (dualMatrix B)) : GloballyProportional A B := by
  intro x
  let v := B⁻¹.val.mulVec (imageColumn A x)
  have hf (p : Point) (hp : incidentForm (.inr p) (lift x) = 0) :
      incidentForm (.inr p) v = 0 := by
    obtain ⟨t, ht, he⟩ := h p
    have hz : imageColumn (dualMatrix A) p ⬝ᵥ imageColumn A x = 0 := by
      rw [dualMatrix_dot, column_cancel_left]
      exact hp
    rw [he, smul_dotProduct, smul_eq_mul] at hz
    exact (dualMatrix_dot B p (imageColumn A x)) ▸ (mul_eq_zero.mp hz).resolve_left ht
  have hy := hf (0, x.2) (by change x.2 - 0*x.1 - x.2*1 = 0; ring)
  have hx := hf (1, x.2-x.1) (by change x.2 - 1*x.1 - (x.2-x.1)*1 = 0; ring)
  change v 1 - 0*v 0 - x.2*v 2 = 0 at hy
  change v 1 - 1*v 0 - (x.2-x.1)*v 2 = 0 at hx
  have hv : v = v 2 • lift x := by
    funext i
    fin_cases i
    · change v 0 = v 2*x.1
      linear_combination hy-hx
    · change v 1 = v 2*x.2
      linear_combination hy
    · change v 2 = v 2*1
      ring
  have hvn : v ≠ 0 := by
    intro hz
    have he := column_cancel B (imageColumn A x)
    change B.val.mulVec v = imageColumn A x at he
    rw [hz, Matrix.mulVec_zero] at he
    exact column_ne_zero A x he.symm
  have hv2 : v 2 ≠ 0 := by
    intro hz
    exact hvn (hv.trans (by rw [hz, zero_smul]))
  have hp := Proportional.mulVec B (show Proportional v (lift x) from ⟨v 2, hv2, hv⟩)
  simpa only [v, column_cancel] using hp

end LowDimensionalTopology.Geometry.GeodesicRigidity.December2026
