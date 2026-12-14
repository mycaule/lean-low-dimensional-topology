module

public import LowDimensionalTopology.Geometry.Teichmuller.NormalizedCanonicalBookCoordinates
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Analytic recovery of the original positive-c matrix coordinates

The image of infinity and the images of two distinct finite real inputs
recover the literal determinant-one entries `(a,c,d)` on the positive-c
branch. Their formula is real analytic when all three images are finite.
The determinant identity and canonical matrix normalization are the existing
credited Li–Zhong interfaces; no new Fricke coordinates are introduced.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology
open scoped ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller

/-- Recover the positive-c determinant-one coordinates from the finite
images `A,B,C` of infinity and of the finite distinct inputs `u,v`. -/
def bookCoordinatesFromBoundary (u v A B C : ℝ) : ℝ × ℝ × ℝ :=
  let c := Real.sqrt ((C - B) / ((A - B) * (A - C) * (v - u)))
  (A * c, c, c * (((A - C) * v - (A - B) * u) / (C - B)))

/-- This formula recovers the same actual matrix with the original positive
lower-left entry; it does not choose a new projective representative. -/
theorem bookCoordinatesFromBoundary_eq (M : RealSL) (hc : 0 < M 1 0)
    (u v : ℝ) (huv : u ≠ v)
    (hu : M 1 0 * u + M 1 1 ≠ 0) (hv : M 1 0 * v + M 1 1 ≠ 0) :
    bookCoordinatesFromBoundary u v (M 0 0 / M 1 0)
      ((M 0 0 * u + M 0 1) / (M 1 0 * u + M 1 1))
      ((M 0 0 * v + M 0 1) / (M 1 0 * v + M 1 1)) =
        bookMatrixCoordinates M := by
  let a := M 0 0
  let b := M 0 1
  let c := M 1 0
  let d := M 1 1
  change 0 < c at hc
  change c * u + d ≠ 0 at hu
  change c * v + d ≠ 0 at hv
  have hdet : a * d - b * c = 1 := LiZhongQC.hnf_sl2_det M
  have hc0 : c ≠ 0 := hc.ne'
  have hvu : v - u ≠ 0 := sub_ne_zero.mpr huv.symm
  have hA (x : ℝ) (hx : c * x + d ≠ 0) :
      a / c - (a * x + b) / (c * x + d) = 1 / (c * (c * x + d)) := by
    rw [div_sub_div a (a * x + b) hc0 hx]
    congr 1
    linear_combination hdet
  have hCB : (a * v + b) / (c * v + d) - (a * u + b) / (c * u + d) =
      (v - u) / ((c * v + d) * (c * u + d)) := by
    rw [div_sub_div (a * v + b) (a * u + b) hv hu]
    congr 1
    linear_combination (v - u) * hdet
  have hsq :
      (((a * v + b) / (c * v + d) - (a * u + b) / (c * u + d)) /
        ((a / c - (a * u + b) / (c * u + d)) *
          (a / c - (a * v + b) / (c * v + d)) * (v - u))) = c ^ 2 := by
    rw [hCB, hA u hu, hA v hv]
    field_simp [hc0, hu, hv, hvu]
    exact div_self (mul_ne_zero
      (by simpa only [mul_comm] using hv) (by simpa only [mul_comm] using hu))
  have hratio :
      ((a / c - (a * v + b) / (c * v + d)) * v -
          (a / c - (a * u + b) / (c * u + d)) * u) /
        ((a * v + b) / (c * v + d) - (a * u + b) / (c * u + d)) = d / c := by
    rw [hCB, hA u hu, hA v hv]
    field_simp [hc0, hu, hv, hvu]
    ring
  change (a / c * Real.sqrt _, Real.sqrt _, Real.sqrt _ * _) = (a, c, d)
  rw [hsq, Real.sqrt_sq hc.le, hratio]
  simp only [div_mul_cancel₀ _ hc0, mul_div_cancel₀ _ hc0]

/-- Real analyticity of the explicit original coordinate recovery formula. -/
theorem contDiffAt_bookCoordinatesFromBoundary
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v A B C : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ ω u x) (hv : ContDiffAt ℝ ω v x)
    (hA : ContDiffAt ℝ ω A x) (hB : ContDiffAt ℝ ω B x)
    (hC : ContDiffAt ℝ ω C x)
    (hAB : A x - B x ≠ 0) (hAC : A x - C x ≠ 0)
    (hvu : v x - u x ≠ 0) (hCB : C x - B x ≠ 0) :
    ContDiffAt ℝ ω (fun y => bookCoordinatesFromBoundary (u y) (v y) (A y) (B y) (C y)) x := by
  let q : E → ℝ := fun y =>
    (C y - B y) / ((A y - B y) * (A y - C y) * (v y - u y))
  have hden : (A x - B x) * (A x - C x) * (v x - u x) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hAB hAC) hvu
  have hq : ContDiffAt ℝ ω q x :=
    (hC.sub hB).div (((hA.sub hB).mul (hA.sub hC)).mul (hv.sub hu)) hden
  have hs : ContDiffAt ℝ ω (fun y => Real.sqrt (q y)) x :=
    hq.sqrt (div_ne_zero hCB hden)
  exact (hA.mul hs).prodMk (hs.prodMk (hs.mul
    ((((hA.sub hC).mul hv).sub ((hA.sub hB).mul hu)).div (hC.sub hB) hCB)))

end LowDimensionalTopology.Geometry.Teichmuller
