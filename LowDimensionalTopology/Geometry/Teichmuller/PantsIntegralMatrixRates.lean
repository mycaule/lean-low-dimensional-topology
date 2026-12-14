/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.PantsIntegralScalarRates

/-! Every entry of one exact integer-coordinate gap transfer has a
quarter-integral logarithmic slope along its actual positive scaling ray. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
namespace LowDimensionalTopology.Geometry.Teichmuller
open Hyperbolic

namespace PantsGapCode
variable {J : Type} (g : PantsGapCode J)
local notation "P₁" => (J → Ioi (0 : ℝ)) × (J → ℝ)

theorem matrix_lattice_logRate (x : P₁) (l v : J → ℤ)
    (hl : ∀ j, (x.1 j).val = (l j : ℝ)) (hv : ∀ j, x.2 j = (v j : ℝ)) :
    PantsMatrixLatticeRate (fun t => g.matrix (scalePants t x)) := by
  let a := (x.1 g.a).val / 2
  let b := (x.1 g.b).val / 2
  let c := (x.1 g.c).val / 2
  have ha : 0 < a := half_pos (x.1 g.a).property
  have hb : 0 < b := half_pos (x.1 g.b).property
  have hA : PantsHalfIntegral a := ⟨l g.a, by dsimp [a]; rw [hl]; ring⟩
  have hB : PantsHalfIntegral b := ⟨l g.b, by dsimp [b]; rw [hl]; ring⟩
  have hC : PantsHalfIntegral c := ⟨l g.c, by dsimp [c]; rw [hl]; ring⟩
  have hscale (j : J) (t : PantsRayParameter) : ((scalePants t x).1 j).val / 2 =
      ((x.1 j).val / 2) * t.val := by dsimp [scalePants]; ring
  let U (t : PantsRayParameter) : PantsTransfer := if g.returning then
      PantsTransfer.returning (half_pos ((scalePants t x).1 g.a).property)
        (((scalePants t x).1 g.b).val / 2) (((scalePants t x).1 g.c).val / 2)
    else PantsTransfer.seam (half_pos ((scalePants t x).1 g.a).property)
      (half_pos ((scalePants t x).1 g.b).property) (((scalePants t x).1 g.c).val / 2)
  have hU : PantsMatrixLatticeRate U := by
    cases hret : g.returning
    · let f (t : PantsRayParameter) := pantsSeamCoefficient (((scalePants t x).1 g.a).val / 2)
        (((scalePants t x).1 g.b).val / 2) (((scalePants t x).1 g.c).val / 2) / 2
      have hf : PantsLatticeLogRate (1/2) f := by
        have hh := (pantsSeamCoefficient_half_logRate ha hb hA hB hC).div
          (PantsLatticeLogRate.constant (1/2) 2 (by norm_num))
        apply hh.congr
        intro t
        dsimp only [f]
        rw [hscale, hscale, hscale]
      have hfp (t : PantsRayParameter) : 0 < f t := half_pos (pantsSeamCoefficient_pos
        (half_pos ((scalePants t x).1 g.a).property) (half_pos ((scalePants t x).1 g.b).property))
      have hr : PantsLatticeLogRate (1/4) (fun t => Real.sqrt (f t)) := by
        have hh := hf.root
        norm_num only at hh
        exact hh
      have hp : PantsLatticeLogRate (1/2) (fun t => Real.sqrt (f t) * Real.sqrt (f t)) :=
        hf.congr (fun t => (Real.mul_self_sqrt (hfp t).le).symm)
      have hh := PantsMatrixLatticeRate.standard (fun t => Real.sqrt_pos_of_pos (hfp t))
        (fun t => Real.sqrt_pos_of_pos (hfp t)) hr hr hp
      simpa [U, hret, PantsTransfer.seam, f] using hh
    · let rb (t : PantsRayParameter) := 2 * pantsReturnWeight (((scalePants t x).1 g.a).val / 2)
        (((scalePants t x).1 g.b).val / 2) (((scalePants t x).1 g.c).val / 2)
          (((scalePants t x).1 g.a).val / 2)
      let rc (t : PantsRayParameter) := 2 * pantsReturnWeight (((scalePants t x).1 g.a).val / 2)
        (((scalePants t x).1 g.b).val / 2) (((scalePants t x).1 g.c).val / 2)
          (-(((scalePants t x).1 g.a).val / 2))
      have hwb : PantsLatticeLogRate (1/2) (fun t => rb t / 2) := by
        apply (pantsReturnWeight_half_logRate ha hA hB hC hA).congr
        intro t
        dsimp only [rb]
        rw [hscale, hscale, hscale]
        ring
      have hwc : PantsLatticeLogRate (1/2) (fun t => rc t / 2) := by
        apply (pantsReturnWeight_half_logRate ha hA hB hC hA.neg).congr
        intro t
        dsimp only [rc]
        rw [hscale, hscale, hscale]
        rw [show (-a) * t.val = -(a * t.val) by ring]
        ring
      have hbr : PantsLatticeLogRate (1/2) rb := by
        apply ((PantsLatticeLogRate.constant (1/2) 2 (by norm_num)).mul hwb).congr
        intro t
        ring
      have hcr : PantsLatticeLogRate (1/2) rc := by
        apply ((PantsLatticeLogRate.constant (1/2) 2 (by norm_num)).mul hwc).congr
        intro t
        ring
      have hbr' : PantsLatticeLogRate (1/4) rb := by have hh := hbr.refine_half; norm_num only at hh; exact hh
      have hcr' : PantsLatticeLogRate (1/4) rc := by have hh := hcr.refine_half; norm_num only at hh; exact hh
      have hrb (t : PantsRayParameter) : 0 < rb t := mul_pos two_pos
        (pantsReturnWeight_pos (half_pos ((scalePants t x).1 g.a).property))
      have hrc (t : PantsRayParameter) : 0 < rc t := mul_pos two_pos
        (pantsReturnWeight_pos (half_pos ((scalePants t x).1 g.a).property))
      have hh := PantsMatrixLatticeRate.standard hrb hrc hbr' hcr' (hbr.mul hcr)
      simpa [U, hret, PantsTransfer.returning, rb, rc] using hh
  let m : ℤ := 2 * g.twist * v g.cuff + g.turns * l g.cuff
  have hoff (t : PantsRayParameter) : g.offset (scalePants t x) / 2 = ((m : ℝ) * (1/4)) * t.val := by
    simp only [offset, scalePants, Pi.smul_apply, smul_eq_mul, hl, hv]
    dsimp only [m]
    push_cast
    ring
  have hplus : PantsLatticeLogRate (1/4) (fun t => Real.exp (g.offset (scalePants t x) / 2)) :=
    (PantsLatticeLogRate.exponential (1/4) m).congr (fun t => congrArg Real.exp (hoff t).symm)
  have hminus : PantsLatticeLogRate (1/4) (fun t => Real.exp (-g.offset (scalePants t x) / 2)) := by
    apply (PantsLatticeLogRate.exponential (1/4) (-m)).congr
    intro t
    apply congrArg Real.exp
    rw [Int.cast_neg]
    have hh := hoff t
    linarith
  have hshift : PantsMatrixLatticeRate (fun t => (U t).shift 0 (g.offset (scalePants t x))) :=
    hU.shift (by simpa only [neg_zero, zero_add] using hplus)
      (by simpa only [neg_zero, zero_sub] using hminus)
      (by simpa only [zero_add] using hplus) (by simpa only [zero_sub] using hminus)
  change PantsMatrixLatticeRate (fun t => (U t).signedShift false g.rev 0 (g.offset (scalePants t x)))
  cases hrev : g.rev
  · simpa [PantsTransfer.signedShift, hrev] using hshift
  · simpa [PantsTransfer.signedShift, hrev] using hshift.flipRight

end PantsGapCode
end LowDimensionalTopology.Geometry.Teichmuller
