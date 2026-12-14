/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.External.LiZhongQC.Lemmas.NielsenBoundary

/-!
# Disc coordinates from the specified Jordan uniformizer

The inverse of the supplied extended-plane map is composed with the Cayley
map and a positive real affine map. The resulting closed-disc coordinate
retains its exact relation to that same extension, including infinity.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Complex Set Metric
open scoped Real

namespace LowDimensionalTopology.Geometry.Quasiconformal
open LiZhongQC

/-- The extended Cayley map followed by the affine map taking `I` to `q`. -/
def jordanCenteredCayleyExt (q : ℂ) (z : ExtPlane) : ExtPlane :=
  mobiusExt (q.im : ℂ) (q.re : ℂ) 0 1 (mobiusExt I I (-1) 1 z)

@[simp] theorem jordanCenteredCayleyExt_one (q : ℂ) :
    jordanCenteredCayleyExt q ((1 : ℂ) : ExtPlane) = extInf := by
  simp [jordanCenteredCayleyExt, mobiusExt]

theorem jordanCenteredCayleyExt_coe (q : ℂ) {z : ℂ} (hz : z ≠ 1) :
    jordanCenteredCayleyExt q (z : ExtPlane) =
      (((q.im : ℂ) * cayleyInv z + (q.re : ℂ) : ℂ) : ExtPlane) := by
  have hd : (-1 : ℂ) * z + 1 ≠ 0 := by
    simpa only [neg_one_mul, neg_add_eq_sub] using sub_ne_zero.mpr hz.symm
  have hC : mobiusFn I I (-1) 1 z = cayleyInv z := by
    dsimp [mobiusFn, cayleyInv]
    congr 1 <;> ring
  rw [jordanCenteredCayleyExt, mobiusExt_coe hd, mobiusExt_coe (by simp), hC]
  simp only [mobiusFn, zero_mul, zero_add, div_one]

/-- The given uniformizer and its specified boundary extension determine
a conformal closed-disc coordinate centered at the prescribed point. -/
theorem jordanUniformizer_discCoordinates
    {D : Set ℂ} (hDo : IsOpen D) (hDb : Bornology.IsBounded D)
    {φ : ℂ → ℂ} {Φ : ExtPlane → ExtPlane}
    (hφ : IsConformalOnto φ D upperHalf) (hΦ : IsHomeoExtension φ D upperHalf Φ)
    {p : ℂ} (hp : p ∈ D) :
    ∃ A : ℂ → ℂ,
      ContinuousOn A (closedBall 0 1) ∧ InjOn A (closedBall 0 1) ∧
      IsConformalOnto A unitDisc D ∧ A 0 = p ∧
      A '' sphere 0 1 = frontier D ∧
      ∀ z ∈ closedBall (0 : ℂ) 1,
        Φ (A z : ExtPlane) = jordanCenteredCayleyExt (φ p) (z : ExtPlane) := by
  let q := φ p
  have hq : 0 < q.im := hφ.mapsTo hp
  have hNdet : (q.im : ℂ) * 1 - (q.re : ℂ) * 0 ≠ 0 := by
    simp only [mul_one, mul_zero, sub_zero]
    exact_mod_cast hq.ne'
  let C : ExtPlane ≃ₜ ExtPlane := mobiusHomeomorph I I (-1) 1 cayley_det
  let N : ExtPlane ≃ₜ ExtPlane := mobiusHomeomorph (q.im : ℂ) (q.re : ℂ) 0 1 hNdet
  let n : ℂ → ℂ := mobiusFn (q.im : ℂ) (q.re : ℂ) 0 1
  have hCc : ∀ z ∈ unitDisc, C (z : ExtPlane) = (cayleyInv z : ExtPlane) := by
    intro z hz
    have hd : (-1 : ℂ) * z + 1 ≠ 0 := by
      simpa only [neg_one_mul, neg_add_eq_sub] using
        cayleyInv_den_ne_zero (mem_ball_zero_iff.mp hz)
    rw [mobiusHomeomorph_apply, mobiusExt_coe hd]
    congr 1
    dsimp [mobiusFn, cayleyInv]
    congr 1 <;> ring
  have hCext : IsHomeoExtension cayleyInv unitDisc upperHalf C := by
    refine ⟨hCc, C.continuous.continuousOn, C.injective.injOn, ?_⟩
    rw [C.image_closure]
    exact congrArg closure cayley_image_disc
  have hNconf : IsConformalOnto n upperHalf upperHalf :=
    isConformalOnto_mobius_upperHalf (a := q.im) (b := q.re) (c := 0) (d := 1)
      (by simpa only [mul_one, mul_zero, sub_zero] using hq)
  have hNc : ∀ z ∈ upperHalf, N (z : ExtPlane) = (n z : ExtPlane) := by
    intro z _hz
    exact mobiusExt_coe (by simp)
  have hNimg : N '' toExt upperHalf = toExt upperHalf :=
    mobiusExt_image_toExt_upperHalf (a := q.im) (b := q.re) (c := 0) (d := 1)
      (by simpa only [mul_one, mul_zero, sub_zero] using hq)
  let B : ℂ → ℂ := n ∘ cayleyInv
  let E : ExtPlane → ExtPlane := N ∘ C
  have hBconf : IsConformalOnto B unitDisc upperHalf :=
    hNconf.comp s35a_x_isConformalOnto_cayleyInv
  have hEext : IsHomeoExtension B unitDisc upperHalf E :=
    hCext.comp_homeomorph s35a_x_isConformalOnto_cayleyInv.mapsTo N hNc hNimg
  have hBzero : B 0 = φ p := by
    dsimp [B, n, mobiusFn, cayleyInv, q]
    simp only [add_zero, sub_zero, div_one, zero_mul, zero_add]
    apply Complex.ext <;> simp
  let ψ := Function.invFunOn φ D
  let Ψ := Function.invFunOn Φ (closure (toExt D))
  have hψconf : IsConformalOnto ψ upperHalf D := hφ.symm hDo
  have hΨext : IsHomeoExtension ψ upperHalf D Ψ := isHomeoExtension_invFunOn hφ hΦ
  have hαconf : IsConformalOnto (ψ ∘ B) unitDisc D := hψconf.comp hBconf
  have hαext : IsHomeoExtension (ψ ∘ B) unitDisc D (Ψ ∘ E) :=
    hΨext.comp hEext hBconf.mapsTo
  obtain ⟨A, hAe, hAc, hAi, _hAimg, hAeq⟩ :=
    qcl_m_descend (isBounded_ball : Bornology.IsBounded unitDisc) hDb hαext
  have hAcl : closure unitDisc = closedBall (0 : ℂ) 1 := closure_ball 0 one_ne_zero
  have hAconf : IsConformalOnto A unitDisc D := by
    refine ⟨hαconf.1.congr hAeq, hAi.mono subset_closure, ?_⟩
    exact (image_congr hAeq).trans hαconf.2.2
  refine ⟨A, by rw [← hAcl]; exact hAc, by rw [← hAcl]; exact hAi,
    hAconf, ?_, ?_, ?_⟩
  · rw [hAeq (mem_ball_self zero_lt_one)]
    change ψ (B 0) = p
    rw [hBzero]
    exact hφ.2.1.leftInvOn_invFunOn hp
  · have hfr := qcl_m_frontier_eq_image isOpen_ball hDo
      (isBounded_ball : Bornology.IsBounded unitDisc) hAc hAi hAconf.2.2
    simpa only [unitDisc, frontier_ball (0 : ℂ) one_ne_zero] using hfr.symm
  · intro z hz
    have hzcl : z ∈ closure unitDisc := hAcl.symm ▸ hz
    have hzext : (z : ExtPlane) ∈ closure (toExt unitDisc) :=
      image_closure_subset_closure_image OnePoint.continuous_coe ⟨z, hzcl, rfl⟩
    have hEmem : E (z : ExtPlane) ∈ Φ '' closure (toExt D) := by
      rw [hΦ.2.2.2, ← hEext.2.2.2]
      exact mem_image_of_mem E hzext
    calc
      Φ (A z : ExtPlane) = Φ (Ψ (E (z : ExtPlane))) := congrArg Φ (hAe z hzcl)
      _ = E (z : ExtPlane) := Function.invFunOn_eq hEmem
      _ = jordanCenteredCayleyExt (φ p) (z : ExtPlane) := rfl

end LowDimensionalTopology.Geometry.Quasiconformal
