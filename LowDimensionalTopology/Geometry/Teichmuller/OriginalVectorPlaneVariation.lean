module

public import LowDimensionalTopology.Geometry.Teichmuller.Marking
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Compactly supported smooth plane variations

A compactly supported real smooth vector field on the complex plane gives
the literal perturbation `z + t • W z`. For a common interval of small times
these maps are smooth diffeomorphisms with positive real Jacobian. The
construction uses the global quantitative inverse function theorem.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set
open scoped Manifold ContDiff Topology NNReal

namespace LowDimensionalTopology.Geometry.Teichmuller.OriginalVectorVariation

/-- The actual affine perturbation in the time parameter. -/
def planePerturbation (W : ℂ → ℂ) (t : ℝ) (z : ℂ) : ℂ := z + t • W z

@[simp]
theorem planePerturbation_zero (W : ℂ → ℂ) (z : ℂ) :
    planePerturbation W 0 z = z := by
  simp [planePerturbation]

theorem planePerturbation_eq_self (W : ℂ → ℂ) (t : ℝ) {z : ℂ}
    (hz : z ∉ tsupport W) : planePerturbation W t z = z := by
  simp [planePerturbation, image_eq_zero_of_notMem_tsupport hz]

/-- Forward smoothness is joint in time and position. -/
theorem planePerturbation_contDiff {W : ℂ → ℂ} (hW : ContDiff ℝ ∞ W) :
    ContDiff ℝ ∞ (fun p : ℝ × ℂ => planePerturbation W p.1 p.2) :=
  contDiff_snd.add (contDiff_fst.smul (hW.comp contDiff_snd))

/-- The initial velocity is the prescribed field itself. -/
theorem planePerturbation_hasDerivAt (W : ℂ → ℂ) (z : ℂ) :
    HasDerivAt (fun t : ℝ => planePerturbation W t z) (W z) 0 := by
  simpa only [planePerturbation, id_eq, one_smul] using
    ((hasDerivAt_id (0 : ℝ)).smul_const (W z)).const_add z

private theorem det_id_add_pos (A : ℂ →L[ℝ] ℂ) (hA : ‖A‖ < 1 / 2) :
    0 < (ContinuousLinearMap.id ℝ ℂ + A).det := by
  have h1 : ‖A 1‖ ≤ ‖A‖ := by simpa using A.le_opNorm (1 : ℂ)
  have hI : ‖A Complex.I‖ ≤ ‖A‖ := by simpa using A.le_opNorm Complex.I
  have ha := (Complex.abs_re_le_norm (A 1)).trans h1
  have hb := (Complex.abs_im_le_norm (A 1)).trans h1
  have hc := (Complex.abs_re_le_norm (A Complex.I)).trans hI
  have hd := (Complex.abs_im_le_norm (A Complex.I)).trans hI
  have hdiag : (1 - ‖A‖) * (1 - ‖A‖) ≤
      (1 + (A 1).re) * (1 + (A Complex.I).im) := by
    apply mul_le_mul
    · linarith [(abs_le.mp ha).1]
    · linarith [(abs_le.mp hd).1]
    · linarith
    · linarith [(abs_le.mp ha).1]
  have hoff : (A 1).im * (A Complex.I).re ≤ ‖A‖ * ‖A‖ := by
    calc
      (A 1).im * (A Complex.I).re ≤ |(A 1).im * (A Complex.I).re| := le_abs_self _
      _ = |(A 1).im| * |(A Complex.I).re| := abs_mul _ _
      _ ≤ ‖A‖ * ‖A‖ := mul_le_mul hb hc (abs_nonneg _) (norm_nonneg _)
  have hdet : (ContinuousLinearMap.id ℝ ℂ + A).det =
      (1 + (A 1).re) * (1 + (A Complex.I).im) -
        (A 1).im * (A Complex.I).re := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI,
      Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, Complex.basisOneI, mul_comm]
  rw [hdet]
  nlinarith

private theorem exists_plane_diffeomorph {W : ℂ → ℂ}
    (hW : ContDiff ℝ ∞ W) {C : ℝ≥0} (hC : LipschitzWith C W)
    (t : ℝ) (ht : |t| * (C : ℝ) < 1 / 2) :
    ∃ F : ℂ ≃ₘ[ℝ] ℂ,
      (F : ℂ → ℂ) = planePerturbation W t ∧ ∀ z, 0 < realJacobian F z := by
  let L : ℂ →L[ℝ] ℂ := ContinuousLinearMap.id ℝ ℂ
  have happ : ApproximatesLinearOn (planePerturbation W t) L univ (‖t‖₊ * C) := by
    intro x _ y _
    have heq : planePerturbation W t x - planePerturbation W t y - L (x - y) =
        t • (W x - W y) := by
      simp only [planePerturbation, L, ContinuousLinearMap.id_apply, smul_sub]
      abel
    rw [heq, norm_smul]
    simpa only [NNReal.coe_mul, coe_nnNorm, mul_assoc] using
      mul_le_mul_of_nonneg_left (hC.norm_sub_le x y) (norm_nonneg t)
  have hsmall : ‖t‖₊ * C <
      ‖((ContinuousLinearEquiv.refl ℝ ℂ).symm : ℂ →L[ℝ] ℂ)‖₊⁻¹ := by
    simp only [ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.coe_refl,
      ContinuousLinearMap.nnNorm_id, inv_one]
    have ht' : ‖t‖ * (C : ℝ) < 1 := by
      rw [Real.norm_eq_abs]
      linarith
    exact_mod_cast ht'
  let H : ℂ ≃ₜ ℂ := ApproximatesLinearOn.toHomeomorph (planePerturbation W t)
    (f' := ContinuousLinearEquiv.refl ℝ ℂ) (c := ‖t‖₊ * C) happ (Or.inr hsmall)
  have hH : (H : ℂ → ℂ) = planePerturbation W t := rfl
  have hder (z : ℂ) : HasFDerivAt (planePerturbation W t)
      (L + t • fderiv ℝ W z) z :=
    (hasFDerivAt_id z).add (((hW.differentiable (by simp)) z).hasFDerivAt.const_smul t)
  have hdet (z : ℂ) : 0 < (L + t • fderiv ℝ W z).det := by
    apply det_id_add_pos
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (norm_fderiv_le_of_lipschitz ℝ hC)
      (abs_nonneg t)).trans_lt ht
  let D (z : ℂ) : ℂ ≃L[ℝ] ℂ :=
    (L + t • fderiv ℝ W z).toContinuousLinearEquivOfDetNeZero (hdet z).ne'
  have hHD (z : ℂ) : HasFDerivAt H (D z : ℂ →L[ℝ] ℂ) z := by
    simpa only [hH, D, ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
      using hder z
  have hHC : ContDiff ℝ ∞ (H : ℂ → ℂ) := by
    rw [hH]
    exact contDiff_id.add (hW.const_smul t)
  let F : ℂ ≃ₘ[ℝ] ℂ :=
    { toEquiv := H.toEquiv
      contMDiff_toFun := hHC.contMDiff
      contMDiff_invFun := (H.contDiff_symm hHD hHC).contMDiff }
  refine ⟨F, hH, fun z => ?_⟩
  change 0 < realJacobian (planePerturbation W t) z
  unfold realJacobian
  rw [(hder z).fderiv]
  exact hdet z

/-- A compactly supported smooth field has a common interval of actual
positive smooth diffeomorphisms with the literal prescribed perturbation.
The total family is the identity outside that interval. -/
theorem exists_compact_plane_variation {W : ℂ → ℂ}
    (hW : ContDiff ℝ ∞ W) (hcompact : HasCompactSupport W) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ F : ℝ → (ℂ ≃ₘ[ℝ] ℂ),
      (∀ t, |t| < ε → (F t : ℂ → ℂ) = planePerturbation W t) ∧
      (∀ t z, 0 < realJacobian (F t) z) ∧
      (∀ t z, z ∉ tsupport W → F t z = z) := by
  classical
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hcompact hW (by simp)
  let ε : ℝ := 1 / (4 * ((C : ℝ) + 1))
  have hden : 0 < 4 * ((C : ℝ) + 1) := by positivity
  have hε : 0 < ε := div_pos zero_lt_one hden
  have htC (t : ℝ) (ht : |t| < ε) : |t| * (C : ℝ) < 1 / 2 := by
    have hh := (lt_div_iff₀ hden).mp ht
    nlinarith [abs_nonneg t]
  have hex (t : ℝ) (ht : |t| < ε) := exists_plane_diffeomorph hW hC t (htC t ht)
  let F (t : ℝ) : ℂ ≃ₘ[ℝ] ℂ :=
    if ht : |t| < ε then (hex t ht).choose else Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞
  have hF (t : ℝ) (ht : |t| < ε) :
      (F t : ℂ → ℂ) = planePerturbation W t := by
    simp only [F, dite_eq_left ht]
    exact (hex t ht).choose_spec.1
  refine ⟨ε, hε, F, hF, ?_, ?_⟩
  · intro t z
    by_cases ht : |t| < ε
    · simp only [F, dite_eq_left ht]
      exact (hex t ht).choose_spec.2 z
    · simp [F, ht, realJacobian]
  · intro t z hz
    by_cases ht : |t| < ε
    · rw [hF t ht]
      exact planePerturbation_eq_self W t hz
    · simp [F, ht]

end LowDimensionalTopology.Geometry.Teichmuller.OriginalVectorVariation
