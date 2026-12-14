/-
Adapted from xiaodaonaoyangyang-prog/takhtajan_teo_wp, commit
8f343944cb72613d5e5b76e23e6717ee06079637 (Apache-2.0),
TakhtajanTeo/Ch1/L613.lean. The elementary Wirtinger helpers retain their
original proofs. The right-hand-side differentiation proof takes the
holomorphic primitive and its proved third derivative explicitly.
-/
module

public import LowDimensionalTopology.External.TakhtajanTeo.Ch1.HalfPlaneVariation

/-! # Wirtinger derivatives of the normalized primitive expression -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open Complex Set MeasureTheory Metric Filter Topology
open scoped ENNReal ComplexConjugate Classical Real

namespace TakhtajanTeo
open LiZhongQC

theorem l613_dz_add {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dz (fun w => f w + g w) z = dz f z + dz g z ∧ dzbar (fun w => f w + g w) z = dzbar f z + dzbar g z := by
  constructor <;> simp only [dz, dzbar, fderiv_fun_add hf hg, add_apply] <;> ring

theorem l613_dz_const (c : ℂ) (z : ℂ) : dz (fun _ : ℂ => c) z = 0 ∧ dzbar (fun _ : ℂ => c) z = 0 := by
  constructor <;> simp [dz, dzbar]

theorem l613_wirt_hol {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    dz f z = deriv f z ∧ dzbar f z = 0 :=
  ⟨dz_eq_deriv hf, (cauchyRiemann_iff.1 hf).2⟩

theorem l613_wirt_conjhol {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    DifferentiableAt ℝ (fun w => conj (f w)) z ∧ dz (fun w => conj (f w)) z = 0 ∧
      dzbar (fun w => conj (f w)) z = conj (deriv f z) := by
  have hr := hf.restrictScalars ℝ
  refine ⟨Complex.conjCLE.toContinuousLinearMap.differentiableAt.comp z hr, ?_, ?_⟩
  · rw [dz_conj hr, (l613_wirt_hol hf).2, map_zero]
  · rw [dzbar_conj hr, (l613_wirt_hol hf).1]

theorem l613_wirt_p (z : ℂ) :
    DifferentiableAt ℝ (fun w : ℂ => w - conj w) z ∧ dz (fun w : ℂ => w - conj w) z = 1 ∧
      dzbar (fun w : ℂ => w - conj w) z = -1 := by
  have hid : DifferentiableAt ℝ (fun w : ℂ => w) z := differentiableAt_id
  have hc : DifferentiableAt ℝ (fun w : ℂ => conj w) z := Complex.conjCLE.toContinuousLinearMap.differentiableAt
  have hcf : fderiv ℝ (fun w : ℂ => conj w) z = Complex.conjCLE.toContinuousLinearMap :=
    Complex.conjCLE.toContinuousLinearMap.fderiv
  have hif : fderiv ℝ (fun w : ℂ => w) z = ContinuousLinearMap.id ℝ ℂ := fderiv_fun_id
  refine ⟨hid.sub hc, ?_, ?_⟩ <;>
  · simp only [dz, dzbar, fderiv_fun_sub hid hc, hcf, hif, sub_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_one, Complex.conj_I]
    ring_nf
    simp [Complex.I_sq]

theorem l613_wirt_u (z : ℂ) :
    DifferentiableAt ℝ (fun w : ℂ => (w - conj w) ^ 2 / 2) z ∧ dz (fun w : ℂ => (w - conj w) ^ 2 / 2) z = z - conj z ∧
      dzbar (fun w : ℂ => (w - conj w) ^ 2 / 2) z = -(z - conj z) := by
  obtain ⟨hpd, hp1, hp2⟩ := l613_wirt_p z
  have he : (fun w : ℂ => (w - conj w) ^ 2 / 2) =
      fun w => (fun _ : ℂ => (1 / 2 : ℂ)) w * ((w - conj w) * (w - conj w)) := by
    funext w; ring
  have hpp : DifferentiableAt ℝ (fun w : ℂ => (w - conj w) * (w - conj w)) z := hpd.mul hpd
  have hcd : DifferentiableAt ℝ (fun _ : ℂ => (1 / 2 : ℂ)) z := differentiableAt_const _
  rw [he]
  refine ⟨hcd.mul hpp, ?_, ?_⟩
  · rw [dz_mul hcd hpp, dz_mul hpd hpd, hp1, (l613_dz_const _ z).1]; ring
  · rw [dzbar_mul hcd hpp, dzbar_mul hpd hpd, hp2, (l613_dz_const _ z).2]; ring


/-- The Ahlfors primitive expression has the actual spatial Wirtinger derivatives. -/
theorem eichler_rhs_wirtinger {Φ φ μ : ℂ → ℂ}
    (hΦ : DifferentiableOn ℂ Φ upperHalf)
    (h3 : ∀ z ∈ upperHalf, deriv (deriv (deriv Φ)) z = φ z)
    (hμ : ∀ z ∈ upperHalf, μ z = (z - conj z) ^ 2 / 2 * conj (φ z)) :
    ContDiffOn ℝ 2 (fun z => (z - conj z) ^ 2 / 2 * conj (deriv (deriv Φ) z) +
        (z - conj z) * conj (deriv Φ z) + conj (Φ z)) upperHalf ∧
      ∀ z ∈ upperHalf,
        dzbar (fun z => (z - conj z) ^ 2 / 2 * conj (deriv (deriv Φ) z) +
          (z - conj z) * conj (deriv Φ z) + conj (Φ z)) z = μ z ∧
        dz (fun z => (z - conj z) ^ 2 / 2 * conj (deriv (deriv Φ) z) +
          (z - conj z) * conj (deriv Φ z) + conj (Φ z)) z =
          (z - conj z) * conj (deriv (deriv Φ) z) + conj (deriv Φ z) := by
  have hUo : IsOpen upperHalf := isOpen_upperHalf
  have hD1 : DifferentiableOn ℂ (deriv Φ) upperHalf := hΦ.deriv hUo
  have hD2 : DifferentiableOn ℂ (deriv (deriv Φ)) upperHalf := hD1.deriv hUo
  refine ⟨?_, fun z hz => ?_⟩
  · have hp : ContDiff ℝ 2 (fun w : ℂ => w - conj w) :=
      contDiff_id.sub Complex.conjCLE.toContinuousLinearMap.contDiff
    have hc : ∀ f : ℂ → ℂ, DifferentiableOn ℂ f upperHalf → ContDiffOn ℝ 2 (fun w => conj (f w)) upperHalf :=
      fun f hf => Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn
        ((hf.contDiffOn hUo).restrict_scalars ℝ)
    exact ((((hp.contDiffOn.pow 2).div_const 2).mul (hc _ hD2)).add (hp.contDiffOn.mul (hc _ hD1))).add (hc _ hΦ)
  have hat : ∀ f : ℂ → ℂ, DifferentiableOn ℂ f upperHalf → DifferentiableAt ℂ f z :=
    fun f hf => hf.differentiableAt (hUo.mem_nhds hz)
  obtain ⟨hC0d, hC0z, hC0b⟩ := l613_wirt_conjhol (hat _ hΦ)
  obtain ⟨hC1d, hC1z, hC1b⟩ := l613_wirt_conjhol (hat _ hD1)
  obtain ⟨hC2d, hC2z, hC2b⟩ := l613_wirt_conjhol (hat _ hD2)
  obtain ⟨hpd, hp1, hp2⟩ := l613_wirt_p z
  obtain ⟨hud, hu1, hu2⟩ := l613_wirt_u z
  have hA : DifferentiableAt ℝ (fun w => (w - conj w) ^ 2 / 2 * conj (deriv (deriv Φ) w)) z :=
    hud.mul hC2d
  have hB : DifferentiableAt ℝ (fun w => (w - conj w) * conj (deriv Φ w)) z := hpd.mul hC1d
  have hAB : DifferentiableAt ℝ (fun w => (w - conj w) ^ 2 / 2 * conj (deriv (deriv Φ) w) +
      (w - conj w) * conj (deriv Φ w)) z := hA.add hB
  -- `Φ''' = φ`
  have hthird := h3 z hz
  refine ⟨?_, ?_⟩
  · rw [(l613_dz_add hAB hC0d).2, (l613_dz_add hA hB).2, dzbar_mul hud hC2d, dzbar_mul hpd hC1d, hC0b, hC1b, hC2b,
      hu2, hp2, hthird, hμ z hz]
    ring
  · rw [(l613_dz_add hAB hC0d).1, (l613_dz_add hA hB).1, dz_mul hud hC2d, dz_mul hpd hC1d, hC0z, hC1z, hC2z,
      hu1, hp1]
    ring

end TakhtajanTeo
