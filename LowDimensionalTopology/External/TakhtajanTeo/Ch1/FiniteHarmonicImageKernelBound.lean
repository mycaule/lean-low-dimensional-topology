/-
Selected proof r24_lintegral_outside from QuasidiskKernel.lean and the
image/pole step of S8Gamma85.s8g_c_inner, adapted from
xiaodaonaoyangyang-prog/takhtajan_teo_wp, commit
8f343944cb72613d5e5b76e23e6717ee06079637. Apache-2.0.
The finite-family consumer uses the same actual normalizedSolution.
No K3/D4 density estimate or uniform L1 bound is assumed or asserted.
-/
module

public import LowDimensionalTopology.External.TakhtajanTeo.Ch1.FiniteHarmonicComplexCoefficient
public import LowDimensionalTopology.External.LiZhongQC.Ch02.S11_IntegralOperators

@[expose] public section
noncomputable section
set_option autoImplicit false

open Complex Set MeasureTheory Metric Filter Topology
open scoped ENNReal NNReal ComplexConjugate Real

namespace TakhtajanTeo
open LiZhongQC

/-- The original inverse-fourth-power integral bound for a set staying at
distance at least R from its pole. No measurability assumption on S is needed. -/
theorem r24_lintegral_outside {z : ℂ} {R : ℝ} (hR : 0 < R) {S : Set ℂ}
    (hS : ∀ u ∈ S, R ≤ ‖u - z‖) :
    ∫⁻ u in S, (‖u - z‖₊ : ℝ≥0∞)⁻¹ ^ 4 ≤ ENNReal.ofReal (π / R ^ 2) := by
  have hsub : S ⊆ {u : ℂ | R < ‖u - z‖} ∪ sphere z R := by
    intro u hu
    rcases (hS u hu).lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr (by rw [mem_sphere, dist_eq_norm]; exact h.symm)
  have hker : ∀ u : ℂ, (‖u - z‖₊ : ℝ≥0∞)⁻¹ ^ 4 = ‖u - z‖ₑ ^ (-(4 : ℝ)) := by
    intro u
    rw [ENNReal.rpow_neg, ← ENNReal.inv_pow, eNorm_eq_nnNorm, ← ENNReal.rpow_natCast]
    norm_num
  calc
    _ ≤ ∫⁻ u in {u : ℂ | R < ‖u - z‖} ∪ sphere z R, (‖u - z‖₊ : ℝ≥0∞)⁻¹ ^ 4 :=
      lintegral_mono_set hsub
    _ ≤ (∫⁻ u in {u : ℂ | R < ‖u - z‖}, (‖u - z‖₊ : ℝ≥0∞)⁻¹ ^ 4) +
        ∫⁻ u in sphere z R, (‖u - z‖₊ : ℝ≥0∞)⁻¹ ^ 4 := lintegral_union_le _ _ _
    _ = ∫⁻ u in {u : ℂ | R < ‖u - z‖}, ‖u - z‖ₑ ^ (-(4 : ℝ)) := by
      rw [setLIntegral_measure_zero _ _ (Measure.addHaar_sphere volume z R), add_zero]
      simp_rw [hker]
    _ = ENNReal.ofReal (2 * π) * ENNReal.ofReal (-R ^ (2 - (4 : ℝ)) / (2 - 4)) :=
      lintegral_compl_ball_sub_enorm_rpow_neg (by norm_num) hR z
    _ = ENNReal.ofReal (π / R ^ 2) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [show (2 : ℝ) - 4 = -2 by norm_num, Real.rpow_neg hR.le]
      rw [show R ^ (2 : ℝ) = R ^ 2 by exact_mod_cast Real.rpow_natCast R 2]
      ring

/-- The actual QC image of the upper half-plane stays outside the disc
about the reflected image point determined by the lower image's complement.
This is the geometric integral step used by the source density argument. -/
theorem qc_reflected_image_kernel_bound {W : ℂ → ℂ} {K : ℝ}
    (hK : IsKQC W univ K) (hs : W '' univ = univ) {s : ℂ} (hsU : s ∈ upperHalf) :
    0 < infDist (W (conj s)) (W '' {u : ℂ | u.im < 0})ᶜ ∧
      (∫⁻ x in W '' upperHalf, (‖x - W (conj s)‖₊ : ℝ≥0∞)⁻¹ ^ 4) ≤
        ENNReal.ofReal (π / infDist (W (conj s)) (W '' {u : ℂ | u.im < 0})ᶜ ^ 2) := by
  obtain ⟨e, he⟩ := t1_homeomorph hK hs
  have hinj : Function.Injective W := by rw [← he]; exact e.injective
  have hLo : IsOpen {u : ℂ | u.im < 0} := isOpen_lt Complex.continuous_im continuous_const
  have hLimg : IsOpen (W '' {u : ℂ | u.im < 0}) := by rw [← he]; exact e.isOpenMap _ hLo
  have hne : (W '' {u : ℂ | u.im < 0})ᶜ.Nonempty := by
    refine ⟨W 0, ?_⟩
    rintro ⟨u, hu, heq⟩
    have hu0 : u = 0 := hinj heq
    rw [hu0] at hu
    exact lt_irrefl (0 : ℝ) hu
  have hcs : conj s ∈ {u : ℂ | u.im < 0} := by
    change (conj s).im < 0
    rw [Complex.conj_im]
    exact neg_neg_of_pos hsU
  have hd : 0 < infDist (W (conj s)) (W '' {u : ℂ | u.im < 0})ᶜ :=
    (hLimg.isClosed_compl.notMem_iff_infDist_pos (x := W (conj s)) hne).mp
      (fun h => h (mem_image_of_mem W hcs))
  refine ⟨hd, r24_lintegral_outside hd ?_⟩
  intro x hx
  have hxc : x ∈ (W '' {u : ℂ | u.im < 0})ᶜ := by
    rintro ⟨u, hu, rfl⟩
    obtain ⟨v, hv, heq⟩ := hx
    have hvu : v = u := hinj heq
    rw [hvu] at hv
    exact not_lt_of_ge (show 0 ≤ u.im from (show 0 < u.im from hv).le) hu
  rw [← dist_eq_norm, dist_comm]
  exact infDist_le_dist_of_mem hxc

/-- The same geometric pole estimate holds for the actual normalized
finite complexification on its proved parameter ball. No density-bound
hypothesis is introduced. -/
theorem finiteHarmonicComplexCoefficient_image_kernel_bound {d : ℕ}
    (a φ : Fin d → ℂ → ℂ) (ha : ∀ i, IsHarmonicU (a i) (φ i)) :
    ∃ r : ℝ, 0 < r ∧ ∀ Q : (Fin d → ℂ) × (Fin d → ℂ), ‖Q‖ < r → ∀ s ∈ upperHalf,
      let W := normalizedSolution (finiteHarmonicComplexCoefficient a Q)
      0 < infDist (W (conj s)) (W '' {u : ℂ | u.im < 0})ᶜ ∧
        (∫⁻ x in W '' upperHalf, (‖x - W (conj s)‖₊ : ℝ≥0∞)⁻¹ ^ 4) ≤
          ENNReal.ofReal (π / infDist (W (conj s)) (W '' {u : ℂ | u.im < 0})ᶜ ^ 2) := by
  obtain ⟨r, hr, hsol⟩ := finiteHarmonicComplexCoefficient_normalizedSolution a φ ha
  refine ⟨r, hr, ?_⟩
  intro Q hQ s hs
  obtain ⟨K, hK⟩ := (hsol Q hQ).1
  exact qc_reflected_image_kernel_bound hK (hsol Q hQ).2.1 hs

end TakhtajanTeo
