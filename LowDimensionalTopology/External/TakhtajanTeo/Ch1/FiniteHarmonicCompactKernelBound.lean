/-
The bounded-weight/product-integral assembly is adapted from s8g_c_L1
(credited to 下属1) in TakhtajanTeo/Ch1/S8Gamma85.lean,
xiaodaonaoyangyang-prog/takhtajan_teo_wp, commit
8f343944cb72613d5e5b76e23e6717ee06079637 (Apache-2.0).
Here compact-domain pole separation and the actual local QC energy replace
the source's global D4 density estimate. The coefficient, normalized solution,
and full upper-half-plane inner integral are unchanged. No identification
with gGamma or parameter regularity of spatial derivatives is asserted.
-/
module

public import LowDimensionalTopology.External.TakhtajanTeo.Ch1.FiniteHarmonicSolutionInverse
public import LowDimensionalTopology.External.TakhtajanTeo.Ch1.FiniteHarmonicInnerKernelBound

@[expose] public section
noncomputable section
set_option autoImplicit false

open Complex Set MeasureTheory Filter Metric Topology
open scoped ENNReal NNReal ComplexConjugate BigOperators Real

namespace TakhtajanTeo
open LiZhongQC

/-- A compact outer set inside the upper half-plane gives a uniform finite
double-kernel L1 bound on every smaller closed parameter ball. The inner
variable still ranges over the entire upper half-plane. -/
theorem finiteHarmonicComplexCoefficient_compact_kernel_bound {d : ℕ}
    (a φ : Fin d → ℂ → ℂ) (ha : ∀ i, IsHarmonicU (a i) (φ i)) :
    ∃ r : ℝ, 0 < r ∧ ∀ F : Set ℂ, IsCompact F → F ⊆ upperHalf →
      ∀ ρ : ℝ, ρ < r → ∃ B : ℝ≥0∞, B < ∞ ∧
        ∀ Q ∈ closedBall (0 : (Fin d → ℂ) × (Fin d → ℂ)) ρ,
          let W := normalizedSolution (finiteHarmonicComplexCoefficient a Q)
          ∫⁻ x in F ×ˢ upperHalf,
            ‖dz W x.2 * dz W (conj x.1) / (W x.2 - W (conj x.1)) ^ 2‖ₑ ^ 2 ≤ B := by
  choose C hC0 hC using fun i => harmonicU_bounded (ha i)
  have hM : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ => hC0 i
  obtain ⟨rE, hrE, henergy⟩ := finiteHarmonicComplexCoefficient_solution_energy_bound a φ ha
  obtain ⟨rK, hrK, k, hk0, hk1, hinner⟩ :=
    finiteHarmonicComplexCoefficient_inner_kernel_bound_ae a φ ha
  let r := min (1 / ((∑ i, C i) + 1)) (min rE rK)
  have hr : 0 < r := lt_min (by positivity) (lt_min hrE hrK)
  refine ⟨r, hr, ?_⟩
  intro F hF hFU ρ hρ
  have hρC : ρ < 1 / ((∑ i, C i) + 1) := hρ.trans_le (min_le_left _ _)
  have hρE : ρ < rE := hρ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hρK : ρ ≤ rK := hρ.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨δ, hδ, hsep⟩ :=
    finiteHarmonicComplexCoefficient_uniform_pole_separation a φ ha C hC0 hC hF hFU hρC
  obtain ⟨E, hEfin, hE⟩ := henergy (conj '' F) (hF.image Complex.continuous_conj) ρ hρE
  let c : ℝ≥0∞ := ENNReal.ofReal ((1 - k ^ 2)⁻¹) ^ 2 * ENNReal.ofReal (π / δ ^ 2)
  have hcfin : c ≠ ∞ := by dsimp [c]; finiteness
  refine ⟨c * E, ENNReal.mul_lt_top hcfin.lt_top hEfin, ?_⟩
  intro Q hQ
  let W := normalizedSolution (finiteHarmonicComplexCoefficient a Q)
  have hE' : ∫⁻ s in F, ‖dz W (conj s)‖ₑ ^ 2 ≤ E := by
    rw [gzE_conj_measurePreserving.setLIntegral_comp_emb
      Complex.conjLIE.toHomeomorph.measurableEmbedding (fun z => ‖dz W z‖ₑ ^ 2) F]
    simpa only [ENNReal.rpow_two] using hE Q hQ
  have hi := ae_restrict_of_ae_restrict_of_subset hFU
    (hinner Q (closedBall_subset_closedBall hρK hQ))
  have hrow : ∀ᵐ s ∂(volume.restrict F),
      (∫⁻ τ in upperHalf, ‖dz W τ * dz W (conj s) / (W τ - W (conj s)) ^ 2‖ₑ ^ 2) ≤
        c * ‖dz W (conj s)‖ₑ ^ 2 := by
    filter_upwards [hi, ae_restrict_mem hF.isClosed.measurableSet] with s hs hsF
    have hδd := hsep Q hQ s hsF
    have hsq : δ ^ 2 ≤ infDist (W (conj s)) (W '' {u : ℂ | u.im < 0})ᶜ ^ 2 :=
      pow_le_pow_left₀ hδ.le hδd 2
    have hpole : ENNReal.ofReal
        (π / infDist (W (conj s)) (W '' {u : ℂ | u.im < 0})ᶜ ^ 2) ≤
        ENNReal.ofReal (π / δ ^ 2) :=
      ENNReal.ofReal_le_ofReal
        (div_le_div_of_nonneg_left Real.pi_pos.le (sq_pos_of_pos hδ) hsq)
    have hJ : ENNReal.ofReal (jacobian W (conj s)) ≤ ‖dz W (conj s)‖ₑ ^ 2 := by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (sub_le_self _ (sq_nonneg _))
    refine hs.2.trans ?_
    calc
      _ ≤ ENNReal.ofReal ((1 - k ^ 2)⁻¹) ^ 2 * ‖dz W (conj s)‖ₑ ^ 2 *
          ENNReal.ofReal (π / δ ^ 2) :=
        mul_le_mul' (mul_le_mul_right hJ _) hpole
      _ = c * ‖dz W (conj s)‖ₑ ^ 2 := by dsimp [c]; ac_rfl
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  refine (lintegral_prod_le _).trans ?_
  calc
    _ ≤ ∫⁻ s in F, c * ‖dz W (conj s)‖ₑ ^ 2 := lintegral_mono_ae hrow
    _ = c * ∫⁻ s in F, ‖dz W (conj s)‖ₑ ^ 2 := lintegral_const_mul' _ _ hcfin
    _ ≤ c * E := mul_le_mul_right hE' c

/-- The same compact-domain bound includes the source's bounded outer and
inner coefficients. It requires no automorphy for independent complex parameters. -/
theorem finiteHarmonicComplexCoefficient_compact_weighted_kernel_bound {d : ℕ}
    (a φ : Fin d → ℂ → ℂ) (ha : ∀ i, IsHarmonicU (a i) (φ i)) :
    ∃ r : ℝ, 0 < r ∧ ∀ F : Set ℂ, IsCompact F → F ⊆ upperHalf →
      ∀ ρ : ℝ, ρ < r → ∀ A B : ℂ → ℂ, ∀ CA CB : ℝ,
        (∀ s ∈ F, ‖A s‖ ≤ CA) → (∀ τ ∈ upperHalf, ‖B τ‖ ≤ CB) →
        ∃ M : ℝ≥0∞, M < ∞ ∧
          ∀ Q ∈ closedBall (0 : (Fin d → ℂ) × (Fin d → ℂ)) ρ,
            let W := normalizedSolution (finiteHarmonicComplexCoefficient a Q)
            ∫⁻ x in F ×ˢ upperHalf,
              ‖A x.1 * (B x.2 *
                (dz W x.2 * dz W (conj x.1) / (W x.2 - W (conj x.1)) ^ 2) ^ 2)‖ₑ ≤ M := by
  obtain ⟨r, hr, hbound⟩ := finiteHarmonicComplexCoefficient_compact_kernel_bound a φ ha
  refine ⟨r, hr, ?_⟩
  intro F hF hFU ρ hρ A B CA CB hA hB
  obtain ⟨M, hMfin, hM⟩ := hbound F hF hFU ρ hρ
  let c := ENNReal.ofReal (max CA 0 * max CB 0)
  refine ⟨c * M, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hMfin, ?_⟩
  intro Q hQ
  let W := normalizedSolution (finiteHarmonicComplexCoefficient a Q)
  have hpt : ∀ x ∈ F ×ˢ upperHalf,
      ‖A x.1 * (B x.2 *
        (dz W x.2 * dz W (conj x.1) / (W x.2 - W (conj x.1)) ^ 2) ^ 2)‖ₑ ≤
      c * ‖dz W x.2 * dz W (conj x.1) / (W x.2 - W (conj x.1)) ^ 2‖ₑ ^ 2 := by
    rintro ⟨s, τ⟩ ⟨hs, hτ⟩
    rw [eNorm_mul, eNorm_mul, eNorm_pow, ← mul_assoc]
    dsimp only [c]
    rw [ENNReal.ofReal_mul (by positivity)]
    gcongr
    · rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal ((hA s hs).trans (le_max_left _ _))
    · rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal ((hB τ hτ).trans (le_max_left _ _))
  calc
    _ ≤ ∫⁻ x in F ×ˢ upperHalf,
        c * ‖dz W x.2 * dz W (conj x.1) / (W x.2 - W (conj x.1)) ^ 2‖ₑ ^ 2 :=
      lintegral_mono_ae ((ae_restrict_mem
        (hF.isClosed.measurableSet.prod isOpen_upperHalf.measurableSet)).mono fun x hx => hpt x hx)
    _ = c * ∫⁻ x in F ×ˢ upperHalf,
        ‖dz W x.2 * dz W (conj x.1) / (W x.2 - W (conj x.1)) ^ 2‖ₑ ^ 2 :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ c * M := mul_le_mul_right (hM Q hQ) c

end TakhtajanTeo
