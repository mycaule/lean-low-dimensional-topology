module

public import LowDimensionalTopology.External.LiZhongQC.Ch02.S13_Representation
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Continuity of normalized plane solutions for the torus period argument

A uniform coefficient difference tending to zero makes the actual normalized
solutions converge at each point. The proof applies the existing normalized
quotient formula and first-variation estimate to that difference. These analytic
ingredients are due to Wu Xiaobin, as recorded in the imported module's
provenance; no torus period-coordinate theorem is assumed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter Topology MeasureTheory
open scoped ComplexConjugate

namespace LowDimensionalTopology.Geometry.Teichmuller.GenusOne

/-- Pointwise continuity of the genuine normalized plane solutions under a
uniformly small coefficient error and an eventual common subunit bound. -/
theorem normalizedSolution_tendsto_of_uniform_error
    {μ : ℕ → ℂ → ℂ} {μ₀ : ℂ → ℂ} {F : ℕ → ℂ → ℂ} {F₀ : ℂ → ℂ}
    (hF : ∀ n, LiZhongQC.IsNormalizedSolution (F n) (μ n))
    (hF₀ : LiZhongQC.IsNormalizedSolution F₀ μ₀)
    {k : ℝ} (hk₀ : 0 ≤ k) (hk : k < 1)
    (hμ₀ : ∀ z : ℂ, ‖μ₀ z‖ ≤ k)
    (hμ : ∀ᶠ n in atTop, ∀ z : ℂ, ‖μ n z‖ ≤ k)
    {error : ℕ → ℝ} (herr₀ : ∀ n, 0 ≤ error n)
    (herr : ∀ n z, ‖μ n z - μ₀ z‖ ≤ error n)
    (hlim : Tendsto error atTop (𝓝 0)) (z : ℂ) :
    Tendsto (fun n => F n z) atTop (𝓝 (F₀ z)) := by
  have hden : 0 < 1 - k ^ 2 := by nlinarith
  let ε : ℕ → ℝ := fun n => error n / (1 - k ^ 2) + 1 / ((n : ℝ) + 1)
  have hεpos (n : ℕ) : 0 < ε n :=
    add_pos_of_nonneg_of_pos (div_nonneg (herr₀ n) hden.le) (by positivity)
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε, zero_div, zero_add] using
      (hlim.div_const (1 - k ^ 2)).add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hmeas₀ : AEStronglyMeasurable μ₀ volume :=
    ((LiZhongQC.measurable_dzbar F₀).div
      (LiZhongQC.measurable_dz F₀)).aestronglyMeasurable.congr hF₀.2.2.2.2
  have hbc₀ : LiZhongQC.IsBeltramiCoeff μ₀ univ k := by
    rw [LiZhongQC.IsBeltramiCoeff, Measure.restrict_univ]
    exact ⟨hmeas₀, Eventually.of_forall hμ₀⟩
  let ν : ℕ → ℂ → ℂ := fun n => LiZhongQC.ahQuot (μ n) μ₀ F₀
  let G : ℕ → ℂ → ℂ := fun n => F n ∘ Function.invFunOn F₀ univ
  have hν : ∀ᶠ n in atTop,
      LiZhongQC.IsNormalizedSolution (G n) (ν n) ∧
        LiZhongQC.IsBeltramiCoeff (ν n) univ (ε n) := by
    filter_upwards [hμ] with n hn
    have hmeas : AEStronglyMeasurable (μ n) volume :=
      ((LiZhongQC.measurable_dzbar (F n)).div
        (LiZhongQC.measurable_dz (F n))).aestronglyMeasurable.congr (hF n).2.2.2.2
    have hbc : LiZhongQC.IsBeltramiCoeff (μ n) univ k := by
      rw [LiZhongQC.IsBeltramiCoeff, Measure.restrict_univ]
      exact ⟨hmeas, Eventually.of_forall hn⟩
    have hQ := LiZhongQC.ah_quotient hk₀ hk hbc hbc₀ (hF n) hF₀
    refine ⟨hQ.1, hQ.2.1, Eventually.of_forall fun w => ?_⟩
    have hb : ‖ν n w‖ ≤ error n / (1 - k ^ 2) :=
      LiZhongQC.ahT_frac_le hk₀ hk (hn _) (hμ₀ _)
        (LiZhongQC.ahT_norm_div_conj_le _) (herr n _)
    exact hb.trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨K, hK⟩ := hF₀.1
  have hleft : Function.invFunOn F₀ univ (F₀ z) = z :=
    hK.2.2.1.2.1.leftInvOn_invFunOn (mem_univ z)
  let C : ℝ := (1 / Real.pi) * ∫ ζ, ‖LiZhongQC.ahKer (F₀ z) ζ‖
  obtain ⟨δ, hδ, hvariation⟩ := LiZhongQC.ah_first_variation (F₀ z) 1 zero_lt_one
  have hsmall : ∀ᶠ n in atTop, ε n ≤ δ :=
    (hεlim.eventually (gt_mem_nhds hδ)).mono fun _ h => h.le
  have hbound : ∀ᶠ n in atTop, ‖F n z - F₀ z‖ ≤ (1 + C) * ε n := by
    filter_upwards [hν, hsmall] with n hn hsmalln
    have hv := hvariation (ν n) (G n) (ε n) (hεpos n) hsmalln hn.2 hn.1
    have hv' : ‖F n z - F₀ z - LiZhongQC.ahVar (ν n) (F₀ z)‖ ≤ ε n := by
      simpa only [G, Function.comp_apply, hleft, one_mul] using hv
    have hV : ‖LiZhongQC.ahVar (ν n) (F₀ z)‖ ≤ C * ε n :=
      LiZhongQC.ah_var_bound (F₀ z) hn.2
    calc
      ‖F n z - F₀ z‖ =
          ‖(F n z - F₀ z - LiZhongQC.ahVar (ν n) (F₀ z)) +
            LiZhongQC.ahVar (ν n) (F₀ z)‖ := by rw [sub_add_cancel]
      _ ≤ ‖F n z - F₀ z - LiZhongQC.ahVar (ν n) (F₀ z)‖ +
          ‖LiZhongQC.ahVar (ν n) (F₀ z)‖ := norm_add_le _ _
      _ ≤ ε n + C * ε n := add_le_add hv' hV
      _ = (1 + C) * ε n := by ring
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun n => norm_nonneg (F n z - F₀ z)) hbound
  simpa only [mul_zero] using hεlim.const_mul (1 + C)

end LowDimensionalTopology.Geometry.Teichmuller.GenusOne
