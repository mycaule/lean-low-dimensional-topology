/-
Selected normalization definitions and reflection proof from
xiaodaonaoyangyang-prog/takhtajan_teo_wp, commit
8f343944cb72613d5e5b76e23e6717ee06079637,
TakhtajanTeo/Basic.lean, TakhtajanTeo/Ch1/S8_FiniteDimensional.lean and
TakhtajanTeo/Ch1/S1_1_TeichmullerTheory.lean. Apache-2.0.
The normalized disc definitions are retained; the reflection proof is specialized
to the disc extension and reuses the target's k24 projective QC interfaces.
-/
module

public import LowDimensionalTopology.External.TakhtajanTeo.Ch1.DiscHarmonic
public import LowDimensionalTopology.External.LiZhongQC.Ch06.S24_QuasiFuchsian
public import LowDimensionalTopology.External.LiZhongQC.Ch10.S33_BersEmbedding
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

open Complex Set MeasureTheory Filter Topology Metric
open scoped ENNReal ComplexConjugate Classical

namespace TakhtajanTeo
open LiZhongQC

/-- Reflection in the unit circle. -/
def refl (z : ℂ) : ℂ := (conj z)⁻¹

/-- Reflection extension of a disc Beltrami differential. -/
def extD (κ : ℂ → ℂ) (z : ℂ) : ℂ :=
  if ‖z‖ < 1 then κ z else if 1 < ‖z‖ then conj (κ (refl z)) * z ^ 2 / conj z ^ 2 else 0

/-- The source plane normalization fixes zero, one and infinity. -/
def IsNormalizedFix (m : ℂ → ℂ) (w : ℂ → ℂ) : Prop :=
  IsQuasiconformal w univ ∧ w '' univ = univ ∧ w 0 = 0 ∧ w 1 = 1 ∧
    ∀ᵐ z, complexDilatation w z = m z

/-- The actual normalized plane solution of the reflected disc coefficient. -/
def wD (κ : ℂ → ℂ) : ℂ → ℂ :=
  if h : ∃ w, IsNormalizedFix (extD κ) w then h.choose else id

private theorem refl_involutive : Function.Involutive refl := by
  intro z
  simp [refl]

private theorem norm_refl (z : ℂ) : ‖refl z‖ = ‖z‖⁻¹ := by
  simp [refl]

private theorem discExtension_refl_symm (κ : ℂ → ℂ) {z : ℂ}
    (h1 : ‖z‖ ≠ 1) (h0 : z ≠ 0) :
    conj (extD κ (refl z)) * z ^ 2 / conj z ^ 2 = extD κ z := by
  have hcz : conj z ≠ 0 := (map_ne_zero conj).mpr h0
  rcases lt_or_gt_of_ne h1 with hlt | hgt
  · have hr : 1 < ‖refl z‖ := by
      rw [norm_refl]
      exact (one_lt_inv₀ (norm_pos_iff.mpr h0)).mpr hlt
    have hnr : ¬ ‖refl z‖ < 1 := not_lt.mpr hr.le
    simp only [extD, ite_eq_left hlt, ite_eq_right hnr, ite_eq_left hr, refl_involutive z]
    simp only [refl, map_div₀, map_mul, map_pow, map_inv₀, Complex.conj_conj]
    field_simp
  · have hr : ‖refl z‖ < 1 := by
      rw [norm_refl]
      exact inv_lt_one_of_one_lt₀ hgt
    simp only [extD, ite_eq_left hr, ite_eq_right (not_lt.mpr hgt.le), ite_eq_left hgt]

theorem discNormalized_refl_comm {κ : ℂ → ℂ} {W : ℂ → ℂ} (hW : IsNormalizedFix (extD κ) W)
    (z : ℂ) : W (refl z) = refl (W z) := by
  obtain ⟨⟨K, hK⟩, hs, h0, h1, hd⟩ := hW
  set f₁ : ℂ → ℂ := fun w => conj (W (conj w)) with hf₁
  have hf₁K : IsKQC f₁ univ K := by
    have h := abR_x_isKQC_conj hK
    rwa [preimage_univ] at h
  have hf₁s : f₁ '' univ = univ := by
    refine eq_univ_of_forall fun w => ?_
    have hw : conj w ∈ W '' univ := by
      rw [hs]
      exact mem_univ _
    obtain ⟨v, -, hv⟩ := hw
    exact ⟨conj v, mem_univ _, by simp only [hf₁, Complex.conj_conj, hv]⟩
  have hf₁0 : f₁ 0 = 0 := by simp [hf₁, h0]
  have hf₁1 : f₁ 1 = 1 := by simp [hf₁, h1]
  have hf₁i : Function.Injective f₁ := fun a b hab =>
    hf₁K.2.2.1.2.1 (mem_univ a) (mem_univ b) hab
  have hf₁c : Continuous f₁ := continuousOn_univ.1 hf₁K.2.2.1.1
  have hGh := k24_m1_isHomeomorphOnto hf₁K hf₁s 0 1 0 one_ne_zero
  have hGK0 := k24_m1_isKQC hf₁K 0 1 0 one_ne_zero
  set G : ℂ → ℂ := fun z => (f₁ (0 + 1 * (z + 0)⁻¹) - f₁ 0)⁻¹ with hG
  have hGK : IsKQC G univ K := b4_isKQC_univ_of_punctured hGh hGK0
  have hGs : G '' univ = univ := hGh.2.2.1
  have hG0 : G 0 = 0 := by simp [hG, hf₁0]
  have hG1 : G 1 = 1 := by simp [hG, hf₁1, hf₁0]
  have heq : G = (fun w : ℂ => w⁻¹) ∘ (f₁ ∘ fun w : ℂ => w⁻¹) := by
    funext w
    simp [hG, hf₁0]
  have hinvd : ∀ x : ℂ, x ≠ 0 → DifferentiableAt ℂ (fun w : ℂ => w⁻¹) x :=
    fun x hx => differentiableAt_inv hx
  have hGd : ∀ᵐ z, complexDilatation G z = extD κ z := by
    have hrefl : ∀ᵐ z, complexDilatation W (refl z) = extD κ (refl z) := abT_ae_conj_inv hd
    have hcirc : ∀ᵐ z : ℂ, ‖z‖ ≠ 1 := by
      have hnull : volume (sphere (0 : ℂ) 1) = 0 := Measure.addHaar_sphere volume 0 1
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with z hz
      exact fun h => hz (by simpa using h)
    filter_upwards [hrefl, hcirc, compl_mem_ae_iff.mpr (measure_singleton (0 : ℂ))] with z hz h1' h0'
    have h0'' : z ≠ 0 := h0'
    have hgz : f₁ z⁻¹ ≠ 0 := by
      intro h
      exact inv_ne_zero h0'' (hf₁i (h.trans hf₁0.symm))
    have hc1 : complexDilatation G z = complexDilatation (f₁ ∘ fun w : ℂ => w⁻¹) z := by
      rw [heq]
      exact s23_dilatation_comp_left (g := f₁ ∘ fun w : ℂ => w⁻¹) (h := fun w : ℂ => w⁻¹)
        (k := fun w : ℂ => w⁻¹) (hf₁c.continuousAt.comp (continuousAt_inv₀ h0''))
        (hinvd _ hgz) (hinvd _ (inv_ne_zero hgz)) (Eventually.of_forall inv_inv)
    have hc2 : complexDilatation (f₁ ∘ fun w : ℂ => w⁻¹) z =
        complexDilatation f₁ z⁻¹ * (conj (deriv (fun w : ℂ => w⁻¹) z) / deriv (fun w : ℂ => w⁻¹) z) :=
      s23_dilatation_comp_right (g := f₁) (T := fun w : ℂ => w⁻¹) (S := fun w : ℂ => w⁻¹)
        (hinvd z h0'') (hinvd _ (inv_ne_zero h0'')) (Eventually.of_forall inv_inv)
        (Eventually.of_forall inv_inv)
    have hc3 : complexDilatation f₁ z⁻¹ = conj (extD κ (refl z)) := by
      have := bg_dilatation_conj W z⁻¹
      rw [← hz]
      simpa [hf₁, refl] using this
    rw [hc1, hc2, hc3, deriv_inv, ← discExtension_refl_symm κ h1' h0'']
    simp only [map_neg, map_inv₀, map_pow]
    field_simp
  have hGW : G = W := by
    refine thm13_5_uniqueness_plane ⟨K, hGK⟩ ⟨K, hK⟩ hGs hs ?_ hG0 hG1 h0 h1
    filter_upwards [hGd, hd] with z a b
    exact a.trans b.symm
  have hz' : W z = refl (W (refl z)) := by
    have h := congrFun hGW z
    simp only [hG, hf₁0, sub_zero, zero_add, one_mul, add_zero] at h
    rw [← h]
    simp [hf₁, refl]
  rw [hz']
  exact (refl_involutive _).symm

theorem discNormalized_injective {κ : ℂ → ℂ} {W : ℂ → ℂ} (hW : IsNormalizedFix (extD κ) W) :
    Function.Injective W := by
  obtain ⟨⟨K, hK⟩, -⟩ := hW
  exact fun _ _ he => hK.2.2.1.2.1 (mem_univ _) (mem_univ _) he

theorem discNormalized_continuous {κ : ℂ → ℂ} {W : ℂ → ℂ} (hW : IsNormalizedFix (extD κ) W) :
    Continuous W := by
  obtain ⟨⟨K, hK⟩, -⟩ := hW
  exact continuousOn_univ.1 hK.2.2.1.1

theorem discNormalized_ne_zero {κ : ℂ → ℂ} {W : ℂ → ℂ} (hW : IsNormalizedFix (extD κ) W)
    {z : ℂ} (hz : z ≠ 0) : W z ≠ 0 := by
  intro h
  exact hz (discNormalized_injective hW (h.trans hW.2.2.1.symm))

/-- `W` maps the unit circle into itself. -/
theorem discNormalized_circle {κ : ℂ → ℂ} {W : ℂ → ℂ} (hW : IsNormalizedFix (extD κ) W)
    {z : ℂ} (hz : ‖z‖ = 1) : ‖W z‖ = 1 := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  have hrz : refl z = z := abR_t_inv_conj_of_norm_one hz
  have h := discNormalized_refl_comm hW z
  rw [hrz] at h
  have hw0 : W z ≠ 0 := discNormalized_ne_zero hW hz0
  have hcw : conj (W z) ≠ 0 := (map_ne_zero conj).mpr hw0
  have h1 : W z * conj (W z) = 1 := by
    have h' : W z = (conj (W z))⁻¹ := h
    nth_rewrite 1 [h']
    exact inv_mul_cancel₀ hcw
  rw [Complex.mul_conj'] at h1
  have h2 : ‖W z‖ ^ 2 = 1 := by exact_mod_cast h1
  have h3 := norm_nonneg (W z)
  nlinarith

/-- A point is on the unit circle iff its image is. -/
theorem discNormalized_circle_iff {κ : ℂ → ℂ} {W : ℂ → ℂ} (hW : IsNormalizedFix (extD κ) W)
    {z : ℂ} (hz : ‖W z‖ = 1) : ‖z‖ = 1 := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [hW.2.2.1, norm_zero] at hz
    exact zero_ne_one hz
  have hrw : refl (W z) = W z := abR_t_inv_conj_of_norm_one hz
  have h := discNormalized_refl_comm hW z
  rw [hrw] at h
  have h' : refl z = z := discNormalized_injective hW h
  have hn : ‖z‖⁻¹ = ‖z‖ := by
    have := congrArg norm h'
    rwa [norm_refl] at this
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have : ‖z‖ ^ 2 = 1 := by
    field_simp at hn
    linarith
  nlinarith

/-- `W` maps the unit disk into itself. -/
theorem discNormalized_disc {κ : ℂ → ℂ} {W : ℂ → ℂ} (hW : IsNormalizedFix (extD κ) W)
    {z : ℂ} (hz : ‖z‖ < 1) : ‖W z‖ < 1 := by
  by_contra hge
  push Not at hge
  have hconn : IsPreconnected (ball (0 : ℂ) 1) := (convex_ball (0 : ℂ) 1).isPreconnected
  have hcont : ContinuousOn (fun y => ‖W y‖) (ball (0 : ℂ) 1) :=
    (discNormalized_continuous hW).norm.continuousOn
  have hz' : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hz
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hmem : (1 : ℝ) ∈ Icc ‖W 0‖ ‖W z‖ := by
    refine ⟨?_, hge⟩
    rw [hW.2.2.1, norm_zero]
    exact zero_le_one
  obtain ⟨y, hy, hyW⟩ := hconn.intermediate_value h0 hz' hcont hmem
  have := discNormalized_circle_iff hW hyW
  have hy' := mem_ball_zero_iff.mp hy
  linarith

/-- `W` maps the exterior of the unit disk into itself. -/
theorem discNormalized_exterior {κ : ℂ → ℂ} {W : ℂ → ℂ} (hW : IsNormalizedFix (extD κ) W)
    {z : ℂ} (hz : 1 < ‖z‖) : 1 < ‖W z‖ := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hr : ‖refl z‖ < 1 := by
    rw [norm_refl]
    exact inv_lt_one_of_one_lt₀ hz
  have h1 := discNormalized_disc hW hr
  rw [discNormalized_refl_comm hW z, norm_refl] at h1
  have hw0 : 0 < ‖W z‖ := norm_pos_iff.mpr (discNormalized_ne_zero hW hz0)
  by_contra hle
  push Not at hle
  have := one_le_inv₀ hw0 |>.mpr hle
  linarith

private theorem aestronglyMeasurable_refl {f : ℂ → ℂ}
    (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (fun z => f (refl z)) volume := by
  have hr : Measurable refl := measurable_inv.comp Complex.continuous_conj.measurable
  have hm : AEStronglyMeasurable (hf.mk f ∘ refl) volume :=
    (hf.stronglyMeasurable_mk.comp_measurable hr).aestronglyMeasurable
  apply hm.congr
  filter_upwards [abT_ae_conj_inv hf.ae_eq_mk] with z hz
  exact hz.symm

/-- Reflection preserves the actual measurable subunit coefficient bound. -/
theorem extD_isBeltramiCoeff {κ : ℂ → ℂ} {k : ℝ} (hk0 : 0 ≤ k)
    (hκ : IsBeltramiCoeff κ unitDisc k) : IsBeltramiCoeff (extD κ) univ k := by
  let g := unitDisc.indicator κ
  have hD : MeasurableSet unitDisc := isOpen_ball.measurableSet
  have hE : MeasurableSet unitDiscExterior := (isOpen_lt continuous_const continuous_norm).measurableSet
  have hg : AEStronglyMeasurable g volume :=
    (aestronglyMeasurable_indicator_iff hD).mpr hκ.1
  have hr : AEStronglyMeasurable (fun z => conj (g (refl z)) * z ^ 2 / conj z ^ 2) volume :=
    ((Complex.continuous_conj.comp_aestronglyMeasurable (aestronglyMeasurable_refl hg)).mul
      (measurable_id.pow_const 2).aestronglyMeasurable).div₀
        ((Complex.continuous_conj.measurable.pow_const 2).aestronglyMeasurable)
  have heq : extD κ = g + unitDiscExterior.indicator
      (fun z => conj (g (refl z)) * z ^ 2 / conj z ^ 2) := by
    funext z
    by_cases hzD : ‖z‖ < 1
    · have hzE : ¬ 1 < ‖z‖ := not_lt.mpr hzD.le
      simp [extD, g, unitDisc, unitDiscExterior, hzD, hzE]
    · by_cases hzE : 1 < ‖z‖
      · have hrD : refl z ∈ unitDisc := by
          rw [LiZhongQC.unitDisc, mem_ball_zero_iff, norm_refl]
          exact inv_lt_one_of_one_lt₀ hzE
        simp [extD, g, unitDiscExterior, hzD, hzE, hrD,
          show z ∉ unitDisc from fun hz => hzD (mem_ball_zero_iff.mp hz)]
      · simp [extD, g, unitDisc, unitDiscExterior, hzD, hzE]
  have hm : AEStronglyMeasurable (extD κ) volume := by
    rw [heq]
    exact hg.add (hr.indicator hE)
  refine ⟨by simpa only [Measure.restrict_univ] using hm, ?_⟩
  rw [Measure.restrict_univ]
  have hb : ∀ᵐ z : ℂ, z ∈ unitDisc → ‖κ z‖ ≤ k :=
    (ae_restrict_iff' hD).mp hκ.2
  filter_upwards [hb, abT_ae_conj_inv hb] with z hz hrz
  by_cases hzD : ‖z‖ < 1
  · simpa only [extD, ite_eq_left hzD] using hz (mem_ball_zero_iff.mpr hzD)
  · by_cases hzE : 1 < ‖z‖
    · have hz0 : z ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one hzE)
      have hrD : refl z ∈ unitDisc := by
        rw [LiZhongQC.unitDisc, mem_ball_zero_iff, norm_refl]
        exact inv_lt_one_of_one_lt₀ hzE
      rw [extD, ite_eq_right hzD, ite_eq_left hzE, norm_div, norm_mul, Complex.norm_conj,
        norm_pow, norm_pow, Complex.norm_conj, mul_div_assoc,
        div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz0)), mul_one]
      exact hrz hrD
    · simpa only [extD, ite_eq_right hzD, ite_eq_right hzE, norm_zero] using hk0

/-- The source's selected map has its original plane normalization and coefficient. -/
theorem wD_spec {κ : ℂ → ℂ} {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hκ : IsBeltramiCoeff κ unitDisc k) : IsNormalizedFix (extD κ) (wD κ) := by
  have hex : ∃ W, IsNormalizedFix (extD κ) W :=
    (thm13_7_normalized_existence hk0 hk1 (extD_isBeltramiCoeff hk0 hκ)).imp
      (fun _ h => h.1)
  unfold wD
  rw [dite_eq_left hex]
  exact hex.choose_spec

/-- The source's selected normalized plane map is a self-map of the whole disc. -/
theorem wD_image_disc {κ : ℂ → ℂ} {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hκ : IsBeltramiCoeff κ unitDisc k) : wD κ '' unitDisc = unitDisc := by
  have hW := wD_spec hk0 hk1 hκ
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact mem_ball_zero_iff.mpr (discNormalized_disc hW (mem_ball_zero_iff.mp hx))
  · intro hy
    have hy' : y ∈ wD κ '' univ := by rw [hW.2.1]; trivial
    obtain ⟨x, _, rfl⟩ := hy'
    refine ⟨x, ?_, rfl⟩
    by_contra hx
    have hx' : 1 ≤ ‖x‖ := by
      by_contra h
      exact hx (mem_ball_zero_iff.mpr (lt_of_not_ge h))
    have hy1 : ‖wD κ x‖ < 1 := mem_ball_zero_iff.mp hy
    rcases hx'.lt_or_eq with h | h
    · linarith [discNormalized_exterior hW h]
    · rw [discNormalized_circle hW h.symm] at hy1
      exact lt_irrefl 1 hy1

end TakhtajanTeo
