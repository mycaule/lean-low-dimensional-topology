/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularOriginalSeamRigidity
public import LowDimensionalTopology.Geometry.Hyperbolic.Metric.LineDistances

/-!
# Actual rigidity of the strict original annular quotient family

The three actual mirror distances recover the strict normalized parameters
`E,r,x`: the concentric distance fixes `E`, the actual signed circle pairings
fix `r`, and the positive center fixes `x`. Their signs are derived from the
original strict placement.

Equal complete original BV cuff lengths in the literal three peripheral words
therefore identify these parameters and produce an analytic, distance-preserving
homeomorphism of the unchanged original quotients. Actual covers, open/closed
cores, the original reflection and the three labelled whole cuff images are
preserved. This concerns the strict annular family only; arbitrary given
pants still require their own geometric normalization.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane ENNReal
namespace LowDimensionalTopology.Geometry.Hyperbolic
open Fuchsian Surfaces Mobius

/-- The actual signed Lorentz pairing of two original circle mirrors. -/
theorem HalfPlaneLine.circle_normalPairing_formula (c d s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    (HalfPlaneLine.circle c s hs).normalPairing (HalfPlaneLine.circle d t ht) =
      (s ^ 2 + t ^ 2 - (c - d) ^ 2) / (2 * s * t) := by
  simp only [HalfPlaneLine.normalPairing, HalfPlaneLine.incenterNormal,
    HalfPlaneLine.incenterOffset,
    LowDimensionalTopology.Geometry.Euclidean.complex_real_inner_coordinates]
  field_simp [hs.ne', ht.ne']
  ring

private theorem abs_normalPairing_eq_cosh_lineDist (L N : HalfPlaneLine) (hLN : L.HDisjoint N) :
    |L.normalPairing N| = Real.cosh (L.lineDist N) :=
  (halfPlane_inversiveProduct_eq_normal_product L N).symm.trans
    (halfPlane_inversiveProduct_eq_cosh_lineDist L N hLN)

/-- Strict original annular placement determines the two signed branches;
absolute inversive products cannot silently change their signs. -/
theorem annularCircle_signed_pairings (E r x : ℝ)
    (hE : 1 < E) (hr : 0 < r) (hin : 1 + r < x) (hout : x + r < E) :
    let C₀ := HalfPlaneLine.circle 0 1 zero_lt_one
    let C₁ := HalfPlaneLine.circle 0 E (zero_lt_one.trans hE)
    let C₂ := HalfPlaneLine.circle x r hr
    C₀.normalPairing C₂ = -Real.cosh (C₀.lineDist C₂) ∧
      C₁.normalPairing C₂ = Real.cosh (C₁.lineDist C₂) := by
  let C₀ := HalfPlaneLine.circle 0 1 zero_lt_one
  let C₁ := HalfPlaneLine.circle 0 E (zero_lt_one.trans hE)
  let C₂ := HalfPlaneLine.circle x r hr
  change C₀.normalPairing C₂ = -Real.cosh (C₀.lineDist C₂) ∧
    C₁.normalPairing C₂ = Real.cosh (C₁.lineDist C₂)
  have hx : 0 < x := (add_pos zero_lt_one hr).trans hin
  have hinner : (1 + r) ^ 2 < x ^ 2 :=
    (sq_lt_sq₀ (by positivity : 0 ≤ 1 + r) hx.le).mpr hin
  have houter : (x + r) ^ 2 < E ^ 2 :=
    (sq_lt_sq₀ (by positivity : 0 ≤ x + r) (zero_lt_one.trans hE).le).mpr hout
  have hneg : C₀.normalPairing C₂ < 0 := by
    rw [HalfPlaneLine.circle_normalPairing_formula]
    norm_num only [zero_sub, neg_sq, one_pow, mul_one]
    exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)
  have hpos : 0 < C₁.normalPairing C₂ := by
    rw [HalfPlaneLine.circle_normalPairing_formula]
    norm_num only [zero_sub, neg_sq]
    exact div_pos (by nlinarith [mul_pos hx hr]) (by positivity)
  obtain ⟨_h01, h02, h12⟩ := annularPairReflectionMirrors_hDisjoint E r x hE hr hin hout
  have he₀ := abs_normalPairing_eq_cosh_lineDist C₀ C₂ h02
  have he₁ := abs_normalPairing_eq_cosh_lineDist C₁ C₂ h12
  rw [abs_of_neg hneg] at he₀
  rw [abs_of_pos hpos] at he₁
  exact ⟨by linarith, he₁⟩

/-- The three actual mirror distances recover the strict original normalized
annular parameters, without a normalization or comparison-map certificate. -/
theorem annular_parameters_eq_of_mirror_distances
    (E r x F s y : ℝ)
    (hE : 1 < E) (hr : 0 < r) (hin : 1 + r < x) (hout : x + r < E)
    (hF : 1 < F) (hs : 0 < s) (hiny : 1 + s < y) (houty : y + s < F)
    (h01 : (HalfPlaneLine.circle 0 1 zero_lt_one).lineDist
        (HalfPlaneLine.circle 0 E (zero_lt_one.trans hE)) =
      (HalfPlaneLine.circle 0 1 zero_lt_one).lineDist
        (HalfPlaneLine.circle 0 F (zero_lt_one.trans hF)))
    (h02 : (HalfPlaneLine.circle 0 1 zero_lt_one).lineDist (HalfPlaneLine.circle x r hr) =
      (HalfPlaneLine.circle 0 1 zero_lt_one).lineDist (HalfPlaneLine.circle y s hs))
    (h12 : (HalfPlaneLine.circle 0 E (zero_lt_one.trans hE)).lineDist (HalfPlaneLine.circle x r hr) =
      (HalfPlaneLine.circle 0 F (zero_lt_one.trans hF)).lineDist (HalfPlaneLine.circle y s hs)) :
    E = F ∧ r = s ∧ x = y := by
  have hlog (a : ℝ) (ha : 1 < a) :
      (HalfPlaneLine.circle 0 1 zero_lt_one).lineDist
        (HalfPlaneLine.circle 0 a (zero_lt_one.trans ha)) = Real.log a := by
    rw [concentric_lineDist, one_div, Real.log_inv, abs_neg, abs_of_pos (Real.log_pos ha)]
  have hEF : E = F := Real.log_injOn_pos (zero_lt_one.trans hE) (zero_lt_one.trans hF)
    ((hlog E hE).symm.trans (h01.trans (hlog F hF)))
  subst F
  obtain ⟨he₀, he₁⟩ := annularCircle_signed_pairings E r x hE hr hin hout
  obtain ⟨hf₀, hf₁⟩ := annularCircle_signed_pairings E s y hF hs hiny houty
  have hpair₀ : (HalfPlaneLine.circle 0 1 zero_lt_one).normalPairing (HalfPlaneLine.circle x r hr) =
      (HalfPlaneLine.circle 0 1 zero_lt_one).normalPairing (HalfPlaneLine.circle y s hs) := by
    rw [he₀, hf₀, h02]
  have hpair₁ : (HalfPlaneLine.circle 0 E (zero_lt_one.trans hE)).normalPairing (HalfPlaneLine.circle x r hr) =
      (HalfPlaneLine.circle 0 E (zero_lt_one.trans hF)).normalPairing (HalfPlaneLine.circle y s hs) := by
    rw [he₁, hf₁, h12]
  rw [HalfPlaneLine.circle_normalPairing_formula, HalfPlaneLine.circle_normalPairing_formula] at hpair₀ hpair₁
  norm_num only [zero_sub, neg_sq, one_pow, mul_one] at hpair₀ hpair₁
  have hp₀ : (1 + r ^ 2 - x ^ 2) * s = (1 + s ^ 2 - y ^ 2) * r := by
    have hh := (div_eq_div_iff (by positivity : (2 : ℝ) * r ≠ 0)
      (by positivity : (2 : ℝ) * s ≠ 0)).mp hpair₀
    linarith
  have hp₁ : (E ^ 2 + r ^ 2 - x ^ 2) * s = (E ^ 2 + s ^ 2 - y ^ 2) * r := by
    have hh := (div_eq_div_iff (by positivity : (2 : ℝ) * E * r ≠ 0)
      (by positivity : (2 : ℝ) * E * s ≠ 0)).mp hpair₁
    have hE0 : E ≠ 0 := (zero_lt_one.trans hE).ne'
    apply mul_left_cancel₀ hE0
    nlinarith only [hh]
  have hfactor : (s - r) * (E ^ 2 - 1) = 0 := by
    linear_combination hp₁ - hp₀
  have hrs : r = s := (sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_right (by nlinarith))).symm
  subst s
  have hxy : x = y := by
    have hsq : x ^ 2 = y ^ 2 := by nlinarith only [hp₀, hr]
    exact (sq_eq_sq₀ (by linarith : 0 ≤ x) (by linarith : 0 ≤ y)).mp hsq
  exact ⟨rfl, rfl, hxy⟩

section OriginalCuffs
variable (E r x F s y : ℝ)
  (hE : 1 < E) (hr : 0 < r) (hin : 1 + r < x) (hout : x + r < E)
  (hF : 1 < F) (hs : 0 < s) (hiny : 1 + s < y) (houty : y + s < F)
local notation "D₁" => HalfPlaneFuchsianGroup.cayleyData
  (annularPairReflectionHalfPlaneData E r x hE hr hin hout)
local notation "D₂" => HalfPlaneFuchsianGroup.cayleyData
  (annularPairReflectionHalfPlaneData F s y hF hs hiny houty)
local notation "M₁" => threeBoundaryQuotientModel D₁
  (annularPairReflectionDiscGroup_noElliptic E r x hE hr hin hout)
local notation "M₂" => threeBoundaryQuotientModel D₂
  (annularPairReflectionDiscGroup_noElliptic F s y hF hs hiny houty)
local notation "S₁" => annularPairReflectionMirrors E r x (zero_lt_one.trans hE) hr
local notation "S₂" => annularPairReflectionMirrors F s y (zero_lt_one.trans hF) hs
local notation "A₁" => annularPeripheralMatrix E r x (zero_lt_one.trans hE) hr
local notation "A₂" => annularPeripheralMatrix F s y (zero_lt_one.trans hF) hs

/-- Equal literal full BV periods in the same three original word labels
recover both sets of actual strict annular parameters. -/
theorem annular_parameters_eq_of_original_cuff_lengths
    (q : Fin 3 → OriginalClosedGeodesic M₁) (p : Fin 3 → OriginalClosedGeodesic M₂)
    (hcovq : ∀ i, LiZhongQC.Covers (M₁).halfPlaneCover (A₁ i) (q i).toLoop)
    (hcovp : ∀ i, LiZhongQC.Covers (M₂).halfPlaneCover (A₂ i) (p i).toLoop)
    (hlength : ∀ i, (q i).length = (p i).length) : E = F ∧ r = s ∧ x = y := by
  have hT (i : Fin 3) : hTranslationLength (hSLIsometry (A₁ i)) =
      hTranslationLength (hSLIsometry (A₂ i)) := by
    rw [← (annularOriginalCuff_length_of_covers E r x hE hr hin hout i (q i) (hcovq i)).2,
      ← (annularOriginalCuff_length_of_covers F s y hF hs hiny houty i (p i) (hcovp i)).2,
      hlength i]
  have h01 : (S₁ 0).lineDist (S₁ 1) = (S₂ 0).lineDist (S₂ 1) := by
    have hh := hT 0
    rw [annularPeripheralMatrix_translationLength_eq E r x hE hr hin hout 0,
      annularPeripheralMatrix_translationLength_eq F s y hF hs hiny houty 0] at hh
    change 2 * (S₁ 1).lineDist (S₁ 0) = 2 * (S₂ 1).lineDist (S₂ 0) at hh
    rw [(S₁ 1).lineDist_comm (S₁ 0), (S₂ 1).lineDist_comm (S₂ 0)] at hh
    linarith
  have h02 : (S₁ 0).lineDist (S₁ 2) = (S₂ 0).lineDist (S₂ 2) := by
    have hh := hT 1
    rw [annularPeripheralMatrix_translationLength_eq E r x hE hr hin hout 1,
      annularPeripheralMatrix_translationLength_eq F s y hF hs hiny houty 1] at hh
    change 2 * (S₁ 0).lineDist (S₁ 2) = 2 * (S₂ 0).lineDist (S₂ 2) at hh
    linarith
  have h12 : (S₁ 1).lineDist (S₁ 2) = (S₂ 1).lineDist (S₂ 2) := by
    have hh := hT 2
    rw [annularPeripheralMatrix_translationLength_eq E r x hE hr hin hout 2,
      annularPeripheralMatrix_translationLength_eq F s y hF hs hiny houty 2] at hh
    change 2 * (S₁ 2).lineDist (S₁ 1) = 2 * (S₂ 2).lineDist (S₂ 1) at hh
    rw [(S₁ 2).lineDist_comm (S₁ 1), (S₂ 2).lineDist_comm (S₂ 1)] at hh
    linarith
  exact annular_parameters_eq_of_mirror_distances E r x F s y hE hr hin hout hF hs hiny houty h01 h02 h12

/-- Two actual original curves covered by the same raw peripheral word have
the same complete trace; no compactness or original speed premise is added. -/
theorem annularOriginalCuffs_range_eq_of_same_covering_word
    (i : Fin 3) (q p : OriginalClosedGeodesic M₁)
    (hcovq : LiZhongQC.Covers (M₁).halfPlaneCover (A₁ i) q.toLoop)
    (hcovp : LiZhongQC.Covers (M₁).halfPlaneCover (A₁ i) p.toLoop) : range q.curve = range p.curve := by
  have hAH := annularPeripheralMatrix_hyperbolic E r x hE hr hin hout i
  have hA : realSLMobius (A₁ i) ≠ 1 := hAH.1.1
  have ht := (realSLMobius_hyperbolic_iff (A₁ i) hA).mp hAH
  let := (threeBoundaryQuotientRiemannSurface D₁).toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, hΓ, hp⟩ := (M₁).exists_halfPlaneCover_uniformization
  have hmem : A₁ i ∈ Γ := (hΓ (A₁ i)).2
    (annularPeripheralMatrix_original_cover_invariant E r x hE hr hin hout i)
  exact (q.trace_eq_axis_image_of_covers hp (A₁ i) hmem hA ht hcovq).trans
    (p.trace_eq_axis_image_of_covers hp (A₁ i) hmem hA ht hcovp).symm

/-- The unchanged original annular quotient models are analytically equivalent
and genuinely isometric when their given three full original cuff lengths
agree. The actual covers, open and closed cores, original reflection, and each
raw-labelled whole cuff image are retained. This is only the strict normalized
annular family, not a normalization theorem for arbitrary given pants. -/
theorem annularOriginalQuotients_isometric_of_cuff_lengths
    (q : Fin 3 → OriginalClosedGeodesic M₁) (p : Fin 3 → OriginalClosedGeodesic M₂)
    (hcovq : ∀ i, LiZhongQC.Covers (M₁).halfPlaneCover (A₁ i) (q i).toLoop)
    (hcovp : ∀ i, LiZhongQC.Covers (M₂).halfPlaneCover (A₂ i) (p i).toLoop)
    (hlength : ∀ i, (q i).length = (p i).length) :
    ∃ f : MobiusDomainQuotient (D₁).domain ≃ₜ MobiusDomainQuotient (D₂).domain,
      RiemannAnalyticMap (threeBoundaryQuotientRiemannSurface D₁).toRiemannAtlas
        (threeBoundaryQuotientRiemannSurface D₂).toRiemannAtlas f ∧
      RiemannAnalyticMap (threeBoundaryQuotientRiemannSurface D₂).toRiemannAtlas
        (threeBoundaryQuotientRiemannSurface D₁).toRiemannAtlas f.symm ∧
      (∀ w : ℍ, f ((M₁).halfPlaneCover w) = (M₂).halfPlaneCover w) ∧
      (∀ u v, (M₂).distance (f u) (f v) = (M₁).distance u v) ∧
      f '' threeBoundaryOpenCore D₁ (annularPairReflectionDiscGroup_nonElementary E r x hE hr hin) =
        threeBoundaryOpenCore D₂ (annularPairReflectionDiscGroup_nonElementary F s y hF hs hiny) ∧
      f '' threeBoundaryClosedCore D₁ (annularPairReflectionDiscGroup_nonElementary E r x hE hr hin) =
        threeBoundaryClosedCore D₂ (annularPairReflectionDiscGroup_nonElementary F s y hF hs hiny) ∧
      (∀ u, f (annularPairDiscQuotientReflection E r x hE hr hin hout u) =
        annularPairDiscQuotientReflection F s y hF hs hiny houty (f u)) ∧
      ∀ i, f '' range (q i).curve = range (p i).curve := by
  obtain ⟨hEF, hrs, hxy⟩ := annular_parameters_eq_of_original_cuff_lengths
    E r x F s y hE hr hin hout hF hs hiny houty q p hcovq hcovp hlength
  subst F
  subst s
  subst y
  refine ⟨Homeomorph.refl _, RiemannAnalyticMap.id _, RiemannAnalyticMap.id _,
    fun _ => rfl, fun _ _ => rfl, ?_, ?_, fun _ => rfl, ?_⟩
  · simp only [Homeomorph.refl_apply, image_id]
  · simp only [Homeomorph.refl_apply, image_id]
  · intro i
    simp only [Homeomorph.refl_apply, image_id]
    exact annularOriginalCuffs_range_eq_of_same_covering_word E r x hE hr hin hout
      i (q i) (p i) (hcovq i) (hcovp i)
end OriginalCuffs

end LowDimensionalTopology.Geometry.Hyperbolic
