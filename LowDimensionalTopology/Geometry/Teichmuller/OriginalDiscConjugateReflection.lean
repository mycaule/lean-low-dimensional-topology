module

public import LowDimensionalTopology.External.TakhtajanTeo.Ch1.DiscWPDefinitions
public import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-!
# Conjugate reflection of the actual normalized disc solution

Conjugation preserves the source normalization at zero, one and infinity.
The reflected source solution is therefore exactly the conjugate of the
same chosen solution. Its inverse and normalized right-translation
derivative satisfy the corresponding pointwise formulas.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Complex Set MeasureTheory Filter Metric
open scoped ComplexConjugate

namespace LowDimensionalTopology.Geometry.Teichmuller.SourceDiscReflection

open LiZhongQC TakhtajanTeo

/-- Conjugate reflection of a plane coefficient or plane map. -/
def conjugateReflection (f : ℂ → ℂ) (z : ℂ) : ℂ := conj (f (conj z))

private theorem conj_preimage_unitDisc : conj ⁻¹' unitDisc = unitDisc := by
  ext z
  simp [unitDisc]

/-- Conjugation preserves the actual measure restricted to the unit disc. -/
theorem conj_measurePreserving_unitDisc :
    MeasurePreserving (fun z : ℂ => conj z)
      (volume.restrict unitDisc) (volume.restrict unitDisc) := by
  have h := gzE_conj_measurePreserving.restrict_preimage
    (show MeasurableSet unitDisc from measurableSet_ball)
  rwa [conj_preimage_unitDisc] at h

/-- Reflection retains the same actual Beltrami bound. -/
theorem isBeltramiCoeff_conjugateReflection {κ : ℂ → ℂ} {k : ℝ}
    (hκ : IsBeltramiCoeff κ unitDisc k) :
    IsBeltramiCoeff (conjugateReflection κ) unitDisc k := by
  refine ⟨Complex.continuous_conj.comp_aestronglyMeasurable
    (hκ.1.comp_measurePreserving conj_measurePreserving_unitDisc), ?_⟩
  filter_upwards [conj_measurePreserving_unitDisc.quasiMeasurePreserving.ae hκ.2]
    with z hz
  simpa only [conjugateReflection, Complex.norm_conj] using hz

/-- The actual circular extension commutes with conjugate reflection. -/
theorem extD_conjugateReflection (κ : ℂ → ℂ) (z : ℂ) :
    extD (conjugateReflection κ) z = conjugateReflection (extD κ) z := by
  simp only [extD, conjugateReflection, Complex.norm_conj]
  split_ifs <;> simp [TakhtajanTeo.refl]

private theorem normalized_conjugateReflection {κ W : ℂ → ℂ}
    (hW : IsNormalizedFix (extD κ) W) :
    IsNormalizedFix (extD (conjugateReflection κ)) (conjugateReflection W) := by
  obtain ⟨⟨K, hK⟩, hs, h0, h1, hd⟩ := hW
  have hK' : IsKQC (conjugateReflection W) univ K := by
    change IsKQC (fun z : ℂ => conj (W (conj z))) univ K
    have h := abR_x_isKQC_conj hK
    simpa only [preimage_univ] using h
  refine ⟨⟨K, hK'⟩, ?_, ?_, ?_, ?_⟩
  · refine eq_univ_of_forall fun z => ?_
    have hz : conj z ∈ W '' univ := by rw [hs]; trivial
    obtain ⟨u, _, hu⟩ := hz
    exact ⟨conj u, mem_univ _, by simp only [conjugateReflection, Complex.conj_conj, hu]⟩
  · simp [conjugateReflection, h0]
  · simp [conjugateReflection, h1]
  · filter_upwards [gzE_conj_measurePreserving.quasiMeasurePreserving.ae hd] with z hz
    change complexDilatation (fun w => conj (W (conj w))) z = _
    rw [bg_dilatation_conj, hz]
    exact (extD_conjugateReflection κ z).symm

/-- The source's exact normalization is preserved, with no correcting
automorphism, for every admissible disc coefficient. -/
theorem wD_conjugateReflection {κ : ℂ → ℂ} {k : ℝ}
    (hk0 : 0 ≤ k) (hk1 : k < 1) (hκ : IsBeltramiCoeff κ unitDisc k) :
    wD (conjugateReflection κ) = conjugateReflection (wD κ) := by
  have hW := normalized_conjugateReflection (wD_spec hk0 hk1 hκ)
  have hW' := wD_spec hk0 hk1 (isBeltramiCoeff_conjugateReflection hκ)
  refine thm13_5_uniqueness_plane hW'.1 hW.1 hW'.2.1 hW.2.1 ?_
    hW'.2.2.1 hW'.2.2.2.1 hW.2.2.1 hW.2.2.2.1
  filter_upwards [hW'.2.2.2.2, hW.2.2.2.2] with z hz hz'
  exact hz.trans hz'.symm

private theorem wD_surjective {κ : ℂ → ℂ} {k : ℝ}
    (hk0 : 0 ≤ k) (hk1 : k < 1) (hκ : IsBeltramiCoeff κ unitDisc k) :
    Function.Surjective (wD κ) := by
  intro z
  have hz : z ∈ wD κ '' univ := by rw [(wD_spec hk0 hk1 hκ).2.1]; trivial
  obtain ⟨u, _, hu⟩ := hz
  exact ⟨u, hu⟩

/-- The inverse is the inverse of the same reflected normalized map. -/
theorem invFun_wD_conjugateReflection {κ : ℂ → ℂ} {k : ℝ}
    (hk0 : 0 ≤ k) (hk1 : k < 1) (hκ : IsBeltramiCoeff κ unitDisc k) (z : ℂ) :
    Function.invFun (wD (conjugateReflection κ)) z =
      conj (Function.invFun (wD κ) (conj z)) := by
  have hκ' := isBeltramiCoeff_conjugateReflection hκ
  apply discNormalized_injective (wD_spec hk0 hk1 hκ')
  rw [Function.rightInverse_invFun (wD_surjective hk0 hk1 hκ') z,
    wD_conjugateReflection hk0 hk1 hκ]
  simp only [conjugateReflection, Complex.conj_conj,
    Function.rightInverse_invFun (wD_surjective hk0 hk1 hκ) (conj z)]

private theorem dz_conjugateReflection (f : ℂ → ℂ) (z : ℂ) :
    dz (conjugateReflection f) z = conj (dz f (conj z)) := by
  have h : fderiv ℝ (conjugateReflection f) z =
      (conjCLE : ℂ →L[ℝ] ℂ).comp
        ((fderiv ℝ f (conj z)).comp (conjCLE : ℂ →L[ℝ] ℂ)) := by
    change fderiv ℝ (conjCLE ∘ (f ∘ conjCLE)) z = _
    rw [ContinuousLinearEquiv.comp_fderiv, ContinuousLinearEquiv.comp_right_fderiv]
    simp only [Complex.conjCLE_apply]
  simp only [dz, h, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    Complex.conjCLE_apply, map_one, Complex.conj_I, map_neg, map_sub, map_mul,
    map_div₀, map_ofNat]
  ring

/-- The source normalized right-translation derivative commutes pointwise
with conjugate reflection of the same coefficient and direction. -/
theorem RnmD_conjugateReflection {κ : ℂ → ℂ} {k : ℝ}
    (hk0 : 0 ≤ k) (hk1 : k < 1) (hκ : IsBeltramiCoeff κ unitDisc k) (μ : ℂ → ℂ) :
    RnmD (conjugateReflection μ) (conjugateReflection κ) =
      conjugateReflection (RnmD μ κ) := by
  funext z
  change
    (fun u => conjugateReflection μ u / (1 - ‖conjugateReflection κ u‖ ^ 2) *
      (dz (wD (conjugateReflection κ)) u /
        conj (dz (wD (conjugateReflection κ)) u)))
      (Function.invFun (wD (conjugateReflection κ)) z) = _
  rw [invFun_wD_conjugateReflection hk0 hk1 hκ z, wD_conjugateReflection hk0 hk1 hκ]
  simp only [dz_conjugateReflection, conjugateReflection, RnmD, Complex.conj_conj,
    Complex.norm_conj, map_mul, map_div₀, map_sub, map_pow, map_one, Complex.conj_ofReal]

end LowDimensionalTopology.Geometry.Teichmuller.SourceDiscReflection
