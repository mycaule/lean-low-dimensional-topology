module

public import LowDimensionalTopology.Geometry.Teichmuller.MeasuredQuadraticDifferential

/-! The actual measured stretch becomes an affine natural-coordinate stretch. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Complex Set Filter Topology
open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.Measured
open Surfaces LiZhongQC
variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
  {F G : SingularMeasuredFoliation R}

theorem measured_regular_axis_charts
    (hc : HasRawCharts F G)
    (hdc : ∀ p e d, ReadsPair F G p e → ReadsPair F G p d →
      SignedChange p e d (Homeomorph.refl X) 1 1) :
    let S := measuredClosedRiemannSurface hc hdc
    let := S.toRiemannAtlas.toChartedSpace
    ∀ (Q : HolomorphicQuadraticDifferential S.toRiemannAtlas),
      (∀ p z, z ∈ (chartAt ℂ p).target →
        (Q : X → ℂ → ℂ) p z = rawCoefficient F G (chartAt ℂ p) z) →
      (∀ p, IsRegularPoint (Q : X → ℂ → ℂ) p ↔ p ∉ F.atlas.singular) →
      ∀ (h : X ≃ₜ X) (l : ℝ), 1 < l →
        (∀ p e d, ReadsPair F G p e → ReadsPair F G (h p) d → SignedChange p e d h l l⁻¹) →
        h '' F.atlas.singular = F.atlas.singular →
        (∀ p, PreservesHomologicalOrientationAt R h p) →
        HasRegularAxisCharts h (Q : X → ℂ → ℂ)
          (((l * l : ℝ) : ℂ) • (Q : X → ℂ → ℂ)) (l * l) := by
  let S := measuredClosedRiemannSurface hc hdc
  let := S.toRiemannAtlas.toChartedSpace
  dsimp only
  intro Q hQ hregular h l hl hchange hsing hpositive
  have hlpos : 0 < l := zero_lt_one.trans hl
  have hlne : l ≠ 0 := hlpos.ne'
  have hKne : ((l * l : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (mul_ne_zero hlne hlne)
  have hsingiff (p : X) : h p ∈ F.atlas.singular ↔ p ∈ F.atlas.singular := by
    constructor
    · intro hp
      obtain ⟨y, hy, hyeq⟩ := hsing.symm ▸ hp
      exact h.injective hyeq ▸ hy
    · intro hp
      exact hsing ▸ (show h p ∈ h '' F.atlas.singular from ⟨p, hp, rfl⟩)
  have hscaled (p : X) :
      IsRegularPoint (((l * l : ℝ) : ℂ) • (Q : X → ℂ → ℂ)) p ↔
        IsRegularPoint (Q : X → ℂ → ℂ) p := by
    simp only [IsRegularPoint, Pi.smul_apply, smul_eq_mul, ne_eq, mul_eq_zero, hKne, false_or]
  refine ⟨?_, ?_⟩
  · intro p
    exact (hregular p).trans ((not_congr (hsingiff p)).symm.trans
      ((hregular (h p)).symm.trans (hscaled (h p)).symm))
  · intro p hp
    have hpr := (hregular p).mp hp
    have hphr : h p ∉ F.atlas.singular := fun hh => hpr ((hsingiff p).mp hh)
    obtain ⟨a, ha, hapos, hA⟩ := exists_measured_natural_parameter hc hdc Q hQ p hpr
    obtain ⟨b, hb, hbpos, hB⟩ := exists_measured_natural_parameter hc hdc Q hQ (h p) hphr
    obtain ⟨s, hs, hrel⟩ := signedChange_common_sign R ha.1 hb.1 hapos hbpos
      (hpositive p) hlpos (inv_pos.mpr hlpos) (hchange p _ _ ha hb)
    have hsne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hLambda_ne : (((s * l : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast (mul_ne_zero hsne hlne)
    have hLambda_sq : (((s * l : ℝ) : ℂ)) ^ 2 = ((l * l : ℝ) : ℂ) := by
      rcases hs with rfl | rfl <;> push_cast <;> ring
    have hη := naturalParameter_mul hB hLambda_ne
    rw [hLambda_sq] at hη
    refine ⟨fun z => a z - a (chartAt ℂ p p),
      fun z => (((s * l : ℝ) : ℂ)) * (b z - b (chartAt ℂ (h p) (h p))), hA, hη, ?_⟩
    let e := chartAt ℂ p
    let d := chartAt ℂ (h p)
    filter_upwards [(e.tendsto_symm (mem_chart_source ℂ p)).eventually hrel,
      e.eventually_right_inverse' (mem_chart_source ℂ p)] with z hz hez
    change (b (d (h (e.symm z))) - b (d (h p))).re =
        s * l * (a (e (e.symm z)) - a (e p)).re ∧
      (b (d (h (e.symm z))) - b (d (h p))).im =
        s * l⁻¹ * (a (e (e.symm z)) - a (e p)).im at hz
    rw [hez] at hz
    change (((s * l : ℝ) : ℂ)) * (b (d (h (e.symm z))) - b (d (h p))) =
      axisStretch (l * l) (a z - a (e p))
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        axisStretch_re]
      rw [hz.1]
      calc
        (s * l) * (s * l * (a z - a (e p)).re) =
            s ^ 2 * (l * l) * (a z - a (e p)).re := by ring
        _ = (l * l) * (a z - a (e p)).re := by rw [hs2, one_mul]
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        axisStretch_im]
      rw [hz.2]
      calc
        (s * l) * (s * l⁻¹ * (a z - a (e p)).im) =
            s ^ 2 * (l * l⁻¹) * (a z - a (e p)).im := by ring
        _ = (a z - a (e p)).im := by rw [hs2, mul_inv_cancel₀ hlne, one_mul, one_mul]

end LowDimensionalTopology.Geometry.Teichmuller.Measured
