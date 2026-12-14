module

public import LowDimensionalTopology.Geometry.Teichmuller.AxisTeichmullerComposition
public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticLeafChartPlaques

/-! Actual self-axis maps scale natural transverse differences by the reciprocal square root. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Complex Set Filter Topology
open scoped Manifold ContDiff ComplexConjugate

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC
variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas)

/-- The original natural transverse coordinates transform by the actual normalized
axis factor, on a common original open neighborhood. -/
theorem selfAxis_natural_abs_height_scaling {f : X ≃ₜ X} {K : ℝ}
    (hf : let := R.toRiemannAtlas.toChartedSpace
      IsAxisTeichmullerMap f (q : X → ℂ → ℂ) ((K : ℂ) • (q : X → ℂ → ℂ)) K)
    {e d : OpenPartialHomeomorph X ℂ} (he : IsQuadraticNaturalLeafChart R q e)
    (hd : IsQuadraticNaturalLeafChart R q d) (p : X) (hp : p ∈ e.source) (hfp : f p ∈ d.source) :
    ∃ W : Set X, IsOpen W ∧ p ∈ W ∧ W ⊆ e.source ∩ f ⁻¹' d.source ∧
      ∀ x ∈ W, ∀ y ∈ W,
        |(d (f y)).im - (d (f x)).im| = (Real.sqrt K)⁻¹ * |(e y).im - (e x).im| := by
  let := R.toRiemannAtlas.toChartedSpace
  let ζ : ℂ → ℂ := fun z => e ((chartAt ℂ p).symm z) - e p
  let D : ℂ → ℂ := fun z => d ((chartAt ℂ (f p)).symm z) - d (f p)
  have hζ : IsNaturalParameterAt (q : X → ℂ → ℂ) p ζ := he.2 p hp
  have hD : IsNaturalParameterAt (q : X → ℂ → ℂ) (f p) D := hd.2 (f p) hfp
  obtain ⟨η, hη, hrel⟩ := hf.anyInitialNaturalParameter p (he.1 hp) hζ
  have hscaled := s26_isNaturalParameterAt_smul hD hf.factor_pos
  have hregular := (hf.regular_iff p).mp (he.1 hp)
  have hex : ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      ∀ᶠ z in 𝓝 (chartAt ℂ (f p) (f p)), η z = ε * ((Real.sqrt K : ℂ) * D z) := by
    rcases eq25_3_natural_parameter_unique hη.1 hscaled.1 hη.2.1 hscaled.2.1
      hη.2.2.2 hscaled.2.2.2 hregular with h | h
    · exact ⟨1, Or.inl rfl, h.mono fun z hz => by simpa only [one_mul] using hz⟩
    · exact ⟨-1, Or.inr rfl, h.mono fun z hz => by simpa only [neg_one_mul] using hz⟩
  obtain ⟨ε, hε, hηD⟩ := hex
  have hsrc := ((chartAt ℂ p).continuousAt (mem_chart_source ℂ p)).tendsto
  have htgt : Tendsto (fun x => chartAt ℂ (f p) (f x)) (𝓝 p) (𝓝 (chartAt ℂ (f p) (f p))) :=
    ((chartAt ℂ (f p)).continuousAt (mem_chart_source ℂ (f p))).tendsto.comp
      (f.continuous.continuousAt : ContinuousAt f p).tendsto
  have hpoint : ∀ᶠ x in 𝓝 p,
      ε * ((Real.sqrt K : ℂ) * (d (f x) - d (f p))) = axisStretch K (e x - e p) := by
    filter_upwards [hsrc.eventually hrel, htgt.eventually hηD,
      (chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p),
      (f.continuous.continuousAt : ContinuousAt f p).preimage_mem_nhds
        ((chartAt ℂ (f p)).open_source.mem_nhds (mem_chart_source ℂ (f p)))]
      with x hx hx' hs hfs
    simp only [ζ, localMapExpr, (chartAt ℂ p).left_inv hs] at hx
    simp only [D, (chartAt ℂ (f p)).left_inv hfs] at hx'
    exact hx'.symm.trans hx
  have hN : (e.source ∩ f ⁻¹' d.source) ∩
      {x | ε * ((Real.sqrt K : ℂ) * (d (f x) - d (f p))) = axisStretch K (e x - e p)} ∈ 𝓝 p :=
    inter_mem (inter_mem (e.open_source.mem_nhds hp)
      ((f.continuous.continuousAt : ContinuousAt f p).preimage_mem_nhds (d.open_source.mem_nhds hfp))) hpoint
  obtain ⟨W, hWS, hWo, hpW⟩ := mem_nhds_iff.mp hN
  refine ⟨W, hWo, hpW, fun x hx => (hWS hx).1, ?_⟩
  intro x hx y hy
  have hxim := congrArg Complex.im (hWS hx).2
  have hyim := congrArg Complex.im (hWS hy).2
  have hroot : 0 < Real.sqrt K := Real.sqrt_pos.mpr hf.factor_pos
  have hscale : |(e y).im - (e x).im| =
      Real.sqrt K * |(d (f y)).im - (d (f x)).im| := by
    rcases hε with rfl | rfl
    · simp only [one_mul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, Complex.sub_im, axisStretch_im] at hxim hyim
      have heq : (e y).im - (e x).im = Real.sqrt K * ((d (f y)).im - (d (f x)).im) := by linarith
      rw [heq, abs_mul, abs_of_pos hroot]
    · simp only [neg_one_mul, Complex.neg_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, Complex.sub_im, axisStretch_im] at hxim hyim
      have heq : (e y).im - (e x).im = -(Real.sqrt K * ((d (f y)).im - (d (f x)).im)) := by linarith
      rw [heq, abs_neg, abs_mul, abs_of_pos hroot]
  rw [hscale, ← mul_assoc, inv_mul_cancel₀ hroot.ne', one_mul]

end LowDimensionalTopology.Geometry.Teichmuller
