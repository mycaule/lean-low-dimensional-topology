module

public import LowDimensionalTopology.Geometry.Teichmuller.TeichmullerConeGeodesic
public import LowDimensionalTopology.External.LiZhongQC.Lemmas.UniformizedUniqueness

/-! Actual natural-coordinate stretch germs on the supplied uniformizations. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology UpperHalfPlane Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller
open LiZhongQC

universe u v

/-- Pull back the supplied normalized coordinate through the actual covering map. -/
theorem uniformization_pullback_natural_model
    {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    {q : S → ℂ → ℂ} (hq : IsHolQuadDiff q)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : ℍ → S}
    (hp : IsUniformization Γ p) (z₀ : ℍ) (m : ℕ) (ζ : ℂ → ℂ)
    (hζ : IsNaturalParameterAtZero q (p z₀) m ζ) :
    let ξ : ℂ → ℂ := fun z => ζ (chartAt ℂ (p z₀) (utm_pext p z))
    AnalyticAt ℂ ξ (z₀ : ℂ) ∧ ξ (z₀ : ℂ) = 0 ∧ deriv ξ (z₀ : ℂ) ≠ 0 ∧
      ∀ᶠ z in 𝓝 (z₀ : ℂ),
        utm_liftQD q p z = (((m : ℂ) + 2) / 2) ^ 2 * ξ z ^ m * deriv ξ z ^ 2 := by
  let P : ℂ → ℂ := fun z => chartAt ℂ (p z₀) (utm_pext p z)
  let ξ : ℂ → ℂ := ζ ∘ P
  change AnalyticAt ℂ ξ (z₀ : ℂ) ∧ ξ (z₀ : ℂ) = 0 ∧ deriv ξ (z₀ : ℂ) ≠ 0 ∧ _
  obtain ⟨U, hU, hzU, _, _, hlocal⟩ :=
    utm_liftQD_local hq hp z₀ (p z₀) (mem_chart_source ℂ (p z₀))
  have hP0 : P (z₀ : ℂ) = chartAt ℂ (p z₀) (p z₀) := by
    dsimp only [P]
    rw [utm_a_pext_eq p z₀.im_pos, UpperHalfPlane.ofComplex_apply]
  have hPan : AnalyticAt ℂ P (z₀ : ℂ) :=
    (show DifferentiableOn ℂ P U from fun z hz =>
      (hlocal z hz).2.1.differentiableAt.differentiableWithinAt).analyticAt (hU.mem_nhds hzU)
  have hPne : deriv P (z₀ : ℂ) ≠ 0 := (hlocal (z₀ : ℂ) hzU).2.2.1
  have hζan : AnalyticAt ℂ ζ (P (z₀ : ℂ)) := by rw [hP0]; exact hζ.1
  have hξan : AnalyticAt ℂ ξ (z₀ : ℂ) := hζan.comp hPan
  have hξd := hζan.differentiableAt.hasDerivAt.comp (z₀ : ℂ) hPan.differentiableAt.hasDerivAt
  refine ⟨hξan, ?_, ?_, ?_⟩
  · change ζ (P (z₀ : ℂ)) = 0
    rw [hP0]
    exact hζ.2.1
  · rw [show deriv ξ (z₀ : ℂ) = deriv ζ (P (z₀ : ℂ)) * deriv P (z₀ : ℂ) from hξd.deriv]
    exact mul_ne_zero (hP0 ▸ hζ.2.2.1) hPne
  · have hPcont : Tendsto P (𝓝 (z₀ : ℂ)) (𝓝 (chartAt ℂ (p z₀) (p z₀))) := by
      have h : Tendsto P (𝓝 (z₀ : ℂ)) (𝓝 (P (z₀ : ℂ))) := hPan.continuousAt
      rwa [hP0] at h
    filter_upwards [hPcont.eventually hζ.2.2.2,
      hPcont.eventually hζ.1.eventually_analyticAt, hU.mem_nhds hzU] with z hcoef hζz hz
    have hPz := (hlocal z hz).2.1
    have hξz := hζz.differentiableAt.hasDerivAt.comp z hPz
    rw [(hlocal z hz).2.2.2, hcoef]
    change _ = (((m : ℂ) + 2) / 2) ^ 2 * ζ (P z) ^ m * deriv ξ z ^ 2
    rw [show deriv ξ z = deriv ζ (P z) * deriv P z from hξz.deriv]
    ring

/-- The actual lift of a Teichmüller map has the same normalized stretch
form at every point of the supplied upper half-plane covers. -/
theorem uniformizedTeichmuller_local_normal_form
    {S : Type u} {T : Type v}
    [TopologicalSpace S] [ChartedSpace ℂ S] [T2Space S] [ConnectedSpace S]
    [IsManifold 𝓘(ℂ) ω S]
    [TopologicalSpace T] [ChartedSpace ℂ T] [T2Space T] [ConnectedSpace T]
    [IsManifold 𝓘(ℂ) ω T]
    {f : S ≃ₜ T} {q : S → ℂ → ℂ} {r : T → ℂ → ℂ} {k : ℝ}
    (hf : IsTeichmullerMap f q r k)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : ℍ → S}
    {Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p' : ℍ → T}
    (hp : IsUniformization Γ p) (hp' : IsUniformization Δ p')
    (F : ℍ ≃ₜ ℍ) (hF : ∀ z, p' (F z) = f (p z)) (z₀ : ℍ) :
    ∃ (m : ℕ) (ξ η : ℂ → ℂ),
      (AnalyticAt ℂ ξ (z₀ : ℂ) ∧ ξ (z₀ : ℂ) = 0 ∧ deriv ξ (z₀ : ℂ) ≠ 0 ∧
        ∀ᶠ z in 𝓝 (z₀ : ℂ),
          utm_liftQD q p z = (((m : ℂ) + 2) / 2) ^ 2 * ξ z ^ m * deriv ξ z ^ 2) ∧
      (AnalyticAt ℂ η (F z₀ : ℂ) ∧ η (F z₀ : ℂ) = 0 ∧ deriv η (F z₀ : ℂ) ≠ 0 ∧
        ∀ᶠ z in 𝓝 (F z₀ : ℂ),
          utm_liftQD r p' z = (((m : ℂ) + 2) / 2) ^ 2 * η z ^ m * deriv η z ^ 2) ∧
      ∀ᶠ z in 𝓝 (z₀ : ℂ),
        η (F (UpperHalfPlane.ofComplex z) : ℂ) = teichStretchZero k m (ξ z) := by
  let x := p z₀
  obtain ⟨m, _, _, hD⟩ := s26d_a_data_exists hf.initial hf.initial_ne x
  obtain ⟨ζ, η₀, hζ, hη₀, hstretch⟩ := s26d_b_zero_local hf x m hD.order
  let P : ℂ → ℂ := fun z => chartAt ℂ x (utm_pext p z)
  let ξ : ℂ → ℂ := ζ ∘ P
  let η : ℂ → ℂ := fun z => η₀ (chartAt ℂ (f x) (utm_pext p' z))
  have hsource := uniformization_pullback_natural_model hf.initial hp z₀ m ζ hζ
  have hη' : IsNaturalParameterAtZero r (p' (F z₀)) m η₀ := by
    rw [hF]
    exact hη₀
  have htarget := uniformization_pullback_natural_model hf.terminal hp' (F z₀) m η₀ hη'
  rw [hF z₀] at htarget
  refine ⟨m, ξ, η, hsource, htarget, ?_⟩
  have hpext : utm_pext p (z₀ : ℂ) = x := by
    rw [utm_a_pext_eq p z₀.im_pos, UpperHalfPlane.ofComplex_apply]
  have hPcont : Tendsto P (𝓝 (z₀ : ℂ)) (𝓝 (chartAt ℂ x x)) := by
    have hchart : ContinuousAt (chartAt ℂ x) (utm_pext p (z₀ : ℂ)) := by
      rw [hpext]
      exact (chartAt ℂ x).continuousAt (mem_chart_source ℂ x)
    have hcont : ContinuousAt P (z₀ : ℂ) :=
      hchart.comp (utm_a_continuousAt hp.1.continuous z₀.im_pos)
    have hP0 : P (z₀ : ℂ) = chartAt ℂ x x := by simp only [P, hpext]
    change Tendsto P (𝓝 (z₀ : ℂ)) (𝓝 (P (z₀ : ℂ))) at hcont
    rwa [hP0] at hcont
  have hsrc : ∀ᶠ z in 𝓝 (z₀ : ℂ), utm_pext p z ∈ (chartAt ℂ x).source :=
    (utm_a_continuousAt hp.1.continuous z₀.im_pos).eventually
      (by rw [hpext]; exact (chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x))
  filter_upwards [hPcont.eventually hstretch, hsrc, isOpen_upperHalf.mem_nhds z₀.im_pos]
    with z hz hzx hzH
  change η₀ (chartAt ℂ (f x) (utm_pext p' (F (UpperHalfPlane.ofComplex z) : ℂ))) = _
  rw [utm_a_pext_eq p' (F (UpperHalfPlane.ofComplex z)).im_pos, UpperHalfPlane.ofComplex_apply, hF]
  have hleft : (chartAt ℂ x).symm (P z) = utm_pext p z := (chartAt ℂ x).left_inv hzx
  have hz' := hz
  change η₀ (chartAt ℂ (f x) (f ((chartAt ℂ x).symm (P z)))) = _ at hz'
  rw [hleft, utm_a_pext_eq p hzH] at hz'
  exact hz'

end LowDimensionalTopology.Geometry.Teichmuller
