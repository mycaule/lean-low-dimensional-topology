/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Riemann.AntianalyticMapTransport

/-! The original preferred-chart anticonformal predicate agrees with
antiholomorphicity in all charts of the same atlas. Consequently analytic
changes of target preserve the actual anticonformal involution. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Complex
open scoped ComplexConjugate

namespace LowDimensionalTopology.Geometry.Surfaces

/-- The original preferred-chart anticonformal involution is
antiholomorphic in every pair of charts of its same original atlas. -/
theorem riemannAntianalyticMap_of_isAnticonformalInvolution
    {X : Type} [TopologicalSpace X] (A : RiemannAtlas X) (J : X ≃ₜ X)
    (hJ : @LiZhongQC.IsAnticonformalInvolution X inferInstance A.toChartedSpace J) :
    RiemannAntianalyticMap A A J := by
  let := A.toChartedSpace
  refine ⟨J.continuous, ?_⟩
  intro e he g hg z hz
  let x := e.symm z
  let e₀ := chartAt ℂ x
  let g₀ := chartAt ℂ (J x)
  have he₀ : e₀ ∈ A.charts := chart_mem_atlas ℂ x
  have hg₀ : g₀ ∈ A.charts := chart_mem_atlas ℂ (J x)
  have hx : x ∈ e.source := e.map_target hz.1
  have hy : J x ∈ g.source := hz.2
  have hx₀ : x ∈ e₀.source := mem_chart_source ℂ x
  have hy₀ : J x ∈ g₀.source := mem_chart_source ℂ (J x)
  let L := e.symm.trans e₀
  let T := g₀.symm.trans g
  have hLx : L z = e₀ x := rfl
  have hL : DifferentiableAt ℂ L z := by
    apply AnalyticAt.differentiableAt
    exact A.transition_analyticAt e e₀ he he₀ z ⟨hz.1, hx₀⟩
  have hT : DifferentiableAt ℂ T (g₀ (J x)) := by
    apply AnalyticAt.differentiableAt
    apply A.transition_analyticAt g₀ g hg₀ hg
    refine ⟨g₀.map_source hy₀, ?_⟩
    change g₀.symm (g₀ (J x)) ∈ g.source
    rwa [g₀.left_inv hy₀]
  have hmid : DifferentiableAt ℂ
      (fun w => conj (riemannChartMap e₀ J g₀ w)) (e₀ x) := by
    apply (hJ.2 x).differentiableAt
    exact (riemannChartMapDomain_isOpen e₀ J g₀ J.continuous).mem_nhds
      (riemannChartMapDomain_mem e₀ J g₀ x hx₀ hy₀)
  have hvalue : riemannChartMap e₀ J g₀ (L z) = g₀ (J x) := by
    rw [hLx]
    change g₀ (J (e₀.symm (e₀ x))) = _
    rw [e₀.left_inv hx₀]
  have hconj : DifferentiableAt ℂ (fun w => conj (T (conj w)))
      (conj (g₀ (J x))) := by
    simpa only [Function.comp_def] using hT.conj_conj
  have hc : DifferentiableAt ℂ
      ((fun w => conj (T (conj w))) ∘
        (fun w => conj (riemannChartMap e₀ J g₀ w)) ∘ L) z := by
    apply DifferentiableAt.comp
    · simp only [Function.comp_apply]
      rwa [hvalue]
    · apply DifferentiableAt.comp
      · rwa [hLx]
      · exact hL
  apply (hc.congr_of_eventuallyEq ?_).differentiableWithinAt
  have hleft : ∀ᶠ w in 𝓝 z, e.symm w ∈ e₀.source :=
    (e.continuousAt_symm hz.1).eventually (e₀.open_source.mem_nhds hx₀)
  have hright : ∀ᶠ w in 𝓝 z, J (e.symm w) ∈ g₀.source :=
    (J.continuous.continuousAt.comp (e.continuousAt_symm hz.1)).eventually
      (g₀.open_source.mem_nhds hy₀)
  filter_upwards [hleft, hright] with w hw hJw
  change conj (g (J (e.symm w))) =
    conj (g (g₀.symm (conj (conj (g₀ (J (e₀.symm (e₀ (e.symm w)))))))))
  rw [e₀.left_inv hw, conj_conj, g₀.left_inv hJw]

/-- The conjugate of the same actual anticonformal involution by an
analytic target homeomorphism is anticonformal in the target atlas. -/
theorem isAnticonformalInvolution_conjugate
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (A : RiemannAtlas X) (B : RiemannAtlas Y)
    (e : X ≃ₜ Y) (he : RiemannAnalyticMap A B e)
    (J : X ≃ₜ X)
    (hJ : @LiZhongQC.IsAnticonformalInvolution X inferInstance A.toChartedSpace J) :
    @LiZhongQC.IsAnticonformalInvolution Y inferInstance B.toChartedSpace
      ((e.symm.trans J).trans e) := by
  apply RiemannAntianalyticMap.isAnticonformalInvolution
  · exact (riemannAntianalyticMap_of_isAnticonformalInvolution A J hJ).conjugate e he
  · intro y
    change e (J (e.symm (e (J (e.symm y))))) = y
    rw [e.symm_apply_apply, hJ.1, e.apply_symm_apply]

end LowDimensionalTopology.Geometry.Surfaces
