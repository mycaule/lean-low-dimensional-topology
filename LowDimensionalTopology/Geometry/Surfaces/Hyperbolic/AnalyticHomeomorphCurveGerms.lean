module
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.Atlas
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.RegularOrthogonalInwardGerms

/-! Actual analytic homeomorphisms preserve regular inward curve germs
and their intrinsic angle in the destination's specified original atlas. -/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
namespace LowDimensionalTopology.Geometry.Surfaces

/-- The coordinate derivative of an actual analytic homeomorphism is
nonzero in every pair of original charts containing the given point. -/
theorem analyticHomeomorph_chart_deriv_ne_zero
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A : RiemannAtlas X} {B : RiemannAtlas Y}
    (f : X ≃ₜ Y) (hf : RiemannAnalyticMap A B f)
    (e : OpenPartialHomeomorph X ℂ) (he : e ∈ A.charts)
    (g : OpenPartialHomeomorph Y ℂ) (hg : g ∈ B.charts)
    (x : X) (hx : x ∈ e.source) (hfx : f x ∈ g.source) :
    deriv (riemannChartMap e f g) (e x) ≠ 0 := by
  let F := e.symm.trans (f.toOpenPartialHomeomorph.trans g)
  have hF : AnalyticOnNhd ℂ F F.source := by
    intro z hz
    exact hf.2 e he g hg z ⟨hz.1, hz.2.2⟩
  have hi := riemannAnalyticMap_homeomorph_symm f hf
  have hG : AnalyticOnNhd ℂ F.symm F.symm.source := by
    intro z hz
    exact hi.2 g hg e he z ⟨hz.1.1, hz.2⟩
  have hz : e x ∈ F.source := by
    refine ⟨e.map_source hx, Set.mem_univ _, ?_⟩
    change f (e.symm (e x)) ∈ g.source
    rwa [e.left_inv hx]
  exact openPartialHomeomorph_analytic_deriv_ne_zero F hF hG (e x) hz

/-- The actual derivative of a continuous original surface curve
transforms by the genuine complex derivative of the given analytic map. -/
theorem RiemannAnalyticMap.curve_map_hasDerivAt
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A : RiemannAtlas X} {B : RiemannAtlas Y} {f : X → Y}
    (hf : RiemannAnalyticMap A B f)
    (e : OpenPartialHomeomorph X ℂ) (he : e ∈ A.charts)
    (g : OpenPartialHomeomorph Y ℂ) (hg : g ∈ B.charts)
    (x : X) (hx : x ∈ e.source) (hfx : f x ∈ g.source)
    (α : ℝ → X) (t : ℝ) (hα : ContinuousAt α t) (hαx : α t = x)
    (v : ℂ) (hv : HasDerivAt (fun s : ℝ => e (α s)) v t) :
    HasDerivAt (fun s : ℝ => g (f (α s)))
      (deriv (riemannChartMap e f g) (e x) * v) t := by
  let F := riemannChartMap e f g
  have hd : DifferentiableAt ℂ F (e x) :=
    (hf.2 e he g hg (e x) (riemannChartMapDomain_mem e f g x hx hfx)).differentiableAt
  have hreal : HasFDerivAt F ((fderiv ℂ F (e x)).restrictScalars ℝ) (e (α t)) := by
    rw [hαx]
    exact hd.hasFDerivAt.restrictScalars ℝ
  have hc := hreal.comp_hasDerivAt t hv
  have hactual : HasDerivAt (fun s : ℝ => g (f (α s)))
      (((fderiv ℂ F (e x)).restrictScalars ℝ) v) t := by
    apply hc.congr_of_eventuallyEq
    have hnear : ∀ᶠ s in 𝓝 t, α s ∈ e.source := by
      apply hα.eventually
      simpa only [hαx] using e.open_source.eventually_mem hx
    filter_upwards [hnear] with s hs
    change g (f (α s)) = g (f (e.symm (e (α s))))
    rw [e.left_inv hs]
  simpa only [ContinuousLinearMap.coe_restrictScalars', fderiv_eq_deriv_mul] using hactual

/-- Transport the same inward curves through an actual analytic
homeomorphism. Both original derivatives remain nonzero, their right
angle is unchanged, and every positive near-endpoint trace is retained. -/
theorem HasRegularOrthogonalInwardGerms.map_analyticHomeomorph
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {S : RiemannSurface Y}
    (f : X ≃ₜ Y) (hf : RiemannAnalyticMap R.toRiemannAtlas S.toRiemannAtlas f)
    {A L : Set X} {x : X} (h : HasRegularOrthogonalInwardGerms R A L x) :
    HasRegularOrthogonalInwardGerms S (f '' A) (f '' L) (f x) := by
  obtain ⟨α, β, e, v, w, he, hx, hαx, hβx, hcα, hcβ, hdα, hdβ,
    hv, hw, hangle, ε, hε, hin⟩ := h
  obtain ⟨g, hg, hfx⟩ := S.toRiemannAtlas.cover (f x)
  let d := deriv (riemannChartMap e f g) (e x)
  have hd : d ≠ 0 := analyticHomeomorph_chart_deriv_ne_zero f hf e he g hg x hx hfx
  have hDα := hf.curve_map_hasDerivAt e he g hg x hx hfx α 0 hcα hαx v hdα
  have hDβ := hf.curve_map_hasDerivAt e he g hg x hx hfx β 0 hcβ hβx w hdβ
  have hfv : d * v ≠ 0 := mul_ne_zero hd hv
  have hfw : d * w ≠ 0 := mul_ne_zero hd hw
  have hfα : ContinuousAt (f ∘ α) 0 := f.continuous.continuousAt.comp hcα
  have hfβ : ContinuousAt (f ∘ β) 0 := f.continuous.continuousAt.comp hcβ
  have hαf : (f ∘ α) 0 = f x := congrArg f hαx
  have hβf : (f ∘ β) 0 = f x := congrArg f hβx
  refine ⟨f ∘ α, f ∘ β, g, d * v, d * w, hg, hfx, hαf, hβf,
    hfα, hfβ, hDα, hDβ, hfv, hfw, ?_, ε, hε, ?_⟩
  · rw [S.toRiemannAtlas.intrinsicCurveAngle_eq g hg (f x) hfx
      (f ∘ α) (f ∘ β) 0 hfα hfβ hαf hβf (d * v) (d * w) hDα hDβ hfv hfw]
    have hsource := R.toRiemannAtlas.intrinsicCurveAngle_eq e he x hx α β 0
      hcα hcβ hαx hβx v w hdα hdβ hv hw
    rw [hsource] at hangle
    unfold riemannCurveAngle at hangle ⊢
    rw [hdα.deriv, hdβ.deriv] at hangle
    simp only [Function.comp_apply, hDα.deriv, hDβ.deriv]
    have hdiff := (hf.2 e he g hg (e x)
      (riemannChartMapDomain_mem e f g x hx hfx)).differentiableAt
    have hconformal := Auxiliary.Analysis.complexDifferentiable_conformalAt hdiff hd
    have hpreserve := InnerProductGeometry.ConformalAt.preserves_angle
      (hdiff.hasFDerivAt.restrictScalars ℝ) hconformal v w
    have heq : InnerProductGeometry.angle (d * v) (d * w) =
        InnerProductGeometry.angle v w := by
      simpa only [ContinuousLinearMap.coe_restrictScalars', fderiv_eq_deriv_mul] using hpreserve
    exact heq.trans hangle
  · intro t ht
    exact ⟨mem_image_of_mem f (hin t ht).1, mem_image_of_mem f (hin t ht).2⟩

end LowDimensionalTopology.Geometry.Surfaces
