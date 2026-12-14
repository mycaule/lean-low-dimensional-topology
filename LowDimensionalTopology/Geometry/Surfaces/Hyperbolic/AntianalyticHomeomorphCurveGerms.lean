module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.AnalyticHomeomorphCurveGerms
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.AntianalyticMapTransport

/-! Actual antiholomorphic homeomorphisms preserve original regular
orthogonal inward germs. The nonzero coordinate derivative is proved from
the actual chart homeomorphism, without an inverse-analyticity assumption. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ComplexConjugate
namespace LowDimensionalTopology.Geometry.Surfaces

/-- Conjugating an actual antiholomorphic chart homeomorphism gives an
analytic open partial homeomorphism, whose derivative is genuinely nonzero. -/
theorem antianalyticHomeomorph_chart_deriv_ne_zero
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A : RiemannAtlas X} {B : RiemannAtlas Y}
    (f : X ≃ₜ Y) (hf : RiemannAntianalyticMap A B f)
    (e : OpenPartialHomeomorph X ℂ) (he : e ∈ A.charts)
    (g : OpenPartialHomeomorph Y ℂ) (hg : g ∈ B.charts)
    (x : X) (hx : x ∈ e.source) (hfx : f x ∈ g.source) :
    deriv (fun z => conj (riemannChartMap e f g z)) (e x) ≠ 0 := by
  let F := (riemannHomeomorphChart e f g).trans
    Complex.conjLIE.toHomeomorph.toOpenPartialHomeomorph
  have hsource : F.source = riemannChartMapDomain e f g := by
    simp only [F, OpenPartialHomeomorph.trans_source,
      Homeomorph.toOpenPartialHomeomorph_source, preimage_univ, inter_univ,
      riemannHomeomorphChart_source]
  have hFd : DifferentiableOn ℂ F F.source := by
    rw [hsource]
    exact hf.2 e he g hg
  have hz : e x ∈ F.source := by
    rw [hsource]
    exact riemannChartMapDomain_mem e f g x hx hfx
  exact openPartialHomeomorph_analytic_forward_deriv_ne_zero F
    (hFd.analyticOnNhd F.open_source) (e x) hz

/-- The actual transformed derivative is conjugation of the complex
derivative times the original velocity, in the specified original charts. -/
theorem RiemannAntianalyticMap.curve_map_hasDerivAt
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A : RiemannAtlas X} {B : RiemannAtlas Y} {f : X → Y}
    (hf : RiemannAntianalyticMap A B f)
    (e : OpenPartialHomeomorph X ℂ) (he : e ∈ A.charts)
    (g : OpenPartialHomeomorph Y ℂ) (hg : g ∈ B.charts)
    (x : X) (hx : x ∈ e.source) (hfx : f x ∈ g.source)
    (α : ℝ → X) (t : ℝ) (hα : ContinuousAt α t) (hαx : α t = x)
    (v : ℂ) (hv : HasDerivAt (fun s : ℝ => e (α s)) v t) :
    HasDerivAt (fun s : ℝ => g (f (α s)))
      (conj (deriv (fun z => conj (riemannChartMap e f g z)) (e x) * v)) t := by
  let F : ℂ → ℂ := fun z => conj (riemannChartMap e f g z)
  have hd : DifferentiableAt ℂ F (e x) :=
    (hf.2 e he g hg).differentiableAt
      ((riemannChartMapDomain_isOpen e f g hf.1).mem_nhds
        (riemannChartMapDomain_mem e f g x hx hfx))
  have hreal : HasFDerivAt F ((fderiv ℂ F (e x)).restrictScalars ℝ) (e (α t)) := by
    rw [hαx]
    exact hd.hasFDerivAt.restrictScalars ℝ
  have hc := hreal.comp_hasDerivAt t hv
  have hactual : HasDerivAt (fun s : ℝ => conj (g (f (α s))))
      (deriv F (e x) * v) t := by
    have hh : HasDerivAt (F ∘ (fun s : ℝ => e (α s))) (deriv F (e x) * v) t := by
      simpa only [ContinuousLinearMap.coe_restrictScalars', fderiv_eq_deriv_mul] using hc
    apply hh.congr_of_eventuallyEq
    have hnear : ∀ᶠ s in 𝓝 t, α s ∈ e.source := by
      apply hα.eventually
      simpa only [hαx] using e.open_source.eventually_mem hx
    filter_upwards [hnear] with s hs
    change conj (g (f (α s))) = conj (g (f (e.symm (e (α s)))))
    rw [e.left_inv hs]
  have hcj := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t hactual
  simpa only [Function.comp_def, Complex.conjCLE_apply, ContinuousLinearEquiv.coe_coe,
    Complex.conj_conj] using hcj

/-- Preserve the same original inward curves, both nonzero derivatives,
and their right angle through an actual antiholomorphic homeomorphism. -/
theorem HasRegularOrthogonalInwardGerms.map_antianalyticHomeomorph
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {S : RiemannSurface Y}
    (f : X ≃ₜ Y) (hf : RiemannAntianalyticMap R.toRiemannAtlas S.toRiemannAtlas f)
    {A L : Set X} {x : X} (h : HasRegularOrthogonalInwardGerms R A L x) :
    HasRegularOrthogonalInwardGerms S (f '' A) (f '' L) (f x) := by
  obtain ⟨α, β, e, v, w, he, hx, hαx, hβx, hcα, hcβ, hdα, hdβ,
    hv, hw, hangle, ε, hε, hin⟩ := h
  obtain ⟨g, hg, hfx⟩ := S.toRiemannAtlas.cover (f x)
  let F : ℂ → ℂ := fun z => conj (riemannChartMap e f g z)
  let d := deriv F (e x)
  have hd : d ≠ 0 := antianalyticHomeomorph_chart_deriv_ne_zero f hf e he g hg x hx hfx
  have hDα := hf.curve_map_hasDerivAt e he g hg x hx hfx α 0 hcα hαx v hdα
  have hDβ := hf.curve_map_hasDerivAt e he g hg x hx hfx β 0 hcβ hβx w hdβ
  have hfv : conj (d * v) ≠ 0 := by simpa using mul_ne_zero hd hv
  have hfw : conj (d * w) ≠ 0 := by simpa using mul_ne_zero hd hw
  have hfα : ContinuousAt (f ∘ α) 0 := f.continuous.continuousAt.comp hcα
  have hfβ : ContinuousAt (f ∘ β) 0 := f.continuous.continuousAt.comp hcβ
  have hαf : (f ∘ α) 0 = f x := congrArg f hαx
  have hβf : (f ∘ β) 0 = f x := congrArg f hβx
  refine ⟨f ∘ α, f ∘ β, g, conj (d * v), conj (d * w), hg, hfx, hαf, hβf,
    hfα, hfβ, hDα, hDβ, hfv, hfw, ?_, ε, hε, ?_⟩
  · rw [S.toRiemannAtlas.intrinsicCurveAngle_eq g hg (f x) hfx
      (f ∘ α) (f ∘ β) 0 hfα hfβ hαf hβf (conj (d * v)) (conj (d * w)) hDα hDβ hfv hfw]
    have hsource := R.toRiemannAtlas.intrinsicCurveAngle_eq e he x hx α β 0
      hcα hcβ hαx hβx v w hdα hdβ hv hw
    rw [hsource] at hangle
    unfold riemannCurveAngle at hangle ⊢
    rw [hdα.deriv, hdβ.deriv] at hangle
    simp only [Function.comp_apply, hDα.deriv, hDβ.deriv]
    have hdiff : DifferentiableAt ℂ F (e x) :=
      (hf.2 e he g hg).differentiableAt
        ((riemannChartMapDomain_isOpen e f g hf.1).mem_nhds
          (riemannChartMapDomain_mem e f g x hx hfx))
    have hconformal := Auxiliary.Analysis.complexDifferentiable_conformalAt hdiff hd
    have hpreserve := InnerProductGeometry.ConformalAt.preserves_angle
      (hdiff.hasFDerivAt.restrictScalars ℝ) hconformal v w
    have hmul : InnerProductGeometry.angle (d * v) (d * w) =
        InnerProductGeometry.angle v w := by
      simpa only [ContinuousLinearMap.coe_restrictScalars', fderiv_eq_deriv_mul] using hpreserve
    exact (Complex.conjLIE.toLinearIsometry.angle_map (d * v) (d * w)).trans (hmul.trans hangle)
  · intro t ht
    exact ⟨mem_image_of_mem f (hin t ht).1, mem_image_of_mem f (hin t ht).2⟩

end LowDimensionalTopology.Geometry.Surfaces
