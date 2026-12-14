module

public import LowDimensionalTopology.Geometry.Surfaces.Riemann.RiemannManifoldEquivalences
public import LowDimensionalTopology.External.Jacobians.Forms.HolomorphicForms
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-! Local analytic scalar representatives and nonzero chart differentials. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Surfaces
universe u
variable {X : Type u} [TopologicalSpace X]

/-- Every actual original complex chart has a nonzero derivative throughout
its source; invertibility follows from its actual analytic inverse. -/
theorem RiemannAtlas.mfderiv_chart_ne_zero (A : RiemannAtlas X)
    (e : OpenPartialHomeomorph X ℂ) (he : e ∈ A.charts) (x : X) (hx : x ∈ e.source) :
    let := A.toChartedSpace
    mfderiv 𝓘(ℂ) 𝓘(ℂ) (e : X → ℂ) x ≠ 0 := by
  let := A.toChartedSpace
  let := A.isManifold
  have hE : e.MDifferentiable 𝓘(ℂ) 𝓘(ℂ) :=
    mdifferentiable_of_mem_atlas (I := 𝓘(ℂ)) (e := e) he
  dsimp only
  intro hz
  obtain ⟨v, hv⟩ := (hE.mfderiv_bijective hx).2 (1 : ℂ)
  rw [hz] at hv
  change (0 : ℂ) = 1 at hv
  exact zero_ne_one hv

/-- A function holomorphic near a point of any actual original chart has
an ordinary analytic scalar expression in that chart, with its values retained. -/
theorem RiemannAtlas.exists_analytic_chart_expression (A : RiemannAtlas X)
    (e : OpenPartialHomeomorph X ℂ) (he : e ∈ A.charts) (x : X) (hx : x ∈ e.source)
    (F : X → ℂ)
    (hF : let := A.toChartedSpace
      ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F y) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (e x) ∧ ∀ᶠ y in 𝓝 x, g (e y) = F y := by
  let := A.toChartedSpace
  let := A.isManifold
  let g : ℂ → ℂ := fun z => F (e.symm z)
  have hdiff : ∀ᶠ z in 𝓝 (e x), DifferentiableAt ℂ g z := by
    filter_upwards [(e.tendsto_symm hx).eventually hF, e.open_target.mem_nhds (e.map_source hx)]
      with z hz hze
    have hcomp := hz.comp z (mdifferentiableAt_atlas_symm (I := 𝓘(ℂ)) (e := e) he hze)
    exact mdifferentiableAt_iff_differentiableAt.mp hcomp
  refine ⟨g, Complex.analyticAt_iff_eventually_differentiableAt.mpr hdiff, ?_⟩
  filter_upwards [e.open_source.mem_nhds hx] with y hy
  exact congrArg F (e.left_inv hy)

end LowDimensionalTopology.Geometry.Surfaces
