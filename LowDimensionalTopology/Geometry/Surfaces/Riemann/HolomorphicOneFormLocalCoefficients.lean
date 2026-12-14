module

public import LowDimensionalTopology.Geometry.Surfaces.Riemann.HolomorphicOneFormLocalCharts
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.NonvanishingHolomorphicOneFormGenus

/-!
Analytic scalar chart coefficients assemble the actual analytic cotangent
section used by `Jacobians.HolomorphicOneForms`. The underlying covector
section is retained literally.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped Manifold ContDiff Bundle

namespace LowDimensionalTopology.Geometry.Surfaces
universe u
variable {X : Type u} [TopologicalSpace X]

private theorem analytic_differential_section [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {F : X → ℂ} {p : X}
    (hF : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω F p) :
    ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ, ℂ →L[ℂ] ℂ)) ω
      (fun x : X => Bundle.TotalSpace.mk' (ℂ →L[ℂ] ℂ)
        (E := fun y : X => TangentSpace 𝓘(ℂ) y →L[ℂ] (Bundle.Trivial X ℂ) y)
        x (mfderiv 𝓘(ℂ) 𝓘(ℂ) F x)) p := by
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  have h := hF.mfderiv_const (m := ω) (by simp)
  convert h using 3 with x
  simp only [inTangentCoordinates, ContinuousLinearMap.inCoordinates,
    Bundle.Trivial.continuousLinearMapAt_trivialization,
    Bundle.Trivial.fiberBundle_trivializationAt',
    ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp, mfld_simps]
  rfl

/-- A globally given covector section whose actual local coefficients are
holomorphic is a holomorphic one-form, with precisely that section as its value. -/
theorem ClosedRiemannSurface.exists_holomorphicOneForm_of_local_coefficients
    (R : ClosedRiemannSurface X) :
    let := R.t2Space
    let := R.compactSpace
    let := R.connectedSpace
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isManifold
    ∀ sigma : ∀ x : X, TangentSpace 𝓘(ℂ) x →L[ℂ] ℂ,
      (∀ p, ∃ e : OpenPartialHomeomorph X ℂ, e ∈ R.toRiemannAtlas.charts ∧
        p ∈ e.source ∧ ∃ g : ℂ → ℂ, AnalyticAt ℂ g (e p) ∧
          ∀ᶠ y in 𝓝 p, sigma y = g (e y) • mfderiv 𝓘(ℂ) 𝓘(ℂ) (e : X → ℂ) y) →
      ∃ alpha : Jacobians.HolomorphicOneForms X, alpha.toFun = sigma := by
  let := R.t2Space
  let := R.compactSpace
  let := R.connectedSpace
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  dsimp only
  intro sigma hlocal
  refine ⟨{ toFun := sigma, contMDiff_toFun := ?_ }, rfl⟩
  intro p
  obtain ⟨e, he, hp, g, hg, hrep⟩ := hlocal p
  have heSmooth : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (e : X → ℂ) p :=
    contMDiffAt_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (I := 𝓘(ℂ)) (n := ω) he) hp
  have hgSmooth : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (fun y : X => g (e y)) p :=
    hg.contDiffAt.contMDiffAt.comp p heSmooth
  have hsection := hgSmooth.smul_section (analytic_differential_section heSmooth)
  apply hsection.congr_of_eventuallyEq
  filter_upwards [hrep] with y hy
  exact congrArg (Bundle.TotalSpace.mk' (ℂ →L[ℂ] ℂ) y) hy

/-- The local coefficient criterion and pointwise nonvanishing suffice for
the original topological genus-one conclusion. -/
theorem ClosedRiemannSurface.hasGenus_one_of_nonvanishing_local_coefficients
    (R : ClosedRiemannSurface X) :
    let := R.t2Space
    let := R.compactSpace
    let := R.connectedSpace
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isManifold
    ∀ sigma : ∀ x : X, TangentSpace 𝓘(ℂ) x →L[ℂ] ℂ,
      (∀ p, ∃ e : OpenPartialHomeomorph X ℂ, e ∈ R.toRiemannAtlas.charts ∧
        p ∈ e.source ∧ ∃ g : ℂ → ℂ, AnalyticAt ℂ g (e p) ∧
          ∀ᶠ y in 𝓝 p, sigma y = g (e y) • mfderiv 𝓘(ℂ) 𝓘(ℂ) (e : X → ℂ) y) →
      (∀ x, sigma x ≠ 0) → R.HasGenus 1 := by
  let := R.t2Space
  let := R.compactSpace
  let := R.connectedSpace
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  dsimp only
  intro sigma hlocal hnonzero
  obtain ⟨alpha, halpha⟩ := R.exists_holomorphicOneForm_of_local_coefficients sigma hlocal
  apply R.hasGenus_one_of_nonvanishing_form alpha
  simpa only [halpha] using hnonzero

end LowDimensionalTopology.Geometry.Surfaces
