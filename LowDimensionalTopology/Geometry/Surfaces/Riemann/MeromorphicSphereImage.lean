module

public import LowDimensionalTopology.Geometry.Surfaces.Riemann.AnalyticOpenMapping
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.RiemannManifoldEquivalences
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.RiemannRoch
public import LowDimensionalTopology.External.Jacobians.ProperDegree.ToSphereGeneral

/-!
# The actual sphere image of an original meromorphic function

The existing meromorphic sphere map sends genuine poles to infinity and uses
the repaired meromorphic value at every other point. Its two target charts
are exactly the original sphere charts. The nonconstant functions supplied
by analytic Riemann–Roch therefore give open surjections onto that same sphere.

The meromorphic map and Riemann–Roch producers are Rado Kirov's existing
Apache-2.0 Jacobians development; their retained source records are in
`External/Jacobians/UPSTREAM.json` and `PROVENANCE.md`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LowDimensionalTopology.Geometry.Surfaces

open Set
open scoped Manifold ContDiff Jacobians.RiemannSphere

private theorem jacobiansSphereCharts_eq :
    (RiemannAtlas.ofManifold Jacobians.RiemannSphere).charts = sphereRiemannAtlas.charts := by
  change {Jacobians.RiemannSphere.chartCoe, Jacobians.RiemannSphere.chartInfty} =
    {sphereFiniteChart, sphereInfinityChart}
  have he : Jacobians.RiemannSphere.inversionHomeomorph = sphereReciprocalHomeomorph := by
    apply Homeomorph.ext
    intro z
    induction z using OnePoint.rec <;> rfl
  have hinf : Jacobians.RiemannSphere.chartInfty = sphereInfinityChart := by
    unfold Jacobians.RiemannSphere.chartInfty sphereInfinityChart
    rw [he]
    rfl
  rw [hinf]
  rfl

universe u

variable {X : Type u} [TopologicalSpace X]

/-- The unchanged repaired meromorphic sphere map is analytic in the original source
atlas and the original two-chart sphere atlas. -/
theorem ClosedRiemannSurface.meromorphicSphereMap_analytic (R : ClosedRiemannSurface X) :
    let := R.t2Space
    let := R.compactSpace
    let := R.connectedSpace
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isManifold
    ∀ f : Jacobians.MeromorphicFunction X,
      RiemannAnalyticMap R.toRiemannAtlas sphereRiemannAtlas f.toRiemannSphere := by
  let := R.t2Space
  let := R.compactSpace
  let := R.connectedSpace
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  dsimp only
  intro f
  have hn := riemannAnalyticMap_of_contMDiff_ofManifold f.contMDiff_toRiemannSphere
  change RiemannAnalyticMap R.toRiemannAtlas
    (RiemannAtlas.ofManifold Jacobians.RiemannSphere) f.toRiemannSphere at hn
  refine ⟨hn.continuous, fun e he g hg => hn.2 e he g ?_⟩
  rwa [jacobiansSphereCharts_eq]

/-- A genuinely nonconstant meromorphic function on the same original closed surface
has an open, surjective sphere map, including at its zeros, poles and branch points. -/
theorem ClosedRiemannSurface.meromorphicSphereMap_open_surjective (R : ClosedRiemannSurface X) :
    let := R.t2Space
    let := R.compactSpace
    let := R.connectedSpace
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isManifold
    ∀ (f : Jacobians.MeromorphicFunction X), (∃ x, f.orderAtPoint x ≠ 0) →
      IsOpenMap f.toRiemannSphere ∧ Function.Surjective f.toRiemannSphere := by
  let := R.t2Space
  let := R.compactSpace
  let := R.connectedSpace
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  dsimp only
  intro f hf
  have ha := R.meromorphicSphereMap_analytic f
  have hnc := f.toRiemannSphere_not_isConstant hf
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  have hpair : ∃ a b : X, f.toRiemannSphere a ≠ f.toRiemannSphere b := by
    classical
    by_contra! heq
    exact hnc ⟨f.toRiemannSphere x₀, fun x => heq x x₀⟩
  exact ⟨ha.isOpenMap_of_nonconstant hpair, ha.surjective_of_nonconstant hpair⟩

/-- The nonconstant meromorphic witness produced by analytic Riemann–Roch maps the
same original closed surface openly and surjectively onto the original sphere. -/
theorem ClosedRiemannSurface.exists_surjective_meromorphicSphereMap (R : ClosedRiemannSurface X) :
    let := R.t2Space
    let := R.compactSpace
    let := R.connectedSpace
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isManifold
    ∃ (D : Jacobians.Divisor X) (f : Jacobians.MeromorphicFunction X),
      f ∈ Jacobians.linearSystem D ∧ ¬ Jacobians.Dolbeault.IsGermConstant f ∧
        RiemannAnalyticMap R.toRiemannAtlas sphereRiemannAtlas f.toRiemannSphere ∧
          IsOpenMap f.toRiemannSphere ∧ Function.Surjective f.toRiemannSphere := by
  let := R.t2Space
  let := R.compactSpace
  let := R.connectedSpace
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  obtain ⟨D, f, hfD, hf⟩ := Jacobians.Dolbeault.exists_nonconstant_meromorphic (X := X)
  have horder : ∃ x, f.orderAtPoint x ≠ 0 := by
    by_contra! hzero
    apply hf
    apply Jacobians.germ_eq_const_of_mem_linearSystem_zero f
    intro x
    change (0 : WithTop ℤ) ≤ f.orderW x
    exact (Jacobians.untop₀_nonneg_iff (α := f.orderW x)).mp (by
      change 0 ≤ f.orderAtPoint x
      rw [hzero x])
  obtain ⟨hopen, hsurj⟩ := R.meromorphicSphereMap_open_surjective f horder
  exact ⟨D, f, hfD, hf, R.meromorphicSphereMap_analytic f, hopen, hsurj⟩

end LowDimensionalTopology.Geometry.Surfaces
