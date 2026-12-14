module

public import LowDimensionalTopology.Geometry.Surfaces.Riemann.TopologicalRiemannRoch
public import LowDimensionalTopology.Geometry.Surfaces.Topology.Genus.ClosedExistence
public import LowDimensionalTopology.External.Jacobians.TailDuality.TailDualityInjective

/-! A nowhere-zero actual holomorphic one-form forces the original handle genus to be one. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Surfaces
open Jacobians Jacobians.Dolbeault Jacobians.LaurentTail
universe u
variable {X : Type u} [TopologicalSpace X] (R : ClosedRiemannSurface X)

/-- The actual zero divisor is canonical when the given holomorphic covector
is nonzero at every point of the original complex surface. -/
theorem ClosedRiemannSurface.zero_isCanonicalDivisor_of_nonvanishing_form :
    let := R.t2Space
    let := R.compactSpace
    let := R.connectedSpace
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isManifold
    ∀ alpha : HolomorphicOneForms X, (∀ x, alpha.toFun x ≠ 0) → R.IsCanonicalDivisor 0 := by
  let := R.t2Space
  let := R.compactSpace
  let := R.connectedSpace
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  dsimp only
  intro alpha halpha
  have hlocal (p : X) : Jacobians.Montel.localRep alpha p p ≠ 0 := by
    intro hz
    exact halpha p (Jacobians.Montel.alpha_toFun_eq_zero_of_localRep_eq_zero alpha p p
      (mem_baseSet_trivializationAt ℂ _ p) hz)
  have horder (p : X) : (holToMero alpha).formOrderW p = 0 := by
    change meromorphicOrderAt (formCoeff (holToSection alpha) p) (chartAt ℂ p p) = 0
    rw [formCoeff_holToSection]
    exact omegaOrderAt_eq_zero_of_localRep_ne_zero alpha p (hlocal p)
  obtain ⟨p⟩ := (inferInstance : Nonempty X)
  refine ⟨holToMero alpha, ⟨p, ?_⟩, ?_⟩
  · rw [horder]
    exact WithTop.coe_ne_top
  · intro x
    rw [horder]
    rfl

/-- A nowhere-zero global holomorphic one-form has zero canonical degree;
the proved analytic-to-handle comparison therefore gives the original genus one. -/
theorem ClosedRiemannSurface.hasGenus_one_of_nonvanishing_form :
    let := R.t2Space
    let := R.compactSpace
    let := R.connectedSpace
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isManifold
    ∀ alpha : HolomorphicOneForms X, (∀ x, alpha.toFun x ≠ 0) → R.HasGenus 1 := by
  let := R.t2Space
  let := R.compactSpace
  let := R.connectedSpace
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  dsimp only
  intro alpha halpha
  obtain ⟨g, hg⟩ := R.exists_hasGenus
  have hK := R.zero_isCanonicalDivisor_of_nonvanishing_form alpha halpha
  have hdeg := (R.canonicalDivisor_degree_and_dimension hK hg).1
  rw [Jacobians.Divisor.deg_zero] at hdeg
  have heq : g = 1 := by omega
  simpa only [heq] using hg

end LowDimensionalTopology.Geometry.Surfaces
