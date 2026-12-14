/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import LowDimensionalTopology.Geometry.Teichmuller.FiniteAnalyticInvariantCoordinates
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalModuliBersAction

/-! Finite stabilizers in the original ambient Bers coordinates. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC
open TeichmullerSpace

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hΓ : IsFuchsian Γ) {p : UpperHalfPlane → X}
    (hp : letI := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)

local notation "E" => Fin (3 * g - 3) → ℂ
local notation "hfree" =>
  @s27g_actsFreely X inferInstance R.toRiemannAtlas.toChartedSpace Γ p hp
local notation "Bers" => bersCoordinates R hg hgenus
  (canonicalHandleGroupPresentation g) hΓ hfree hp
local notation "A" => originalModuliBersAction R hg hgenus hΓ hp

/-- A finite subgroup fixing an original Bers point admits actual holomorphic
linearizing coordinates on an invariant neighborhood inside the Bers domain. -/
theorem originalModuliBersAction_finite_linearization
    (Δ : Subgroup (MappingClassGroup R)) [Finite Δ]
    (z : E) (hz : z ∈ range Bers) (hfixed : ∀ χ : Δ, A χ z = z) :
    ∃ e : OpenPartialHomeomorph E E,
      z ∈ e.source ∧ e.source ⊆ range Bers ∧ e z = 0 ∧
      AnalyticOnNhd ℂ e e.source ∧ AnalyticOnNhd ℂ e.symm e.target ∧
      HasFDerivAt e (ContinuousLinearMap.id ℂ E) z ∧
      (∀ χ : Δ, ∀ x ∈ e.source, A χ x ∈ e.source) ∧
      (∀ χ : Δ, ∀ x, e (A χ x) = fderiv ℂ (A χ) z (e x)) := by
  let := Fintype.ofFinite Δ
  exact FiniteAnalytic.exists_invariant_analytic_linearization
    ((A).comp Δ.subtype) (range Bers)
    (isOpen_range_bersCoordinates R hg hgenus (canonicalHandleGroupPresentation g) hΓ hfree hp)
    z hz hfixed (fun χ x hx => analyticAt_originalModuliBersAction R hg hgenus hΓ hp χ x hx)

end LowDimensionalTopology.Geometry.Teichmuller
