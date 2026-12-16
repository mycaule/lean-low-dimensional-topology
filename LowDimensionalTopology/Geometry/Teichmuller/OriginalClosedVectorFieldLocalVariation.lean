module

public import LowDimensionalTopology.Geometry.Teichmuller.MappingClassGroup
public import LowDimensionalTopology.Geometry.Teichmuller.RiemannianConformality
public import LowDimensionalTopology.Geometry.Teichmuller.SmoothFormInterior
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalMetricGreenPartition
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalVectorLocalization
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalVectorVariationComposition

/-!
# Actual local variations of every original smooth vector field

The finite original-chart partition localizes the prescribed native field.
Each localized field has an actual chart-supported variation. Their finite
composition has the original field as its initial velocity, because the
unchanged partition weights sum to one.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set
open scoped Manifold ContDiff BigOperators

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces OriginalMetricGreen OriginalVectorVariation AtlasMetricConstruction
universe u

/-- Every original smooth vector field is the actual initial velocity of a
jointly smooth local family in the original homotopy-identity subgroup. -/
theorem originalClosedVectorFieldLocalVariation {X : Type u} [TopologicalSpace X]
    (R : ClosedRiemannSurface X) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isRealManifold
    ∀ V : FormInterior.SmoothVectorField 𝓘(ℝ, ℂ) (M := X),
      ∃ (epsilon : ℝ), 0 < epsilon ∧
        ∃ Phi : ℝ → ↥(OrientedSurfaceAut.homotopyIdentitySubgroup R),
          (∀ x : X, (Phi 0).val.smooth.toHomeomorph x = x) ∧
          ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
            (fun p : ℝ × X => (Phi p.1).val.smooth.toHomeomorph p.2)
            (Set.Ioo (-epsilon) epsilon ×ˢ Set.univ) ∧
          ∀ (e : OriginalComplexChart R.toRiemannSurface)
              (x : X) (hx : x ∈ e.val.source),
            HasDerivAt (fun t : ℝ => e.val ((Phi t).val.smooth.toHomeomorph x))
              (SmoothSurfaceEquiv.originalChartDifferentialEquiv e x hx (V x)) 0 := by
  classical
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isRealManifold
  intro _ _ V
  obtain ⟨ρ, s, hsub, _hoff, hsum⟩ := exists_finite_chart_partition R
  have hlocal (i : X) := exists_localized_native_variation R
    (chosenChart R.toRiemannSurface i) (ρ i) (hsub i) (ρ i).contMDiff V
  choose ε hε Phi hzero hs hv using hlocal
  obtain ⟨δ, hδ, hzero', hs', hv'⟩ := exists_finite_composition_variation R s.toList
    Phi (fun i x => ρ i x • V x) (fun i _ => ⟨ε i, hε i, hzero i, hs i, hv i⟩)
  have hsumV (x : X) : (s.toList.map (fun i => ρ i x • V x)).sum = V x := by
    rw [Finset.sum_map_toList, ← Finset.sum_smul, hsum x, one_smul]
  refine ⟨δ, hδ, (fun t => (s.toList.map (fun i => Phi i t)).prod), hzero', hs', ?_⟩
  intro e x hx
  simpa only [hsumV x] using hv' e x hx

end LowDimensionalTopology.Geometry.Teichmuller
