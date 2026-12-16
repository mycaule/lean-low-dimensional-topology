module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeNonpausingArcLengthParameter
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticFiniteTraceLength
public import LowDimensionalTopology.Geometry.Teichmuller.NativeFiniteQuadraticMinimum

/-! # Lipschitz normalization of a finite minimum -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped ENNReal NNReal

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC

/-- A finite actual minimum has a non-pausing Lipschitz representative
with the same length and trace and an exact continuous monotone clock. -/
theorem normalize_native_finite_minimum_lipschitz
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : UpperHalfPlane → X} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
        (utm_liftQD_differentiableOn q.property hp)
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ {a b : UpperHalfPlane} (γ : Path a b), a ≠ b →
        phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) γ < ⊤ →
        (∀ η : Path a b, phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) γ ≤
          phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) η) →
        ∃ (δ : Path a b) (K : NNReal),
          NativePathHasNoPause δ ∧
          LipschitzOnWith K (fun u : ℝ => (δ.extend u : ℂ)) (Icc 0 1) ∧
          phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) γ =
            phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) δ ∧
          (∀ η : Path a b, phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) δ ≤
            phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) η) ∧
          IsNativeQuadraticLocalGeodesic (qH : UpperHalfPlane → ℂ → ℂ) δ ∧
          Set.range δ = Set.range γ ∧
          ∃ (σ : unitInterval → unitInterval) (hσ : Continuous σ)
            (hσ0 : σ 0 = 0) (hσ1 : σ 1 = 1),
            Monotone σ ∧ γ = δ.reparam σ hσ hσ0 hσ1 := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
    (utm_liftQD_differentiableOn q.property hp)
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  dsimp only
  intro a b γ hab hfinite hmin
  have hγLip := nativeH_lipschitz_of_length_lt_top
    (qH : UpperHalfPlane → ℂ → ℂ) γ hfinite
  obtain ⟨δ, K, σ, hσ, hσ0, hσ1, hNoPause, hδLip, hσmono, hEq⟩ :=
    native_path_nonpausing_arclength_parameter γ hab hγLip
  have hlength := native_length_eq_reparam_of_lipschitz R q hp γ δ σ hσ hσ0 hσ1
    hσmono hEq hγLip ⟨K, hδLip⟩
  have hδfinite : phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) δ < ⊤ :=
    hlength.symm.trans_lt hfinite
  have hδmin (η : Path a b) :
      phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) δ ≤
        phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) η :=
    hlength.symm.trans_le (hmin η)
  refine ⟨δ, K, hNoPause, hδLip, hlength, hδmin,
    ⟨native_finite_allPathMinimum_isPhiGeodesic R q hq hp δ hδfinite hδmin,
      Or.inr hNoPause⟩, ?_, σ, hσ, hσ0, hσ1, hσmono, hEq⟩
  rw [hEq, Path.range_reparam]

end LowDimensionalTopology.Geometry.Teichmuller
