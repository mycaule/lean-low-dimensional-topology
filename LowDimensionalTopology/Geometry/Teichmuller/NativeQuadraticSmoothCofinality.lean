module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticLiftedFiniteMinimum
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticMinimumNormalization
public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticPiecewiseSmoothDistance
public import LowDimensionalTopology.Geometry.Teichmuller.NativePathIntervalFibers

/-!
# Original smooth cofinality from an attained native minimum

For distinct fixed endpoints, the existing actual lifted finite minimum
and its smooth normalization give a smooth competitor no longer than any
supplied path. On the diagonal the original constant path has length zero.
The original epsilon-cofinality proposition follows with all its original
objects and parameters. No approximation construction is required.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Topology ENNReal

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC

/-- The exact original smooth-cofinality proposition follows from the
actual attained minimum and the actual source-smooth normalization. -/
theorem nativeQuadraticSmoothCofinality :
    ∀ {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X) (g : ℕ),
      2 ≤ g → R.HasGenus g →
      ∀ q : HolomorphicQuadraticDifferential R.toRiemannAtlas, q ≠ 0 →
      ∀ {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
        {p : UpperHalfPlane → X},
        letI := R.toRiemannAtlas.toChartedSpace
        letI := R.toRiemannAtlas.isManifold
        ∀ _hp : IsUniformization Γ p,
          let ψ : ℂ → ℂ := utm_liftQD (q : X → ℂ → ℂ) p
          let qH := upperHalfNativeQuadratic ψ
            (utm_liftQD_differentiableOn q.property _hp)
          letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
          ∀ {a b : UpperHalfPlane} (γ : Path a b),
            phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) γ < ⊤ →
            ∀ ε : NNReal, 0 < ε → ∃ δ : Path a b,
              HasPiecewiseSmoothChartSubdivision upperHalfNativeSurface δ ∧
              phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) δ ≤
                phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) γ + (ε : ENNReal) := by
  classical
  intro X _ R _g _hg _hgenus q hq Γ p
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let ψ := utm_liftQD (q : X → ℂ → ℂ) p
  let qH := upperHalfNativeQuadratic ψ (utm_liftQD_differentiableOn q.property hp)
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  dsimp only
  intro a b γ _hfinite ε _hε
  by_cases hab : a = b
  · subst b
    refine ⟨Path.refl a, hasPiecewiseSmoothChartSubdivision_refl upperHalfNativeSurface a, ?_⟩
    exact (quadraticLengthPath_refl upperHalfNativeSurface qH a).le.trans bot_le
  · obtain ⟨η, hηfinite, hηmin⟩ := exists_native_lifted_finite_minimum R q hq hp a b
    obtain ⟨δ, hδsm, _hδgeo, hδmin, _hδrange⟩ :=
      normalize_native_finite_minimum R q hq hp η hab hηfinite hηmin
    exact ⟨δ, hδsm, (hδmin γ).trans le_self_add⟩

end LowDimensionalTopology.Geometry.Teichmuller
