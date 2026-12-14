module

public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticFiniteMinimumFibers
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticCompactTraceZeros
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticLipschitzNormalization

/-!
# Finitely many zero times of a normalized actual quadratic minimum

Injectivity converts the established finite set of zeros on the compact
trace into finitely many times. The exact monotone factorization, original
weighted length, and minimum of the supplied path are retained.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped ENNReal NNReal Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC LowDimensionalTopology.Unproved.Teichmuller

/-- An injective actual path meets the zeros of the same lifted coefficient
at finitely many times. Endpoints are included. -/
theorem native_quadratic_injective_path_zero_times_finite
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : UpperHalfPlane → X} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ _hp : IsUniformization Γ p, ∀ {a b : UpperHalfPlane} (γ : Path a b),
      Function.Injective γ →
      {t : unitInterval | utm_liftQD (q : X → ℂ → ℂ) p (γ t : ℂ) = 0}.Finite := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp a b γ hinj
  apply Set.Finite.of_injOn (f := fun t : unitInterval => (γ t : ℂ))
    (t := {z | z ∈ Set.range (fun t : unitInterval => (γ t : ℂ)) ∧
      utm_liftQD (q : X → ℂ → ℂ) p z = 0})
  · intro t ht
    exact ⟨⟨t, rfl⟩, ht⟩
  · intro s _ t _ heq
    exact hinj (UpperHalfPlane.coe_injective heq)
  · exact native_quadratic_path_trace_zeros_finite R q hq hp γ

/-- A finite minimum of the original lifted length is injective and has
finitely many genuine zero times when its actual clock has no pauses. -/
theorem native_quadratic_nonpausing_minimum_injective_zero_times
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : UpperHalfPlane → X} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
        (utm_liftQD_differentiableOn q.property hp)
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ {a b : UpperHalfPlane} (γ : Path a b),
        phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) γ < ⊤ →
        (∀ η : Path a b, phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) γ ≤
          phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) η) →
        NativePathHasNoPause γ →
        Function.Injective γ ∧
          {t : unitInterval | utm_liftQD (q : X → ℂ → ℂ) p (γ t : ℂ) = 0}.Finite := by
  let := R.t2Space
  let := R.connectedSpace
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let ψ : ℂ → ℂ := utm_liftQD (q : X → ℂ → ℂ) p
  let qH := upperHalfNativeQuadratic ψ (utm_liftQD_differentiableOn q.property hp)
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  let := upperHalfNativeSurface.t2Space
  let := upperHalfNativeSurface.connectedSpace
  let := upperHalfNativeSurface.toRiemannAtlas.isManifold
  dsimp only
  intro a b γ hfinite hmin hclock
  have hqne : (q : X → ℂ → ℂ) ≠ 0 := fun hzero => hq (Subtype.ext hzero)
  obtain ⟨z, hz, hψz⟩ := utm_liftQD_ne q.property hqne hp
  have hqHne : (qH : UpperHalfPlane → ℂ → ℂ) ≠ 0 := by
    intro hzero
    have heq : (qH : UpperHalfPlane → ℂ → ℂ) ⟨z, hz⟩ z = 0 :=
      congrFun (congrFun hzero ⟨z, hz⟩) z
    change upperHalf.indicator ψ z = 0 at heq
    rw [Set.indicator_of_mem hz] at heq
    exact hψz heq
  have hinj := quadratic_finite_nonpausing_minimum_injective
    qH.property hqHne γ hfinite hmin hclock
  exact ⟨hinj, native_quadratic_injective_path_zero_times_finite R q hq hp γ hinj⟩

/-- A supplied finite minimum admits an injective Lipschitz representative
with finitely many zero times and the exact original monotone clock. -/
theorem normalize_native_finite_minimum_finite_zero_times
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
          NativePathHasNoPause δ ∧ Function.Injective δ ∧
          {t : unitInterval | utm_liftQD (q : X → ℂ → ℂ) p (δ t : ℂ) = 0}.Finite ∧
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
  obtain ⟨δ, K, hclock, hLip, hlength, hδmin, hgeo, htrace, hfactor⟩ :=
    normalize_native_finite_minimum_lipschitz R q hq hp γ hab hfinite hmin
  have hδfinite : phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) δ < ⊤ :=
    hlength.symm.trans_lt hfinite
  obtain ⟨hinj, hzero⟩ := native_quadratic_nonpausing_minimum_injective_zero_times
    R q hq hp δ hδfinite hδmin hclock
  exact ⟨δ, K, hclock, hinj, hzero, hLip, hlength, hδmin, hgeo, htrace, hfactor⟩

end LowDimensionalTopology.Geometry.Teichmuller
