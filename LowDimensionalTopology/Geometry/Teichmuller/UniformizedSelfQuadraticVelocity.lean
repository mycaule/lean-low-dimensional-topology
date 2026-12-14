module

public import LowDimensionalTopology.Geometry.Teichmuller.UniformizedTeichmullerSelfGeodesic
public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticVelocityComponents

/-! Actual quadratic velocities under an area-normalized Teichmüller lift. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology UpperHalfPlane Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC

/-- At every regular point where the original and image clocks are
differentiable, their intrinsic flat velocity components scale reciprocally. -/
theorem uniformizedSelfTeichmuller_quadratic_velocity
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    {f : X ≃ₜ X} {k : ℝ}
    (hf : let := R.toRiemannAtlas.toChartedSpace
      IsTeichmullerMap f (q : X → ℂ → ℂ)
        ((((1 + k) / (1 - k) : ℝ) : ℂ) • (q : X → ℂ → ℂ)) k)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : ℍ → X} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ (_hp : IsUniformization Γ p) (F : ℍ ≃ₜ ℍ) (_hF : ∀ z, p (F z) = f (p z))
      (γ : ℝ → ℍ) (t : ℝ),
      DifferentiableAt ℝ (fun u => (γ u : ℂ)) t →
      DifferentiableAt ℝ (fun u => (F (γ u) : ℂ)) t →
      utm_liftQD (q : X → ℂ → ℂ) p (γ t : ℂ) ≠ 0 →
      let ψ := utm_liftQD (q : X → ℂ → ℂ) p
      let v := ψ (γ t : ℂ) * deriv (fun u => (γ u : ℂ)) t ^ 2
      let w := ψ (F (γ t) : ℂ) * deriv (fun u => (F (γ u) : ℂ)) t ^ 2
      quadraticHorizontalSquare w = ((1 + k) / (1 - k)) * quadraticHorizontalSquare v ∧
        quadraticVerticalSquare w = ((1 + k) / (1 - k))⁻¹ * quadraticVerticalSquare v := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  let := R.t2Space
  let := R.connectedSpace
  intro hp F hF γ t hγ hδ hreg
  let K : ℝ := (1 + k) / (1 - k)
  have hK : 0 < K := div_pos (by linarith [hf.k_nonneg]) (by linarith [hf.k_lt_one])
  obtain ⟨m, ξ, η, hξ, hη, hrel⟩ :=
    uniformizedTeichmuller_local_normal_form hf hp hp F hF (γ t)
  have hm : m = 0 := by
    by_contra hm
    have hz := hξ.2.2.2.self_of_nhds
    rw [hξ.2.1, zero_pow hm, mul_zero, zero_mul] at hz
    exact hreg hz
  subst m
  have hξcoef : utm_liftQD (q : X → ℂ → ℂ) p (γ t : ℂ) = deriv ξ (γ t : ℂ) ^ 2 := by
    simpa only [Nat.cast_zero, zero_add, div_self (by norm_num : (2 : ℂ) ≠ 0), one_pow,
      pow_zero, one_mul] using hξ.2.2.2.self_of_nhds
  have hηcoef : (K : ℂ) * utm_liftQD (q : X → ℂ → ℂ) p (F (γ t) : ℂ) =
      deriv η (F (γ t) : ℂ) ^ 2 := by
    have hh := hη.2.2.2.self_of_nhds
    rw [utm_liftQD_smul] at hh
    simpa only [K, Pi.smul_apply, smul_eq_mul, Nat.cast_zero, zero_add,
      div_self (by norm_num : (2 : ℂ) ≠ 0), one_pow, pow_zero, one_mul] using hh
  have hξvel := hξ.1.differentiableAt.hasDerivAt.scomp t hγ.hasDerivAt
  have hηvel := hη.1.differentiableAt.hasDerivAt.scomp t hδ.hasDerivAt
  let u : ℂ := deriv (fun x => (γ x : ℂ)) t * deriv ξ (γ t : ℂ)
  let v : ℂ := deriv (fun x => (F (γ x) : ℂ)) t * deriv η (F (γ t) : ℂ)
  have hactual : (fun x => η (F (γ x) : ℂ)) =ᶠ[𝓝 t]
      (fun x => teichStretchZero k 0 (ξ (γ x : ℂ))) := by
    filter_upwards [hγ.continuousAt.eventually hrel] with x hx
    simpa only [UpperHalfPlane.ofComplex_apply] using hx
  have hordinary : (fun x => η (F (γ x) : ℂ)) =ᶠ[𝓝 t]
      (fun x => teichStretch k (ξ (γ x : ℂ))) := by
    simpa only [s26d_a_teichStretchZero_zero] using hactual
  have hξre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hξvel
  have hξim := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hξvel
  have hηre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hηvel
  have hηim := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hηvel
  have hreEq : (fun x => (η (F (γ x) : ℂ)).re) =ᶠ[𝓝 t]
      (fun x => K * (ξ (γ x : ℂ)).re) := by
    exact hordinary.mono fun x hx => (congrArg Complex.re hx).trans
      (s26u_teichStretch_real_form hf.k_lt_one _).1
  have himEq : (fun x => (η (F (γ x) : ℂ)).im) =ᶠ[𝓝 t]
      (fun x => (ξ (γ x : ℂ)).im) := by
    exact hordinary.mono fun x hx => (congrArg Complex.im hx).trans
      (s26u_teichStretch_real_form hf.k_lt_one _).2
  have hre : v.re = K * u.re :=
    hηre.unique ((hξre.const_mul K).congr_of_eventuallyEq hreEq)
  have him : v.im = u.im := hηim.unique (hξim.congr_of_eventuallyEq himEq)
  have hsource : utm_liftQD (q : X → ℂ → ℂ) p (γ t : ℂ) *
      deriv (fun x => (γ x : ℂ)) t ^ 2 = u ^ 2 := by
    rw [hξcoef]
    dsimp only [u]
    ring
  have htarget : (K : ℂ) * (utm_liftQD (q : X → ℂ → ℂ) p (F (γ t) : ℂ) *
      deriv (fun x => (F (γ x) : ℂ)) t ^ 2) = v ^ 2 := by
    rw [← mul_assoc, hηcoef]
    dsimp only [v]
    ring
  dsimp only
  rw [hsource]
  exact quadratic_velocity_components_of_stretch hK hre him htarget

/-- The same lifted normalized self map preserves the actual coefficient zero set. -/
theorem uniformizedSelfTeichmuller_zero_image
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    {f : X ≃ₜ X} {k : ℝ}
    (hf : let := R.toRiemannAtlas.toChartedSpace
      IsTeichmullerMap f (q : X → ℂ → ℂ)
        ((((1 + k) / (1 - k) : ℝ) : ℂ) • (q : X → ℂ → ℂ)) k)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : ℍ → X} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ (_hp : IsUniformization Γ p) (F : ℍ ≃ₜ ℍ) (_hF : ∀ z, p (F z) = f (p z))
      (z : ℍ), utm_liftQD (q : X → ℂ → ℂ) p (z : ℂ) = 0 →
        utm_liftQD (q : X → ℂ → ℂ) p (F z : ℂ) = 0 := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  let := R.t2Space
  let := R.connectedSpace
  intro hp F hF z hz
  let K : ℝ := (1 + k) / (1 - k)
  have hK : 0 < K := div_pos (by linarith [hf.k_nonneg]) (by linarith [hf.k_lt_one])
  have hKc : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
  obtain ⟨m, ξ, η, hξ, hη, _⟩ :=
    uniformizedTeichmuller_local_normal_form hf hp hp F hF z
  have hm : m ≠ 0 := by
    intro hm
    subst m
    have hh := hξ.2.2.2.self_of_nhds
    simp only [Nat.cast_zero, zero_add, div_self (by norm_num : (2 : ℂ) ≠ 0),
      one_pow, pow_zero, one_mul, hz] at hh
    exact pow_ne_zero 2 hξ.2.2.1 hh.symm
  have hh := hη.2.2.2.self_of_nhds
  rw [hη.2.1, zero_pow hm, mul_zero, zero_mul, utm_liftQD_smul] at hh
  change (K : ℂ) * utm_liftQD (q : X → ℂ → ℂ) p (F z : ℂ) = 0 at hh
  exact (mul_eq_zero.mp hh).resolve_left hKc

/-- The velocity scaling law also holds at coefficient zeros. -/
theorem uniformizedSelfTeichmuller_quadratic_velocity_all
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    {f : X ≃ₜ X} {k : ℝ}
    (hf : let := R.toRiemannAtlas.toChartedSpace
      IsTeichmullerMap f (q : X → ℂ → ℂ)
        ((((1 + k) / (1 - k) : ℝ) : ℂ) • (q : X → ℂ → ℂ)) k)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : ℍ → X} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ (_hp : IsUniformization Γ p) (F : ℍ ≃ₜ ℍ) (_hF : ∀ z, p (F z) = f (p z))
      (γ : ℝ → ℍ) (t : ℝ),
      DifferentiableAt ℝ (fun u => (γ u : ℂ)) t →
      DifferentiableAt ℝ (fun u => (F (γ u) : ℂ)) t →
      let ψ := utm_liftQD (q : X → ℂ → ℂ) p
      let v := ψ (γ t : ℂ) * deriv (fun u => (γ u : ℂ)) t ^ 2
      let w := ψ (F (γ t) : ℂ) * deriv (fun u => (F (γ u) : ℂ)) t ^ 2
      quadraticHorizontalSquare w = ((1 + k) / (1 - k)) * quadraticHorizontalSquare v ∧
        quadraticVerticalSquare w = ((1 + k) / (1 - k))⁻¹ * quadraticVerticalSquare v := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp F hF γ t hγ hδ
  by_cases hz : utm_liftQD (q : X → ℂ → ℂ) p (γ t : ℂ) = 0
  · have hz' := uniformizedSelfTeichmuller_zero_image R q hf hp F hF (γ t) hz
    dsimp only
    simp only [hz, hz', zero_mul, quadraticHorizontalSquare, quadraticVerticalSquare,
      norm_zero, Complex.zero_re, add_zero, sub_zero, mul_zero]
    constructor <;> trivial
  · exact uniformizedSelfTeichmuller_quadratic_velocity R q hf hp F hF γ t hγ hδ hz

end LowDimensionalTopology.Geometry.Teichmuller
