module

public import LowDimensionalTopology.Geometry.Surfaces.Riemann.HolomorphicQuadraticDifferential
public import LowDimensionalTopology.External.LiZhongQC.Lemmas.UniformizedUniqueness

/-!
# Unit rotations preserve the original quadratic lengths

Multiplication of the actual holomorphic quadratic differential by a complex
scalar of norm one preserves its length density. The same original path,
every admissible chart subdivision, and every monotone reparametrization
therefore have the same length. No regularity of the path clock or finite
length is assumed.

The final identity retains the same covering map and its actual lifted
coefficient. These identities do not select a horizontal direction for an
arbitrary locally straight continuous segment.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC

universe u

/-- Every actual native interval length is unchanged by a unit rotation of
the same holomorphic quadratic differential, including infinite lengths. -/
theorem native_quadratic_phiLengthOn_unitRotation
    {X : Type u} [TopologicalSpace X] (R : RiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    (u : ℂ) (hu : ‖u‖ = 1) :
    letI := R.toRiemannAtlas.toChartedSpace
    ∀ {a b : X} (γ : Path a b) (s t : ℝ),
      phiLengthOn ((u • q : HolomorphicQuadraticDifferential R.toRiemannAtlas) :
        X → ℂ → ℂ) γ s t = phiLengthOn (q : X → ℂ → ℂ) γ s t := by
  let := R.toRiemannAtlas.toChartedSpace
  intro a b γ s t
  change phiLengthOn (fun x z => u * (q : X → ℂ → ℂ) x z) γ s t = _
  simp only [phiLengthOn, phiDensity, norm_mul, hu, one_mul]

/-- The length of the same original path is unchanged under a unit rotation. -/
theorem native_quadratic_phiLengthPath_unitRotation
    {X : Type u} [TopologicalSpace X] (R : RiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    (u : ℂ) (hu : ‖u‖ = 1) :
    letI := R.toRiemannAtlas.toChartedSpace
    ∀ {a b : X} (γ : Path a b),
      phiLengthPath ((u • q : HolomorphicQuadraticDifferential R.toRiemannAtlas) :
        X → ℂ → ℂ) γ = phiLengthPath (q : X → ℂ → ℂ) γ := by
  let := R.toRiemannAtlas.toChartedSpace
  intro a b γ
  exact native_quadratic_phiLengthOn_unitRotation R q u hu γ 0 1

/-- The infimum over the very same monotone clocks is unchanged under a unit
rotation. This does not assert that any one of those clocks has finite length. -/
theorem native_quadratic_phiLengthPathInv_unitRotation
    {X : Type u} [TopologicalSpace X] (R : RiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    (u : ℂ) (hu : ‖u‖ = 1) :
    letI := R.toRiemannAtlas.toChartedSpace
    ∀ {a b : X} (γ : Path a b),
      phiLengthPathInv
        ((u • q : HolomorphicQuadraticDifferential R.toRiemannAtlas) : X → ℂ → ℂ) γ =
          phiLengthPathInv (q : X → ℂ → ℂ) γ := by
  let := R.toRiemannAtlas.toChartedSpace
  intro a b γ
  simp only [phiLengthPathInv, native_quadratic_phiLengthPath_unitRotation R q u hu]

/-- The original lift through the same map has the same pointwise length
density after rotating the original differential by a scalar of norm one. -/
theorem native_quadratic_liftDensity_unitRotation
    {X : Type u} [TopologicalSpace X] (R : RiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    (u : ℂ) (hu : ‖u‖ = 1) :
    letI := R.toRiemannAtlas.toChartedSpace
    ∀ (p : UpperHalfPlane → X) (z : ℂ),
      phiDensity (utm_liftQD
        ((u • q : HolomorphicQuadraticDifferential R.toRiemannAtlas) : X → ℂ → ℂ) p) z =
          phiDensity (utm_liftQD (q : X → ℂ → ℂ) p) z := by
  let := R.toRiemannAtlas.toChartedSpace
  intro p z
  change phiDensity (utm_liftQD (fun x w => u * (q : X → ℂ → ℂ) x w) p) z = _
  simp only [phiDensity, utm_liftQD, norm_mul, hu, one_mul]

end LowDimensionalTopology.Geometry.Teichmuller
