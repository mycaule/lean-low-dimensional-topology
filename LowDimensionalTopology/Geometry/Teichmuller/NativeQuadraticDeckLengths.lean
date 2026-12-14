/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticDistanceContinuity
public import LowDimensionalTopology.Geometry.Surfaces.Covering.DeckDisplacementMinimum
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticMinimumNormalizationRealization
public import LowDimensionalTopology.Geometry.Hyperbolic.Isometry.Displacement.DisplacementFunctions
public import LowDimensionalTopology.External.LiZhongQC.Ch08.S30_ModularGroupDiscontinuity

/-! The lifted quadratic length and distance descend under all genuine
deck transformations of any supplied upper half-plane uniformization. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC Filter
open scoped ENNReal NNReal

open Hyperbolic

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : ℍ → X}

/-- One and the same matrix acts on the entire upper half-plane. -/
theorem exists_uniformizing_deck_matrix [ChartedSpace ℂ X]
    (hp : IsUniformization Γ p) (a : deck p) :
    ∃ A ∈ Γ, ∀ z : ℍ, a • z = A • z := by
  obtain ⟨A, hA, ha⟩ := (hp.2.2.2 UpperHalfPlane.I (a • UpperHalfPlane.I)).mp
    (deck.proj_smul a _).symm
  have he : (fun z : ℍ => a • z) = fun z : ℍ => A • z :=
    hp.1.eq_of_comp_eq a.val.continuous (hSLIsometry A).continuous
      (by funext z; exact (deck.proj_smul a z).trans (s30a_p_smul hp hA z).symm) _ ha.symm
  exact ⟨A, hA, congrFun he⟩

/-- The lifted length agrees with that of its projection, even if the
original clock produces infinite length. -/
theorem native_lifted_quadratic_length_eq :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
        (utm_liftQD_differentiableOn q.property hp)
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ {a b : ℍ} (γ : Path a b) {s t : X} (α : Path s t),
        (∀ u, p (γ u) = α u) →
          phiLengthPath (qH : ℍ → ℂ → ℂ) γ = phiLengthPath (q : X → ℂ → ℂ) α := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
    (utm_liftQD_differentiableOn q.property hp)
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  dsimp only
  intro a b γ s t α hγ
  have hle : phiLengthPath (q : X → ℂ → ℂ) α ≤ phiLengthPath (qH : ℍ → ℂ → ℂ) γ := by
    have hs : p a = s := by simpa only [γ.source, α.source] using hγ 0
    have ht : p b = t := by simpa only [γ.target, α.target] using hγ 1
    subst s t
    have he : α = γ.map hp.1.continuous := by
      apply Path.ext
      funext u
      exact (hγ u).symm
    rw [he]
    exact actualUniformizingProjection_pathLength_le R.toRiemannSurface q hp γ
  rcases lt_or_eq_of_le (le_top : phiLengthPath (q : X → ℂ → ℂ) α ≤ ⊤) with hfin | hinf
  · obtain ⟨hlip, he⟩ := utm_length_lift q.property hp α γ.toContinuousMap hγ hfin
    exact (liftedQuadraticLengthOn_eq_integral_of_lipschitz R.toRiemannSurface q hp
      a b γ 0 1 le_rfl zero_lt_one le_rfl hlip).trans he
  · exact le_antisymm (by rw [hinf]; exact le_top) hle

/-- Each lift of a loop has the same displacement comparison after deck transport. -/
theorem native_quadratic_deck_invariant :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
        (utm_liftQD_differentiableOn q.property hp)
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ (A : deck p) (a b : ℍ), phiDistRS (qH : ℍ → ℂ → ℂ) (A • a) (A • b) =
        phiDistRS (qH : ℍ → ℂ → ℂ) a b := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
    (utm_liftQD_differentiableOn q.property hp)
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  dsimp only
  let D := phiDistRS (qH : ℍ → ℂ → ℂ)
  have hle (A : deck p) (a b : ℍ) : D (A • a) (A • b) ≤ D a b := by
    refine le_iInf fun γ => ?_
    let α := γ.map hp.1.continuous
    have h := native_lifted_quadratic_length_eq R q hp (γ.map A.val.continuous) α
      (fun u => deck.proj_smul A (γ u))
    exact (s25s_dist_le_length (γ.map A.val.continuous)).trans_eq
      (h.trans (native_lifted_quadratic_length_eq R q hp γ α fun _ => rfl).symm)
  intro A a b
  exact le_antisymm (hle A a b) (by simpa only [inv_smul_smul] using hle A⁻¹ (A • a) (A • b))

end LowDimensionalTopology.Geometry.Teichmuller
