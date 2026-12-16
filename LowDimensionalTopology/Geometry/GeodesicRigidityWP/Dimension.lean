module

public import LowDimensionalTopology.Unproved.GeodesicRigidityWP.FiniteType
public import LowDimensionalTopology.External.DifferentialGeometry.Bundle.TangentSpace

/-!
# Dimension of two diffeomorphic WP spaces

The derivative identifies the two model spaces even before choosing common
real coordinates for the projective rigidity theorem.
-/

@[expose] public section

noncomputable section

open DifferentialGeometry
open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.GeodesicRigidityWP

open Unproved.GeodesicRigidityWP

variable {E E' T T' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [MetricSpace T] [ChartedSpace E T] [IsManifold 𝓘(ℝ, E) ∞ T]
  [MetricSpace T'] [ChartedSpace E' T'] [IsManifold 𝓘(ℝ, E') ∞ T']
  {g n g' n' : ℕ}

/-- The identity marking gives a point also in the punctured case. -/
def WP.basePoint (W : WP E T g n) : T :=
  W.points.project (Teichmuller.MarkedRiemannSurface.refl W.surface.closed)

/-- The real model equivalence canonically supplied by a diffeomorphism. -/
def modelEquiv (W : WP E T g n) (F : T ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E')⟯ T') : E ≃L[ℝ] E' :=
  (tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) W.basePoint).symm.trans
    ((F.mfderivToContinuousLinearEquiv (by decide) W.basePoint).trans
      (tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E')) (F W.basePoint)))

theorem complexity_eq (W : WP E T g n) (W' : WP E' T' g' n')
    (h : BersFiniteType W) (h' : BersFiniteType W')
    (F : T ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E')⟯ T') : 3 * g + n = 3 * g' + n' := by
  have he := (modelEquiv W F).toLinearEquiv.finrank_eq
  have hd := h.2
  have hd' := h'.2
  omega

theorem real_dimension_gt_two (W : WP E T g n) (h : BersFiniteType W)
    (hc : 5 ≤ 3 * g + n) : 2 < Module.finrank ℝ E := by
  have hd := h.2
  omega

/-- In complex dimension one the real tangent plane has a nonzero orthogonal pair. -/
theorem WP.exists_plane {A : Type*} [MetricSpace A] [ChartedSpace ℂ A] [IsManifold 𝓘(ℝ, ℂ) ∞ A]
    (W : WP ℂ A g n) (p : A) :
    ∃ x y : TangentSpace 𝓘(ℝ, ℂ) p, x ≠ 0 ∧ y ≠ 0 ∧ W.metric.inner p x y = 0 := by
  let e := tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, ℂ)) p
  let : Nontrivial (TangentSpace 𝓘(ℝ, ℂ) p) := e.toEquiv.nontrivial
  let : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, ℂ) p) :=
    e.toLinearEquiv.symm.finiteDimensional
  obtain ⟨x, hx⟩ := exists_ne (0 : TangentSpace 𝓘(ℝ, ℂ) p)
  have hd : Module.finrank ℝ ℝ < Module.finrank ℝ (TangentSpace 𝓘(ℝ, ℂ) p) := by
    rw [e.toLinearEquiv.finrank_eq, Complex.finrank_real_complex, Module.finrank_self]
    decide
  obtain ⟨y, hy, hy'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := (W.metric.inner p x).toLinearMap) hd)
  exact ⟨x, y, hx, hy', hy⟩

end LowDimensionalTopology.Geometry.GeodesicRigidityWP
