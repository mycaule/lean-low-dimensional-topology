module

public import LowDimensionalTopology.Geometry.GeodesicRigidityWP.Dimension
public import LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.MainTheorem
public import LowDimensionalTopology.Geometry.GeodesicRigidityWP.MetricRigidity
public import LowDimensionalTopology.Geometry.GeodesicRigidityWP.MarkedQuotient
public import LowDimensionalTopology.Unproved.GeodesicRigidityWP.Curvature

/-!
# Geodesic rigidity of the Weil–Petersson metric

Theorem B of the manuscript. The two real manifolds are written in common
model coordinates, as for Theorem A. See `modelEquiv` for the equivalence of
arbitrary tangent models supplied by the given diffeomorphism.

All geometric inputs from the literature are explicit propositions in
`Unproved.GeodesicRigidityWP`. No claim about any mapping of two different
augmented spaces is an input. The proof works for incomplete metrics.
-/

@[expose] public section

noncomputable section

open scoped Manifold ContDiff UpperHalfPlane

namespace LowDimensionalTopology.Geometry.GeodesicRigidityWP

open Unproved.GeodesicRigidityWP

variable {E T₁ T₂ A B O : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [MetricSpace T₁] [ChartedSpace E T₁] [IsManifold 𝓘(ℝ, E) ∞ T₁]
  [MetricSpace T₂] [ChartedSpace E T₂] [IsManifold 𝓘(ℝ, E) ∞ T₂]
  [MetricSpace A] [ChartedSpace ℂ A] [IsManifold 𝓘(ℝ, ℂ) ∞ A]
  [MetricSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℝ, ℂ) ∞ B]
  [TopologicalSpace O] [ChartedSpace ℂ O]
  {g₁ n₁ g₂ n₂ : ℕ}

local notation "I" => 𝓘(ℝ, E)

/-- Theorem B. A WP geodesic mapping in complexity at least two recovers the
ordered surface type and pulls the entire target metric back to the source metric. -/
theorem weilPetersson_geodesic_rigidity (W₁ : WP E T₁ g₁ n₁) (W₂ : WP E T₂ g₂ n₂)
    (torus : WP ℂ A 1 1) (sphere : WP ℂ B 0 4)
    (orb : Orbifold.BeltramiPresentation 𝓘(ℝ, ℂ) O ℍ)
    (h₁ : 5 ≤ 3 * g₁ + n₁) (h₂ : 5 ≤ 3 * g₂ + n₂)
    (hBers : BersFiniteType W₁) (hWP : WolpertCurvature W₁)
    (hcover : BrockMargalitOrbifoldPullback 𝓘(ℝ, ℂ) orb torus.beltrami sphere.beltrami)
    (hfarey : BrockMargalitFarey torus)
    (hc₁ : WolpertBrockMargalitStrata W₁ torus sphere)
    (hc₂ : WolpertBrockMargalitStrata W₂ torus sphere)
    (F : T₁ ≃ₘ⟮I, I⟯ T₂)
    (hF : Kahler.Projective.PreservesUnparameterizedGeodesicsAlong W₁.metric W₂.metric F) :
    (g₁, n₁) = (g₂, n₂) ∧ ∀ (p : T₁) (v w : TangentSpace I p),
      W₂.metric.inner (F p) (mfderiv I I F p v) (mfderiv I I F p w) =
        W₁.metric.inner p v w := by
  let : ConnectedSpace T₁ := hBers.1
  obtain ⟨⟨J, hK⟩, hneg⟩ := hWP
  obtain ⟨c, hc, ht⟩ := Kahler.projective_rigidity W₁.metric W₂.metric J hK
    (real_dimension_gt_two W₁ hBers h₁) hneg F hF
  let f := tensorSimilarity W₁.metric W₂.metric W₁.length W₂.length F hc ht
  obtain ⟨hr, hg, hn⟩ := similarity_rigidity W₁ W₂ torus sphere orb h₁ h₂ hcover hfarey hc₁ hc₂ f
  have hunit : c = 1 := (Real.sq_sqrt hc.le).symm.trans hr
  refine ⟨Prod.ext hg hn, fun p v w => ?_⟩
  rw [ht, hunit, one_mul]

end LowDimensionalTopology.Geometry.GeodesicRigidityWP
