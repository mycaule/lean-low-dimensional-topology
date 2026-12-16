module

public import LowDimensionalTopology.Geometry.GeodesicRigidityWP.Orbifold.BeltramiCoverPullback

/-!
# The classical common-orbifold identification in complexity one

This is an explicitly unproved proposition, not an axiom. It records the smooth
maps underlying the biholomorphic pullback parametrizations in the concluding
remark of Brock–Margalit, *Weil–Petersson isometries via the pants complex*,
Section 3.2, together with their actual surface covers and infinitesimal
Beltrami pullback formulas. The common orbifold has signature `(0; 2,2,2; 1)`.
The two covering degrees are respectively two and four.

No WP tensor homothety, curvature relation, or supremum relation is assumed.
Those are conclusions proved from the integral presentations in the geometry
directory. Instantiating this proposition for the original punctured-surface
Teichmüller spaces remains a separate geometric obligation.

Source: <https://jeffbrock.net/home/text/papers/dan/www/wp.pdf>, p. 8.
-/

@[expose] public section
noncomputable section

open scoped Manifold ContDiff

namespace LowDimensionalTopology.Unproved.GeodesicRigidityWP

open LowDimensionalTopology.Geometry.GeodesicRigidityWP.Orbifold

universe uE uH uO uT₁₁ uT₀₄ uS₀ uS₁₁ uS₀₄

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type uH} [TopologicalSpace H]
  {O : Type uO} [TopologicalSpace O] [ChartedSpace H O]
  {T₁₁ : Type uT₁₁} [TopologicalSpace T₁₁] [ChartedSpace H T₁₁]
  {T₀₄ : Type uT₀₄} [TopologicalSpace T₀₄] [ChartedSpace H T₀₄]
  {S₀ : Type uS₀} [MeasurableSpace S₀]
  {S₁₁ : Type uS₁₁} [MeasurableSpace S₁₁]
  {S₀₄ : Type uS₀₄} [MeasurableSpace S₀₄]

/-- The reduced smooth and infinitesimal content of the two classical
biholomorphic orbifold pullback parametrizations. All measures, coefficients,
projections, local sheets and phases are explicit in the supplied data. -/
def BrockMargalitOrbifoldPullback (I : ModelWithCorners ℝ E H)
    (B₀ : BeltramiPresentation I O S₀)
    (B₁₁ : BeltramiPresentation I T₁₁ S₁₁)
    (B₀₄ : BeltramiPresentation I T₀₄ S₀₄) : Prop :=
  ∃ (A₁₁ : O ≃ₘ⟮I, I⟯ T₁₁) (A₀₄ : O ≃ₘ⟮I, I⟯ T₀₄),
    Nonempty (BeltramiCoverPullback I A₁₁ 2 B₀ B₁₁) ∧
    Nonempty (BeltramiCoverPullback I A₀₄ 4 B₀ B₀₄)

end LowDimensionalTopology.Unproved.GeodesicRigidityWP
