module

public import LowDimensionalTopology.Geometry.GeodesicRigidityWP.Models
public import LowDimensionalTopology.Geometry.GeodesicRigidityWP.Pants.Classification
public import LowDimensionalTopology.Unproved.GeodesicRigidityWP.Completion

/-!
# Recovering the WP scale and the surface type from the metric

Transport the shortest boundary distance of a complexity-one stratum through
the restriction of the ambient similarity. The maximum at each vertex fixes
the scale. Counting the strict inequalities and maximising over all vertices
then determines the genus. The link itself supplies the complexity.
-/

@[expose] public section

noncomputable section

open UniformSpace
open scoped Manifold ContDiff UpperHalfPlane

namespace LowDimensionalTopology.Geometry.GeodesicRigidityWP

open Unproved.GeodesicRigidityWP

theorem label_score {A B X : Type*} [MetricSpace A] [MetricSpace B] [MetricSpace X]
    {s t : ℝ} (hs : BoundaryScore A s) (ht : BoundaryScore B t)
    (G : Pants.Graph) (e : G.Edge)
    (h : (G.IsLoop e → Nonempty (A ≃ᵢ X)) ∧ (¬G.IsLoop e → Nonempty (B ≃ᵢ X))) :
    BoundaryScore X (G.label s t e) := by
  by_cases he : G.IsLoop e
  · rw [G.label_of_loop _ _ he]
    exact hs.isometry (h.1 he).some
  rw [G.label_of_nonloop _ _ he]
  exact ht.isometry (h.2 he).some

variable {E₁ E₂ T₁ T₂ A B O : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [MetricSpace T₁] [ChartedSpace E₁ T₁] [IsManifold 𝓘(ℝ, E₁) ∞ T₁]
  [MetricSpace T₂] [ChartedSpace E₂ T₂] [IsManifold 𝓘(ℝ, E₂) ∞ T₂]
  [MetricSpace A] [ChartedSpace ℂ A] [IsManifold 𝓘(ℝ, ℂ) ∞ A]
  [MetricSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℝ, ℂ) ∞ B]
  [TopologicalSpace O] [ChartedSpace ℂ O]
  {g₁ n₁ g₂ n₂ : ℕ}

/-- Even a metric similarity recovers the type and has squared scale one.
There is no smoothness or dimension hypothesis on this map. -/
theorem similarity_rigidity (W₁ : WP E₁ T₁ g₁ n₁) (W₂ : WP E₂ T₂ g₂ n₂)
    (torus : WP ℂ A 1 1) (sphere : WP ℂ B 0 4)
    (orb : Orbifold.BeltramiPresentation 𝓘(ℝ, ℂ) O ℍ)
    (h₁ : 5 ≤ 3 * g₁ + n₁) (h₂ : 5 ≤ 3 * g₂ + n₂)
    (hcover : BrockMargalitOrbifoldPullback 𝓘(ℝ, ℂ) orb torus.beltrami sphere.beltrami)
    (hfarey : BrockMargalitFarey torus)
    (hc₁ : WolpertBrockMargalitStrata W₁ torus sphere)
    (hc₂ : WolpertBrockMargalitStrata W₂ torus sphere)
    {r : ℝ} (f : Similarity T₁ T₂ r) :
    r ^ 2 = 1 ∧ g₁ = g₂ ∧ n₁ = n₂ := by
  obtain ⟨s, ht, hs, hlt, hneg⟩ := complexity_one_scores torus sphere orb hcover hfarey
  obtain ⟨D, L, hd, hd', him⟩ := hc₁
  obtain ⟨D', L', he, he', him'⟩ := hc₂
  let G := fun p => (D p).toGraph
  let H := fun p => (D' p).toGraph
  have hG (p) : (G p).HasType g₁ n₁ := by
    obtain ⟨hc, ht', hb, hr⟩ := hd p
    exact (D p).hasType_of_cycleRank hc ht' hb hr
  have hH (p) : (H p).HasType g₂ n₂ := by
    obtain ⟨hc, ht', hb, hr⟩ := he p
    exact (D' p).hasType_of_cycleRank hc ht' hb hr
  let v := f.completion.nodes
  refine Pants.scale_genus_punctures_eq G H h₁ h₂ (fun p => (hd p).1) (fun p => (he p).1)
    hG hH (Pants.realizesCanonical_of_realizes_diagrams G h₁ hd')
    (Pants.realizesCanonical_of_realizes_diagrams H h₂ he') hlt hneg (pow_pos f.positive 2) v ?_
  intro p
  obtain ⟨e, he⟩ := Link.match_edges f.completion
    (show f.completion.equiv p.val = (v p).val from rfl) (L p) (L' (v p))
  refine ⟨e, fun i => ?_⟩
  have src := label_score ht hs (G p) i (him p i)
  have tgt := label_score ht hs (H (v p)) (e i) (him' (v p) (e i))
  exact tgt.unique (src.map (he i).some)

end LowDimensionalTopology.Geometry.GeodesicRigidityWP
