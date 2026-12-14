/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalPositiveSphereEmbedding
public import LowDimensionalTopology.Geometry.Surfaces.Topology.ClosedPantsAmbientChart

/-! A genuine whole ambient pants comparison can be chosen positive for
the original complex orientation. Reflection changes the whole sphere
embedding and its closed-core restriction together, preserving all three
literal standard boundary labels. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped OnePoint

namespace LowDimensionalTopology.Geometry.Surfaces

/-- Reflect the actual whole ambient map when required. The same choice
is made on the closed core, so every original labelled boundary is kept
and no new orientation witness is assumed. -/
theorem exists_positive_closed_pants_ambient_embedding
    {X : Type} [TopologicalSpace X] (R : RiemannSurface X) (K : Set X)
    (E : closure K ≃ₜ pantsClosedPlanarRegion)
    (G : C(X, OnePoint ℂ)) (hG : IsEmbedding G)
    (hpoint : ∀ q : closure K, G q.val = ((E q).val : OnePoint ℂ)) :
    let := R.t2Space
    let := R.toRiemannAtlas.toChartedSpace
    let := sphereRiemannSurface.toRiemannAtlas.toChartedSpace
    ∃ (E' : closure K ≃ₜ pantsClosedPlanarRegion)
      (G' : C(X, OnePoint ℂ)) (hG' : IsOpenEmbedding G'),
      (∀ i q, (E' q).val ∈ pantsModelBoundaryCircle i ↔
        (E q).val ∈ pantsModelBoundaryCircle i) ∧
      (∀ q : closure K, G' q.val = ((E' q).val : OnePoint ℂ)) ∧
      sphereRiemannSurface.complexHomologicalOrientation.comap hG' =
        R.complexHomologicalOrientation := by
  let := R.t2Space
  let := R.toRiemannAtlas.toChartedSpace
  let := sphereRiemannSurface.toRiemannAtlas.toChartedSpace
  have hg : IsOpenEmbedding G := G.continuous.isOpenEmbedding_of_injective
    (E := ℂ) (F := ℂ) hG.injective rfl
  obtain ⟨G', hG', hchoice, hpos⟩ := exists_positive_sphere_open_embedding R G hg
  rcases hchoice with hchoice | hchoice
  · subst G'
    exact ⟨E, G, hG', fun _ _ => Iff.rfl, hpoint, hpos⟩
  · let E' := E.trans pantsClosedPlanarReflection
    refine ⟨E', G', hG', ?_, ?_, hpos⟩
    · intro i q
      exact pantsClosedPlanarReflection_boundary i (E q)
    · intro q
      rw [hchoice]
      change sphereConjugationHomeomorph (G q.val) = _
      rw [hpoint, sphereConjugationHomeomorph_coe]
      rfl

/-- Choose the positive whole sphere comparison and its genuine ambient
chart together. Their commuting square holds on the entire open source,
so the canonical positive orientation can be read in every boundary chart. -/
theorem exists_positive_closed_pants_ambient_chart
    {X : Type} [TopologicalSpace X] (R : RiemannSurface X) (K : Set X)
    (E : closure K ≃ₜ pantsClosedPlanarRegion)
    (G : C(X, OnePoint ℂ)) (hG : IsEmbedding G)
    (hpoint : ∀ q : closure K, G q.val = ((E q).val : OnePoint ℂ)) :
    let := R.t2Space
    let := R.toRiemannAtlas.toChartedSpace
    let := sphereRiemannSurface.toRiemannAtlas.toChartedSpace
    ∃ (E' : closure K ≃ₜ pantsClosedPlanarRegion) (Φ : OpenPartialHomeomorph X ℂ)
      (G' : C(X, OnePoint ℂ)) (hG' : IsOpenEmbedding G'),
      (∀ i q, (E' q).val ∈ pantsModelBoundaryCircle i ↔
        (E q).val ∈ pantsModelBoundaryCircle i) ∧
      closure K ⊆ Φ.source ∧
      (∀ q : closure K, Φ q.val = (E' q).val) ∧
      pantsClosedPlanarRegion ⊆ Φ.target ∧
      Φ.IsImage (closure K) pantsClosedPlanarRegion ∧
      Φ.IsImage (interior (closure K)) pantsPlanarRegion ∧
      (∀ x ∈ Φ.source, (Φ x : OnePoint ℂ) = G' x) ∧
      sphereRiemannSurface.complexHomologicalOrientation.comap hG' =
        R.complexHomologicalOrientation := by
  let := R.t2Space
  let := R.toRiemannAtlas.toChartedSpace
  let := sphereRiemannSurface.toRiemannAtlas.toChartedSpace
  obtain ⟨E', G', hG', hlabel, hpoint', hpos⟩ :=
    exists_positive_closed_pants_ambient_embedding R K E G hG hpoint
  obtain ⟨Φ, hs, hΦ, ht, hcl, hopen, hglobal⟩ :=
    exists_closed_pants_ambient_chart R K E' G' hG'.isEmbedding hpoint'
  exact ⟨E', Φ, G', hG', hlabel, hs, hΦ, ht, hcl, hopen, hglobal, hpos⟩

end LowDimensionalTopology.Geometry.Surfaces
