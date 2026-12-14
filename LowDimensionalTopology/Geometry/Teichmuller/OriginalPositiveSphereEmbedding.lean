/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalHandleReflection
public import LowDimensionalTopology.Geometry.Surfaces.Topology.Genus.MarkedGenusZeroSurfaces

/-! An actual open sphere embedding may be made positive by choosing the
original map or its literal postcomposition by sphere conjugation. The
negative sign of the unchanged sphere conjugation is proved in its finite
chart at the actual origin; no positive-coordinate certificate is supplied. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped OnePoint ComplexConjugate
namespace LowDimensionalTopology.Geometry.Surfaces
open TauCeti

/-- Literal sphere conjugation reverses every homological orientation,
by its actual negative real derivative in the original finite chart. -/
theorem sphereConjugation_not_preserves_homologicalOrientation
    (o : let := sphereRiemannSurface.toRiemannAtlas.toChartedSpace
      HomologicalOrientation (OnePoint ℂ) ℂ 2) :
    let := sphereRiemannSurface.toRiemannAtlas.toChartedSpace
    o.comap sphereConjugationHomeomorph.isOpenEmbedding ≠ o := by
  let := sphereRiemannSurface.toRiemannAtlas.toChartedSpace
  have hx : sphereConjugationHomeomorph ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
    rw [sphereConjugationHomeomorph_coe]
    simp only [map_zero]
  have hxφ : ((0 : ℂ) : OnePoint ℂ) ∈ sphereFiniteChart.source := by
    rw [sphereFiniteChart_source]
    exact OnePoint.coe_ne_infty 0
  have hlocal : (sphereFiniteChart ∘ sphereConjugationHomeomorph ∘ sphereFiniteChart.symm) = conj := by
    funext z
    simp only [Function.comp_apply, sphereFiniteChart_symm,
      sphereConjugationHomeomorph_coe, sphereFiniteChart_coe]
  have hder : HasFDerivAt
      (sphereFiniteChart ∘ sphereConjugationHomeomorph ∘ sphereFiniteChart.symm)
      (Complex.conjCLE : ℂ →L[ℝ] ℂ) (sphereFiniteChart ((0 : ℂ) : OnePoint ℂ)) := by
    rw [hlocal]
    exact (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt
  have hdet : (Complex.conjCLE : ℂ →L[ℝ] ℂ).det < 0 := by
    change LinearMap.det Complex.conjAe.toLinearEquiv.toLinearMap < 0
    rw [← LinearMap.det_toMatrix Complex.basisOneI, Complex.toMatrix_conjAe]
    norm_num [Matrix.det_fin_two]
  exact not_preserves_homologicalOrientation_of_fixed_negative_chart o
    sphereConjugationHomeomorph ((0 : ℂ) : OnePoint ℂ) hx sphereFiniteChart hxφ _ hder hdet

/-- The actual canonical complex sphere orientation changes sign under
literal conjugation. -/
theorem sphereConjugation_comap_complexHomologicalOrientation :
    let := sphereRiemannSurface.toRiemannAtlas.toChartedSpace
    sphereRiemannSurface.complexHomologicalOrientation.comap
        sphereConjugationHomeomorph.isOpenEmbedding =
      -sphereRiemannSurface.complexHomologicalOrientation := by
  let := sphereRiemannSurface.toRiemannAtlas.toChartedSpace
  exact (HomologicalOrientation.eq_or_eq_neg Complex.finrank_real_complex
    sphereRiemannSurface.complexHomologicalOrientation
    (sphereRiemannSurface.complexHomologicalOrientation.comap
      sphereConjugationHomeomorph.isOpenEmbedding)).resolve_left
        (sphereConjugation_not_preserves_homologicalOrientation _)

/-- Choose exactly the given actual open embedding or literal sphere
conjugation after it, so that its pulled-back complex homological orientation
is the original source complex orientation. -/
theorem exists_positive_sphere_open_embedding
    {X : Type} [TopologicalSpace X] (R : RiemannSurface X)
    (G : C(X, OnePoint ℂ)) (hG : IsOpenEmbedding G) :
    let := R.t2Space
    let := R.toRiemannAtlas.toChartedSpace
    let := sphereRiemannSurface.toRiemannAtlas.toChartedSpace
    ∃ G' : C(X, OnePoint ℂ), ∃ hG' : IsOpenEmbedding G',
      (G' = G ∨ G' = (ContinuousMap.ofClass sphereConjugationHomeomorph).comp G) ∧
      sphereRiemannSurface.complexHomologicalOrientation.comap hG' =
        R.complexHomologicalOrientation := by
  let := R.t2Space
  let := R.connectedSpace
  let := R.toRiemannAtlas.toChartedSpace
  let := sphereRiemannSurface.toRiemannAtlas.toChartedSpace
  let o := sphereRiemannSurface.complexHomologicalOrientation
  let p := R.complexHomologicalOrientation
  rcases HomologicalOrientation.eq_or_eq_neg Complex.finrank_real_complex p (o.comap hG) with hp | hn
  · exact ⟨G, hG, Or.inl rfl, hp⟩
  · let G' := (ContinuousMap.ofClass sphereConjugationHomeomorph).comp G
    have hG' : IsOpenEmbedding G' := sphereConjugationHomeomorph.isOpenEmbedding.comp hG
    refine ⟨G', hG', Or.inr rfl, ?_⟩
    calc
      o.comap hG' = (o.comap sphereConjugationHomeomorph.isOpenEmbedding).comap hG := by
        rw [HomologicalOrientation.comap_comap]
      _ = p := by
        rw [show o.comap sphereConjugationHomeomorph.isOpenEmbedding = -o from
          sphereConjugation_comap_complexHomologicalOrientation,
          HomologicalOrientation.comap_neg, hn, neg_neg]

end LowDimensionalTopology.Geometry.Surfaces
