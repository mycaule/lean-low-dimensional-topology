/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalEndpointModelNormalization
public import LowDimensionalTopology.Geometry.Hyperbolic.Isometry.ParabolicEllipticNormalForms

/-! Hyperbolicity and genuinely dynamically labelled ideal endpoints of
the actual last ordered polygon pair follow from its true monodromy.
They require no normalized model or extra endpoint data. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane OnePoint

namespace LowDimensionalTopology.Geometry.Surfaces
open HandlePresentation Hyperbolic Mobius Teichmuller

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X} {g : ℕ}

/-- The true endpoint deck maps of the last two prescribed sides do not
commute, by the same actual whole deck-group marking. -/
theorem HyperbolicSurfaceModel.markedPolygon_final_pair_noncommuting
    (M : HyperbolicSurfaceModel R.toRiemannSurface) (hg : 1 < g)
    (e : X ≃ₜ PolygonQuotient g) (a : ℍ)
    (ha : M.halfPlaneCover a = e.symm (boundaryBase g).val) :
    ¬ Commute (M.markedPolygonEndpointDeck e a ha (finalHandle hg, 0))
      (M.markedPolygonEndpointDeck e a ha (finalHandle hg, 1)) := by
  obtain ⟨ρ, hρ⟩ := M.exists_markedPolygonDeckEquiv (by omega) e a ha
  rw [hρ, hρ]
  intro h
  apply surface_generator_ne_commute_final_b hg (Sum.inl (finalHandle hg)) (by simp)
  exact Commute.of_map ρ.injective h

/-- Both actual final matrices are hyperbolic in the genuine original
cover, with either sign of each determinant-one representative allowed. -/
theorem HyperbolicSurfaceModel.markedPolygon_final_pair_hyperbolic
    (M : HyperbolicSurfaceModel R.toRiemannSurface) (hg : 1 < g)
    (e : X ≃ₜ PolygonQuotient g) (a : ℍ)
    (ha : M.halfPlaneCover a = e.symm (boundaryBase g).val)
    (γ : Edge g → Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hγ : ∀ (d : Edge g) (z : ℍ), γ d • z = M.markedPolygonEndpointDeck e a ha d • z) :
    ∀ i : Fin 2, MobiusHyperbolic (realSLMobius (γ (finalHandle hg, i))) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.compactSpace
  obtain ⟨Γ, hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  have hnoncomm := M.markedPolygon_final_pair_noncommuting hg e a ha
  have hne (i : Fin 2) : M.markedPolygonEndpointDeck e a ha (finalHandle hg, i) ≠ 1 := by
    fin_cases i
    · intro h
      change M.markedPolygonEndpointDeck e a ha (finalHandle hg, 0) = 1 at h
      exact hnoncomm (by rw [h]; simp)
    · intro h
      change M.markedPolygonEndpointDeck e a ha (finalHandle hg, 1) = 1 at h
      exact hnoncomm (by rw [h]; simp)
  intro i
  let A := γ (finalHandle hg, i)
  have hA : realSLMobius A ≠ 1 := by
    intro he
    apply hne i
    apply Subtype.ext
    apply Homeomorph.ext
    intro z
    change M.markedPolygonEndpointDeck e a ha (finalHandle hg, i) • z = z
    rw [← hγ]
    apply halfPlaneBoundaryPoint_injective
    exact (realSLMobius_action A z).symm.trans (by rw [he]; rfl)
  have hmem : A ∈ Γ := by
    apply (hΓ A).mpr
    intro z
    rw [hγ]
    exact deck.proj_smul _ z
  have hA1 : A ≠ 1 := by intro he; exact hA (by rw [he, map_one])
  have hAm1 : A ≠ -1 := by intro he; exact hA (by rw [he, realSLMobius_neg, map_one])
  have hh := LiZhongQC.s27f_hyp hp hmem hA1 hAm1
  have ht : 4 < (Matrix.trace A.val) ^ 2 := by
    change 2 < |A 0 0 + A 1 1| at hh
    rw [← Matrix.trace_fin_two] at hh
    nlinarith [sq_abs (Matrix.trace A.val)]
  exact (realSLMobius_hyperbolic_iff A hA).mpr ht

/-- All four dynamically labelled endpoints of the actual last pair
exist and belong to the actual ideal real boundary. -/
theorem HyperbolicSurfaceModel.markedPolygon_final_pair_dynamic_endpoints
    (M : HyperbolicSurfaceModel R.toRiemannSurface) (hg : 1 < g)
    (e : X ≃ₜ PolygonQuotient g) (a : ℍ)
    (ha : M.halfPlaneCover a = e.symm (boundaryBase g).val)
    (γ : Edge g → Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hγ : ∀ (d : Edge g) (z : ℍ), γ d • z = M.markedPolygonEndpointDeck e a ha d • z) :
    ∃ attract repel : Fin 2 → ExtendedComplex,
      ∀ i : Fin 2,
        IsMobiusAttractingRepellingPair (realSLMobius (γ (finalHandle hg, i)))
          (attract i) (repel i) ∧
        attract i ∈ halfPlaneIdealBoundary ∧ repel i ∈ halfPlaneIdealBoundary := by
  have hhyper := M.markedPolygon_final_pair_hyperbolic hg e a ha γ hγ
  have hpair (i : Fin 2) : ∃ u v : ExtendedComplex,
      IsMobiusAttractingRepellingPair (realSLMobius (γ (finalHandle hg, i))) u v :=
    mobius_loxodromic_attracting_repelling _ (hhyper i).1
  choose attract repel hends using hpair
  refine ⟨attract, repel, fun i => ?_⟩
  have ht := (realSLMobius_hyperbolic_iff _ (hhyper i).1.1).mp (hhyper i)
  exact ⟨hends i,
    realSLMobius_hyperbolic_fixed_boundary _ ht _ (hends i).2.1,
    realSLMobius_hyperbolic_fixed_boundary _ ht _ (hends i).2.2.1⟩

end LowDimensionalTopology.Geometry.Surfaces
