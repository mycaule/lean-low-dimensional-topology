/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticDeckLengths

/-! A non-pausing shortest quadratic representative of a prescribed
nontrivial deck class, minimizing over all choices of the base point. -/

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

/-- Every two actual loops with the same endpoint transformation upstairs
belong to the same oriented free homotopy class. -/
theorem freelyHomotopic_of_same_deck [ChartedSpace ℂ X] (hp : IsUniformization Γ p)
    (A : deck p) (α β : Loop X) (c d : C(unitInterval, ℍ))
    (hc : ∀ t, p (c t) = α.2 t) (hd : ∀ t, p (d t) = β.2 t)
    (ha : c 1 = A • c 0) (hb : d 1 = A • d 0) :
    FreelyHomotopic α β := by
  obtain ⟨B, hB, hAB⟩ := exists_uniformizing_deck_matrix hp A
  rw [hAB] at ha hb
  have hcov : Covers p B α := by
    refine ⟨fun u => c (projIcc 0 1 zero_le_one u),
      (c.continuous.comp continuous_projIcc).continuousOn, fun u hu => ?_, ?_⟩
    · rw [hc, projIcc_of_mem _ hu, Path.extend_extends' _ (⟨u, hu⟩ : unitInterval)]
    · simp only [projIcc_left, projIcc_right]
      exact ha
  exact s30a_fh_bwd hp hB hcov d hb β fun t => (hd t).symm

/-- Minimize the displacement for the given deck transformation and take
a smooth subdivided minimum joining the resulting lifted endpoints. -/
theorem exists_native_quadratic_axis_segment (hq : q ≠ 0) :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
        (utm_liftQD_differentiableOn q.property hp)
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ A : deck p, A ≠ 1 → ∃ (z : ℍ) (γ : Path z (A • z)),
        HasPiecewiseSmoothChartSubdivision upperHalfNativeSurface γ ∧
        IsNativeQuadraticLocalGeodesic (qH : ℍ → ℂ → ℂ) γ ∧
        0 < phiLengthPath (qH : ℍ → ℂ → ℂ) γ ∧ phiLengthPath (qH : ℍ → ℂ → ℂ) γ < ⊤ ∧
        phiLengthPath (qH : ℍ → ℂ → ℂ) γ = phiDistRS (qH : ℍ → ℂ → ℂ) z (A • z) ∧
        ∀ w : ℍ, phiDistRS (qH : ℍ → ℂ → ℂ) z (A • z) ≤
          phiDistRS (qH : ℍ → ℂ → ℂ) w (A • w) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
    (utm_liftQD_differentiableOn q.property hp)
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  dsimp only
  let := R.compactSpace
  let := R.t2Space
  let := R.connectedSpace
  let := upperHalfNativeSurface.toRiemannAtlas.isManifold
  intro A hA
  let Q : ℍ → ℂ → ℂ := qH
  let D := phiDistRS Q
  have hne : Q ≠ 0 := by
    obtain ⟨z, hz, hψz⟩ := utm_liftQD_ne q.property (fun h => hq (Subtype.ext h)) hp
    intro hzero
    have heq := congrFun (congrFun hzero ⟨z, hz⟩) z
    change upperHalf.indicator (utm_liftQD (q : X → ℂ → ℂ) p) z = 0 at heq
    rw [Set.indicator_of_mem hz] at heq
    exact hψz heq
  have hpos (z w : ℍ) (h : z ≠ w) : 0 < D z w :=
    local_quadratic_distance_pos qH.property hne h
  have hiso (g : deck p) : Isometry (fun z : ℍ => g • z) := by
    obtain ⟨B, _, hB⟩ := exists_uniformizing_deck_matrix hp g
    simp only [hB]
    exact (hSLIsometry B).isometry
  have hfin (a b : ℍ) : D a b < ⊤ := by
    obtain ⟨γ, hγ, _⟩ := exists_native_lifted_finite_minimum R q hq hp a b
    exact (s25s_dist_le_length γ).trans_lt hγ
  have hsplit (a b : ℍ) (h : 1 < dist a b) :
      ∃ c, dist a c = 1 ∧ D a c + D c b ≤ D a b := by
    obtain ⟨γ, _, hm⟩ := exists_native_lifted_finite_minimum R q hq hp a b
    exact quadratic_minimum_split h γ hm
  obtain ⟨z, hz⟩ := DeckMinimum.attained D (continuous_quadratic_distance qH.property)
    (native_quadratic_deck_invariant R q hp) hpos hp.1 hp.2.2.1 hiso hfin hsplit A
  have hd : z ≠ A • z := fun he => hA
    (Auxiliary.Topology.covering_deck_fixedPoint_eq_one hp.1 A z he.symm)
  obtain ⟨σ, hs, hm⟩ := exists_native_lifted_finite_minimum R q hq hp z (A • z)
  obtain ⟨γ, hsm, hgeo, hmin, _⟩ :=
    native_finite_minimum_smooth_normalization R q hq hp σ hd hs hm
  have hlen : phiLengthPath Q γ = D z (A • z) :=
    le_antisymm (le_iInf hmin) (s25s_dist_le_length γ)
  exact ⟨z, γ, hsm, hgeo, (hpos _ _ hd).trans_eq hlen.symm,
    hlen.trans_lt (hfin _ _), hlen, hz⟩

end LowDimensionalTopology.Geometry.Teichmuller
