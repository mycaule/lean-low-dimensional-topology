/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.SignedCanonicalChordLifts
public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalChordIdealEndpoints
import all LowDimensionalTopology.Geometry.Teichmuller.CanonicalChordIdealEndpoints

/-! Native ideal limits of the two genuine chord lifts, before deciding
the sign of the original ordered alpha endpoint. The chord decks remain
beta inverse and beta-alpha-beta inverse. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane OnePoint

namespace LowDimensionalTopology.Geometry.Teichmuller.SignedCanonicalFuchsianModel
open Surfaces Surfaces.HandlePresentation Hyperbolic Mobius CanonicalAxisSeparation

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X} {g : ℕ}
variable {hg : 1 < g} {e : X ≃ₜ PolygonQuotient g} {m : MarkedRiemannSurface.{0, 0} R}

private theorem generator_hyperbolic_of_attracting
    (P : SignedCanonicalFuchsianModel hg e m) (d : Edge g)
    {ξ : ExtendedComplex} (hξ : MobiusAttractiveFixedPoint (realSLMobius (P.matrices d)) ξ) :
    MobiusHyperbolic (realSLMobius (P.matrices d)) := by
  let := m.surface.toRiemannSurface.toRiemannAtlas.toChartedSpace
  let := m.surface.compactSpace
  obtain ⟨η, hpair⟩ := hξ
  have hn := attracting_pair_ne_one hpair
  obtain ⟨Γ, hΓ, hp⟩ := P.model.exists_halfPlaneCover_uniformization
  have hmem : P.matrices d ∈ Γ := by
    apply (hΓ _).mpr
    intro z
    rw [P.represents]
    exact deck.proj_smul _ z
  have h1 : P.matrices d ≠ 1 := fun he => hn (by rw [he, map_one])
  have hm1 : P.matrices d ≠ -1 := fun he => hn (by rw [he, realSLMobius_neg, map_one])
  have ht := LiZhongQC.s27f_hyp hp hmem h1 hm1
  apply (realSLMobius_hyperbolic_iff _ hn).mpr
  rw [Matrix.trace_fin_two]
  nlinarith [sq_abs (P.matrices d 0 0 + P.matrices d 1 1)]

/-- The actual first chord runs from infinity to zero. The second chord runs
between the actual beta-images of the final alpha's labelled fixed points. -/
theorem last_chord_lifts_ideal_endpoints (P : SignedCanonicalFuchsianModel hg e m)
    (a b : C(ℝ, ℍ))
    (ha : ∀ t, a (t + 1) = (P.matrices (finalHandle hg, (1 : Fin 2)))⁻¹ • a t)
    (hb : ∀ t, b (t + 1) = (P.matrices (finalHandle hg, (1 : Fin 2)) *
      P.matrices (finalHandle hg, (0 : Fin 2)) *
      (P.matrices (finalHandle hg, (1 : Fin 2)))⁻¹) • b t) :
    ∃ r : ExtendedComplex,
      IsMobiusAttractingRepellingPair (realSLMobius (P.matrices (finalHandle hg, 0))) (P.sign : ℂ) r ∧
      r ∈ halfPlaneIdealBoundary ∧
      Tendsto (fun t => ((a t : ℂ) : ExtendedComplex)) atTop (𝓝 (0 : ℂ)) ∧
      Tendsto (fun t => ((a t : ℂ) : ExtendedComplex)) atBot (𝓝 ∞) ∧
      Tendsto (fun t => ((b t : ℂ) : ExtendedComplex)) atTop
        (𝓝 ((realSLMobius (P.matrices (finalHandle hg, 1))).val (P.sign : ℂ))) ∧
      Tendsto (fun t => ((b t : ℂ) : ExtendedComplex)) atBot
        (𝓝 ((realSLMobius (P.matrices (finalHandle hg, 1))).val r)) := by
  let A := P.matrices (finalHandle hg, (0 : Fin 2))
  let B := P.matrices (finalHandle hg, (1 : Fin 2))
  obtain ⟨r, hr⟩ := P.alpha_attracting
  have hA : MobiusHyperbolic (realSLMobius A) :=
    P.generator_hyperbolic_of_attracting _ ⟨r, hr⟩
  have hB : MobiusHyperbolic (realSLMobius B) :=
    P.generator_hyperbolic_of_attracting _ ⟨(0 : ℂ), P.beta_attracting_repelling⟩
  have hAt : 4 < (Matrix.trace A.val) ^ 2 := (realSLMobius_hyperbolic_iff A hA.1.1).mp hA
  have hrboundary : r ∈ halfPlaneIdealBoundary :=
    realSLMobius_hyperbolic_fixed_boundary A hAt r hr.2.2.1
  have h1boundary : ((P.sign : ℂ) : ExtendedComplex) ∈ halfPlaneIdealBoundary := by
    simp [coe_mem_halfPlaneIdealBoundary]
  have hBi : MobiusLoxodromic (realSLMobius B⁻¹) := by
    rw [map_inv]
    exact DiscreteGroups.mobiusLoxodromic_inv hB.1
  have hBipair : IsMobiusAttractingRepellingPair (realSLMobius B⁻¹) (0 : ℂ) ∞ := by
    rw [map_inv]
    exact DiscreteGroups.IsMobiusAttractingRepellingPair.inverse P.beta_attracting_repelling
  obtain ⟨hap, ham⟩ := equivariant_line_ideal_endpoints B⁻¹ hBi hBipair
    ((coe_mem_halfPlaneIdealBoundary (0 : ℂ)).mpr (by simp))
    (by simp [halfPlaneIdealBoundary]) a a.continuous ha
  have hD : MobiusLoxodromic (realSLMobius (B * A * B⁻¹)) := by
    rw [map_mul, map_mul, map_inv]
    exact mobiusLoxodromic_conjugation_forward _ _ hA.1
  have hDpair : IsMobiusAttractingRepellingPair (realSLMobius (B * A * B⁻¹))
      ((realSLMobius B).val (P.sign : ℂ)) ((realSLMobius B).val r) := by
    rw [map_mul, map_mul, map_inv]
    exact hr.conjugation (realSLMobius B)
  obtain ⟨hbp, hbm⟩ := equivariant_line_ideal_endpoints (B * A * B⁻¹) hD hDpair
    (realSLMobius_maps_boundary B h1boundary) (realSLMobius_maps_boundary B hrboundary)
    b b.continuous hb
  exact ⟨r, hr, hrboundary, hap, ham, hbp, hbm⟩

end LowDimensionalTopology.Geometry.Teichmuller.SignedCanonicalFuchsianModel
