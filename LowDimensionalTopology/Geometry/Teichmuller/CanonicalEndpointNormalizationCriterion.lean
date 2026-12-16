/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalEndpointModelNormalization
public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalBoundaryTripleNormalization

/-! An exact criterion for the original normalized model uses the same
ordered endpoint monodromy of any actual model of that marked surface.
The criterion is necessary as well as sufficient; no relabelling of the
last handle or change of the prescribed polygon is permitted. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped UpperHalfPlane OnePoint

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation Hyperbolic Mobius

private theorem labelled_attracting_repelling_pair_unique
    {f : complexMobiusGroup} {a b c d : ExtendedComplex}
    (h : IsMobiusAttractingRepellingPair f a b)
    (k : IsMobiusAttractingRepellingPair f c d) : a = c ∧ b = d := by
  classical
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset ({a, b, c, d} : Finset ExtendedComplex)
  have hz' : z ≠ a ∧ z ≠ b ∧ z ≠ c ∧ z ≠ d := by simpa using hz
  exact ⟨tendsto_nhds_unique (h.2.2.2.1 z hz'.2.1) (k.2.2.2.1 z hz'.2.2.2),
    tendsto_nhds_unique (h.2.2.2.2 z hz'.1) (k.2.2.2.2 z hz'.2.2.1)⟩

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X} {g : ℕ}

/-- Actual normalized-model existence is equivalent to the positive real
normalizability of the same three dynamically labelled endpoint points. -/
theorem nonempty_normalizedCanonicalModel_iff_endpoint_normalizer
    (hg : 1 < g) (e : X ≃ₜ PolygonQuotient g)
    (m : MarkedRiemannSurface.{0, 0} R)
    (M : HyperbolicSurfaceModel m.surface.toRiemannSurface) (a : ℍ)
    (ha : M.halfPlaneCover a =
      (m.marking.toHomeomorph.symm.trans e).symm (boundaryBase g).val)
    (γ : Edge g → Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hγ : ∀ (d : Edge g) (z : ℍ), γ d • z =
      M.markedPolygonEndpointDeck (m.marking.toHomeomorph.symm.trans e) a ha d • z)
    (α betaAttract betaRepel : ExtendedComplex)
    (hα : MobiusAttractiveFixedPoint (realSLMobius (γ (finalHandle hg, 0))) α)
    (hβ : IsMobiusAttractingRepellingPair
      (realSLMobius (γ (finalHandle hg, 1))) betaAttract betaRepel) :
    Nonempty (NormalizedCanonicalFuchsianModel hg e m) ↔
      ∃ U : Matrix.SpecialLinearGroup (Fin 2) ℝ,
        (realSLMobius U).val betaRepel = (0 : ℂ) ∧
        (realSLMobius U).val α = (1 : ℂ) ∧ (realSLMobius U).val betaAttract = ∞ := by
  constructor
  · rintro ⟨P⟩
    obtain ⟨U, hU⟩ := m.exists_markedPolygonEndpointDeck_conjugator m M P.model e a
      P.liftBase ha P.liftBase_proj (MarkedRiemannSurface.equivalent_refl m)
    have hconj (d : Edge g) : realSLMobius (P.matrices d) =
        realSLMobius U * realSLMobius (γ d) * (realSLMobius U)⁻¹ := by
      calc
        realSLMobius (P.matrices d) = realSLMobius (U * γ d * U⁻¹) := by
          apply realSLMobius_eq_of_native_action
          intro z
          have hh := hU d (U⁻¹ • z)
          rw [← hγ, ← P.represents] at hh
          simpa only [mul_smul, smul_inv_smul] using hh.symm
        _ = _ := by rw [map_mul, map_mul, map_inv]
    have hβ' := hβ.conjugation (realSLMobius U)
    rw [← hconj (finalHandle hg, 1)] at hβ'
    have hβends := labelled_attracting_repelling_pair_unique hβ' P.beta_attracting_repelling
    obtain ⟨r, hr⟩ := hα
    obtain ⟨r', hr'⟩ := P.alpha_attracting
    have hα' := hr.conjugation (realSLMobius U)
    rw [← hconj (finalHandle hg, 0)] at hα'
    have hαend := (labelled_attracting_repelling_pair_unique hα' hr').1
    exact ⟨U, hβends.2, hαend, hβends.1⟩
  · rintro ⟨U, hUr, hUa, hUb⟩
    obtain ⟨P, _hbase, _hcover, _hmatrices⟩ :=
      exists_normalizedCanonicalModel_of_endpoint_normalizer hg e m M a ha γ hγ
        α betaAttract betaRepel hα hβ U hUa hUb hUr
    exact ⟨P⟩

/-- The sign of the actual middle endpoint in any ordered beta-normalized
frame is the exact obstruction to the original normalized marked model. -/
theorem nonempty_normalizedCanonicalModel_iff_positive_endpoint
    (hg : 1 < g) (e : X ≃ₜ PolygonQuotient g)
    (m : MarkedRiemannSurface.{0, 0} R)
    (M : HyperbolicSurfaceModel m.surface.toRiemannSurface) (a : ℍ)
    (ha : M.halfPlaneCover a =
      (m.marking.toHomeomorph.symm.trans e).symm (boundaryBase g).val)
    (γ : Edge g → Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hγ : ∀ (d : Edge g) (z : ℍ), γ d • z =
      M.markedPolygonEndpointDeck (m.marking.toHomeomorph.symm.trans e) a ha d • z)
    (α betaAttract betaRepel : ExtendedComplex)
    (hα : MobiusAttractiveFixedPoint (realSLMobius (γ (finalHandle hg, 0))) α)
    (hβ : IsMobiusAttractingRepellingPair
      (realSLMobius (γ (finalHandle hg, 1))) betaAttract betaRepel)
    (Q : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hQr : (realSLMobius Q).val betaRepel = (0 : ℂ))
    (hQb : (realSLMobius Q).val betaAttract = ∞)
    (x : ℝ) (hQa : (realSLMobius Q).val α = ((x : ℂ) : ExtendedComplex)) :
    Nonempty (NormalizedCanonicalFuchsianModel hg e m) ↔ 0 < x := by
  rw [nonempty_normalizedCanonicalModel_iff_endpoint_normalizer
    hg e m M a ha γ hγ α betaAttract betaRepel hα hβ]
  exact realSLMobius_ordered_triple_normalizer_iff betaRepel α betaAttract Q hQr hQb x hQa

/-- For the original fixed polygon marking, availability at every marked
target is exactly the same positive endpoint condition at the reference. -/
theorem canonicalNormalizedModelsAvailable_iff_positive_reference_endpoint
    (R : ClosedRiemannSurface X) (hg : 1 < g) (e : X ≃ₜ PolygonQuotient g)
    (M : HyperbolicSurfaceModel R.toRiemannSurface) (a : ℍ)
    (ha : M.halfPlaneCover a = e.symm (boundaryBase g).val)
    (γ : Edge g → Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hγ : ∀ (d : Edge g) (z : ℍ), γ d • z = M.markedPolygonEndpointDeck e a ha d • z)
    (α betaAttract betaRepel : ExtendedComplex)
    (hα : MobiusAttractiveFixedPoint (realSLMobius (γ (finalHandle hg, 0))) α)
    (hβ : IsMobiusAttractingRepellingPair
      (realSLMobius (γ (finalHandle hg, 1))) betaAttract betaRepel)
    (Q : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hQr : (realSLMobius Q).val betaRepel = (0 : ℂ))
    (hQb : (realSLMobius Q).val betaAttract = ∞)
    (x : ℝ) (hQa : (realSLMobius Q).val α = ((x : ℂ) : ExtendedComplex)) :
    (∀ m, Nonempty (NormalizedCanonicalFuchsianModel (R := R) hg e m)) ↔ 0 < x := by
  rw [canonicalNormalizedModelsAvailable_iff_reference]
  exact nonempty_normalizedCanonicalModel_iff_positive_endpoint hg e
    (MarkedRiemannSurface.refl R) M a ha γ hγ α betaAttract betaRepel hα hβ Q hQr hQb x hQa

end LowDimensionalTopology.Geometry.Teichmuller
