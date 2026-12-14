/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.SignedCanonicalFuchsianModel

/-! The actual endpoint sign and the entire signed normalized projective
system depend only on the original marked equivalence class. The common
positive real conjugator comes from the actual analytic covering lift.
Its zero/infinity normalization is a positive dilation; the two unit signs
then force equal signs and a trivial conjugator. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane OnePoint

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation Hyperbolic Mobius Fuchsian

private theorem signed_dynamic_pair_unique
    {f : complexMobiusGroup} {a b c d : ExtendedComplex}
    (h : IsMobiusAttractingRepellingPair f a b)
    (k : IsMobiusAttractingRepellingPair f c d) : a = c ∧ b = d := by
  classical
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset ({a, b, c, d} : Finset ExtendedComplex)
  have hz' : z ≠ a ∧ z ≠ b ∧ z ≠ c ∧ z ≠ d := by simpa using hz
  exact ⟨tendsto_nhds_unique (h.2.2.2.1 z hz'.2.1) (k.2.2.2.1 z hz'.2.2.2),
    tendsto_nhds_unique (h.2.2.2.2 z hz'.1) (k.2.2.2.2 z hz'.2.2.1)⟩

namespace SignedCanonicalFuchsianModel
variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X} {g : ℕ}
    {hg : 1 < g} {e : X ≃ₜ PolygonQuotient g} {m n : MarkedRiemannSurface.{0, 0} R}

/-- Actual equivalent original markings give one identical endpoint sign
and every identical ordered projective generator, including the negative
normalization branch. No model-availability hypothesis is used. -/
theorem sign_and_generators_eq_of_equivalent
    (P : SignedCanonicalFuchsianModel hg e m) (Q : SignedCanonicalFuchsianModel hg e n)
    (hmn : MarkedRiemannSurface.Equivalent m n) :
    P.sign = Q.sign ∧ ∀ d : Edge g, realSLMobius (P.matrices d) = realSLMobius (Q.matrices d) := by
  obtain ⟨U, hU⟩ := m.exists_markedPolygonEndpointDeck_conjugator n P.model Q.model e
    P.liftBase Q.liftBase P.liftBase_proj Q.liftBase_proj hmn
  have hconj (d : Edge g) : realSLMobius (Q.matrices d) =
      realSLMobius U * realSLMobius (P.matrices d) * (realSLMobius U)⁻¹ := by
    calc
      realSLMobius (Q.matrices d) = realSLMobius (U * P.matrices d * U⁻¹) := by
        apply realSLMobius_eq_of_native_action
        intro z
        have hh := hU d (U⁻¹ • z)
        rw [← P.represents, ← Q.represents] at hh
        simpa only [mul_smul, smul_inv_smul] using hh.symm
      _ = _ := by rw [map_mul, map_mul, map_inv]
  have hβ := P.beta_attracting_repelling.conjugation (realSLMobius U)
  rw [← hconj (finalHandle hg, 1)] at hβ
  have hends := signed_dynamic_pair_unique hβ Q.beta_attracting_repelling
  obtain ⟨k, hk⟩ := mobius_fix_zero_infty_eq_scaling (realSLMobius U) hends.2 hends.1
  obtain ⟨r, hr, hkr⟩ := scaling_preserves_halfPlane_positive k
    (hk ▸ realSLMobius_image_openHalfPlane U)
  obtain ⟨p, hp⟩ := P.alpha_attracting
  obtain ⟨q, hq⟩ := Q.alpha_attracting
  have hα := hp.conjugation (realSLMobius U)
  rw [← hconj (finalHandle hg, 0)] at hα
  have hsign := (signed_dynamic_pair_unique hα hq).1
  rw [hk, mobiusScaling_coe, hkr] at hsign
  have hreal := congrArg Complex.re (OnePoint.coe_eq_coe.mp hsign)
  simp only [Units.val_mk0, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero] at hreal
  have hsame : P.sign = Q.sign ∧ r = 1 := by
    rcases P.sign_eq with hp | hp <;> rcases Q.sign_eq with hq | hq
    · refine ⟨hp.trans hq.symm, ?_⟩
      rw [hp, hq] at hreal
      linarith
    · rw [hp, hq] at hreal
      linarith
    · rw [hp, hq] at hreal
      linarith
    · refine ⟨hp.trans hq.symm, ?_⟩
      rw [hp, hq] at hreal
      linarith
  have hUone : (realSLMobius U).val (1 : ℂ) = (1 : ℂ) := by
    rw [hk, mobiusScaling_coe, hkr]
    simp [hsame.2]
  have hUid : realSLMobius U = 1 :=
    mobius_eq_one_of_fixes_zero_one_infty _ hends.2 hUone hends.1
  refine ⟨hsame.1, fun d => ?_⟩
  have hh := hconj d
  rw [hUid, one_mul, inv_one, mul_one] at hh
  exact hh.symm

/-- The endpoint sign is constant on the actual native Teichmüller class. -/
theorem sign_eq_of_equivalent
    (P : SignedCanonicalFuchsianModel hg e m) (Q : SignedCanonicalFuchsianModel hg e n)
    (hmn : MarkedRiemannSurface.Equivalent m n) : P.sign = Q.sign :=
  (P.sign_and_generators_eq_of_equivalent Q hmn).1

/-- Every literal ordered projective generator of the signed canonical
system is determined by the original native marked equivalence class. -/
theorem generators_eq
    (P : SignedCanonicalFuchsianModel hg e m) (Q : SignedCanonicalFuchsianModel hg e n)
    (hmn : MarkedRiemannSurface.Equivalent m n) :
    ∀ d : Edge g, realSLMobius (P.matrices d) = realSLMobius (Q.matrices d) :=
  (P.sign_and_generators_eq_of_equivalent Q hmn).2

/-- All actual endpoint deck maps of a signed model still realize the
full standard surface group on this same original covering. -/
theorem exists_deckMarking (P : SignedCanonicalFuchsianModel hg e m) :
    ∃ ρ : LiZhongQC.surfaceGroup g ≃* deck P.model.halfPlaneCover,
      ∀ (d : Edge g) (z : ℍ), P.matrices d • z =
        ρ (PresentedGroup.of (edgeLabelEquiv g d)) • z := by
  obtain ⟨ρ, hρ⟩ := P.model.exists_markedPolygonDeckEquiv (by omega)
    (m.marking.toHomeomorph.symm.trans e) P.liftBase P.liftBase_proj
  refine ⟨ρ, fun d z => ?_⟩
  exact (P.represents d z).trans
    (congrArg (fun k : deck P.model.halfPlaneCover => k • z) (hρ d))

end SignedCanonicalFuchsianModel
end LowDimensionalTopology.Geometry.Teichmuller
