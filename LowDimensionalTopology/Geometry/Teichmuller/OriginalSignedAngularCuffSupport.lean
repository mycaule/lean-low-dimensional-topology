/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.AngularOneSupportFromActualFibers
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNPeripheralCuffConjugacy

/-! Every prescribed full covering matrix of an actual simple original
cuff has the genuine canonical-strip fibers. Consequently the literal
angular coefficient in every prescribed positive frame has one support.
The proof transports the existing original fibers through the actual
same-loop deck conjugator; it does not replace the prescribed matrix. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

/-- Canonical-strip fibers are preserved by an actual deck conjugacy,
including equality only after passing to the genuine projective action. -/
theorem canonical_fibers_of_actual_deck_conjugacy
    {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    {Γ : Subgroup Deck} {p : ℍ → X} (hp : LiZhongQC.IsUniformization Γ p)
    (A B T : Deck) (hT : T ∈ Γ)
    (hB : realSLMobius (T * A * T⁻¹) = realSLMobius B)
    (hfib : ∀ z ∈ hCanonicalRegion A, ∀ w ∈ hCanonicalRegion A,
      p z = p w ↔ ∃ n : ℤ, w = A ^ n • z) :
    ∀ z ∈ hCanonicalRegion B, ∀ w ∈ hCanonicalRegion B,
      p z = p w ↔ ∃ n : ℤ, w = B ^ n • z := by
  have hregion : hCanonicalRegion B = (fun z : ℍ => T • z) '' hCanonicalRegion A :=
    (hCanonicalRegion_congr _ _ hB).symm.trans (hCanonicalRegion_conjugation A T)
  intro z hz w hw
  obtain ⟨z₀, hz₀, rfl⟩ := hregion ▸ hz
  obtain ⟨w₀, hw₀, rfl⟩ := hregion ▸ hw
  have hpower (n : ℤ) : B ^ n • (T • z₀) = T • (A ^ n • z₀) := by
    have he : realSLMobius (B ^ n) = realSLMobius (T * A ^ n * T⁻¹) := by
      rw [map_zpow, ← hB]
      simp only [map_mul, map_inv, map_zpow]
      simpa only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] using
        (((MulAut.conj (realSLMobius T)).toMonoidHom).map_zpow
          (realSLMobius A) n).symm
    have h := congrArg (fun E : ℍ ≃ᵢ ℍ => E (T • z₀))
      (hSLIsometry_eq_of_realSLMobius_eq _ _ he)
    change B ^ n • (T • z₀) = (T * A ^ n * T⁻¹) • (T • z₀) at h
    simpa only [mul_smul, inv_smul_smul] using h
  rw [LiZhongQC.s30a_p_smul hp hT, LiZhongQC.s30a_p_smul hp hT,
    hfib z₀ hz₀ w₀ hw₀]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, (congrArg (fun z : ℍ => T • z) hn).trans (hpower n).symm⟩
  · rintro ⟨n, hn⟩
    refine ⟨n, (MulAction.injective T) ?_⟩
    exact hn.trans (hpower n)

/-- Every given full cover of the same single-traversal original cuff,
rather than a newly chosen cover, has its exact cyclic canonical fibers. -/
theorem originalCuff_canonical_fibers_of_covers
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A : Deck) (hA : A ∈ Γ) (hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop) :
    ∀ z ∈ hCanonicalRegion A, ∀ w ∈ hCanonicalRegion A,
      M.halfPlaneCover z = M.halfPlaneCover w ↔ ∃ n : ℤ, w = A ^ n • z := by
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨B, _hB, _htB, hB, hcovB, _hsimple, hfib⟩ :=
    q.exists_canonical_collar_fibers_of_circle_injective hp hq
  obtain ⟨T, hT, hTA⟩ := original_covers_same_loop_projective_conjugacy hp
    B A hB hA q.toLoop hcovB hcov
  exact canonical_fibers_of_actual_deck_conjugacy hp B A T hT hTA hfib

/-- In every prescribed positive full-cuff frame, the original literal
angular coefficient has at most one nonzero projective right-coset term. -/
theorem originalCuff_angular_one_support_of_covers
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hA : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s)) :
    let ΓQ := Γ.map (MulAut.conj Q).toMonoidHom
    ∀ ζ : ℂ,
      ∀ u v : Quotient (QuotientGroup.rightRel (projectiveDilationSubgroup ΓQ s)),
        rightCosetInfinitesimalZeroExtension (canonicalBandWidth s hs) ΓQ s u ζ ≠ 0 →
          rightCosetInfinitesimalZeroExtension (canonicalBandWidth s hs) ΓQ s v ζ ≠ 0 →
            u = v := by
  let := R.toRiemannAtlas.toChartedSpace
  exact normalizedAngular_one_support_of_canonical_fibers hp A Q s hs hA hQA
    (originalCuff_canonical_fibers_of_covers q hq hp A hA hcov)

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
