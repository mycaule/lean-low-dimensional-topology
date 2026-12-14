/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalSignedAngularMarkedPath
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNTargetPhaseClassConsumer
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNTargetIntrinsicComparison

/-! The actual angular raw coefficient produces the continuous marked-class
path used in the real-angle argument. Genuine whole intrinsic analytic
comparisons determine all lengths. The remaining circle-phase geometry is
explicit; neither a final class identity nor a real-branch identity is an input. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Surfaces.HandlePresentation
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ
local notation "Width" => Set.Ioo (0 : ℝ) (Real.pi / 2)

/-- For the same raw angular QC family, genuine whole analytic pants
comparisons and the explicit circle-phase law imply the exact prescribed
inverse-FN class. The original raw representative, reference full BV
lengths, arbitrary real branch, and signed affine parameter are retained. -/
theorem angular_marked_family_eq_inverse_of_intrinsic_comparisons
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    {e : X ≃ₜ PolygonQuotient g}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R hg e)
    (hAlt : ∀ n : MarkedRiemannSurface.{0, 0} R,
      Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA n))
    (D₀ : OriginalFNRealization M inc)
    (φ : C(nativeFrickeImage hA, Fin (3 * g - 3) → Circle))
    (Θ : C(nativeFrickeImage hA, Fin (3 * g - 3) → ℝ))
    (hφ : ∀ (n : MarkedRiemannSurface.{0, 0} R)
      (N : HyperbolicSurfaceModel n.surface.toRiemannSurface)
      (D : OriginalFNRealization N inc) (_transport : OriginalFNMarkedTransport D₀ n D)
      (k : Fin (3 * g - 3)),
      φ ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk n),
        ⟨TeichmullerSpace.mk n, rfl⟩⟩ k = D.phase k)
    (hΘ : ∀ k, Circle.exp ∘ (fun x => Θ x k) = fun x => φ x k)
    (hF : IsHomeomorph (originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ))
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)
    (θ : Width) (s : ℝ)
    (hsep : ∀ ζ : ℂ,
      ∀ u v : Quotient (QuotientGroup.rightRel (projectiveDilationSubgroup Γ s)),
        rightCosetInfinitesimalZeroExtension θ Γ s u ζ ≠ 0 →
          rightCosetInfinitesimalZeroExtension θ Γ s v ζ ≠ 0 → u = v)
    (j : Fin (3 * g - 3)) (a : ℝ) :
    let := R.toRiemannAtlas.toChartedSpace
    let := nativeFrickeTopology hA
    let F := originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ
    let x₀ := nativeFrickeHomeomorph hA hAlt (TeichmullerSpace.basePoint R)
    ∀ (γ : C(ℝ, TeichmullerSpace.{0, 0} R))
      (μ : ℝ → LiZhongQC.MarkedRS X)
      (n : ℝ → MarkedRiemannSurface.{0, 0} R)
      (N : ∀ t, HyperbolicSurfaceModel (n t).surface.toRiemannSurface)
      (D : ∀ t, OriginalFNRealization (N t) inc)
      (_transport : ∀ t, OriginalFNMarkedTransport D₀ (n t) (D t)),
      (∀ t, LiZhongQC.s27u_liftCoeff p (μ t).marking =ᵐ[
        volume.restrict LiZhongQC.upperHalf] rightCosetCoefficientSum θ Γ s t) →
      (∀ t, Quot.mk (LiZhongQC.MarkedRS.Equiv (S₀ := X)) (n t).toSource =
        Quot.mk (LiZhongQC.MarkedRS.Equiv (S₀ := X)) (μ t)) →
      ∀ (P : ∀ t k, (D₀.pants k).Extension ≃ₜ ((D t).pants k).Extension),
        (∀ t k, RiemannAnalyticMap (D₀.pants k).riemannSurface.toRiemannAtlas
          ((D t).pants k).riemannSurface.toRiemannAtlas (P t k)) →
        (∀ t k i, P t k '' range ((D₀.pants k).cuff i).curve =
          range (((D t).pants k).cuff i).curve) →
        (∀ t k, (D t).phase k =
          if k = j then D₀.phase k * Circle.exp (a * t) else D₀.phase k) →
        (∀ ξ, F (nativeFrickeHomeomorph hA hAlt (γ ξ)) =
          ((F x₀).1, Function.update (F x₀).2 j ξ)) →
        ∀ t, Quot.mk (LiZhongQC.MarkedRS.Equiv (S₀ := X)) (μ t) =
          TeichmullerSpace.toSource R (γ ((F x₀).2 j + a * t)) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := nativeFrickeTopology hA
  let F := originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ
  let x₀ := nativeFrickeHomeomorph hA hAlt (TeichmullerSpace.basePoint R)
  dsimp only
  intro γ μ n N D transport hμ hn P hP hlabel hphase hγ
  obtain ⟨δ, hδ₀, hδclass⟩ := exists_angular_fricke_class_path R hg hgenus hA hp θ s hsep
  have hnδ (t : ℝ) : TeichmullerSpace.mk (n t) = δ t := by
    apply TeichmullerSpace.toSource_injective R
    exact (hn t).trans (hδclass t (μ t) (hμ t))
  have hlength (t : ℝ) (k : Fin (3 * g - 3)) :
      ((D t).cuff k).length = (D₀.cuff k).length :=
    D₀.cuff_lengths_eq_of_intrinsic_analytic_comparisons (D t) (P t) (hP t) (hlabel t) k
  have hclass := originalFN_class_path_eq_inverse_of_target_pants
    R hg hgenus hA hAlt D₀ φ Θ hφ hΘ hF j a δ γ hδ₀ n N D transport
    hnδ hlength hphase hγ
  intro t
  exact (hδclass t (μ t) (hμ t)).trans (congrArg (TeichmullerSpace.toSource R) (hclass t))

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
