/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNAngularPathEmbedding
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularConstructedCoordinatePath

/-! The actual raw angular surgery gives a closed embedded real line of
native marked classes. Its own continuous original FN angle supplies an
explicit continuous left inverse. The given full period, normalizer,
negative seam germ and literal coefficients are retained; no global FN
homeomorphism, coordinate rigidity or gluing assumption is used. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Topology
open scoped UpperHalfPlane unitInterval MatrixGroups
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian Surfaces.HandlePresentation
local notation "Deck" => SL(2, ℝ)

/-- The constructed angular parameter path is a genuine closed embedded
line, and distinct physical parameters determine distinct original native
marked classes. Its actual original angular coordinate is a continuous
left inverse, with the complete cuff BV length as its period scale. -/
theorem OriginalFNRealization.exists_constructed_angular_closed_embedding
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    {e : X ≃ₜ PolygonQuotient g}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R hg e)
    (hAlt : ∀ n : MarkedRiemannSurface.{0, 0} R,
      Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA n))
    (D : OriginalFNRealization M inc)
    (φ : C(nativeFrickeImage hA, Fin (3 * g - 3) → Circle))
    (Θ : C(nativeFrickeImage hA, Fin (3 * g - 3) → ℝ))
    (hφ : ∀ (n : MarkedRiemannSurface.{0, 0} R)
      (N : HyperbolicSurfaceModel n.surface.toRiemannSurface)
      (E : OriginalFNRealization N inc) (_transport : OriginalFNMarkedTransport D n E)
      (k : Fin (3 * g - 3)),
      φ ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk n),
        ⟨TeichmullerSpace.mk n, rfl⟩⟩ k = E.phase k)
    (hΘ : ∀ k, Circle.exp ∘ (fun x => Θ x k) = fun x => φ x k)
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (j : Fin (3 * g - 3)) (A Q : Deck) (s : ℝ) (hs : 0 < s) (hAΓ : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A (D.cuff j).toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s)) :
    let := R.toRiemannAtlas.toChartedSpace
    let := nativeFrickeTopology hA
    let F := originalFNRealCoordinateMap R hg hgenus hA hAlt D Θ
    let x₀ := nativeFrickeHomeomorph hA hAlt (TeichmullerSpace.basePoint R)
    let lengths₀ := (F x₀).1
    let angles₀ := (F x₀).2
    ∃ (b : Fin 2) (v : C(I, ℍ)) (δ : C(ℝ, TeichmullerSpace.{0, 0} R))
      (μ : ℝ → LiZhongQC.MarkedRS X),
      OriginalFNCopyLeftGerm D j b ∧
      (∀ u : I, LiZhongQC.adjustProjection M.halfPlaneCover Q (v u) =
        (D.pants (inc.copy (j, b)).1).projection ((D.seam (j, b)).curve u)) ∧
      (v 0).re = 0 ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ u : I, 0 < (u : ℝ) → (u : ℝ) < ε → (v u).re < 0) ∧
      δ 0 = TeichmullerSpace.basePoint R ∧
      (∀ t, Quot.mk (LiZhongQC.MarkedRS.Equiv (S₀ := X)) (μ t) = TeichmullerSpace.toSource R (δ t)) ∧
      (∀ t, LiZhongQC.s27u_liftCoeff (LiZhongQC.adjustProjection M.halfPlaneCover Q) (μ t).marking =ᵐ[
        volume.restrict LiZhongQC.upperHalf] rightCosetCoefficientSum (canonicalBandWidth s hs)
          (Γ.map (MulAut.conj Q).toMonoidHom) s t) ∧
      (∀ t, F (nativeFrickeHomeomorph hA hAlt (δ t)) =
        (lengths₀, Function.update angles₀ j
          (angles₀ j + (if b = 0 then 1 else -1) * (2 * Real.pi / (D.cuff j).length.toReal) * t))) ∧
      Function.LeftInverse (originalFNAngularRetraction hA hAlt Θ j (angles₀ j)
        ((if b = 0 then 1 else -1) * (2 * Real.pi / (D.cuff j).length.toReal))) δ ∧
      IsClosedEmbedding δ ∧
      (∀ t u : ℝ, δ t = δ u ↔ t = u) ∧
      ∀ t u : ℝ, Quot.mk (LiZhongQC.MarkedRS.Equiv (S₀ := X)) (μ t) =
        Quot.mk (LiZhongQC.MarkedRS.Equiv (S₀ := X)) (μ u) ↔ t = u := by
  let := R.toRiemannAtlas.toChartedSpace
  let := nativeFrickeTopology hA
  let C := originalFNRealCoordinateMap R hg hgenus hA hAlt D Θ
  let x₀ := nativeFrickeHomeomorph hA hAlt (TeichmullerSpace.basePoint R)
  let lengths := (C x₀).1
  let angles := (C x₀).2
  dsimp only
  obtain ⟨b, v, δ, μ, hb, hv, hv₀, hneg, hδ₀, hclass, hcoeff, hcoords⟩ :=
    OriginalFNRealization.exists_constructed_angular_coordinate_path R hg hgenus hA hAlt D
      φ Θ hφ hΘ hp j A Q s hs hAΓ hcov hQA
  let a : ℝ := (if b = 0 then 1 else -1) * (2 * Real.pi / (D.cuff j).length.toReal)
  have ha : a ≠ 0 := by
    apply mul_ne_zero
    · split_ifs <;> norm_num
    · exact (div_pos (mul_pos (by norm_num) Real.pi_pos) (D.cuff j).length_toReal_pos).ne'
  obtain ⟨hret, hemb⟩ := originalFN_coordinate_path_leftInverse_and_isClosedEmbedding
    hA hAlt hgenus D Θ lengths angles j a ha δ hcoords
  refine ⟨b, v, δ, μ, hb, hv, hv₀, hneg, hδ₀, hclass, hcoeff, hcoords, hret, hemb, ?_, ?_⟩
  · intro t u
    exact hemb.isEmbedding.injective.eq_iff
  · intro t u
    constructor
    · intro he
      apply hemb.isEmbedding.injective
      apply TeichmullerSpace.toSource_injective R
      exact (hclass t).symm.trans (he.trans (hclass u))
    · intro he
      subst u
      rfl

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
