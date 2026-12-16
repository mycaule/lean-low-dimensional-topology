/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNTransverseTwistLengthConvexityProof
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNSignedDehnLengthShiftProof
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNTransverseOtherTwistsInvariantProof
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNThreeBlockSpectrum
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNOrientedCoordinates

/-! The prescribed three blocks on the marked surface are a proper
embedding. All marked phase, gluing, convexity, invariance and twist-shift
inputs are constructed from the specified curves. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    {e : X ≃ₜ PolygonQuotient g}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (hA : ∀ m, Nonempty (NormalizedCanonicalFuchsianModel (R := R) hg e m))
    (D₀ : OriginalFNRealization M inc)

/-- The single-angle conclusion in the actual real coordinate chart,
including its minimum over the whole real line. -/
theorem originalFN_transverse_length_strictConvex_proper
    (φ : C(nativeFrickeImage hA, Fin (3*g-3) → Circle))
    (Θ : C(nativeFrickeImage hA, Fin (3*g-3) → ℝ))
    (hφ : ∀ (m : MarkedRiemannSurface.{0,0} R)
      (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
      (D : OriginalFNRealization N inc) (_transport : OriginalFNMarkedTransport D₀ m D)
      (j : Fin (3*g-3)),
      φ ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
        ⟨TeichmullerSpace.mk m, rfl⟩⟩ j = D.phase j)
    (hΘ : ∀ j, Circle.exp ∘ (fun t => Θ t j) = fun t => φ t j) :
  letI := nativeFrickeTopology hA
  ∀ (t₀ : nativeFrickeImage hA) (j : Fin (3 * g - 3))
    (τ : OriginalClosedGeodesic M),
    Function.Injective (τ.periodic.lift : AddCircle (1 : ℝ) → X) →
    Set.range τ.curve ⊆
      (D₀.component ((inc.copy (j, 0)).1)).val ∪
        Set.range (D₀.cuff j).curve ∪
          (D₀.component ((inc.copy (j, 1)).1)).val →
    Set.range τ.curve ≠ Set.range (D₀.cuff j).curve →
    (Set.range τ.curve ∩ Set.range (D₀.cuff j).curve).Nonempty →
    ∀ γ : C(ℝ, TeichmullerSpace.{0, 0} R),
      (∀ s : ℝ,
        originalFNRealCoordinateMap R hg hgenus hA D₀ Θ
          (nativeFrickeHomeomorph hA (γ s)) =
            ((originalFNRealCoordinateMap R hg hgenus hA D₀ Θ t₀).1,
              Function.update
                (originalFNRealCoordinateMap R hg hgenus hA D₀ Θ t₀).2 j
                ((originalFNRealCoordinateMap R hg hgenus hA D₀ Θ t₀).2 j + s))) →
      let f : ℝ → ℝ := fun s =>
        frickeGeodesicLength R hg hgenus hA τ.toLoop
          (nativeFrickeHomeomorph hA (γ s))
      StrictConvexOn ℝ Set.univ f ∧ IsProperMap f ∧
        ∃! s : ℝ, ∀ r : ℝ, f s ≤ f r :=
  originalFNTransverseTwistLengthConvexity_proved R hg hgenus hA D₀ φ Θ
    hφ hΘ

variable (T : OriginalFNThreeBlockData D₀)

private theorem three_block_embedding_and_finite :
    (Topology.IsEmbedding (originalFNThreeBlockLengthMap R hg hgenus hA D₀ T) ∧
      IsProperMap (originalFNThreeBlockLengthMap R hg hgenus hA D₀ T)) ∧
      ∃ classes : Fin (9 * g - 9) → EssentialSimpleFreeClass X,
        let f : nativeFrickeImage hA → (Fin (9 * g - 9) → Set.Ioi (0 : ℝ)) :=
          fun t i => frickeMarkedLengthSpectrum R (Nat.succ_le_of_lt hg) hgenus hA t (classes i)
        Topology.IsEmbedding f ∧ IsProperMap f := by
  let := nativeFrickeTopology hA
  obtain ⟨φ, Θ, _, hΘ, _, he⟩ := exists_originalFNAnalyticRealCoordinates_from_reference
    R hg hgenus hA D₀ (nativeFrickeHomeomorph hA (TeichmullerSpace.basePoint R))
  have hφ (m : MarkedRiemannSurface.{0, 0} R)
      (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
      (D : OriginalFNRealization N inc) (u : OriginalFNMarkedTransport D₀ m D)
      (j : Fin (3 * g - 3)) :
      φ (Set.rangeFactorization (finiteFrickeCoordinates hA) (TeichmullerSpace.mk m)) j =
        D.phase j := (congrFun (hΘ j) _).symm.trans (he m N D u j).2
  exact ⟨originalFNThreeBlockLengthMap_properEmbedding R hg hgenus hA D₀ T
    φ Θ hφ hΘ,
    nativeFiniteLengthEmbedding_of_originalFNThreeBlock R hg hgenus hA D₀ T
    φ Θ hφ hΘ
     ⟩

/-- The actual ordered lengths of the given cuffs, transverse curves, and
their once-twisted classes give a proper embedding in the positive orthant. -/
theorem originalFNThreeBlockLengthMap_properEmbedding_proved :
    Topology.IsEmbedding (originalFNThreeBlockLengthMap R hg hgenus hA D₀ T) ∧
      IsProperMap (originalFNThreeBlockLengthMap R hg hgenus hA D₀ T) :=
  (three_block_embedding_and_finite R hg hgenus hA D₀ T).1

include D₀ T in
/-- Retain exactly the simple free classes in the specified three blocks. -/
theorem nativeFiniteLengthEmbedding_of_threeBlockData :
    ∃ classes : Fin (9 * g - 9) → EssentialSimpleFreeClass X,
      let f : nativeFrickeImage hA → (Fin (9 * g - 9) → Set.Ioi (0 : ℝ)) :=
        fun t i => frickeMarkedLengthSpectrum R (Nat.succ_le_of_lt hg) hgenus hA t (classes i)
      Topology.IsEmbedding f ∧ IsProperMap f :=
  (three_block_embedding_and_finite R hg hgenus hA D₀ T).2

include D₀ T in
/-- The full positive spectrum follows from the same prescribed curves. -/
theorem frickeMarkedLengthSpectrum_properEmbedding_of_threeBlockData :
    Topology.IsEmbedding
      (frickeMarkedLengthSpectrum R (Nat.succ_le_of_lt hg) hgenus hA) ∧
      IsProperMap (frickeMarkedLengthSpectrum R (Nat.succ_le_of_lt hg) hgenus hA) := by
  obtain ⟨C, hEmbedding, hProper⟩ :=
    nativeFiniteLengthEmbedding_of_threeBlockData R hg hgenus hA D₀ T
  exact frickeMarkedLengthSpectrum_properEmbedding_of_finiteEvaluation
    R hg hgenus hA C hEmbedding hProper

end LowDimensionalTopology.Geometry.Teichmuller
