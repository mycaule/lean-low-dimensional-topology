/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNAnalyticRealCoordinates
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularCuffReflectionFixedPoints

/-! Full ordered BV phases determine the pointwise compatibility of cuff
maps. The two seam feet are retained separately; neither equality of the
maps nor a pre-existing gluing is used in the proof. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation

/-- Two phase-preserving maps with their respective prescribed seam-foot
anchors agree at every actual cuff point when the ordered seam phases agree.
The maps need not have been assembled into an ambient surface map. -/
theorem originalCuff_maps_eq_of_ordered_phase
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {S : RiemannSurface Y}
    {M : HyperbolicSurfaceModel R} {N : HyperbolicSurfaceModel S}
    (q : OriginalClosedGeodesic M) (r : OriginalClosedGeodesic N)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (hr : Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → Y))
    (T₀ T₁ : range q.curve → range r.curve)
    (hT₀ : ∀ a b, originalCuffTwistPhase r hr (T₀ a) (T₀ b) = originalCuffTwistPhase q hq a b)
    (hT₁ : ∀ a b, originalCuffTwistPhase r hr (T₁ a) (T₁ b) = originalCuffTwistPhase q hq a b)
    (a₀ a₁ : range q.curve) (b₀ b₁ : range r.curve)
    (h₀ : T₀ a₀ = b₀) (h₁ : T₁ a₁ = b₁)
    (hphase : originalCuffTwistPhase q hq a₀ a₁ = originalCuffTwistPhase r hr b₀ b₁) :
    T₀ = T₁ := by
  have hanchor : T₀ a₁ = b₁ := by
    apply originalCuffTwistPhase_injective_right r hr b₀
    calc
      originalCuffTwistPhase r hr b₀ (T₀ a₁) =
          originalCuffTwistPhase r hr (T₀ a₀) (T₀ a₁) := by rw [h₀]
      _ = originalCuffTwistPhase q hq a₀ a₁ := hT₀ a₀ a₁
      _ = originalCuffTwistPhase r hr b₀ b₁ := hphase
  funext x
  apply originalCuffTwistPhase_injective_right r hr b₁
  calc
    originalCuffTwistPhase r hr b₁ (T₀ x) =
        originalCuffTwistPhase r hr (T₀ a₁) (T₀ x) := by rw [hanchor]
    _ = originalCuffTwistPhase q hq a₁ x := hT₀ a₁ x
    _ = originalCuffTwistPhase r hr (T₁ a₁) (T₁ x) := (hT₁ a₁ x).symm
    _ = originalCuffTwistPhase r hr b₁ (T₁ x) := by rw [h₁]

/-- Equality of the prescribed full real FN coordinates yields equality
of every actual ordered seam phase in any two marked realizations. The
actual target phase law and the given continuous real branch are unchanged. -/
theorem OriginalFNRealization.phases_eq_of_real_coordinates
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    {e : X ≃ₜ PolygonQuotient g}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R hg e)
    (hAlt : ∀ m : MarkedRiemannSurface.{0, 0} R,
      Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA m))
    (D₀ : OriginalFNRealization M inc)
    (φ : C(nativeFrickeImage hA, Fin (3 * g - 3) → Circle))
    (Θ : C(nativeFrickeImage hA, Fin (3 * g - 3) → ℝ))
    (hφ : ∀ (m : MarkedRiemannSurface.{0, 0} R)
      (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
      (D : OriginalFNRealization N inc) (_transport : OriginalFNMarkedTransport D₀ m D)
      (j : Fin (3 * g - 3)),
      φ ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
        ⟨TeichmullerSpace.mk m, rfl⟩⟩ j = D.phase j)
    (hΘ : ∀ j, Circle.exp ∘ (fun t => Θ t j) = fun t => φ t j)
    (m n : MarkedRiemannSurface.{0, 0} R)
    (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
    (P : HyperbolicSurfaceModel n.surface.toRiemannSurface)
    (D : OriginalFNRealization N inc) (E : OriginalFNRealization P inc)
    (tD : OriginalFNMarkedTransport D₀ m D) (tE : OriginalFNMarkedTransport D₀ n E)
    (hcoord :
      originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ
        ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
          ⟨TeichmullerSpace.mk m, rfl⟩⟩ =
      originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ
        ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk n),
          ⟨TeichmullerSpace.mk n, rfl⟩⟩)
    (j : Fin (3 * g - 3)) : D.phase j = E.phase j := by
  have hangle := congrArg (fun v :
      (Fin (3 * g - 3) → Set.Ioi (0 : ℝ)) × (Fin (3 * g - 3) → ℝ) => v.2 j) hcoord
  change Θ _ j = Θ _ j at hangle
  exact (hφ m N D tD j).symm.trans
    ((congrFun (hΘ j) _).symm.trans
      ((congrArg Circle.exp hangle).trans ((congrFun (hΘ j) _).trans (hφ n P E tE j))))

end LowDimensionalTopology.Geometry.Teichmuller
