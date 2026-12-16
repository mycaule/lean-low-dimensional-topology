/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularAllRealAngles
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNAnalyticRealCoordinates

/-! Arbitrary complete real twists are now constructed on every actual
marked target while preserving its full cuff lengths. Consequently the
original marked gluing predicate reduces to realization of positive length
vectors by actual marked targets and their original transports. No such
length realization is asserted here. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
variable {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
variable {e : X ≃ₜ PolygonQuotient g}
variable {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
variable (hA : ∀ m, Nonempty (NormalizedCanonicalFuchsianModel (R := R) hg e m))

variable (D₀ : OriginalFNRealization M inc)
variable (φ : C(nativeFrickeImage hA, Fin (3 * g - 3) → Circle))
variable (Θ : C(nativeFrickeImage hA, Fin (3 * g - 3) → ℝ))

include hgenus in
/-- Actual marked realization of every positive length vector suffices
for the complete original gluing predicate. Every full real angle is
supplied by the constructed angular paths, not by an additional premise. -/
theorem originalFNMarkedGluingRealization_of_lengths
    (hlengths : ∀ lengths : Fin (3 * g - 3) → Ioi (0 : ℝ),
      ∃ (m : MarkedRiemannSurface.{0, 0} R)
        (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
        (D : OriginalFNRealization N inc) (_t : OriginalFNMarkedTransport D₀ m D),
        ∀ j, (D.cuff j).length.toReal = (lengths j : ℝ)) :
    (∀ (m : MarkedRiemannSurface.{0, 0} R)
      (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
      (D : OriginalFNRealization N inc) (_transport : OriginalFNMarkedTransport D₀ m D)
      (j : Fin (3 * g - 3)),
      φ ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
        ⟨TeichmullerSpace.mk m, rfl⟩⟩ j = D.phase j) →
    (∀ j, Circle.exp ∘ (fun t => Θ t j) = fun t => φ t j) →
    ∀ (lengths : Fin (3 * g - 3) → Set.Ioi (0 : ℝ))
      (angles : Fin (3 * g - 3) → ℝ),
      ∃ (m : MarkedRiemannSurface.{0, 0} R)
        (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
        (D : OriginalFNRealization N inc) (_transport : OriginalFNMarkedTransport D₀ m D),
        (∀ j, (D.cuff j).length.toReal = (lengths j : ℝ)) ∧
          Θ ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
            ⟨TeichmullerSpace.mk m, rfl⟩⟩ = angles := by
  intro hφ hΘ lengths angles
  obtain ⟨m, N, D, t, hD⟩ := hlengths lengths
  obtain ⟨n, N', E, u, hE, hangle⟩ :=
    AngularTwist.OriginalFNRealization.exists_marked_target_with_full_real_angles
      R hg hgenus hA D₀ φ Θ hφ hΘ m D t angles
  exact ⟨n, N', E, u, fun j => (hE j).trans (hD j), hangle⟩

variable (hφ : ∀ (m : MarkedRiemannSurface.{0, 0} R)
  (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
  (D : OriginalFNRealization N inc) (_t : OriginalFNMarkedTransport D₀ m D)
  (j : Fin (3 * g - 3)),
  φ ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
    ⟨TeichmullerSpace.mk m, rfl⟩⟩ j = D.phase j)
variable (hΘ : ∀ j, Circle.exp ∘ (fun x => Θ x j) = fun x => φ x j)

include hgenus hφ hΘ in
/-- In the original admissible phase context, arbitrary marked gluing
is equivalent to its positive-length part. The right side still requires
actual marked surfaces, complete pants data and the original transport. -/
theorem originalFNMarkedGluingRealization_iff_lengths :
    ((∀ (m : MarkedRiemannSurface.{0, 0} R)
      (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
      (D : OriginalFNRealization N inc) (_transport : OriginalFNMarkedTransport D₀ m D)
      (j : Fin (3 * g - 3)),
      φ ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
        ⟨TeichmullerSpace.mk m, rfl⟩⟩ j = D.phase j) →
    (∀ j, Circle.exp ∘ (fun t => Θ t j) = fun t => φ t j) →
    ∀ (lengths : Fin (3 * g - 3) → Set.Ioi (0 : ℝ))
      (angles : Fin (3 * g - 3) → ℝ),
      ∃ (m : MarkedRiemannSurface.{0, 0} R)
        (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
        (D : OriginalFNRealization N inc) (_transport : OriginalFNMarkedTransport D₀ m D),
        (∀ j, (D.cuff j).length.toReal = (lengths j : ℝ)) ∧
          Θ ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
            ⟨TeichmullerSpace.mk m, rfl⟩⟩ = angles) ↔
      ∀ lengths : Fin (3 * g - 3) → Ioi (0 : ℝ),
      ∃ (m : MarkedRiemannSurface.{0, 0} R)
        (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
        (D : OriginalFNRealization N inc) (_t : OriginalFNMarkedTransport D₀ m D),
        ∀ j, (D.cuff j).length.toReal = (lengths j : ℝ) := by
  constructor
  · intro h lengths
    obtain ⟨m, N, D, t, hD, _hangle⟩ :=
      h hφ hΘ lengths (fun _ => 0)
    exact ⟨m, N, D, t, hD⟩
  · exact originalFNMarkedGluingRealization_of_lengths R hg hgenus hA D₀ φ Θ

include hφ hΘ in
/-- The actual image of the original complete coordinate map contains
every full real-angle vector over each length vector that it realizes.
The remaining image restriction is entirely in the length component. -/
theorem originalFNRealCoordinateMap_range_eq_length_range_prod :
    let F := originalFNRealCoordinateMap R hg hgenus hA D₀ Θ
    range F = (Prod.fst '' range F) ×ˢ (univ : Set (Fin (3 * g - 3) → ℝ)) := by
  dsimp only
  let F := originalFNRealCoordinateMap R hg hgenus hA D₀ Θ
  change range F = (Prod.fst '' range F) ×ˢ (univ : Set (Fin (3 * g - 3) → ℝ))
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨⟨F x, ⟨x, rfl⟩, rfl⟩, mem_univ _⟩
  · rintro ⟨⟨y, ⟨x, rfl⟩, hlength⟩, _⟩
    obtain ⟨u, hu⟩ := AngularTwist.OriginalFNRealization.exists_full_real_angles_at_fixed_lengths
      R hg hgenus hA D₀ φ Θ hφ hΘ x z.2
    exact ⟨u, hu.trans (Prod.ext hlength rfl)⟩

end LowDimensionalTopology.Geometry.Teichmuller
