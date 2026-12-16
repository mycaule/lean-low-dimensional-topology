/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNPrescribedGeometricTarget
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNLocalPantsRealization
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNRealizationFromLengths

/-! The actual prescribed annular targets supply all the local inputs to
the marking implication. Consequently that one local-to-marked implication
gives every prescribed positive length vector and the original complete
real-angle marked gluing conclusion. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Surfaces.HandlePresentation

set_option maxHeartbeats 2000000 in
/-- Actual annular targets provide the labelled positive comparisons and
strong analytic seam germs internally. The local marking implication is
applied to their same literal quotient, same model, and same cuff family. -/
theorem originalFNMarkedLengths_of_local_pants_inputs
    {X : Type} [TopologicalSpace X] (R₀ : ClosedRiemannSurface X)
    {M₀ : HyperbolicSurfaceModel R₀.toRiemannSurface} {g : ℕ}
    {inc : OriginalFNCuffIncidence g} (D₀ : OriginalFNRealization M₀ inc)
    (hg : 2 ≤ g) (hLocal : OriginalFNMarkedLengthsOfLocalPantsInputs R₀ D₀)
    (lengths : Fin (3 * g - 3) → Ioi (0 : ℝ)) :
    ∃ (m : MarkedRiemannSurface.{0, 0} R₀)
      (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
      (D : OriginalFNRealization N inc) (_t : OriginalFNMarkedTransport D₀ m D),
      ∀ j, (D.cuff j).length.toReal = (lengths j : ℝ) := by
  obtain ⟨E, r, x, hE, hr, hin, hout, q, ht, hs, hd, H, S, Mtarget, c,
    _hP, _hsourceLength, _hcensus, hpositive, hseams, _hgenus,
    hlength, _hclock, hsimple, htrace, _hrest⟩ :=
    exists_prescribed_original_geometric_pants_target_with_marking_inputs
      D₀ hg lengths (fun _ => 0)
  let R := fun a => originalFiniteAnnularPantsSurface (E a) (r a) (x a)
    (hE a) (hr a) (hin a) (hout a)
  let N := fun a => originalFiniteAnnularPantsModel (E a) (r a) (x a)
    (hE a) (hr a) (hin a) (hout a)
  let U := fun a => originalFiniteAnnularPantsCore (E a) (r a) (x a)
    (hE a) (hr a) (hin a) (hout a)
  obtain ⟨F, hF, Dtarget, t, hD⟩ :=
    hLocal _ R N U q ht hs hd H hpositive hseams S Mtarget c hsimple htrace
  let m : MarkedRiemannSurface.{0, 0} R₀ :=
    { carrier := Quotient (originalGeodesicPantsGluingSetoid inc R N U q ht hs hd H)
      topology := inferInstance
      surface := S
      marking := F
      orientation_preserving := hF }
  refine ⟨m, Mtarget, Dtarget, t, fun j => ?_⟩
  rw [hD j, hlength j, ENNReal.toReal_ofReal (lengths j).property.le]

/-- The local positive-pants and analytic-strong-seam marking implication
implies the complete original marked gluing predicate. Every required
local input is constructed for the actual prescribed annular target. -/
theorem originalFNMarkedGluingRealization_of_local_pants_inputs
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    {e : X ≃ₜ PolygonQuotient g}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (hA : ∀ m, Nonempty (NormalizedCanonicalFuchsianModel (R := R) hg e m))
    (D₀ : OriginalFNRealization M inc)
    (φ : C(nativeFrickeImage hA, Fin (3 * g - 3) → Circle))
    (Θ : C(nativeFrickeImage hA, Fin (3 * g - 3) → ℝ))
    (hLocal : OriginalFNMarkedLengthsOfLocalPantsInputs R D₀) :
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
            ⟨TeichmullerSpace.mk m, rfl⟩⟩ = angles :=
  originalFNMarkedGluingRealization_of_lengths R hg hgenus hA D₀ φ Θ
    (originalFNMarkedLengths_of_local_pants_inputs R D₀ (by omega) hLocal)

end LowDimensionalTopology.Geometry.Teichmuller
