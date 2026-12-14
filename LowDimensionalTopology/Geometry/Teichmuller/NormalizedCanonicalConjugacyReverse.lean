/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.NormalizedCanonicalMarkedReverse
public import LowDimensionalTopology.Geometry.Hyperbolic.Isometry.IsometricCircle.BoundaryIsometricCircles
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNCanonicalMarkingDeckEquiv

/-! A single conjugacy of the complete prescribed canonical generator
systems gives original marked equivalence. Dynamic normalization eliminates
the conjugator; the existing whole-cover argument supplies the marking
homotopy. This requires every generator, not just one peripheral pair. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane OnePoint
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation Hyperbolic Mobius
namespace NormalizedCanonicalFuchsianModel
variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {g : ℕ} {hg : 1 < g} {e : X ≃ₜ PolygonQuotient g}
    {m n : MarkedRiemannSurface.{0, 0} R}

/-- The original dynamic labels at zero, one and infinity force a
simultaneous conjugator of the given canonical systems to be the identity. -/
theorem full_generator_conjugator_eq_one
    (P : NormalizedCanonicalFuchsianModel hg e m) (Q : NormalizedCanonicalFuchsianModel hg e n)
    (A : complexMobiusGroup)
    (hgen : ∀ d : Edge g, A * realSLMobius (P.matrices d) * A⁻¹ = realSLMobius (Q.matrices d)) :
    A = 1 := by
  exact normalizedCanonicalPair_conjugator_eq_one
    (realSLMobius (P.matrices (finalHandle hg, 0)))
    (realSLMobius (P.matrices (finalHandle hg, 1)))
    (realSLMobius (Q.matrices (finalHandle hg, 0)))
    (realSLMobius (Q.matrices (finalHandle hg, 1))) A
    P.alpha_attracting Q.alpha_attracting P.beta_attracting_repelling Q.beta_attracting_repelling
    (hgen (finalHandle hg, 0)).symm (hgen (finalHandle hg, 1)).symm

/-- A single comparison of ALL prescribed generators produces actual
marked equivalence, including the original marking homotopy. No target
homeomorphism, smooth approximation or homotopy certificate is an input. -/
theorem equivalent_of_generators_conjugate
    (P : NormalizedCanonicalFuchsianModel hg e m) (Q : NormalizedCanonicalFuchsianModel hg e n)
    (A : complexMobiusGroup)
    (hgen : ∀ d : Edge g, A * realSLMobius (P.matrices d) * A⁻¹ = realSLMobius (Q.matrices d)) :
    MarkedRiemannSurface.Equivalent m n := by
  have hA := P.full_generator_conjugator_eq_one Q A hgen
  apply P.equivalent_of_generators_eq Q
  intro d
  simpa only [hA, one_mul, inv_one, mul_one] using hgen d

/-- The same conclusion uses the actual disc-model generators directly.
The fixed Cayley coordinate transports the one full-group conjugator;
no real-matrix representative or disc-preservation certificate is needed. -/
theorem equivalent_of_disc_generators_conjugate
    (P : NormalizedCanonicalFuchsianModel hg e m) (Q : NormalizedCanonicalFuchsianModel hg e n)
    (A : complexMobiusGroup)
    (hgen : ∀ d : Edge g, A * discCayleyMobius (P.matrices d) * A⁻¹ =
      discCayleyMobius (Q.matrices d)) :
    MarkedRiemannSurface.Equivalent m n := by
  apply P.equivalent_of_generators_conjugate Q (cayleyMobius⁻¹ * A * cayleyMobius)
  intro d
  have h := congrArg (fun f : complexMobiusGroup => cayleyMobius⁻¹ * f * cayleyMobius) (hgen d)
  simpa only [discCayleyMobius, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel,
    mul_inv_cancel, inv_mul_cancel_left, one_mul, mul_one] using h

/-- An actual whole deck-group conjugacy with the original based-word
action supplies the complete marked equivalence. The word compatibility
is available from the anchored original marking, independently of A. -/
theorem equivalent_of_whole_deck_conjugacy
    (P : NormalizedCanonicalFuchsianModel hg e m) (Q : NormalizedCanonicalFuchsianModel hg e n)
    (ρ : P.model.group ≃* Q.model.group)
    (hword : ∀ w : FreeGroup (StandardLabels g), ρ (canonicalWordDiscDeck P w) =
      canonicalWordDiscDeck Q w)
    (A : complexMobiusGroup)
    (hconj : ∀ a : P.model.group, A * a.val * A⁻¹ = (ρ a).val) :
    MarkedRiemannSurface.Equivalent m n := by
  apply P.equivalent_of_disc_generators_conjugate Q A
  intro d
  have h := hconj (canonicalWordDiscDeck P (FreeGroup.of (edgeLabelEquiv g d)))
  rw [hword] at h
  simpa only [canonicalWordDiscDeck_val, FreeGroup.lift_apply_of,
    Equiv.symm_apply_apply] using h

end NormalizedCanonicalFuchsianModel
end LowDimensionalTopology.Geometry.Teichmuller
