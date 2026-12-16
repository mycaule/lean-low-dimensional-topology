/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalOrientedCanonicalEndpointSign
public import LowDimensionalTopology.Geometry.Teichmuller.SignedCanonicalMarkingSign

/-! Actual positive normalized canonical models for the unchanged polygon
of any original orientation-compatible cut. The original full availability
contract holds for every original marked target. No endpoint sign, model,
or extra polygon witness is required as input. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X} {g : ℕ}

/-- An actual positive original cut supplies the full original normalized
model contract at every marked target, with every ordered slot unchanged. -/
theorem canonicalNormalizedModelsAvailable_of_originalOrientedCut
    (hg : 1 < g) {p : X}
    (D : OriginalOrientedCanonicalCut R g (lt_trans Nat.zero_lt_one hg) p) :
    ∀ m, Nonempty (NormalizedCanonicalFuchsianModel (R := R) hg D.polygon m) := by
  obtain ⟨P⟩ := nonempty_signedCanonicalFuchsianModel R hg D.polygon (MarkedRiemannSurface.refl R)
  have hp : P.sign = 1 := signedCanonicalModel_sign_eq_one_of_originalOrientedCut hg D P
  let N := P.toNormalized hp
  intro m
  exact N.nonempty_at_other_marked_target m

/-- Every actual endpoint frame of the same positive original cut has
positive middle coordinate in its actual positively oriented beta frame. -/
theorem OriginalCanonicalEndpointFrame.coordinate_pos_of_originalOrientedCut
    (hg : 1 < g) {p : X}
    (D : OriginalOrientedCanonicalCut R g (lt_trans Nat.zero_lt_one hg) p)
    (F : OriginalCanonicalEndpointFrame R hg D.polygon) : 0 < F.coordinate :=
  (F.availability_iff_positive R hg D.polygon).mp
    (canonicalNormalizedModelsAvailable_of_originalOrientedCut hg D)

/-- The same original endpoint sign is positive at every marked target
for the same original positive polygon. This does not identify matrices
at different marked points. -/
theorem SignedCanonicalFuchsianModel.sign_eq_one_of_originalOrientedCut
    (hg : 1 < g) {p : X}
    (D : OriginalOrientedCanonicalCut R g (lt_trans Nat.zero_lt_one hg) p)
    {m : MarkedRiemannSurface.{0, 0} R}
    (P : SignedCanonicalFuchsianModel hg D.polygon m) : P.sign = 1 := by
  have hp : 0 < P.sign := P.normalized_nonempty_iff_positive.mp
    (canonicalNormalizedModelsAvailable_of_originalOrientedCut hg D m)
  rcases P.sign_eq with hh | hh
  · exact hh
  · rw [hh] at hp
    norm_num at hp

end LowDimensionalTopology.Geometry.Teichmuller
