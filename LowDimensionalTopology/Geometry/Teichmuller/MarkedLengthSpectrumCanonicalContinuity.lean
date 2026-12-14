module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeFrickeCanonicalContinuity
public import LowDimensionalTopology.Geometry.Teichmuller.FrickeMarkedLengthSpectrumContinuity
public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalLastPairAxisAlternationProof

/-!
# The actual marked length spectrum on the original coefficient quotient

The same positive marked spectrum is continuous for the original coefficient
quotient topology. Its Fricke-image continuity is pulled back along the
actual finite coordinates, using the proved alternation of the supplied
canonical models. Every fixed finite family of original classes therefore
has a continuous evaluation map. No separating family or proper embedding
is asserted here.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces Surfaces.HandlePresentation

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
variable {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
variable {e : X ≃ₜ PolygonQuotient g}

/-- The unchanged full positive spectrum is continuous on the original
coefficient quotient, from the supplied canonical models alone. -/
theorem markedLengthSpectrum_canonical_continuous
    (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R hg e) :
    Continuous (markedLengthSpectrum R (Nat.succ_le_of_lt hg) hgenus) := by
  let hAlt : ∀ m : MarkedRiemannSurface.{0, 0} R,
      Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA m) :=
    fun m => (chosenCanonicalModel hA m).canonicalLastPairAxisAlternation
  let F : TeichmullerSpace.{0, 0} R → nativeFrickeImage hA :=
    fun t => ⟨finiteFrickeCoordinates hA t, ⟨t, rfl⟩⟩
  have hF : Continuous F :=
    (nativeFrickeCoordinates_canonical_continuous R hg hgenus e hA).subtype_mk
      (fun t => ⟨t, rfl⟩)
  have hc :=
    (frickeMarkedLengthSpectrum_continuous R hg hgenus hA hAlt).comp hF
  apply hc.congr
  intro t
  let := nativeFrickeTopology hA
  have hcoord : F t = nativeFrickeHomeomorph hA hAlt t := by
    apply Subtype.ext
    exact (nativeFrickeHomeomorph_apply hA hAlt t).symm
  change markedLengthSpectrum R (Nat.succ_le_of_lt hg) hgenus
    ((nativeFrickeHomeomorph hA hAlt).symm (F t)) =
      markedLengthSpectrum R (Nat.succ_le_of_lt hg) hgenus t
  rw [hcoord, Homeomorph.symm_apply_apply]

/-- Every fixed list of the original `9g-9` classes gives a continuous
positive-length evaluation on the same original coefficient quotient. -/
theorem markedLengthSpectrum_finiteEvaluation_canonical_continuous
    (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R hg e)
    (C : Fin (9 * g - 9) → EssentialSimpleFreeClass X) :
    Continuous (fun t : TeichmullerSpace.{0, 0} R => fun i =>
      markedLengthSpectrum R (Nat.succ_le_of_lt hg) hgenus t (C i)) := by
  exact continuous_pi (fun i => (continuous_apply (C i)).comp
    (markedLengthSpectrum_canonical_continuous R hg hgenus hA))

end LowDimensionalTopology.Geometry.Teichmuller
