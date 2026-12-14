module

public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalNormalizedModelTransport
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalNormalizedCanonicalSystems

/-!
# Original canonical systems from one reference model

One actual normalized model on the prescribed original reference cut supplies
the normalized models needed by the original-system construction. The
separate prescribed positive smooth realization remains explicit.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces

/-- A single model on the unchanged reference cut suffices for the unique
complete projective system on every original marked surface. -/
theorem existsUnique_originalNormalizedCanonicalSystem_of_reference
    {g : ℕ} (hg : 1 < g) (B : OriginalGeneratorMarkedSurface g)
    (D : OriginalOrientedCanonicalCut B.surface g
      (lt_trans Nat.zero_lt_one hg) B.point)
    (hD : D.family = B.classes)
    (P : NormalizedCanonicalFuchsianModel hg D.polygon
      (MarkedRiemannSurface.refl B.surface))
    (hRealize : Unproved.Teichmuller.OriginalGeneratorPrescribedPositiveSmoothRealization hg B)
    (N : OriginalGeneratorMarkedSurface g) :
    ∃! s : OriginalCanonicalSystemData g, IsOriginalNormalizedCanonicalSystem hg N s := by
  exact existsUnique_originalNormalizedCanonicalSystem hg B D hD
    ((canonicalNormalizedModelsAvailable_iff_reference B.surface hg D.polygon).mpr ⟨P⟩)
    hRealize N

end LowDimensionalTopology.Geometry.Teichmuller
