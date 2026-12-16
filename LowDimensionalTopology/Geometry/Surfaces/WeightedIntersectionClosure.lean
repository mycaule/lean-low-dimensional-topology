module

public import LowDimensionalTopology.Geometry.Surfaces.IntersectionSpectra

/-!
# Small coordinates in the nonzero weighted intersection closure

The closure is taken in the full nonnegative spectrum product on the original
essential simple free classes, and only the zero function is then removed.
The small-coordinate assertion is an explicit geometric input.
No space of geometric measured foliations or identification with one is assumed
by the definition of this set.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LowDimensionalTopology.Geometry.Surfaces

/-- The closure of all positively weighted original intersection spectra, in
the full nonnegative spectrum space, with the zero function removed. -/
def nonzeroWeightedIntersectionSpectrumClosure
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X) {g : ℕ}
    (hg : 2 ≤ g) (hgenus : R.HasGenus g) :
    Set (NonnegativeSpectrum X) :=
  closure (Set.range (fun p : Set.Ioi (0 : ℝ) × EssentialSimpleFreeClass X =>
    (weightedIntersectionSpectrum R hg hgenus p).val)) \ {0}

end LowDimensionalTopology.Geometry.Surfaces
