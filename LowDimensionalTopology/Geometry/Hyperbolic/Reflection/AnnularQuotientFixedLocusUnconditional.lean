module

public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularReflectionTorsion
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularQuotientFixedLocus

/-! The complete fixed locus on the original annular quotient follows from
the proved finite-order classification in the same full mirror group. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Hyperbolic

open DiscreteGroups.Action

/-- Every fixed point of the actual quotient reflection is the projection
of a point on one of the three original mirrors, and conversely. -/
theorem annularPairQuotientReflection_fixed_iff_mirror_projection
    (E r x : ℝ) (hE : 1 < E) (hr : 0 < r)
    (hin : 1 + r < x) (hout : x + r < E)
    (q : orbitQuotient
      (annularPairReflectionGroup E r x (zero_lt_one.trans hE) hr) ℍ) :
    annularPairQuotientReflection E r x (zero_lt_one.trans hE) hr q = q ↔
      ∃ i : Fin 3, ∃ z : ℍ,
        z ∈ (annularPairReflectionMirrors E r x (zero_lt_one.trans hE) hr i).carrier ∧
        orbitProjection
          (annularPairReflectionGroup E r x (zero_lt_one.trans hE) hr) ℍ z = q :=
  annularPairQuotientReflection_fixed_iff_mirror_projection_of_torsion
    E r x hE hr hin hout (annularReflectionTorsion E r x hE hr hin hout) q

end LowDimensionalTopology.Geometry.Hyperbolic
