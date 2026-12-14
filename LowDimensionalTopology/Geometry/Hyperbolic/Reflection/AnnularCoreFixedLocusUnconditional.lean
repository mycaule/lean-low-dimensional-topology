module

public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularReflectionTorsion
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularCoreFixedLocus

/-!
# The complete fixed loci on the original annular Nielsen cores

The proved classification in the original mirror subgroup supplies the
finite-order input to the existing native-core and Cayley disc-core results.
The original Nielsen lift, its quotient image and the actual restricted
reflections are retained.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Hyperbolic

open DiscreteGroups.Action Fuchsian Surfaces

variable (E r x : ℝ) (hE : 1 < E) (hr : 0 < r)
variable (hin : 1 + r < x) (hout : x + r < E)

local notation "P" => annularPairReflectionHalfPlaneData E r x hE hr hin hout
local notation "S" => annularPairReflectionMirrors E r x (zero_lt_one.trans hE) hr
local notation "G" => annularPairReflectionGroup E r x (zero_lt_one.trans hE) hr
local notation "π" => orbitProjection G ℍ
local notation "J" => annularPairQuotientReflection E r x (zero_lt_one.trans hE) hr
local notation "K" => HalfPlaneFuchsianGroup.cayleyCoordinate P ⁻¹'
  fuchsianNielsenCore (HalfPlaneFuchsianGroup.cayleyData P)
    (annularPairReflectionDiscGroup_nonElementary E r x hE hr hin)
local notation "C" => π '' K
local notation "Cd" => threeBoundaryOpenCore (HalfPlaneFuchsianGroup.cayleyData P)
  (annularPairReflectionDiscGroup_nonElementary E r x hE hr hin)

/-- A fixed point in the actual native core image has an original mirror
lift in the same Nielsen lift, and every such projection is fixed. -/
theorem annularPairQuotientReflection_fixed_iff_core_mirror_projection
    (q : orbitQuotient G ℍ) (hq : q ∈ C) :
    J q = q ↔ ∃ i : Fin 3, ∃ z ∈ K ∩ (S i).carrier, π z = q :=
  annularPairQuotientReflection_fixed_iff_core_mirror_projection_of_torsion
    E r x hE hr hin hout (annularReflectionTorsion E r x hE hr hin hout) q hq

/-- The actual native-core reflection has exactly the original clipped
mirror projections as its fixed points. -/
theorem annularPairCoreReflection_fixed_iff_mirror_projection
    (q : C) :
    annularPairCoreReflection E r x hE hr hin hout q = q ↔
      ∃ i : Fin 3, ∃ z ∈ K ∩ (S i).carrier, π z = q.val :=
  annularPairCoreReflection_fixed_iff_mirror_projection_of_torsion
    E r x hE hr hin hout (annularReflectionTorsion E r x hE hr hin hout) q

/-- The actual disc-core reflection has exactly the Cayley projections of
the same clipped original mirrors as its fixed points. -/
theorem annularPairDiscCoreReflection_fixed_iff_mirror_projection
    (q : Cd) :
    annularPairDiscCoreReflection E r x hE hr hin hout q = q ↔
      ∃ i : Fin 3, ∃ z ∈ K ∩ (S i).carrier,
        mobiusDomainProjection (P).cayleyData.domain ((P).cayleyCoordinate z) = q.val :=
  annularPairDiscCoreReflection_fixed_iff_mirror_projection_of_torsion
    E r x hE hr hin hout (annularReflectionTorsion E r x hE hr hin hout) q

end LowDimensionalTopology.Geometry.Hyperbolic
