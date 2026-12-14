/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularMirrorProductCover
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularPairCayleyOrbitTransport

/-! The literal native annular lift is exactly the preimage of the actual
original quotient core; the whole native group preserves its actual cover. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Hyperbolic
open Fuchsian Surfaces LowDimensionalTopology.Geometry.DiscreteGroups.Action

variable (E r x : ℝ) (hE : 1 < E) (hr : 0 < r)
  (hin : 1 + r < x) (hout : x + r < E)
local notation "P" => annularPairReflectionHalfPlaneData E r x hE hr hin hout
local notation "D" => HalfPlaneFuchsianGroup.cayleyData P
local notation "N" => threeBoundaryQuotientModel D
  (annularPairReflectionDiscGroup_noElliptic E r x hE hr hin hout)
local notation "G" => annularPairReflectionGroup E r x (zero_lt_one.trans hE) hr
local notation "hNE" => annularPairReflectionDiscGroup_nonElementary E r x hE hr hin

/-- The canonical native Cayley coordinate gives precisely the original
half-plane covering point, not just a second equivalent quotient map. -/
theorem annularNative_halfPlaneCover_eq_projection (z : ℍ) :
    (N).halfPlaneCover z = mobiusDomainProjection (D).domain ((P).cayleyCoordinate z) := by
  change mobiusDomainProjection (D).domain ((D).finiteCoordinate.symm (halfPlaneToDisc z)) = _
  rw [← (P).cayleyCoordinate_finite z, (D).finiteCoordinate.symm_apply_apply]

/-- The exact open native Nielsen lift used by the simple-chord
classification is the full preimage of the unchanged original open core. -/
theorem annularNative_preimage_openCore :
    (N).halfPlaneCover ⁻¹' threeBoundaryOpenCore D hNE =
      (P).cayleyCoordinate ⁻¹' fuchsianNielsenCore D hNE := by
  ext z
  rw [mem_preimage, annularNative_halfPlaneCover_eq_projection E r x hE hr hin hout]
  change (P).cayleyCoordinate z ∈ mobiusDomainProjection (D).domain ⁻¹' threeBoundaryOpenCore D hNE ↔ _
  exact Set.ext_iff.mp (preimage_threeBoundaryOpenCore D hNE) ((P).cayleyCoordinate z)

/-- Every element of the entire original native pair-product group is an
actual deck transformation of the unchanged original covering projection. -/
theorem annularNativeGroup_original_cover_invariant (g : ℍ ≃ᵢ ℍ) (hg : g ∈ G) (z : ℍ) :
    (N).halfPlaneCover (g z) = (N).halfPlaneCover z := by
  rw [annularNative_halfPlaneCover_eq_projection E r x hE hr hin hout,
    annularNative_halfPlaneCover_eq_projection E r x hE hr hin hout]
  rw [← annularPairCayleyOrbitHomeomorph_projection E r x hE hr hin hout,
    ← annularPairCayleyOrbitHomeomorph_projection E r x hE hr hin hout]
  exact congrArg (annularPairCayleyOrbitHomeomorph E r x hE hr hin hout)
    (orbitProjection_smul G ℍ (⟨g, hg⟩ : G) z)

end LowDimensionalTopology.Geometry.Hyperbolic
