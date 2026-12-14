/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Topology.Genus.CanonicalHandleEuler
public import LowDimensionalTopology.Geometry.Surfaces.Topology.Genus.Closed
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.NegativeEulerNonElementary

/-!
# The actual original genus gives its original Euler characteristic

The original topological handle-genus homeomorphism transports the genuine
finite handle CW structure to the unchanged original carrier. Its actual
Euler characteristic is therefore `2 - 2g`, and every actual hyperbolic model
of an original closed surface of genus at least two is non-elementary.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace LowDimensionalTopology.Geometry.Surfaces

variable {X : Type} [TopologicalSpace X]

/-- The original positive topological genus supplies genuine finite CW
type on the unchanged original carrier. -/
theorem ClosedRiemannSurface.positiveGenus_finiteCWType
    (R : ClosedRiemannSurface X) {g : ℕ} (hg : 0 < g) (hgenus : R.HasGenus g) :
    TauCeti.FiniteCWType X := by
  cases g with
  | zero => omega
  | succ g =>
    let := HandleSeparation.canonicalHandleQuotientT2 (g + 1)
    let := HandleCW.canonicalHandleCW (g + 1) (by omega)
    let := HandleCW.canonicalHandleCW_finite (g + 1) (by omega)
    let E : X ≃ₜ (univ : Set (Quot (CanonicalHandleIdent (g + 1)))) :=
      (Classical.choice hgenus).trans (Homeomorph.Set.univ _).symm
    exact E.finiteCWType

/-- The independently defined Euler characteristic on the unchanged
original carrier is exactly the original topological handle-genus formula. -/
theorem ClosedRiemannSurface.positiveGenus_eulerChar
    (R : ClosedRiemannSurface X) {g : ℕ} (hg : 0 < g) (hgenus : R.HasGenus g) :
    let _ := R.positiveGenus_finiteCWType hg hgenus
    TauCeti.eulerChar X = 2 - 2 * (g : ℤ) := by
  let := R.positiveGenus_finiteCWType hg hgenus
  change TauCeti.eulerChar X = 2 - 2 * (g : ℤ)
  cases g with
  | zero => omega
  | succ g =>
    let := HandleSeparation.canonicalHandleQuotientT2 (g + 1)
    let := HandleCW.canonicalHandleCW (g + 1) (by omega)
    let := HandleCW.canonicalHandleCW_finite (g + 1) (by omega)
    let E : X ≃ₜ (univ : Set (Quot (CanonicalHandleIdent (g + 1)))) :=
      (Classical.choice hgenus).trans (Homeomorph.Set.univ _).symm
    rw [E.eulerChar_eq, TauCeti.eulerChar_cwComplex, canonicalHandleCW_euler (g + 1) (by omega)]

/-- Every actual model of the original closed surface of genus at least
two is non-elementary, with the required negative Euler characteristic
produced from the original genus rather than assumed separately. -/
theorem ClosedRiemannSurface.model_nonElementary_of_genus_ge_two
    (R : ClosedRiemannSurface X) {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    (M : HyperbolicSurfaceModel R.toRiemannSurface) : DiscreteGroups.IsNonElementary M.group := by
  let := R.positiveGenus_finiteCWType (by omega) hgenus
  apply M.nonElementary_of_negative_euler
  rw [R.positiveGenus_eulerChar (by omega) hgenus]
  omega

end LowDimensionalTopology.Geometry.Surfaces
