/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalWholePantsBoundaryGerms
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularOriginalPantsExistence

/-! The actual prescribed annular models supply the regularity and
geodesic-line germs required for genuine two-sector seam construction.
All hypotheses are their original real mirror inequalities. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Hyperbolic
open Surfaces Fuchsian Mobius

/-- The unchanged annular Nielsen model has a connected regular-open
whole half-plane preimage with a genuine isolated geodesic boundary germ
at every frontier point. No pants, connectedness or chart certificate is
an input. -/
theorem annularPair_actual_halfPlane_boundary_germs (E r x : ℝ)
    (hE : 1 < E) (hr : 0 < r) (hin : 1 + r < x) (hout : x + r < E) :
    let P := (annularPairReflectionHalfPlaneData E r x hE hr hin hout).cayleyData
    let hNE := annularPairReflectionDiscGroup_nonElementary E r x hE hr hin
    let hno := annularPairReflectionDiscGroup_noElliptic E r x hE hr hin hout
    let M := threeBoundaryQuotientModel P hno
    let U := threeBoundaryOpenCore P hNE
    IsPreconnected (M.halfPlaneCover ⁻¹' U) ∧
      interior (closure (M.halfPlaneCover ⁻¹' U)) = M.halfPlaneCover ⁻¹' U ∧
      ∀ u ∈ frontier (M.halfPlaneCover ⁻¹' U), ∃ L : HalfPlaneLine,
        ∀ᶠ v in 𝓝 u, v ∈ frontier (M.halfPlaneCover ⁻¹' U) ↔ v ∈ L.carrier := by
  dsimp only
  let P := (annularPairReflectionHalfPlaneData E r x hE hr hin hout).cayleyData
  let hNE := annularPairReflectionDiscGroup_nonElementary E r x hE hr hin
  let hno := annularPairReflectionDiscGroup_noElliptic E r x hE hr hin hout
  let M := threeBoundaryQuotientModel P hno
  let U := threeBoundaryOpenCore P hNE
  have hp : IsHyperbolicPairOfPants M U :=
    (annularPair_originalCore_isPants_and_compact E r x hE hr hin hout).1
  have hc := (threeBoundaryQuotientModel_preimage_openCore_isConnected P hNE hno).isPreconnected
  let A : ℍ ≃ₜ extendedUnitDisc := cayleyHomeomorph.trans discFiniteHomeomorph.symm
  have hh : IsPreconnected (M.halfPlaneCover ⁻¹' U) := A.isPreconnected_preimage.mpr hc
  exact ⟨hh, hp.actual_preimage_regular_line_germs M U hc⟩

end LowDimensionalTopology.Geometry.Hyperbolic
