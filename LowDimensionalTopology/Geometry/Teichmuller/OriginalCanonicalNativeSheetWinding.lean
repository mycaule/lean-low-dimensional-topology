/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalCanonicalCutIsotopyWinding
public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalHandleChordChartInverse

/-! Positivity for the exact native chord chart used by the local ray
sheet, after its actual half-plane straightening. The supplied chart inverse
is the literal native polygon projection, already produced by the chart
construction; no orientation assumption on the lift is introduced. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces
open HandlePresentation Auxiliary.Analysis

/-- The actual native ray-sheet inverse has positive local winding after
any genuine half-plane ambient isotopy, in the original complex coordinate. -/
theorem originalCanonicalCut_native_sheet_isotopy_positiveLocalWinding
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} {hg : 0 < g} {p : X}
    (D : OriginalOrientedCanonicalCut R g hg p)
    (M : HyperbolicSurfaceModel R.toRiemannSurface)
    (e : OpenPartialHomeomorph (PolygonQuotient g) ℂ)
    (he : ∀ z ∈ ball (0 : ℂ) 1, e.symm z = projection g (HandleCW.closedDiscClamp z))
    (q : OpenPartialHomeomorph ℍ X)
    (hq : ∀ u ∈ q.source, q u = M.halfPlaneCover u)
    (Φ : TauCeti.AmbientIsotopy ℍ)
    (h0 : 0 ∈ (q.trans (D.polygon.toOpenPartialHomeomorph.trans e)).target) :
    HasPositiveLocalWindingAt
      (fun w => (Φ.final ((q.trans (D.polygon.toOpenPartialHomeomorph.trans e)).symm w) : ℂ)) 0 := by
  let c := D.polygon.toOpenPartialHomeomorph.trans e
  have hc (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) :
      c.symm w = originalCanonicalCutPlane D.polygon w := by
    change D.polygon.symm (e.symm w) = D.polygon.symm (projection g (HandleCW.closedDiscClamp w))
    rw [he w hw]
  have hz : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hq0 : originalCanonicalCutPlane D.polygon 0 ∈ q.target := by
    change 0 ∈ c.target ∧ c.symm 0 ∈ q.target at h0
    rw [← hc 0 hz]
    exact h0.2
  have hw := originalCanonicalCut_isotopy_sheet_positiveLocalWinding R D M q hq Φ hz hq0
  apply hw.congr_on isOpen_ball hz
  intro w hw
  change (Φ.final (q.symm (originalCanonicalCutPlane D.polygon w)) : ℂ) =
    (Φ.final (q.symm (c.symm w)) : ℂ)
  rw [hc w hw]


/-- The same straightened inverse chart is continuous and injective on
its entire actual target. Any smaller circle neighborhood inherits both. -/
theorem native_sheet_isotopy_continuous_inj
    (E : OpenPartialHomeomorph ℍ ℂ) (Φ : TauCeti.AmbientIsotopy ℍ) :
    ContinuousOn (fun w => (Φ.final (E.symm w) : ℂ)) E.target ∧
      InjOn (fun w => (Φ.final (E.symm w) : ℂ)) E.target := by
  constructor
  · exact UpperHalfPlane.continuous_coe.comp_continuousOn
      (Φ.final.continuous.comp_continuousOn E.symm.continuousOn)
  · intro z hz w hw he
    apply E.symm.injOn hz hw
    apply Φ.finalHomeomorph.injective
    simpa only [Φ.finalHomeomorph_apply] using UpperHalfPlane.ext he

end LowDimensionalTopology.Geometry.Surfaces
