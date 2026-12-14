/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalCanonicalCutSheetWinding
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalCanonicalCutQCPositiveTransport
import all LowDimensionalTopology.Geometry.Teichmuller.OriginalCanonicalCutQCPositiveTransport
public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.HalfPlaneIsotopyLocalWinding

/-! The actual original positive cut stays positive after lifting through
its actual covering sheet and straightening by any actual half-plane
ambient isotopy. All coordinates refer to the same original plane map. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces
open HandlePresentation Auxiliary.Analysis

/-- Continuity and injectivity of the literal lifted cut on the actual
inverse sheet domain, without replacing its arbitrary off-domain extension. -/
theorem originalCanonicalCut_sheet_continuous_inj
    {X : Type} [TopologicalSpace X] {g : ℕ}
    (e : X ≃ₜ PolygonQuotient g) (q : OpenPartialHomeomorph ℍ X) :
    let H := originalCanonicalCutPlane e
    let U := ball (0 : ℂ) 1 ∩ H ⁻¹' q.target
    let F := fun w => (q.symm (H w) : ℂ)
    ContinuousOn F U ∧ InjOn F U := by
  dsimp only
  constructor
  · exact UpperHalfPlane.continuous_coe.comp_continuousOn
      (q.symm.continuousOn.comp (originalCanonicalCutPlane e).continuous.continuousOn
        (fun _ hw => hw.2))
  · intro z hz w hw he
    exact originalCanonicalCutPlane_injOn e hz.1 hw.1
      (q.symm.injOn hz.2 hw.2 (UpperHalfPlane.ext he))

/-- Every genuine half-plane ambient isotopy, including the actual
boundary-fixed crosscut straightening, preserves positive local winding
of the same original lifted polygon. No smoothness of the cut is assumed. -/
theorem originalCanonicalCut_isotopy_sheet_positiveLocalWinding
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} {hg : 0 < g} {p : X}
    (D : OriginalOrientedCanonicalCut R g hg p)
    (M : HyperbolicSurfaceModel R.toRiemannSurface)
    (q : OpenPartialHomeomorph ℍ X)
    (hq : ∀ u ∈ q.source, q u = M.halfPlaneCover u)
    (Φ : TauCeti.AmbientIsotopy ℍ)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hzq : originalCanonicalCutPlane D.polygon z ∈ q.target) :
    HasPositiveLocalWindingAt
      (fun w => (Φ.final (q.symm (originalCanonicalCutPlane D.polygon w)) : ℂ)) z := by
  let H := originalCanonicalCutPlane D.polygon
  let U := ball (0 : ℂ) 1 ∩ H ⁻¹' q.target
  let F : ℂ → ℂ := fun w => (q.symm (H w) : ℂ)
  let G : ℂ → ℂ := fun w => (Φ.final (UpperHalfPlane.ofComplex w) : ℂ)
  have hU : IsOpen U := isOpen_ball.inter (q.open_target.preimage H.continuous)
  have hzU : z ∈ U := ⟨hz, hzq⟩
  have hFc := originalCanonicalCut_sheet_continuous_inj D.polygon q
  have hFw : HasPositiveLocalWindingAt F z :=
    originalCanonicalCut_sheet_positiveLocalWinding R D M q hq hz hzq
  have hGw : HasPositiveLocalWindingAt G (F z) :=
    hasPositiveLocalWindingAt_halfPlaneAmbientIsotopy Φ (q.symm (H z))
  have hGc : ContinuousOn G {w : ℂ | 0 < w.im} ∧ InjOn G {w : ℂ | 0 < w.im} := by
    simpa only [G, Φ.finalHomeomorph_apply] using
      halfPlaneHomeomorph_planeMap_continuous_inj Φ.finalHomeomorph
  have hh := hFw.comp hGw hU hzU hFc.1 hFc.2
    (isOpen_lt continuous_const Complex.continuous_im) (q.symm (H z)).im_pos hGc.1 hGc.2
  have he : G ∘ F = fun w => (Φ.final (q.symm (H w)) : ℂ) := by
    funext w
    dsimp only [G, F, Function.comp_apply]
    rw [UpperHalfPlane.ofComplex_apply]
  rw [he] at hh
  exact hh

end LowDimensionalTopology.Geometry.Surfaces
