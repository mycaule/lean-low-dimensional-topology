/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Riemann.AnalyticEmbeddingWindingSign
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalHandleReflection
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalCanonicalCutQCPositiveTransport
import all LowDimensionalTopology.Geometry.Teichmuller.OriginalCanonicalCutQCPositiveTransport

/-! Orient an actual canonical polygon on any closed surface of positive
genus. The comparison uses the original topological side pairing, and
reflects the disc only if the entire interior sheet has negative winding. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Surfaces

open HandlePresentation Auxiliary.Analysis Metric
open scoped ComplexConjugate

variable {X : Type} [TopologicalSpace X] {g : ℕ}

private theorem originalCanonicalCutPlane_reflected (e : X ≃ₜ PolygonQuotient g)
    (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
    originalCanonicalCutPlane (e.trans (handlePolygonReflection g).symm) z =
      originalCanonicalCutPlane e (conj z) := by
  change e.symm (handlePolygonReflection g (projection g (HandleCW.closedDiscClamp z))) =
    e.symm (projection g (HandleCW.closedDiscClamp (conj z)))
  rw [handlePolygonReflection_projection]
  apply congrArg e.symm
  apply congrArg (projection g)
  apply Subtype.ext
  have h := (mem_ball_zero_iff.mp hz).le
  change conj (HandleCW.closedDiscClamp z).val = _
  rw [HandleCW.closedDiscClamp_eq_of_norm_le h,
    HandleCW.closedDiscClamp_eq_of_norm_le (by simpa using h : ‖conj z‖ ≤ 1)]

private theorem original_cut_of_positive_winding (R : ClosedRiemannSurface X) (hg : 0 < g)
    (e : X ≃ₜ PolygonQuotient g)
    (h : ∀ c ∈ R.toRiemannAtlas.charts, ∀ z ∈ ball (0 : ℂ) 1 ∩
      originalCanonicalCutPlane e ⁻¹' c.source, HasLocalWindingAt (c ∘ originalCanonicalCutPlane e) z 1) :
    ∃ x, Nonempty (OriginalOrientedCanonicalCut R g hg x) := by
  refine ⟨e.symm (boundaryBase g).val, ⟨⟨e, e.apply_symm_apply _, ?_⟩⟩⟩
  intro c hc
  let F := originalCanonicalCutPlane e
  apply isSensePreserving_of_positiveLocalWinding
    (isOpen_ball.inter (c.open_source.preimage F.continuous))
  · exact c.continuousOn.comp F.continuous.continuousOn (fun _ hz => hz.2)
  · intro z hz w hw he
    exact originalCanonicalCutPlane_injOn e hz.1 hw.1 (c.injOn hz.2 hw.2 he)
  · intro z hz
    exact hasLocalWindingAt_one_iff.mp (h c hc z hz)

/-- The original genus and complex atlas alone provide an oriented
canonical cut. The basepoint is the image of the polygon vertex. -/
theorem ClosedRiemannSurface.exists_originalOrientedCanonicalCut
    (R : ClosedRiemannSurface X) (hg : 0 < g) (hgenus : R.HasGenus g) :
    ∃ x, Nonempty (OriginalOrientedCanonicalCut R g hg x) := by
  have hpoly : Nonempty (X ≃ₜ PolygonQuotient g) := by
    cases g with
    | zero => omega
    | succ n => exact hgenus
  obtain ⟨e⟩ := hpoly
  obtain ⟨d, hd, hs⟩ := exists_uniform_analyticEmbedding_windingSign R.toRiemannAtlas
    (originalCanonicalCutPlane e) isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected
    (originalCanonicalCutPlane e).continuous.continuousOn (originalCanonicalCutPlane_injOn e)
  rcases hd with rfl | rfl
  · exact original_cut_of_positive_winding R hg e hs
  · apply original_cut_of_positive_winding R hg (e.trans (handlePolygonReflection g).symm)
    intro c hc z hz
    have hconj : conj z ∈ ball (0 : ℂ) 1 := by simpa [mem_ball_zero_iff] using hz.1
    have hm : originalCanonicalCutPlane e (conj z) ∈ c.source := by
      rw [← originalCanonicalCutPlane_reflected e z hz.1]
      exact hz.2
    have hw := (hs c hc (conj z) ⟨hconj, hm⟩).precomp_conj
    rw [Complex.conj_conj, neg_neg] at hw
    exact hw.congr_on isOpen_ball hz.1 (fun w hw =>
      congrArg c (originalCanonicalCutPlane_reflected e w hw).symm)


end LowDimensionalTopology.Geometry.Surfaces
