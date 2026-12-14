/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCutNielsenSignature
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalMaximalCutIntrinsicCircles
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNoncompactGeodesicCircle

/-! Maximality makes every essential circle of the actual open core
peripheral through a homotopy on the same whole exact-stabilizer quotient.
The homotopy is not assumed to stay in the compact cut. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius Fuchsian Teichmuller

/-- The full-circle peripheral condition for the unchanged original core.
Its boundary representative comes from the actual original simple geodesic
forced onto the intrinsic frontier by maximality. -/
theorem IsGeodesicDecomposingSystem.nielsenCore_simple_circles_peripheral
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {L : Set (Set X)}
    (hL : IsGeodesicDecomposingSystem M L) (hfinite : L.Finite)
    (P : Set X) (hP : P ∈ hL.pantsDecomposition) (s : M.discCover ⁻¹' P)
    (hNE : DiscreteGroups.IsNonElementary (pantsNielsenStabilizer M P s))
    (hcore : pantsNielsenKernel M P s =
      threeBoundaryOpenCore (originalHyperbolicDiscGroup (pantsNielsenExtensionModel M P s)) hNE) :
    ∀ c : EssentialSimpleCircle (MobiusDomainQuotient
        (originalHyperbolicDiscGroup (pantsNielsenExtensionModel M P s)).domain),
      range c.val ⊆ threeBoundaryOpenCore
        (originalHyperbolicDiscGroup (pantsNielsenExtensionModel M P s)) hNE →
      ∃ d : C(Circle, MobiusDomainQuotient
          (originalHyperbolicDiscGroup (pantsNielsenExtensionModel M P s)).domain),
        c.val.Homotopic d ∧ range d ⊆ frontier (threeBoundaryOpenCore
          (originalHyperbolicDiscGroup (pantsNielsenExtensionModel M P s)) hNE) := by
  intro c hc
  have hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M, range q.curve = C := by
    intro C hC
    obtain ⟨q, _hq, htrace⟩ := hL.exists_geodesic hC
    exact ⟨q, htrace⟩
  let W := M.geodesicComplementCutCompletion L hfinite hgeo P hP s
  have hcK : range c.val ⊆ pantsNielsenKernel M P s := by rw [hcore]; exact hc
  obtain ⟨q, hq, hfree, hfront⟩ :=
    hL.intrinsic_circle_straightens_to_boundary R hfinite P hP s W c hcK
  obtain ⟨d, hdtrace, hdfree⟩ := q.exists_essentialSimpleCircle_general hq
  refine ⟨d.val, ?_, ?_⟩
  · apply (circleRepresentativeLoop_freelyHomotopic_iff c.val d.val).mp
    exact LiZhongQC.s30b_fh_trans hfree (LiZhongQC.s30b_fh_symm hdfree)
  · rw [← hcore]
    intro x hx
    apply hfront
    rw [← hdtrace]
    exact hx

end LowDimensionalTopology.Geometry.Surfaces
