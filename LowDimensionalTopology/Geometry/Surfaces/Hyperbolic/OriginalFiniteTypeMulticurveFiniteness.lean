/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors

The closed-surface finiteness theorem used below invokes the project-local
adaptation of Google DeepMind formal-papers' Kneser bound; its source and
copyright are retained in PaperLibStandardPantsFiniteness.lean.
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Topology.FiniteTypeCompactAnalyticEmbedding
public import LowDimensionalTopology.Geometry.Surfaces.Topology.EssentialSimpleHomotopyEmbedding
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalHomotopyRetractGenus
public import LowDimensionalTopology.Geometry.Teichmuller.PaperLibStandardPantsFiniteness

/-! Actual multicurves on the given finite-type carrier are finite. The
compact double is chosen once, independently of every finite subfamily. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Surfaces
open Teichmuller
variable {S : Type} [TopologicalSpace S] {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}

/-- The fixed compact analytic receiver and its homotopy retraction transfer
the closed Kneser bound to the same original finite-type curve family. -/
theorem OriginalCompleteGeodesicBoundaryMetric.multicurve_finite_of_finite_type
    (G : OriginalCompleteGeodesicBoundaryMetric U A)
    (hfinite : HasFiniteRetainedConformalPresentation U A) (hnegative : OriginalNegativeEulerBetti S)
    {F : Set (EssentialSimpleCircle S)} (hF : IsMulticurve F) : F.Finite := by
  obtain ⟨Y, tY, R, j, r, hj, hh⟩ := hfinite.hasCompactAnalyticHomotopyEmbedding
  let := tY
  obtain ⟨g, hg, hgenus⟩ := G.exists_genus_ge_two_of_homotopy_retract hnegative R j r hh
  have hMC := hF.mapHomotopyEmbedding j r hh hj
  have hfin := original_isMulticurve_finite R hg hgenus hMC
  exact hfin.of_finite_image (EssentialSimpleCircle.mapHomotopyEmbedding_injective j r hh hj).injOn

/-- No separate finiteness certificate is needed for an original interior geodesic family. -/
theorem OriginalCompleteGeodesicBoundaryMetric.interiorMulticurve_finite_of_finite_type
    (G : OriginalCompleteGeodesicBoundaryMetric U A)
    (hfinite : HasFiniteRetainedConformalPresentation U A) (hnegative : OriginalNegativeEulerBetti S)
    {F : Set (EssentialSimpleCircle S)} (hF : IsOriginalInteriorGeodesicMulticurve G F) : F.Finite :=
  G.multicurve_finite_of_finite_type hfinite hnegative hF.1

/-- Inclusion-chain unions keep all the actual interior circle maps and their geodesic certificates. -/
theorem IsOriginalInteriorGeodesicMulticurve.sUnion_of_isChain
    {G : OriginalCompleteGeodesicBoundaryMetric U A}
    {c : Set (Set (EssentialSimpleCircle S))} (hchain : IsChain (· ⊆ ·) c)
    (hc : ∀ F ∈ c, IsOriginalInteriorGeodesicMulticurve G F) :
    IsOriginalInteriorGeodesicMulticurve G (⋃₀ c) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro a ha b hb hab
    obtain ⟨F, hF, haF⟩ := mem_sUnion.mp ha
    obtain ⟨H, hH, hbH⟩ := mem_sUnion.mp hb
    rcases hchain.total hF hH with hFH | hHF
    · exact (hc H hH).1.1 (hFH haF) hbH hab
    · exact (hc F hF).1.1 haF (hHF hbH) hab
  · intro a ha b hb hab
    obtain ⟨F, hF, haF⟩ := mem_sUnion.mp ha
    obtain ⟨H, hH, hbH⟩ := mem_sUnion.mp hb
    rcases hchain.total hF hH with hFH | hHF
    · exact (hc H hH).1.2 (hFH haF) hbH hab
    · exact (hc F hF).1.2 haF (hHF hbH) hab
  · intro a ha
    obtain ⟨F, hF, haF⟩ := mem_sUnion.mp ha
    exact (hc F hF).2.1 a haF
  · intro a ha
    obtain ⟨F, hF, haF⟩ := mem_sUnion.mp ha
    exact (hc F hF).2.2 a haF

/-- Extend the given circles literally to a maximal actual interior family. -/
theorem IsOriginalInteriorGeodesicMulticurve.exists_maximal_superset
    {G : OriginalCompleteGeodesicBoundaryMetric U A} {F : Set (EssentialSimpleCircle S)}
    (hF : IsOriginalInteriorGeodesicMulticurve G F) :
    ∃ C : Set (EssentialSimpleCircle S), F ⊆ C ∧ Maximal (IsOriginalInteriorGeodesicMulticurve G) C := by
  classical
  refine zorn_subset_nonempty {C | IsOriginalInteriorGeodesicMulticurve G C} ?_ F hF
  intro c hc hchain _
  refine ⟨⋃₀ c, IsOriginalInteriorGeodesicMulticurve.sUnion_of_isChain hchain (fun C hC => hc hC), ?_⟩
  exact fun C hC => subset_sUnion_of_mem hC

/-- The original prescribed family extends to a finite maximal one in the same
metric, retaining its circle parametrizations pointwise. -/
theorem OriginalCompleteGeodesicBoundaryMetric.exists_finite_maximal_interior_multicurve
    (G : OriginalCompleteGeodesicBoundaryMetric U A)
    (hfinite : HasFiniteRetainedConformalPresentation U A) (hnegative : OriginalNegativeEulerBetti S)
    (F : Set (EssentialSimpleCircle S)) (hF : IsOriginalInteriorGeodesicMulticurve G F) :
    ∃ C : Set (EssentialSimpleCircle S), F ⊆ C ∧ C.Finite ∧
      Maximal (IsOriginalInteriorGeodesicMulticurve G) C := by
  obtain ⟨C, hFC, hC⟩ := hF.exists_maximal_superset
  exact ⟨C, hFC, G.interiorMulticurve_finite_of_finite_type hfinite hnegative hC.1, hC⟩

end LowDimensionalTopology.Geometry.Surfaces
