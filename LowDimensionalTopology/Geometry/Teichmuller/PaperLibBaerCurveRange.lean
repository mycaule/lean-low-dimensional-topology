/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors

Uses The PaperLib contributors' curve and geodesic theorems from
https://github.com/google-deepmind/formal-papers, commit
e40841e338ca701766205118b02a9f4339ceef94 (Apache 2.0).
-/
module

public import LowDimensionalTopology.External.PaperLib.Topology.SurfaceMappingClass.CurveSystem.Basic
public import LowDimensionalTopology.Geometry.Surfaces.EssentialSimpleCircleRangeClassUnconditional
public import LowDimensionalTopology.Geometry.Surfaces.EssentialSimpleClassHomeomorph

/-!
# Original circle images under ambient isotopies

An original essential embedded circle has an essential image in PaperLib's
independent subset definition. An ambient isotopy of two such images
preserves their original unoriented free class. The parameterization
comparison uses the proved circle-homeomorphism homotopy dichotomy.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Topology

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces

namespace PaperLibBaer

open TopologicalSpace

/-- The image of an original essential embedded circle satisfies the
independently defined PaperLib essential-subset predicate. -/
theorem isEssentialSimpleClosedCurve_range
    {X : Type} [TopologicalSpace X] [T2Space X] (c : EssentialSimpleCircle X) :
    IsEssentialSimpleClosedCurve (range c.val) := by
  let e : Circle ≃ range c.val := Equiv.ofInjective c.val c.property.1
  have he : Continuous e := c.val.continuous.subtype_mk (fun z => mem_range_self z)
  refine ⟨⟨he.homeoOfEquivCompactToT2⟩, ?_⟩
  rintro ⟨x, H⟩
  apply c.property.2
  refine ⟨x, ?_⟩
  have H' := H.comp (ContinuousMap.Homotopic.refl (⟨e, he⟩ : C(Circle, range c.val)))
  exact H'

/-- An actual ambient isotopy of the images preserves the project's
unoriented free class, including a possible change of circle parameter. -/
theorem freeClass_eq_of_ambientlyIsotopic_range
    {X : Type} [TopologicalSpace X] [T2Space X]
    (c d : EssentialSimpleCircle X)
    (H : IsAmbientlyIsotopicSet (range c.val) (range d.val)) :
    c.freeClass = d.freeClass := by
  obtain ⟨Φ, hΦ⟩ := H
  let c' := c.mapHomeomorph Φ.finalHomeomorph
  have hmap : Φ.final.comp c.val = c'.val := by
    ext z
    exact (TauCeti.AmbientIsotopy.finalHomeomorph_apply Φ (c.val z)).symm
  have Hmap : c.val.Homotopic c'.val := by
    rw [← hmap]
    exact (Φ.isotopic c.isClosedEmbedding.isEmbedding).homotopic
  have hclass : c.freeClass = c'.freeClass :=
    (EssentialSimpleCircle.freeClass_eq_iff c c').mpr (Or.inl Hmap)
  apply hclass.trans
  apply EssentialSimpleCircle.freeClass_eq_of_range_eq
  change range (Φ.finalHomeomorph ∘ c.val) = range d.val
  rw [range_comp, hΦ]

end PaperLibBaer

end LowDimensionalTopology.Geometry.Teichmuller
