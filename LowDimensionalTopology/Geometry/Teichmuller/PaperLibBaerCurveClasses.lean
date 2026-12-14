/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors

Uses The PaperLib contributors' curve and geodesic theorems from
https://github.com/google-deepmind/formal-papers, commit
e40841e338ca701766205118b02a9f4339ceef94 (Apache 2.0).
-/
module

public import LowDimensionalTopology.External.PaperLib.Topology.SurfaceMappingClass.PantsGeodesic
public import LowDimensionalTopology.Geometry.Teichmuller.PaperLibStandardPantsCover
public import LowDimensionalTopology.Geometry.Teichmuller.PaperLibBaerCurveRange

/-!
# Original free classes and PaperLib's ambient curve classes

PaperLib's curve quotient uses ambient isotopy of actual subsets, whereas
the project uses actual embedded circle maps modulo unrestricted free
homotopy and reversal. We compare these definitions through primitive
closed geodesics and the actual universal covering map. In particular,
equality of the two quotients is proved instead of identifying them by
definition.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Topology
open scoped MatrixGroups Pointwise unitInterval UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces

namespace PaperLibBaer

open TopologicalSpace
open TauCeti.UpperHalfPlane (geodesicLine isometry_geodesicLine)

variable {g : ℕ} (hg : 2 ≤ g)

/-- PaperLib's selected primitive geodesic, read as an actual original
essential circle map rather than an ambient-isotopy quotient element. -/
def canonicalGeodesicCircle (α : EssentialCurveClass (HyperbolicSurface g hg)) :
    EssentialSimpleCircle (HyperbolicSurface g hg) :=
  ⟨closedGeodesicMap hg (geodesicRep hg α).γ (geodesicRep hg α).mem
      (geodesicRep hg α).ne_one,
    closedGeodesicMap_injective_of_axis_disjoint hg (geodesicRep hg α).mem
      (geodesicRep hg α).ne_one (geodesicRep hg α).prim (geodesicRep hg α).axis_disj,
    not_nullhomotopic_closedGeodesicMap hg (geodesicRep hg α).mem
      (geodesicRep hg α).ne_one⟩

theorem canonicalGeodesicCircle_range
    (α : EssentialCurveClass (HyperbolicSurface g hg)) :
    range (canonicalGeodesicCircle hg α).val = geodesicSet hg α := by
  exact (closedGeodesicSet_eq_range hg (geodesicRep hg α).γ (geodesicRep hg α).mem
    (geodesicRep hg α).ne_one).symm

/-- The canonical geodesic of the image's ambient class has the original
circle's original free class. -/
theorem freeClass_eq_canonicalGeodesicCircle
    (c : EssentialSimpleCircle (HyperbolicSurface g hg)) :
    c.freeClass =
      (canonicalGeodesicCircle hg
        (EssentialCurveClass.mk (range c.val) (isEssentialSimpleClosedCurve_range c))).freeClass := by
  let α := EssentialCurveClass.mk (range c.val) (isEssentialSimpleClosedCurve_range c)
  have H : IsAmbientlyIsotopicSet (range c.val) (geodesicSet hg α) :=
    EssentialCurveClass.mk_eq_mk_iff.mp (mk_geodesicSet hg α).symm
  apply freeClass_eq_of_ambientlyIsotopic_range
  rwa [canonicalGeodesicCircle_range]

private def geodesicLift (A : hyperbolicSurfaceGroup g hg) (hne : (A : PSL(2, ℝ)) ≠ 1) :
    C(ℝ, ℍ) :=
  ⟨fun t => geodesicLine (hyperbolicAxisFrame g hg A A.property hne)
      (t * hyperbolicTranslationLength g hg A A.property hne),
    (isometry_geodesicLine _).continuous.comp (continuous_id.mul continuous_const)⟩

private theorem geodesicLift_projection (A : hyperbolicSurfaceGroup g hg)
    (hne : (A : PSL(2, ℝ)) ≠ 1) (t : ℝ) :
    hyperbolicSurfaceProj g hg (geodesicLift hg A hne t) =
      closedGeodesicMap hg A A.property hne (Circle.exp (2 * Real.pi * t)) :=
  (closedGeodesicMap_apply_exp hg A.property hne t).symm

private theorem geodesicLift_period (A : hyperbolicSurfaceGroup g hg)
    (hne : (A : PSL(2, ℝ)) ≠ 1) (t : ℝ) :
    geodesicLift hg A hne (t + 1) = A • geodesicLift hg A hne t := by
  change geodesicLine _ ((t + 1) * _) = (A : PSL(2, ℝ)) • geodesicLine _ (t * _)
  rw [add_mul, one_mul, smul_geodesicLine_hyperbolicAxisFrame]

private theorem geodesicSet_eq_of_homotopy_lifts
    {f k : C(Circle, HyperbolicSurface g hg)} {c d : C(ℝ, ℍ)}
    {A B : hyperbolicSurfaceGroup g hg}
    (hneA : (A : PSL(2, ℝ)) ≠ 1) (hneB : (B : PSL(2, ℝ)) ≠ 1)
    (hc : ∀ t : ℝ, hyperbolicSurfaceProj g hg (c t) = f (Circle.exp (2 * Real.pi * t)))
    (hd : ∀ t : ℝ, hyperbolicSurfaceProj g hg (d t) = k (Circle.exp (2 * Real.pi * t)))
    (hcper : ∀ t : ℝ, c (t + 1) = A • c t)
    (hdper : ∀ t : ℝ, d (t + 1) = B • d t) (H : f.Homotopic k) :
    closedGeodesicSet hg A A.property hneA = closedGeodesicSet hg B B.property hneB := by
  obtain ⟨δ, hδ⟩ := circle_homotopy_deck_conjugacy
    (hyperbolicSurfaceProj g hg) (isCoveringMap_hyperbolicSurfaceProj g hg)
    (hyperbolicSurfaceProj_smul g hg)
    (fun z w h => (hyperbolicSurfaceProj_eq_iff g hg z w).mp h)
    hc hd hcper hdper H
  have hconj : (A : PSL(2, ℝ)) = (δ : PSL(2, ℝ)) * (B : PSL(2, ℝ)) * (δ : PSL(2, ℝ))⁻¹ := by
    have hmul := congrArg (fun q : hyperbolicSurfaceGroup g hg => (q : PSL(2, ℝ))) hδ
    simp only [Subgroup.coe_mul] at hmul
    rw [← hmul]
    group
  simpa only [← hconj] using
    closedGeodesicSet_conj hg B.property hneB δ.property
      (hconj ▸ A.property) (hconj ▸ hneA)

/-- Equality of actual free classes forces equality of the selected
geodesic subsets, allowing reversal of the full circle traversal. -/
theorem canonical_geodesicSet_eq_of_freeClass_eq
    (α β : EssentialCurveClass (HyperbolicSurface g hg))
    (H : (canonicalGeodesicCircle hg α).freeClass =
      (canonicalGeodesicCircle hg β).freeClass) :
    geodesicSet hg α = geodesicSet hg β := by
  let A : hyperbolicSurfaceGroup g hg := ⟨(geodesicRep hg α).γ, (geodesicRep hg α).mem⟩
  let B : hyperbolicSurfaceGroup g hg := ⟨(geodesicRep hg β).γ, (geodesicRep hg β).mem⟩
  have hA : (A : PSL(2, ℝ)) ≠ 1 := (geodesicRep hg α).ne_one
  have hB : (B : PSL(2, ℝ)) ≠ 1 := (geodesicRep hg β).ne_one
  let c := geodesicLift hg A hA
  let d := geodesicLift hg B hB
  rcases (EssentialSimpleCircle.freeClass_eq_iff _ _).mp H with H | H
  · exact geodesicSet_eq_of_homotopy_lifts hg hA hB
      (geodesicLift_projection hg A hA) (geodesicLift_projection hg B hB)
      (geodesicLift_period hg A hA) (geodesicLift_period hg B hB) H
  · let d' : C(ℝ, ℍ) := ⟨fun t => d (-t), d.continuous.comp continuous_neg⟩
    have hdi : ∀ t : ℝ, hyperbolicSurfaceProj g hg (d' t) =
        ((canonicalGeodesicCircle hg β).val.comp circleReversal)
          (Circle.exp (2 * Real.pi * t)) := by
      intro t
      rw [ContinuousMap.comp_apply]
      change hyperbolicSurfaceProj g hg (d (-t)) =
        (canonicalGeodesicCircle hg β).val ((Circle.exp (2 * Real.pi * t))⁻¹)
      rw [geodesicLift_projection]
      congr 1
      rw [mul_neg, Circle.exp_neg]
    have hdiper : ∀ t : ℝ, d' (t + 1) = B⁻¹ • d' t := by
      intro t
      change d (-(t + 1)) = B⁻¹ • d (-t)
      apply (eq_inv_smul_iff).mpr
      rw [show -(t + 1) = -t - 1 by ring]
      have hp := geodesicLift_period hg B hB (-t - 1)
      simpa only [sub_add_cancel] using hp.symm
    have hBi : ((B⁻¹ : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ)) ≠ 1 :=
      inv_ne_one.mpr hB
    have heq := geodesicSet_eq_of_homotopy_lifts hg hA hBi
      (geodesicLift_projection hg A hA) hdi (geodesicLift_period hg A hA) hdiper H
    exact heq.trans (closedGeodesicSet_inv hg B.property hB (B⁻¹).property hBi)

/-- On the actual standard closed surface, the original free-class
equality and PaperLib's ambient-isotopy-class equality coincide. -/
theorem essentialCurveClass_eq_iff_freeClass_eq
    (c d : EssentialSimpleCircle (HyperbolicSurface g hg)) :
    EssentialCurveClass.mk (range c.val) (isEssentialSimpleClosedCurve_range c) =
      EssentialCurveClass.mk (range d.val) (isEssentialSimpleClosedCurve_range d) ↔
        c.freeClass = d.freeClass := by
  constructor
  · intro H
    exact freeClass_eq_of_ambientlyIsotopic_range c d (EssentialCurveClass.mk_eq_mk_iff.mp H)
  · intro H
    apply (geodesicSet_eq_iff hg).mp
    apply canonical_geodesicSet_eq_of_freeClass_eq hg
    exact (freeClass_eq_canonicalGeodesicCircle hg c).symm.trans
      (H.trans (freeClass_eq_canonicalGeodesicCircle hg d))

end PaperLibBaer

end LowDimensionalTopology.Geometry.Teichmuller
