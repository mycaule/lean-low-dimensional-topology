/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalCanonicalCutLocalOrientation
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalHomologicalPositiveRepresentative
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalCanonicalCutQCTransportUnconditional
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalGeneratorComparisonDirect

/-! Positive smooth realization of the full prescribed geometric marking.
The polygon comparison is smoothed in its own homotopy class, then
the single basepoint track transports all the given ordered classes. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation


private theorem simultaneous_loop_transport
    {X Y ι : Type} [TopologicalSpace X] [TopologicalSpace Y] (f h : C(X, Y))
    (H : h.Homotopy f) (p : X) (q : Y) (he : f p = q)
    (d : ι → Path p p) (e : ι → Path q q) (hde : ∀ i t, f (d i t) = e i t) :
    ∃ c : Path (h p) q, ∀ i, FundamentalGroup.fundamentalGroupMulEquivOfPath c
      (FundamentalGroup.map h p (pathClass (d i))) = pathClass (e i) := by
  subst q
  refine ⟨H.evalAt p, fun i => ?_⟩
  rw [homotopy_basedLoop_transport]
  have hm : (d i).map f.continuous = e i := by
    ext t
    exact hde i t
  unfold pathClass
  rw [TauCeti.FundamentalGroup.map_fromPath, hm]

variable {g : ℕ} (hg : 1 < g) (B : OriginalGeneratorMarkedSurface g)

include hg in
/-- Extract the actual oriented polygon realizing the given based classes. -/
theorem OriginalGeneratorMarkedSurface.exists_canonical_cut :
    ∃ D : OriginalOrientedCanonicalCut B.surface g (lt_trans Nat.zero_lt_one hg) B.point,
      D.family = B.classes := by
  cases g with
  | zero => omega
  | succ n => exact B.canonical

/-- A single smooth positive diffeomorphism and a single connecting path
carry every prescribed generator of the reference to its actual target. -/
theorem originalGeneratorPrescribedPositiveSmoothRealization_proved :
    Unproved.Teichmuller.OriginalGeneratorPrescribedPositiveSmoothRealization hg B := by
  intro N
  obtain ⟨D, hD⟩ := B.exists_canonical_cut hg
  obtain ⟨E, hE⟩ := N.exists_canonical_cut hg
  let f := D.polygon.trans E.polygon.symm
  obtain ⟨x, hx⟩ := D.comparison_positive_at_center E
  obtain ⟨F, ho, H⟩ := exists_positive_smooth_in_homotopy_class_of_one_localOrientation
    B.surface N.surface hg B.genus f x hx
  refine ⟨F, ho, ?_⟩
  rw [← hD, ← hE]
  apply simultaneous_loop_transport (ContinuousMap.ofClass f)
    (ContinuousMap.ofClass F.toHomeomorph) (Classical.choice H.symm) B.point N.point _
    D.loop E.loop
  · intro i t
    change E.polygon.symm (D.polygon (D.loop i t)) = E.loop i t
    rw [D.loop_apply, E.loop_apply, D.polygon.apply_symm_apply]
  · change E.polygon.symm (D.polygon B.point) = N.point
    rw [D.vertex, E.basepoint_eq]

/-- Every reference family admits canonical marking transport. -/
theorem originalCanonicalFamilyMarkingTransport_proved :
    Unproved.Teichmuller.OriginalCanonicalFamilyMarkingTransport hg B := by
  obtain ⟨D, hD⟩ := B.exists_canonical_cut hg
  exact originalCanonicalFamilyMarkingTransport hg B D hD

/-- The literal comparison with the geometric-generator quotient is a
bijection, with both original geometric inputs discharged. -/
theorem originalGeneratorComparison_bijective_proved :
    Function.Bijective
      (originalGeneratorComparison hg B (originalCanonicalFamilyMarkingTransport_proved hg B)) :=
  originalGeneratorComparison_bijective hg B
    (originalCanonicalFamilyMarkingTransport_proved hg B)
    (originalGeneratorPrescribedPositiveSmoothRealization_proved hg B)


end LowDimensionalTopology.Geometry.Teichmuller
