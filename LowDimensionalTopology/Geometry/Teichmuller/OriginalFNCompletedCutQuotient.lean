/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNIntrinsicProjectionUniqueness
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedPantsTopology
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalClosedPantsCompletion

/-! The finite disjoint union of the specified closed intrinsic kernels
recovers the unchanged original closed surface through its actual projections.
No cuff copies are identified before taking this actual projection quotient. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ}
    {inc : OriginalFNCuffIncidence g}

/-- The finite disjoint union retains the original component index and
the exact closed intrinsic kernel belonging to that component. -/
abbrev OriginalFNRealization.CompletedCut (D : OriginalFNRealization M inc) : Type :=
  Σ a : Fin (2 * g - 2), closure (D.pants a).kernel

/-- The specified original projections on all actual completed pants. -/
def OriginalFNRealization.completedCutProjection (D : OriginalFNRealization M inc) :
    C(D.CompletedCut, X) where
  toFun x := (D.pants x.1).projection x.2.val
  continuous_toFun := continuous_sigma fun a =>
    (D.pants a).projection.continuous.comp continuous_subtype_val

theorem OriginalFNRealization.completedCut_compactSpace (D : OriginalFNRealization M inc) :
    CompactSpace D.CompletedCut := by
  let (a : Fin (2 * g - 2)) : CompactSpace (closure (D.pants a).kernel) :=
    isCompact_iff_compactSpace.mp (D.pants a).compact_kernel
  exact inferInstanceAs (CompactSpace (Σ a : Fin (2 * g - 2), closure (D.pants a).kernel))

/-- Every unchanged original point belongs to one of the actual closed
component images, including both copies of each cutting cuff. -/
theorem OriginalFNRealization.completedCutProjection_surjective
    (D : OriginalFNRealization M inc) : Function.Surjective D.completedCutProjection := by
  let L := range (fun j => range (D.cuff j).curve)
  have hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C := by
    rintro C ⟨j, rfl⟩
    exact ⟨D.cuff j, D.simple j, rfl⟩
  intro x
  have hx : x ∈ ⋃ P : {P : Set X // P ∈ geodesicComplementComponents L}, closure P.val :=
    (M.geodesicComplement_iUnion_closure L (finite_range _) D.decomposing.1.2 hgeo).symm ▸ mem_univ x
  obtain ⟨P, hxP⟩ := mem_iUnion.mp hx
  obtain ⟨a, ha⟩ := D.component.surjective P
  have hxA : x ∈ closure (D.component a).val := by rwa [ha]
  rw [← (D.pants a).projection_closure_kernel_image] at hxA
  obtain ⟨y, hy, hxy⟩ := hxA
  exact ⟨⟨a, ⟨y, hy⟩⟩, hxy⟩

/-- Compactness of all actual closed kernels makes their original
projection a quotient map for the original surface topology. -/
theorem OriginalFNRealization.completedCutProjection_isQuotientMap
    (D : OriginalFNRealization M inc) : IsQuotientMap D.completedCutProjection := by
  let := R.t2Space
  let := D.completedCut_compactSpace
  exact D.completedCutProjection.continuous.isClosedMap.isQuotientMap
    D.completedCutProjection.continuous D.completedCutProjection_surjective

/-- Identifying exactly the actual original projection fibers recovers
the same original surface, rather than an independently constructed model. -/
def OriginalFNRealization.completedCutReconstructionHomeomorph
    (D : OriginalFNRealization M inc) : Quotient (Setoid.ker D.completedCutProjection) ≃ₜ X :=
  D.completedCutProjection_isQuotientMap.homeomorph

/-- Each actual completed point is either in its original open kernel
or on one of its three prescribed intrinsic cuff copies. -/
theorem OriginalFNRealization.completedPoint_kernel_or_cuff
    (D : OriginalFNRealization M inc) (a : Fin (2 * g - 2))
    (x : closure (D.pants a).kernel) :
    x.val ∈ (D.pants a).kernel ∨ ∃ i, x.val ∈ range ((D.pants a).cuff i).curve := by
  by_cases hx : x.val ∈ (D.pants a).kernel
  · exact Or.inl hx
  right
  have hfront : x.val ∈ frontier (D.pants a).kernel := by
    rw [(isOpen_pantsNielsenKernel _ _ _ (D.pants a).pants).frontier_eq]
    exact ⟨x.property, hx⟩
  rw [(D.pants a).frontier_eq_iUnion_cuff] at hfront
  exact mem_iUnion.mp hfront

end LowDimensionalTopology.Geometry.Teichmuller
