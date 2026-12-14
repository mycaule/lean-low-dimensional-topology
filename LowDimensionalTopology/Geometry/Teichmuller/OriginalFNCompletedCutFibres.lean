/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNCompletedCutQuotient

/-! The actual completed projection is injective off the original finite
cut. Its boundary points are exactly the points projecting onto that cut. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ}
    {inc : OriginalFNCuffIncidence g}

/-- An actual open pants component lies off every original cutting cuff. -/
theorem OriginalFNRealization.component_subset_off_cut
    (D : OriginalFNRealization M inc) (a : Fin (2 * g - 2)) :
    (D.component a).val ⊆ (⋃₀ range (fun j => range (D.cuff j).curve))ᶜ := by
  obtain ⟨x, _hx, hC⟩ := (D.component a).property
  rw [← hC]
  exact connectedComponentIn_subset _ _

/-- Interior projection points stay off the whole original cut. -/
theorem OriginalFNRealization.kernel_projection_off_cut
    (D : OriginalFNRealization M inc) (a : Fin (2 * g - 2))
    (x : (D.pants a).Extension) (hx : x ∈ (D.pants a).kernel) :
    (D.pants a).projection x ∉ ⋃₀ range (fun j => range (D.cuff j).curve) := by
  apply D.component_subset_off_cut a
  exact (D.pants a).projection_kernel_image.le ⟨x, hx, rfl⟩

/-- In a specified completed piece, projection off the cut is equivalent
to membership in that piece's original open kernel. -/
theorem OriginalFNRealization.completedPoint_kernel_iff_off_cut
    (D : OriginalFNRealization M inc) (a : Fin (2 * g - 2))
    (x : closure (D.pants a).kernel) :
    x.val ∈ (D.pants a).kernel ↔
      (D.pants a).projection x.val ∉ ⋃₀ range (fun j => range (D.cuff j).curve) := by
  constructor
  · exact D.kernel_projection_off_cut a x.val
  · intro hx
    rcases D.completedPoint_kernel_or_cuff a x with h | ⟨i, hi⟩
    · exact h
    exfalso
    apply hx
    apply mem_sUnion.mpr
    refine ⟨range (D.cuff (inc.copy.symm (a, i)).1).curve, mem_range_self _, ?_⟩
    exact (D.pants a).projection_cuff_image i |>.le (mem_image_of_mem (D.pants a).projection hi)

/-- A completed point is on the real intrinsic boundary exactly when its
unchanged original projection is on the original finite cut. -/
theorem OriginalFNRealization.completedPoint_frontier_iff_on_cut
    (D : OriginalFNRealization M inc) (a : Fin (2 * g - 2))
    (x : closure (D.pants a).kernel) :
    x.val ∈ frontier (D.pants a).kernel ↔
      (D.pants a).projection x.val ∈ ⋃₀ range (fun j => range (D.cuff j).curve) := by
  rw [(isOpen_pantsNielsenKernel _ _ _ (D.pants a).pants).frontier_eq]
  constructor
  · intro hx
    by_contra hn
    exact hx.2 ((D.completedPoint_kernel_iff_off_cut a x).mpr hn)
  · intro hx
    exact ⟨x.property, fun hi => D.kernel_projection_off_cut a x.val hi hx⟩

/-- The actual completed projection has a single representative away
from the cut, including the actual component index. -/
theorem OriginalFNRealization.completedCutProjection_injective_off_cut
    (D : OriginalFNRealization M inc) (x y : D.CompletedCut)
    (hx : D.completedCutProjection x ∉ ⋃₀ range (fun j => range (D.cuff j).curve))
    (hxy : D.completedCutProjection x = D.completedCutProjection y) : x = y := by
  rcases x with ⟨a, x⟩
  rcases y with ⟨b, y⟩
  have hxK := (D.completedPoint_kernel_iff_off_cut a x).mpr hx
  have hyK := (D.completedPoint_kernel_iff_off_cut b y).mpr (hxy ▸ hx)
  have hxC : (D.pants a).projection x.val ∈ (D.component a).val :=
    (D.pants a).projection_kernel_image.le (mem_image_of_mem (D.pants a).projection hxK)
  have hyC : (D.pants a).projection x.val ∈ (D.component b).val := by
    rw [show (D.pants a).projection x.val = (D.pants b).projection y.val from hxy]
    exact (D.pants b).projection_kernel_image.le (mem_image_of_mem (D.pants b).projection hyK)
  have hab : a = b := by
    by_cases he : (D.component a).val = (D.component b).val
    · exact D.component.injective (Subtype.ext he)
    · exact False.elim (disjoint_left.mp (geodesicComplementComponents_pairwise_disjoint _
        (D.component a).property (D.component b).property he) hxC hyC)
  cases hab
  have he : x = y := Subtype.ext ((D.pants a).projection_injOn_kernel hxK hyK hxy)
  exact congrArg (Sigma.mk a) he

end LowDimensionalTopology.Geometry.Teichmuller
