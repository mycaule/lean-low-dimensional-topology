module

public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalQuadraticArcMeasures

/-! Canonical transverse arc measures have full support in the original parameter. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces
variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
  {q : HolomorphicQuadraticDifferential R.toRiemannAtlas} {A : SingularFoliationAtlas R}

theorem canonicalQuadraticArcMeasure_pos_open
    (hA : IsHorizontalFoliationAtlasOf R q A) (α : A.TransverseArc)
    (U : Set unitInterval) (hUo : IsOpen U) (hUne : U.Nonempty) :
    0 < canonicalQuadraticArcMeasure (q := q) α U := by
  obtain ⟨t, htU⟩ := hUne
  obtain ⟨P, hP⟩ := exists_quadraticTransverseCoordinatePatch hA α t
  obtain ⟨a, b, _, habN, habsub⟩ := exists_Icc_mem_subset_of_mem_nhds
    (inter_mem hP (hUo.mem_nhds htU))
  obtain ⟨u, hu, v, hv, hne⟩ := (infinite_of_mem_nhds t habN).nontrivial
  let l := min u v
  let r := max u v
  have hlr : l < r := by
    rcases lt_or_gt_of_ne hne with h | h
    · simpa only [l, r, min_eq_left h.le, max_eq_right h.le] using h
    · simpa only [l, r, min_eq_right h.le, max_eq_left h.le] using h
  have hsub : Icc l r ⊆ Icc a b := Icc_subset_Icc
    (le_min hu.1 hv.1) (max_le hu.2 hv.2)
  have hsubP : Icc l r ⊆ P.interval := fun x hx => (habsub (hsub hx)).1
  have hsubU : Icc l r ⊆ U := fun x hx => (habsub (hsub hx)).2
  have hheight : P.height r ≠ P.height l := by
    intro heq
    have hle : r = l := by
      rcases P.monotone with hm | hm
      · exact hm.injOn (hsubP ⟨hlr.le, le_rfl⟩) (hsubP ⟨le_rfl, hlr.le⟩) heq
      · exact hm.injOn (hsubP ⟨hlr.le, le_rfl⟩) (hsubP ⟨le_rfl, hlr.le⟩) heq
    exact hlr.ne hle.symm
  have hvalue := canonicalQuadraticArcMeasure_law hA α (P.subpatch l r hlr.le hsubP)
  change canonicalQuadraticArcMeasure (q := q) α (Icc l r) =
    ENNReal.ofReal |P.height r - P.height l| at hvalue
  have hpositive : 0 < canonicalQuadraticArcMeasure (q := q) α (Icc l r) := by
    rw [hvalue]
    exact ENNReal.ofReal_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr hheight))
  exact hpositive.trans_le (measure_mono hsubU)

end LowDimensionalTopology.Geometry.Teichmuller
