/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors

The chartwise collar transfer adapts the topological argument from TauCeti,
commit d5573ad059a8028aea4cb19c15fa53e5197803b2,
Geometry/Manifold/Boundary/Collar/Topological.lean (Apache 2.0). The boundary
here is the intrinsic surface boundary and needs no smooth compatibility.
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedPantsManifoldBoundary
public import LowDimensionalTopology.External.TauCeti.Geometry.Manifold.Boundary.Collar.Brown
public import LowDimensionalTopology.External.TauCeti.Geometry.Manifold.Boundary.Collar.Retraction
public import Mathlib.Tactic.FinCases
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Genuine topological collars of the full original completed-cut boundary

An explicit product collar on the standard half-space transfers through the
actual C0 charts. Brown's compact-boundary theorem assembles the local collars.
The resulting inward push identifies the original open piece, by its actual
inclusion, with the homotopy type of the same literal completed piece.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped NNReal

namespace LowDimensionalTopology.Geometry.Surfaces

open Hyperbolic
open LowDimensionalTopology.Unproved.Teichmuller

/-- Intrinsic surface interior is preserved by every actual local chart. -/
theorem openPartialHomeomorph_isInteriorPoint_iff
    {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (e : OpenPartialHomeomorph Y Z) (y : Y) (hy : y ∈ e.source) :
    GraphMinor.Surface.IsInteriorPoint (e y) ↔ GraphMinor.Surface.IsInteriorPoint y := by
  have hs := GraphMinor.Surface.isInteriorPoint_iff_of_isOpenEmbedding
    e.open_source.isOpenEmbedding_subtypeVal (x := ⟨y, hy⟩)
  have ht := GraphMinor.Surface.isInteriorPoint_iff_of_isOpenEmbedding
    e.open_target.isOpenEmbedding_subtypeVal (x := ⟨e y, e.map_source hy⟩)
  exact ht.trans ((GraphMinor.Surface.isInteriorPoint_homeomorph_iff
    e.toHomeomorphSourceTarget ⟨y, hy⟩).trans hs.symm)

/-- The actual local chart identifies the full intrinsic boundary in its
source with the intrinsic boundary of the model in its target. -/
theorem openPartialHomeomorph_boundary_iff
    {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (e : OpenPartialHomeomorph Y Z) (y : Y) (hy : y ∈ e.source) :
    e y ∈ GraphMinor.Surface.bd Z ↔ y ∈ GraphMinor.Surface.bd Y :=
  not_congr (openPartialHomeomorph_isInteriorPoint_iff e y hy)

/-- The standard surface half-space in tangential and nonnegative normal
coordinates, with its actual topology. -/
def surfaceHalfSpaceProductHomeomorph : EuclideanHalfSpace 2 ≃ₜ ℝ × ℝ≥0 where
  toFun u := (u.val 1, ⟨u.val 0, u.property⟩)
  invFun p := ⟨WithLp.toLp 2 ![(p.2 : ℝ), p.1], p.2.property⟩
  left_inv u := by
    apply Subtype.ext
    ext i
    fin_cases i <;> rfl
  right_inv p := by cases p; rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The entire intrinsic boundary of the surface half-space has its usual
tangential real coordinate. -/
def surfaceHalfSpaceBoundaryHomeomorph : GraphMinor.Surface.bd (EuclideanHalfSpace 2) ≃ₜ ℝ where
  toFun u := u.val.val 1
  invFun t := ⟨⟨WithLp.toLp 2 ![(0 : ℝ), t], le_rfl⟩, by
    change ¬ GraphMinor.Surface.IsInteriorPoint _
    rw [halfSpace_isInteriorPoint_iff]
    exact lt_irrefl 0⟩
  left_inv u := by
    apply Subtype.ext
    apply Subtype.ext
    have hu : u.val.val 0 = 0 := by
      have hn : ¬ 0 < u.val.val 0 := by
        exact u.property ∘ (halfSpace_isInteriorPoint_iff u.val).mpr
      exact le_antisymm (not_lt.mp hn) u.val.property
    ext i
    fin_cases i
    · exact hu.symm
    · rfl
  right_inv _t := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The actual model collar uses the complete tangential boundary and
normal depth in `[0,1)`. -/
def surfaceHalfSpaceCollar
    (p : GraphMinor.Surface.bd (EuclideanHalfSpace 2) × Ico (0 : ℝ) 1) : EuclideanHalfSpace 2 :=
  surfaceHalfSpaceProductHomeomorph.symm
    (surfaceHalfSpaceBoundaryHomeomorph p.1, ⟨p.2.val, p.2.property.1⟩)

/-- The explicit product map is a genuine open collar of the whole model
boundary. -/
theorem surfaceHalfSpaceCollar_isCollar :
    TauCeti.IsCollar (Subtype.val : GraphMinor.Surface.bd (EuclideanHalfSpace 2) → EuclideanHalfSpace 2)
      surfaceHalfSpaceCollar := by
  have ht : IsOpenEmbedding (fun t : Ico (0 : ℝ) 1 => (⟨t.val, t.property.1⟩ : ℝ≥0)) := by
    apply IsOpenEmbedding.inclusion (s := Ico (0 : ℝ) 1) (t := Ici (0 : ℝ)) (fun _ h => h.1)
    have he : (Subtype.val ⁻¹' Ico (0 : ℝ) 1 : Set (Ici (0 : ℝ))) =
        {t : Ici (0 : ℝ) | (t : ℝ) < 1} := by
      ext t
      exact and_iff_right t.property
    rw [he]
    exact isOpen_Iio.preimage continuous_subtype_val
  refine ⟨surfaceHalfSpaceProductHomeomorph.symm.isOpenEmbedding.comp
    (surfaceHalfSpaceBoundaryHomeomorph.isOpenEmbedding.prodMap ht), ?_⟩
  intro u
  apply surfaceHalfSpaceProductHomeomorph.injective
  rw [show surfaceHalfSpaceCollar (u, ⟨0, by norm_num⟩) =
    surfaceHalfSpaceProductHomeomorph.symm (surfaceHalfSpaceBoundaryHomeomorph u, 0) from rfl,
    Homeomorph.apply_symm_apply]
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    have hn : ¬ 0 < u.val.val 0 := u.property ∘ (halfSpace_isInteriorPoint_iff u.val).mpr
    exact (le_antisymm (not_lt.mp hn) u.val.property).symm

/-- The actual chart on the boundary, restricted to any portion of its
target, is a homeomorphism of the intrinsic boundary subspaces. -/
def surfaceChartBoundaryHomeomorph
    {Y : Type*} [TopologicalSpace Y]
    (e : OpenPartialHomeomorph Y (EuclideanHalfSpace 2))
    {O : Set (EuclideanHalfSpace 2)} (hO : O ⊆ e.target) :
    (Subtype.val ⁻¹' (e.source ∩ e ⁻¹' O) : Set (GraphMinor.Surface.bd Y)) ≃ₜ
      (Subtype.val ⁻¹' O : Set (GraphMinor.Surface.bd (EuclideanHalfSpace 2))) where
  toFun p := ⟨⟨e p.val.val, (openPartialHomeomorph_boundary_iff e p.val.val p.property.1).2
    p.val.property⟩, p.property.2⟩
  invFun z := ⟨⟨e.symm z.val.val,
    (openPartialHomeomorph_boundary_iff e (e.symm z.val.val) (e.map_target (hO z.property))).1
      (by rw [e.right_inv (hO z.property)]; exact z.val.property)⟩,
    e.map_target (hO z.property), by
      rw [mem_preimage, e.right_inv (hO z.property)]
      exact z.property⟩
  left_inv p := Subtype.ext (Subtype.ext (e.left_inv p.property.1))
  right_inv z := Subtype.ext (Subtype.ext (e.right_inv (hO z.property)))
  continuous_toFun := ((e.continuousOn.comp_continuous
    (continuous_subtype_val.comp continuous_subtype_val) fun p => p.property.1).subtype_mk _).subtype_mk _
  continuous_invFun := ((e.continuousOn_symm.comp_continuous
    (continuous_subtype_val.comp continuous_subtype_val) fun z => hO z.property).subtype_mk _).subtype_mk _

/-- Every actual C0 half-space chart supplies local collars of the full
intrinsic boundary; positive collar depth is strictly interior. -/
theorem halfSpaceChartedSpace_boundary_isLocallyCollared
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y] :
    TauCeti.IsLocallyCollared (Subtype.val : GraphMinor.Surface.bd Y → Y) := by
  let C := surfaceHalfSpaceCollar
  have hC : TauCeti.IsCollar
      (Subtype.val : GraphMinor.Surface.bd (EuclideanHalfSpace 2) → EuclideanHalfSpace 2) C :=
    surfaceHalfSpaceCollar_isCollar
  apply TauCeti.isLocallyCollared_iff.mpr
  intro x
  set e := chartAt (EuclideanHalfSpace 2) x.val
  have hxe : x.val ∈ e.source := mem_chart_source _ _
  have hxB : e x.val ∈ GraphMinor.Surface.bd (EuclideanHalfSpace 2) :=
    (openPartialHomeomorph_boundary_iff e x.val hxe).2 x.property
  have hT : IsOpen {q | C q ∈ e.target} := e.open_target.preimage hC.isOpenEmbedding.continuous
  obtain ⟨u, v, hu, hv, hxu, h0v, huv⟩ := isOpen_prod_iff.1 hT
    ⟨e x.val, hxB⟩ ⟨0, le_rfl, zero_lt_one⟩
    (by rw [mem_ofPred_eq, hC.apply_zero]; exact e.map_source hxe)
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hu
  obtain ⟨r, hr, hrv⟩ := Metric.isOpen_iff.1 hv _ h0v
  have hε : min r 1 ∈ Ioc (0 : ℝ) 1 := ⟨lt_min hr one_pos, min_le_right _ _⟩
  have hεv (t : Ico (0 : ℝ) 1) : (⟨min r 1 * t, mul_nonneg hε.1.le t.property.1,
      (mul_le_of_le_one_left t.property.1 hε.2).trans_lt t.property.2⟩ : Ico (0 : ℝ) 1) ∈ v := by
    apply hrv
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg hε.1.le t.property.1)]
    exact (mul_lt_of_lt_one_right hε.1 t.property.2).trans_le (min_le_left _ _)
  have hOt : IsOpen (Subtype.val ⁻¹' (O ∩ e.target) :
      Set (GraphMinor.Surface.bd (EuclideanHalfSpace 2))) :=
    (hO.inter e.open_target).preimage continuous_subtype_val
  set a := surfaceChartBoundaryHomeomorph e (inter_subset_right : O ∩ e.target ⊆ e.target)
  have hc := (((hC.restrict hOt).scale _ hε).comp_homeomorph a).openPartialHomeomorph_comp e.symm
    (by
      rintro _ ⟨⟨p, t⟩, rfl⟩
      exact huv ⟨(a p).property.1, hεv t⟩)
  have hfa : ⇑e.symm ∘ (Subtype.val ∘ Subtype.val) ∘ ⇑a =
      (Subtype.val : GraphMinor.Surface.bd Y → Y) ∘
        (Subtype.val : (Subtype.val ⁻¹' (e.source ∩ e ⁻¹' (O ∩ e.target)) :
          Set (GraphMinor.Surface.bd Y)) → GraphMinor.Surface.bd Y) :=
    funext fun p => e.left_inv p.property.1
  rw [hfa] at hc
  refine ⟨_, (e.isOpen_inter_preimage (hO.inter e.open_target)).preimage continuous_subtype_val,
    ⟨hxe, hxu, e.map_source hxe⟩, _, hc, ?_⟩
  rintro ⟨p, t⟩ ⟨y, hy⟩
  have hmem : C ((a p).val, _) ∈ e.target := huv ⟨(a p).property.1, hεv t⟩
  have hyB := (openPartialHomeomorph_boundary_iff e y.val
    (hy ▸ e.map_target hmem : y.val ∈ e.source)).2 y.property
  simp only [Function.comp_apply, Prod.map_apply, id_eq] at hy
  rw [hy, e.right_inv hmem] at hyB
  have h0 : min r 1 * (t : ℝ) = 0 := hC.apply_mem_range_iff.mp ⟨⟨_, hyB⟩, rfl⟩
  exact (mul_eq_zero.1 h0).resolve_left hε.1.ne'

/-- Brown's theorem assembles the actual local half-space collars into a
single collar of the complete intrinsic boundary of a compact surface. -/
theorem halfSpaceChartedSpace_boundary_isCollared
    {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanHalfSpace 2) Y] :
    TauCeti.IsCollared (Subtype.val : GraphMinor.Surface.bd Y → Y) := by
  let : CompactSpace (GraphMinor.Surface.bd Y) :=
    isCompact_iff_compactSpace.mp
      (GraphMinor.Surface.cuff_statement Y isSurface_of_halfSpaceChartedSpace).1.isCompact
  exact halfSpaceChartedSpace_boundary_isLocallyCollared.isCollared Subtype.val_injective

end LowDimensionalTopology.Geometry.Surfaces
