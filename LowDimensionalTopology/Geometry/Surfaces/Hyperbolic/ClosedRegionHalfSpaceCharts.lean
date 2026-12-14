/-
Copyright (c) 2026 gpt-lean-low-dimensional-topology contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology contributors
-/
module
public import LowDimensionalTopology.Geometry.Hyperbolic.Convexity.NativeRegularBoundaryGerms
public import LowDimensionalTopology.Geometry.Surfaces.Topology.FiniteRetainedHalfSpaceCharts
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.AxisPowerLoops

/-!
# Half-space charts on actual closed hyperbolic regions

A regular native region whose frontier genuinely has local line germs is
carried by the actual Klein chart and a real affine coordinate to one closed
half-plane. Actual covering branches transport these charts to the original
closed region subtype. Interior points use ordinary complex charts. The
resulting atlas is C0 and preserves the original topology; it asserts no
smooth or analytic structure on the boundary.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology ComplexConjugate
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Hyperbolic
open LowDimensionalTopology.Geometry.Surfaces

/-- An actual regular native region with a true local line frontier admits
a complex ambient chart carrying its closed side exactly to the closed right
half-plane. The original topology and the given region are retained. -/
theorem exists_native_boundary_halfSpace_chart
    {I : Set ℍ} (hI : IsOpen I) (hreg : interior (closure I) = I)
    {x : ℍ} (hx : x ∈ frontier I) (N : HalfPlaneLine)
    (he : ∀ᶠ y in 𝓝 x, y ∈ frontier I ↔ y ∈ N.carrier) :
    ∃ e : OpenPartialHomeomorph ℍ ℂ, x ∈ e.source ∧
      ∀ y ∈ e.source, y ∈ closure I ↔ 0 ≤ (e y).re := by
  obtain ⟨m, t, hm, _hline, hclosed⟩ :=
    native_regular_closed_line_germ hI hreg hx N he
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hclosed
  have hm' : -conj m ≠ 0 := neg_ne_zero.mpr (star_ne_zero.mpr hm)
  let A := (Homeomorph.mulLeft₀ (-conj m) hm').trans (Homeomorph.addLeft (t : ℂ))
  let E := isOpenEmbedding_halfPlaneKleinCoordinate.toOpenPartialHomeomorph halfPlaneKleinCoordinate
  let e := (E.trans A.toOpenPartialHomeomorph).restrOpen (Metric.ball x r) Metric.isOpen_ball
  have hxE : x ∈ E.source := mem_univ _
  have hxe : x ∈ e.source := ⟨⟨hxE, mem_univ _⟩, Metric.mem_ball_self hr⟩
  refine ⟨e, hxe, fun y hy => ?_⟩
  have hyball : y ∈ Metric.ball x r := hy.2
  have hinner : inner ℝ m (halfPlaneKleinCoordinate y) =
      (conj m * halfPlaneKleinCoordinate y).re := by
    rw [real_inner_eq_re_inner, RCLike.inner_apply, mul_comm]
    rfl
  have hmem : y ∈ closure I ↔ inner ℝ m (halfPlaneKleinCoordinate y) ≤ t := hball hyball
  rw [hinner] at hmem
  have hval : (e y).re = t - (conj m * halfPlaneKleinCoordinate y).re := by
    change ((t : ℂ) + (-conj m) * halfPlaneKleinCoordinate y).re = _
    simp only [neg_mul, Complex.add_re, Complex.ofReal_re, Complex.neg_re, sub_eq_add_neg]
  rw [hval]
  exact hmem.trans sub_nonneg.symm

end LowDimensionalTopology.Geometry.Hyperbolic

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic RetainedHalfSpace

/-- True covering branches transport native one-sided line germs to half-space
charts on the original closed region subtype. -/
theorem HyperbolicSurfaceModel.exists_closedRegion_halfSpace_chart
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (I : Set X) (hI : IsOpen I)
    (hreg : interior (closure (M.halfPlaneCover ⁻¹' I)) = M.halfPlaneCover ⁻¹' I)
    (hloc : ∀ u ∈ frontier (M.halfPlaneCover ⁻¹' I),
      ∃ N : HalfPlaneLine, ∀ᶠ v in 𝓝 u,
        v ∈ frontier (M.halfPlaneCover ⁻¹' I) ↔ v ∈ N.carrier)
    (x : closure I) :
    ∃ e : OpenPartialHomeomorph (closure I) (EuclideanHalfSpace 2), x ∈ e.source := by
  let := R.toRiemannAtlas.toChartedSpace
  by_cases hxI : x.val ∈ I
  · let e := (chartAt ℂ x.val).restrOpen I hI
    have hx : x.val ∈ e.source := ⟨mem_chart_source ℂ x.val, hxI⟩
    have hm : ∀ y ∈ e.source, y ∈ closure I ↔ e y ∈ (univ : Set ℂ) := by
      intro y hy
      exact iff_of_true (subset_closure hy.2) (mem_univ _)
    let f := (((subtypeChart e (closure I) (univ : Set ℂ) x hx hm).trans
      (Homeomorph.Set.univ ℂ).toOpenPartialHomeomorph).trans planePositiveChart).trans
        rightPlaneHalfSpaceHomeomorph.toOpenPartialHomeomorph
    exact ⟨f, ⟨⟨⟨hx, mem_univ _⟩, mem_univ _⟩, mem_univ _⟩⟩
  · obtain ⟨u, hu⟩ := M.halfPlaneCover_surjective x.val
    have hcl : M.halfPlaneCover ⁻¹' closure I = closure (M.halfPlaneCover ⁻¹' I) :=
      M.halfPlaneCover_covering.isOpenMap.preimage_closure_eq_closure_preimage
        M.halfPlaneCover_covering.continuous I
    have hucl : u ∈ closure (M.halfPlaneCover ⁻¹' I) := by
      rw [← hcl]
      simpa only [mem_preimage, hu] using x.property
    have huf : u ∈ frontier (M.halfPlaneCover ⁻¹' I) := by
      rw [(hI.preimage M.halfPlaneCover_covering.continuous).frontier_eq]
      exact ⟨hucl, by simpa only [mem_preimage, hu] using hxI⟩
    obtain ⟨N, hN⟩ := hloc u huf
    obtain ⟨n, hun, hn⟩ := exists_native_boundary_halfSpace_chart
      (hI.preimage M.halfPlaneCover_covering.continuous) hreg huf N hN
    obtain ⟨E, huE, hE⟩ := M.halfPlaneCover_covering.isLocalHomeomorph u
    have hxE : x.val ∈ E.target := hu ▸ ((congrFun hE u) ▸ E.map_source huE)
    have hEu : E.symm x.val = u := by
      rw [← hu, congrFun hE u]
      exact E.left_inv huE
    let e := E.symm.trans n
    have hxe : x.val ∈ e.source := ⟨hxE, by
      change E.symm x.val ∈ n.source
      rw [hEu]
      exact hun⟩
    have hm : ∀ y ∈ e.source, y ∈ closure I ↔ e y ∈ {z : ℂ | 0 ≤ z.re} := by
      intro y hy
      have hyp : M.halfPlaneCover (E.symm y) = y := by
        rw [hE]
        exact E.right_inv hy.1
      have hiff : y ∈ closure I ↔ E.symm y ∈ closure (M.halfPlaneCover ⁻¹' I) := by
        rw [← hcl]
        change y ∈ closure I ↔ M.halfPlaneCover (E.symm y) ∈ closure I
        rw [hyp]
      exact hiff.trans (hn (E.symm y) hy.2)
    let f := (subtypeChart e (closure I) {z : ℂ | 0 ≤ z.re} x hxe hm).trans
      rightPlaneHalfSpaceHomeomorph.toOpenPartialHomeomorph
    exact ⟨f, ⟨hxe, mem_univ _⟩⟩

/-- A genuine C0 half-space atlas on the literal closed region, preserving
its original subtype topology. The geometric hypotheses are native germs. -/
@[instance_reducible] def HyperbolicSurfaceModel.closedRegionChartedSpace
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (I : Set X) (hI : IsOpen I)
    (hreg : interior (closure (M.halfPlaneCover ⁻¹' I)) = M.halfPlaneCover ⁻¹' I)
    (hloc : ∀ u ∈ frontier (M.halfPlaneCover ⁻¹' I),
      ∃ N : HalfPlaneLine, ∀ᶠ v in 𝓝 u,
        v ∈ frontier (M.halfPlaneCover ⁻¹' I) ↔ v ∈ N.carrier) :
    ChartedSpace (EuclideanHalfSpace 2) (closure I) where
  atlas := univ
  chartAt x := (M.exists_closedRegion_halfSpace_chart I hI hreg hloc x).choose
  mem_chart_source x := (M.exists_closedRegion_halfSpace_chart I hI hreg hloc x).choose_spec
  chart_mem_atlas _ := mem_univ _

end LowDimensionalTopology.Geometry.Surfaces
