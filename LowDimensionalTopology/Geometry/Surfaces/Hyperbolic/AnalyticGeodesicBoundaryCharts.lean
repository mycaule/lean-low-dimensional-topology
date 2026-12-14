/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedRegionHalfSpaceCharts
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.HyperbolicReflectionPencils
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.CyclicBoundaryGluing
public import LowDimensionalTopology.Geometry.Hyperbolic.Convexity.HorocyclicRegions
public import LowDimensionalTopology.Geometry.Hyperbolic.Convexity.GeneralizedModelSides

/-!
# Analytic coordinates identifying the actual inward geodesic-boundary side

The old closed-region half-space charts use the Klein map and are C0.
Here genuine hyperbolic isometries carry the actual regular interior germ
to `Re > 0`, and its actual closure germ to `Re ≥ 0`. The side is selected
from an actual interior point; it is not inferred from a period normalizer.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane MatrixGroups

namespace LowDimensionalTopology.Geometry.Hyperbolic
open Surfaces TauCeti TauCeti.UpperHalfPlane Matrix.SpecialLinearGroup

private def boundaryPSLIsometry (B : PSL(2, ℝ)) : ℍ ≃ᵢ ℍ :=
  ⟨(Homeomorph.smul B).toEquiv, isometry_smul ℍ B⟩

private theorem closure_positive_re :
    closure {z : ℍ | 0 < z.re} = {z : ℍ | 0 ≤ z.re} := by
  have hh := UpperHalfPlane.isOpenMap_re.preimage_closure_eq_closure_preimage
    UpperHalfPlane.continuous_re (Ioi (0 : ℝ))
  rw [closure_Ioi] at hh
  exact hh.symm

/-- A genuine line and a specified actual side admit a positive analytic
normalizer carrying that side to the right half-plane. -/
theorem HalfPlaneLine.exists_PSL_side_normalizer
    (N : HalfPlaneLine) (u : ℍ) (hu : u ∉ N.carrier) :
    ∃ B : PSL(2, ℝ),
      (fun z : ℍ => B • z) '' N.carrier = (HalfPlaneLine.vertical 0).carrier ∧
      0 < (B • u : ℍ).re := by
  obtain ⟨A, hA⟩ := N.exists_SL_normalizer
  let B : PSL(2, ℝ) := A
  have hB : (fun z : ℍ => B • z) '' N.carrier = (HalfPlaneLine.vertical 0).carrier := by
    rw [← hA, N.realGLMap_carrier]
    rfl
  have hne : (B • u : ℍ).re ≠ 0 := by
    intro hzero
    have hm : B • u ∈ (HalfPlaneLine.vertical 0).carrier := hzero
    rw [← hB, (MulAction.injective B).mem_set_image] at hm
    exact hu hm
  by_cases hpos : 0 < (B • u : ℍ).re
  · exact ⟨B, hB, hpos⟩
  · have hneg : (B • u : ℍ).re < 0 := lt_of_le_of_ne (not_lt.mp hpos) hne
    have hS : (fun z : ℍ => pslS • z) '' (HalfPlaneLine.vertical 0).carrier =
        (HalfPlaneLine.vertical 0).carrier := by
      apply subset_antisymm
      · rintro _ ⟨z, hz, rfl⟩
        change (pslS • z : ℍ).re = 0
        rw [re_pslS_smul, show z.re = 0 from hz, neg_zero, zero_div]
      · intro z hz
        refine ⟨pslS • z, ?_, ?_⟩
        · change (pslS • z : ℍ).re = 0
          rw [re_pslS_smul, show z.re = 0 from hz, neg_zero, zero_div]
        · change pslS • (pslS • z) = z
          rw [← mul_smul, pslS_mul_self, one_smul]
    refine ⟨pslS * B, ?_, ?_⟩
    · simpa only [mul_smul, ← image_image, hB] using hS
    · rw [mul_smul, re_pslS_smul]
      exact div_pos (neg_pos.mpr hneg) (Complex.normSq_pos.mpr (B • u : ℍ).ne_zero)

/-- The selected positive normalizer identifies the actual open and
closed geometric sides, including the entire physical boundary line. -/
theorem HalfPlaneLine.PSL_normalized_sides
    (N : HalfPlaneLine) (u : ℍ) (hu : u ∉ N.carrier) (B : PSL(2, ℝ))
    (hB : (fun z : ℍ => B • z) '' N.carrier = (HalfPlaneLine.vertical 0).carrier)
    (hpos : 0 < (B • u : ℍ).re) :
    (∀ z : ℍ, z ∈ openHHalfPlane N u ↔ 0 < (B • z : ℍ).re) ∧
      ∀ z : ℍ, z ∈ closedHHalfPlane N u ↔ 0 ≤ (B • z : ℍ).re := by
  let f := boundaryPSLIsometry B
  have hopen : f '' openHHalfPlane N u = {z : ℍ | 0 < z.re} := by
    rw [native_image_open_halfPlane f N (.vertical 0) hB u hu]
    exact openHHalfPlane_vertical_right 0 (B • u) hpos
  have hclosed : f '' closedHHalfPlane N u = {z : ℍ | 0 ≤ z.re} := by
    calc
      f '' closedHHalfPlane N u = closure (f '' openHHalfPlane N u) :=
        f.toHomeomorph.image_closure _
      _ = _ := by rw [hopen, closure_positive_re]
  constructor
  · intro z
    have hh := Set.ext_iff.mp hopen (f z)
    rw [f.injective.mem_set_image] at hh
    exact hh
  · intro z
    have hh := Set.ext_iff.mp hclosed (f z)
    rw [f.injective.mem_set_image] at hh
    exact hh

/-- Genuine regular geodesic-boundary germs have actual SL/PSL analytic
coordinates identifying their actual interior and closure sides. No
one-sidedness or boundary-chart certificate is assumed. -/
theorem exists_native_analytic_boundary_halfPlane_germ
    {I : Set ℍ} (hI : IsOpen I) (hreg : interior (closure I) = I)
    {x : ℍ} (hx : x ∈ frontier I) (N : HalfPlaneLine)
    (he : ∀ᶠ y in 𝓝 x, y ∈ frontier I ↔ y ∈ N.carrier) :
    ∃ B : PSL(2, ℝ),
      (B • x : ℍ).re = 0 ∧
      (∀ᶠ y in 𝓝 x, y ∈ I ↔ 0 < (B • y : ℍ).re) ∧
      (∀ᶠ y in 𝓝 x, y ∈ closure I ↔ 0 ≤ (B • y : ℍ).re) ∧
      RiemannAnalyticMap (RiemannAtlas.ofManifold ℍ) (RiemannAtlas.ofManifold ℍ)
        (fun z : ℍ => B • z) := by
  obtain ⟨m, t, hm, hLine, hOpen⟩ := native_regular_open_line_germ hI hreg hx N he
  obtain ⟨a, ha, hball⟩ := Metric.mem_nhds_iff.mp hOpen
  obtain ⟨u, huBall, huI⟩ := mem_closure_iff.mp (frontier_subset_closure hx)
    (Metric.ball x a) Metric.isOpen_ball (Metric.mem_ball_self ha)
  have hu : inner ℝ m (halfPlaneKleinCoordinate u) < t := (hball huBall).mp huI
  have huN : u ∉ N.carrier := fun hh => hu.ne ((hLine u).mp hh)
  obtain ⟨B, hB, hBpos⟩ := N.exists_PSL_side_normalizer u huN
  obtain ⟨hBo, hBc⟩ := N.PSL_normalized_sides u huN B hB hBpos
  have ho : openHHalfPlane N u = {z | inner ℝ m (halfPlaneKleinCoordinate z) < t} :=
    native_open_halfPlane_eq_lt N m t hLine u hu
  have hc : closedHHalfPlane N u = {z | inner ℝ m (halfPlaneKleinCoordinate z) ≤ t} :=
    native_closed_halfPlane_eq_le N m t hm hLine u hu
  have hClosed := Auxiliary.Topology.angular_closure_germ (A := I)
    (B := {y : ℍ | inner ℝ m (halfPlaneKleinCoordinate y) < t}) (x := x) hOpen
  rw [native_support_cut_closure hm t] at hClosed
  have hxN : x ∈ N.carrier := (he.self_of_nhds).mp hx
  have hBx : (B • x : ℍ).re = 0 := by
    have hh := Set.mem_image_of_mem (fun z : ℍ => B • z) hxN
    rw [hB] at hh
    exact hh
  refine ⟨B, hBx, ?_, ?_, ?_⟩
  · filter_upwards [hOpen] with y hy
    exact hy.trans (by simpa only [ho, mem_ofPred_eq] using hBo y)
  · filter_upwards [hClosed] with y hy
    exact hy.trans (by simpa only [hc, mem_ofPred_eq] using hBc y)
  · obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective B
    rw [← hA]
    simpa only [UpperHalfPlane.pslMk_smul] using
      riemannAnalyticMap_of_contMDiff_ofManifold
        (LiZhongQC.k22u_mdifferentiable_contMDiff (LiZhongQC.s27t_mdifferentiable_smul A))

end LowDimensionalTopology.Geometry.Hyperbolic

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

/-- True analytic covering branches and the derived actual inward side
give analytic ambient half-plane charts at the boundary of the unchanged
closed region. Both its open interior and its closure are identified. -/
theorem HyperbolicSurfaceModel.exists_analytic_closedRegion_boundary_chart
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (I : Set X) (hI : IsOpen I)
    (hreg : interior (closure (M.halfPlaneCover ⁻¹' I)) = M.halfPlaneCover ⁻¹' I)
    (hloc : ∀ u ∈ frontier (M.halfPlaneCover ⁻¹' I),
      ∃ N : HalfPlaneLine, ∀ᶠ v in 𝓝 u,
        v ∈ frontier (M.halfPlaneCover ⁻¹' I) ↔ v ∈ N.carrier)
    (x : X) (hx : x ∈ frontier I) :
    ∃ e : OpenPartialHomeomorph X ℍ,
      x ∈ e.source ∧ (e x).re = 0 ∧
      (∀ y ∈ e.source, y ∈ I ↔ 0 < (e y).re) ∧
      (∀ y ∈ e.source, y ∈ closure I ↔ 0 ≤ (e y).re) ∧
      RiemannAnalyticMap
        (R.toRiemannAtlas.liftLocalHomeomorph (Subtype.val : e.source → X)
          e.open_source.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
        (RiemannAtlas.ofManifold ℍ) (fun y : e.source => e y.val) := by
  obtain ⟨u, hu⟩ := M.halfPlaneCover_surjective x
  have huf : u ∈ frontier (M.halfPlaneCover ⁻¹' I) := by
    rw [← M.halfPlaneCover_covering.isOpenMap.preimage_frontier_eq_frontier_preimage
      M.halfPlaneCover_covering.continuous]
    simpa only [mem_preimage, hu] using hx
  obtain ⟨N, hN⟩ := hloc u huf
  obtain ⟨B, hBu, hBo, hBc, hBa⟩ := exists_native_analytic_boundary_halfPlane_germ
    (hI.preimage M.halfPlaneCover_covering.continuous) hreg huf N hN
  obtain ⟨E, huE, hE⟩ := M.halfPlaneCover_covering.isLocalHomeomorph u
  have hEx : x ∈ E.target := hu ▸ ((congrFun hE u) ▸ E.map_source huE)
  have hEu : E.symm x = u := by
    rw [← hu, congrFun hE u]
    exact E.left_inv huE
  obtain ⟨a, ha, hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hBo (inter_mem hBc (E.open_source.mem_nhds huE)))
  have hballE : Metric.ball u a ⊆ E.source := fun v hv => (hball hv).2.2
  let W := E '' Metric.ball u a
  have hW : IsOpen W := E.isOpen_image_of_subset_source Metric.isOpen_ball hballE
  have hxW : x ∈ W := ⟨u, Metric.mem_ball_self ha, (congrFun hE u).symm.trans hu⟩
  let e := (E.symm.trans (Homeomorph.smul B).toOpenPartialHomeomorph).restrOpen W hW
  have hxe : x ∈ e.source := ⟨⟨hEx, mem_univ _⟩, hxW⟩
  have hpre (y : X) (hy : y ∈ e.source) : E.symm y ∈ Metric.ball u a := by
    obtain ⟨v, hv, hEy⟩ := hy.2
    rw [← hEy, E.left_inv (hballE hv)]
    exact hv
  have hproj (y : X) (hy : y ∈ e.source) : M.halfPlaneCover (E.symm y) = y := by
    rw [hE]
    exact E.right_inv hy.1.1
  have hclosure : M.halfPlaneCover ⁻¹' closure I = closure (M.halfPlaneCover ⁻¹' I) :=
    M.halfPlaneCover_covering.isOpenMap.preimage_closure_eq_closure_preimage
      M.halfPlaneCover_covering.continuous I
  refine ⟨e, hxe, ?_, ?_, ?_, ?_⟩
  · change (B • E.symm x : ℍ).re = 0
    rw [hEu]
    exact hBu
  · intro y hy
    have hh := (hball (hpre y hy)).1
    change M.halfPlaneCover (E.symm y) ∈ I ↔ 0 < (B • E.symm y : ℍ).re at hh
    rwa [hproj y hy] at hh
  · intro y hy
    have hh := (hball (hpre y hy)).2.1
    change E.symm y ∈ closure (M.halfPlaneCover ⁻¹' I) ↔ 0 ≤ (B • E.symm y : ℍ).re at hh
    rw [← hclosure] at hh
    change M.halfPlaneCover (E.symm y) ∈ closure I ↔ _ at hh
    rwa [hproj y hy] at hh
  · let p : ℍ → X := fun z => M.halfPlaneCover (B⁻¹ • z)
    have hBi := riemannAnalyticMap_homeomorph_symm (Homeomorph.smul B) hBa
    have hpa : RiemannAnalyticMap (RiemannAtlas.ofManifold ℍ) R.toRiemannAtlas p :=
      M.halfPlaneCover_analytic.comp hBi
    have hpl : IsLocalHomeomorph p :=
      (M.halfPlaneCover_covering.comp_homeomorph (Homeomorph.smul B⁻¹)).isLocalHomeomorph
    have hec : Continuous (fun y : e.source => e y.val) :=
      continuousOn_iff_continuous_domRestrict.mp e.continuousOn
    apply RiemannAnalyticMap.of_comp_localHomeomorph hpa hpl hec
    have heq : p ∘ (fun y : e.source => e y.val) = (Subtype.val : e.source → X) := by
      funext y
      change M.halfPlaneCover (B⁻¹ • (B • E.symm y.val)) = y.val
      rw [inv_smul_smul]
      exact hproj y.val y.property
    change RiemannAnalyticMap _ R.toRiemannAtlas (p ∘ (fun y : e.source => e y.val))
    rw [heq]
    exact R.toRiemannAtlas.liftLocalHomeomorph_projection_analytic _ _

end LowDimensionalTopology.Geometry.Surfaces
