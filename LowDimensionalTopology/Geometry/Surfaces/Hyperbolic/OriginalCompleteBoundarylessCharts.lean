module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenDoubleCharts
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.Covering
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.RiemannManifold
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenDoubleTransitions

/-! # The same original complete surface when its retained boundary is empty

The whole interior is identified with the same literal S. Genuine half-plane
charts are obtained by including the strictly positive part of each original
closed-half-plane chart. No connected empty-glue double is asserted.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Surfaces

/-- The actual continuous fold onto the native closed right half-plane. -/
def originalHalfPlaneFold : ℍ → originalBorderedHalfPlane :=
  boundaryDoubleBase ∘ originalHalfPlaneDoubleHomeomorph.symm

theorem originalHalfPlaneFold_continuous : Continuous originalHalfPlaneFold :=
  boundaryDoubleBase_continuous.comp originalHalfPlaneDoubleHomeomorph.symm.continuous

@[simp] theorem originalHalfPlaneFold_val (z : originalBorderedHalfPlane) :
    originalHalfPlaneFold z.val = z := by
  let q : BoundaryDouble originalBorderedHalfPlane originalHalfPlaneBoundary :=
    Quotient.mk _ (true, z)
  have hq : originalHalfPlaneDoubleHomeomorph q = z.val := rfl
  unfold originalHalfPlaneFold
  rw [← hq, Function.comp_apply, originalHalfPlaneDoubleHomeomorph.symm_apply_apply]
  rfl

theorem originalHalfPlaneFold_of_nonneg (z : ℍ) (hz : 0 ≤ z.re) :
    (originalHalfPlaneFold z).val = z :=
  congrArg Subtype.val (originalHalfPlaneFold_val ⟨z, hz⟩)

variable {S : Type} [TopologicalSpace S] {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
    (G : OriginalCompleteGeodesicBoundaryMetric U A) (hU : ∀ x : S, x ∈ U)

/-- This is the literal whole interior, without replacing the original carrier. -/
def originalWholeInteriorHomeomorph : S ≃ₜ U where
  toFun x := ⟨x, hU x⟩
  invFun := Subtype.val
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_id.subtype_mk _
  continuous_invFun := continuous_subtype_val

/-- The given original atlas transported along its actual whole-interior inclusion. -/
def originalWholeInteriorAtlas : RiemannAtlas S :=
  A.liftLocalHomeomorph (originalWholeInteriorHomeomorph hU)
    (originalWholeInteriorHomeomorph hU).isLocalHomeomorph

/-- The same literal original S is a genuine Riemann surface. -/
def OriginalCompleteGeodesicBoundaryMetric.boundarylessRiemannSurface : RiemannSurface S where
  toRiemannAtlas := originalWholeInteriorAtlas (A := A) hU
  t2Space := by
    let := G.metric.replaceTopology G.topology_eq
    infer_instance
  connectedSpace := G.connected

theorem originalWholeInteriorHomeomorph_analytic :
    RiemannAnalyticMap (originalWholeInteriorAtlas (A := A) hU) A (originalWholeInteriorHomeomorph hU) :=
  A.liftLocalHomeomorph_projection_analytic _ _

theorem originalWholeInteriorHomeomorph_symm_analytic :
    RiemannAnalyticMap A (originalWholeInteriorAtlas (A := A) hU) (originalWholeInteriorHomeomorph hU).symm :=
  riemannAnalyticMap_homeomorph_symm _ (originalWholeInteriorHomeomorph_analytic (A := A) hU)

/-- A genuine open half-plane chart on the same original carrier. The target
is open in H, because the actual whole interior lies strictly on this side. -/
def OriginalCompleteGeodesicBoundaryMetric.boundarylessHalfPlaneChart
    (e : OpenPartialHomeomorph S originalBorderedHalfPlane) (he : e ∈ G.charts) :
    OpenPartialHomeomorph S ℍ where
  toFun x := (e x).val
  invFun z := e.symm (originalHalfPlaneFold z)
  source := e.source
  target := {z : ℍ | 0 < z.re ∧ originalHalfPlaneFold z ∈ e.target}
  map_source' x hx := by
    have hpos := (G.interior_iff e he x hx).mp (hU x)
    exact ⟨hpos, (originalHalfPlaneFold_val (e x)).symm ▸ e.map_source hx⟩
  map_target' z hz := e.map_target hz.2
  left_inv' x hx := by
    rw [originalHalfPlaneFold_val]
    exact e.left_inv hx
  right_inv' z hz := by
    rw [e.right_inv hz.2]
    exact originalHalfPlaneFold_of_nonneg z hz.1.le
  open_source := e.open_source
  open_target := (isOpen_lt continuous_const UpperHalfPlane.continuous_re).inter
    (e.open_target.preimage originalHalfPlaneFold_continuous)
  continuousOn_toFun := continuous_subtype_val.comp_continuousOn e.continuousOn
  continuousOn_invFun := e.continuousOn_symm.comp originalHalfPlaneFold_continuous.continuousOn
    (fun _ hz => hz.2)

@[simp] theorem OriginalCompleteGeodesicBoundaryMetric.boundarylessHalfPlaneChart_source
    (e : OpenPartialHomeomorph S originalBorderedHalfPlane) (he : e ∈ G.charts) :
    (G.boundarylessHalfPlaneChart hU e he).source = e.source := rfl

@[simp] theorem OriginalCompleteGeodesicBoundaryMetric.boundarylessHalfPlaneChart_apply
    (e : OpenPartialHomeomorph S originalBorderedHalfPlane) (he : e ∈ G.charts) (x : S) :
    G.boundarylessHalfPlaneChart hU e he x = (e x).val := rfl

/-- The original metric is preserved on the entire actual source of this chart. -/
theorem OriginalCompleteGeodesicBoundaryMetric.boundarylessHalfPlaneChart_isometry
    (e : OpenPartialHomeomorph S originalBorderedHalfPlane) (he : e ∈ G.charts) :
    letI := G.metric.replaceTopology G.topology_eq
    Isometry (fun x : e.source => G.boundarylessHalfPlaneChart hU e he x.val) := by
  let := G.metric.replaceTopology G.topology_eq
  intro x y
  exact G.local_isometry e he x y

/-- The genuine source of the original open H chart. -/
def OriginalCompleteGeodesicBoundaryMetric.boundarylessChartDomain
    (e : OpenPartialHomeomorph S originalBorderedHalfPlane) (he : e ∈ G.charts) :
    TopologicalSpace.Opens S :=
  ⟨(G.boundarylessHalfPlaneChart hU e he).source,
    (G.boundarylessHalfPlaneChart hU e he).open_source⟩

/-- Its genuine target, open in the actual native H. -/
def OriginalCompleteGeodesicBoundaryMetric.boundarylessChartRange
    (e : OpenPartialHomeomorph S originalBorderedHalfPlane) (he : e ∈ G.charts) :
    TopologicalSpace.Opens ℍ :=
  ⟨(G.boundarylessHalfPlaneChart hU e he).target,
    (G.boundarylessHalfPlaneChart hU e he).open_target⟩

def OriginalCompleteGeodesicBoundaryMetric.boundarylessChartHomeomorph
    (e : OpenPartialHomeomorph S originalBorderedHalfPlane) (he : e ∈ G.charts) :
    G.boundarylessChartDomain hU e he ≃ₜ G.boundarylessChartRange hU e he :=
  (G.boundarylessHalfPlaneChart hU e he).toHomeomorphSourceTarget

set_option backward.isDefEq.respectTransparency false in
/-- The H charts are analytic in the given original complex atlas, not merely
in a separately chosen model atlas. -/
theorem OriginalCompleteGeodesicBoundaryMetric.boundarylessChartHomeomorph_analytic
    (e : OpenPartialHomeomorph S originalBorderedHalfPlane) (he : e ∈ G.charts) :
    letI := (originalWholeInteriorAtlas (A := A) hU).toChartedSpace
    letI := (originalWholeInteriorAtlas (A := A) hU).isManifold
    RiemannAnalyticMap
      (RiemannAtlas.ofManifold (G.boundarylessChartDomain hU e he))
      (RiemannAtlas.ofManifold (G.boundarylessChartRange hU e he))
      (G.boundarylessChartHomeomorph hU e he) := by
  let B := originalWholeInteriorAtlas (A := A) hU
  let := B.toChartedSpace
  let := B.isManifold
  let := A.toChartedSpace
  let := A.isManifold
  let V := G.boundarylessChartDomain hU e he
  let W := G.boundarylessChartRange hU e he
  let E : V ≃ₜ W := G.boundarylessChartHomeomorph hU e he
  have hsource (u : V) : u.val ∈ e.source := u.property
  have hEA := (originalWholeInteriorHomeomorph_analytic (A := A) hU).contMDiff
  have hmd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun u : V => (e u.val).val) := by
    intro u
    have hmem : originalWholeInteriorHomeomorph hU u.val ∈
        (Subtype.val : U → S) ⁻¹' e.source := hsource u
    have heA := (G.analytic e he).contMDiffAt
      ((e.open_source.preimage continuous_subtype_val).mem_nhds hmem)
    have hinc : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
        (fun v : V => originalWholeInteriorHomeomorph hU v.val) u :=
      (hEA.mdifferentiable (by simp) u.val).comp u
        ((contMDiff_subtype_val (I := 𝓘(ℂ)) (n := ω)).mdifferentiable (by simp) u)
    have houter : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
        (fun z : U => ((e z.val).val : ℂ)) (originalWholeInteriorHomeomorph hU u.val) :=
      heA.mdifferentiableAt (by simp)
    have hc : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
        (fun v : V => ((e v.val).val : ℂ)) u := by
      have h := houter.comp u hinc
      exact h
    have hcomp := (UpperHalfPlane.mdifferentiableAt_ofComplex (e u.val).val.im_pos).comp u hc
    have heq : (UpperHalfPlane.ofComplex ∘ fun v : V => ((e v.val).val : ℂ)) =
        (fun v : V => (e v.val).val) := by
      funext v
      exact UpperHalfPlane.ofComplex_apply _
    rw [heq] at hcomp
    exact hcomp
  have hfun : (fun u : V => (E u).val) = (fun u : V => (e u.val).val) := rfl
  have hc : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (fun u : V => (E u).val) := by
    rw [hfun]
    exact (LiZhongQC.k22u_mdifferentiable_contMDiff hmd).of_le (by simp)
  have hE : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) E :=
    ((ContMDiff.subtypeVal_comp_iff W E).mp hc).mdifferentiable (by simp)
  exact riemannAnalyticMap_of_contMDiff_ofManifold
    (LiZhongQC.k22u_mdifferentiable_contMDiff hE)

/-- The inverse charts are analytic by the actual homeomorphism theorem. -/
theorem OriginalCompleteGeodesicBoundaryMetric.boundarylessChartHomeomorph_symm_analytic
    (e : OpenPartialHomeomorph S originalBorderedHalfPlane) (he : e ∈ G.charts) :
    letI := (originalWholeInteriorAtlas (A := A) hU).toChartedSpace
    letI := (originalWholeInteriorAtlas (A := A) hU).isManifold
    RiemannAnalyticMap
      (RiemannAtlas.ofManifold (G.boundarylessChartRange hU e he))
      (RiemannAtlas.ofManifold (G.boundarylessChartDomain hU e he))
      (G.boundarylessChartHomeomorph hU e he).symm := by
  let := (originalWholeInteriorAtlas (A := A) hU).toChartedSpace
  let := (originalWholeInteriorAtlas (A := A) hU).isManifold
  exact riemannAnalyticMap_homeomorph_symm _ (G.boundarylessChartHomeomorph_analytic hU e he)

end LowDimensionalTopology.Geometry.Surfaces
