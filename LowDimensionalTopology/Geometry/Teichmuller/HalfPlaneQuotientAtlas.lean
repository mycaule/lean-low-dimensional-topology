/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.AnalyticLocalHalfPlaneInverseCharts
public import LowDimensionalTopology.Geometry.Teichmuller.NativeHyperbolicAtlasCoverGerms

/-! Actual local half-plane sheets form a raw hyperbolic atlas when their
equal fibers are related by genuine local real SL projection squares.
No target metric comparison or raw chart family is supplied as input. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane Manifold MatrixGroups
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces
universe u v
variable {Y : Type u} [TopologicalSpace Y] {ι : Type v}
    (p : ι → ℍ → Y) (U : ι → Set ℍ)

/-- All actual sheets of the original half-plane projections in their
specified domains; no arbitrary choice of sheet values is introduced. -/
def HalfPlaneQuotientSheet := Σ i, {l : OpenPartialHomeomorph ℍ Y //
  p i = l ∧ l.source ⊆ U i}

def halfPlaneQuotientChart (i : HalfPlaneQuotientSheet p U) : OpenPartialHomeomorph Y ℍ :=
  i.2.val.symm

/-- The actual local projections supply a covering raw half-plane atlas. -/
theorem halfPlaneQuotientChart_cover
    (hU : ∀ i, IsOpen (U i)) (hp : ∀ i, IsLocalHomeomorphOn (p i) (U i))
    (hcover : ∀ y, ∃ i x, x ∈ U i ∧ p i x = y) (y : Y) :
    ∃ i, y ∈ (halfPlaneQuotientChart p U i).source := by
  obtain ⟨i, x, hx, rfl⟩ := hcover y
  obtain ⟨l, hxl, hl⟩ := hp i x hx
  let e := l.restrOpen (U i) (hU i)
  refine ⟨⟨i, e, hl, inter_subset_right⟩, ?_⟩
  change p i x ∈ e.target
  rw [show p i = (e : ℍ → Y) from hl]
  exact e.map_source ⟨hxl, hx⟩

/-- The SAME local real SL fiber squares determine every raw inverse
chart transition, including charts coming from different pants. -/
theorem halfPlaneQuotientChart_overlap
    (hfiber : ∀ i x, x ∈ U i → ∀ j y, y ∈ U j → p i x = p j y →
      ∃ A : SL(2, ℝ), A • x = y ∧
        (fun z => p j (A • z)) =ᶠ[𝓝 x] p i)
    (i j : HalfPlaneQuotientSheet p U) (y : Y)
    (hi : y ∈ (halfPlaneQuotientChart p U i).source)
    (hj : y ∈ (halfPlaneQuotientChart p U j).source) :
    ∃ A : SL(2, ℝ), (halfPlaneQuotientChart p U j : Y → ℍ) =ᶠ[𝓝 y]
      fun z => A • halfPlaneQuotientChart p U i z := by
  let e := i.2.val
  let f := j.2.val
  have hip : p i.1 (e.symm y) = y := (congrFun i.2.property.1 _).trans (e.right_inv hi)
  have hjp : p j.1 (f.symm y) = y := (congrFun j.2.property.1 _).trans (f.right_inv hj)
  obtain ⟨A, hA, hsq⟩ := hfiber i.1 (e.symm y) (i.2.property.2 (e.map_target hi))
    j.1 (f.symm y) (j.2.property.2 (f.map_target hj)) (hip.trans hjp.symm)
  have hnear : ∀ᶠ z in 𝓝 y, A • e.symm z ∈ f.source := by
    have hcont := (continuous_const_smul A).continuousAt.comp (e.continuousAt_symm hi)
    have hm : A • e.symm y ∈ f.source := by rw [hA]; exact f.map_target hj
    exact hcont.eventually (f.open_source.mem_nhds hm)
  refine ⟨A, ?_⟩
  filter_upwards [e.open_target.mem_nhds hi, hnear, (e.continuousAt_symm hi).eventually hsq]
    with z hz hfz hsqz
  have heq : f (A • e.symm z) = z := by
    rw [← j.2.property.1, hsqz, i.2.property.1]
    exact e.right_inv hz
  change f.symm z = A • e.symm z
  exact (congrArg f.symm heq.symm).trans (f.left_inv hfz)

/-- Original analytic half-plane projection germs make all these SAME
inverse charts analytic in every original target complex chart. -/
theorem halfPlaneQuotientChart_analytic (R : RiemannSurface Y)
    (ha : letI := R.toRiemannAtlas.toChartedSpace
      ∀ i z, z ∈ U i → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (p i) z)
    (i : HalfPlaneQuotientSheet p U) (e : OriginalComplexChart R) :
    AnalyticOnNhd ℂ (fun z => (halfPlaneQuotientChart p U i (e.val.symm z) : ℂ))
      (e.val.symm.trans (halfPlaneQuotientChart p U i)).source :=
  analytic_halfPlane_sheet_inverse R (p i.1) (U i.1) (ha i.1)
    i.2.val i.2.property.1 i.2.property.2 e

/-- Every original projection has a raw chart with the literal identity
inverse square near the chosen original half-plane point. -/
theorem halfPlaneQuotientChart_local_inverse
    (hU : ∀ i, IsOpen (U i)) (hp : ∀ i, IsLocalHomeomorphOn (p i) (U i))
    (i : ι) (x : ℍ) (hx : x ∈ U i) :
    ∃ j : HalfPlaneQuotientSheet p U,
      p i x ∈ (halfPlaneQuotientChart p U j).source ∧
      (fun z => halfPlaneQuotientChart p U j (p i z)) =ᶠ[𝓝 x] id := by
  obtain ⟨l, hxl, hl⟩ := hp i x hx
  let e := l.restrOpen (U i) (hU i)
  have hxe : x ∈ e.source := ⟨hxl, hx⟩
  refine ⟨⟨i, e, hl, inter_subset_right⟩, ?_, ?_⟩
  · change p i x ∈ e.target
    rw [show p i = (e : ℍ → Y) from hl]
    exact e.map_source hxe
  · filter_upwards [e.open_source.mem_nhds hxe] with z hz
    change e.symm (p i z) = z
    rw [show p i = (e : ℍ → Y) from hl, e.left_inv hz]

end LowDimensionalTopology.Geometry.Teichmuller
