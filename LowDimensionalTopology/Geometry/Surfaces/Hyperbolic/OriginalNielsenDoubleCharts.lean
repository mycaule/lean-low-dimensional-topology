module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenMetricDouble
public import LowDimensionalTopology.Geometry.Hyperbolic.Models.HalfPlane.Geodesic

/-!
# Actual charts across the retained boundary double

The literal double of the closed geodesic half-plane is homeomorphic to the
whole hyperbolic half-plane by identity on one sheet and axis reflection on
the other. Each supplied original boundary chart therefore unfolds to an
actual open partial homeomorphism on the same literal double. Their sources
cover every point, including seam points, with exact formulas on both sheets.
Analytic compatibility of the resulting charts is a separate next step.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces

open Hyperbolic UpperHalfPlane

abbrev originalHalfPlaneBoundary : Set originalBorderedHalfPlane := {z | z.val.re = 0}

theorem originalHalfPlane_reflection_re (z : ℍ) : (J • z).re = -z.re := by
  change ((J • z : ℍ) : ℂ).re = -(z : ℂ).re
  rw [coe_J_smul]
  simp

theorem originalHalfPlane_reflection_fixed (z : ℍ) (hz : z.re = 0) : J • z = z := by
  apply UpperHalfPlane.ext
  apply Complex.ext
  · rw [coe_J_smul]
    change -z.re = z.re
    rw [hz, neg_zero]
  · rw [coe_J_smul]
    simp

theorem originalHalfPlane_reflection_reflection (z : ℍ) : J • (J • z) = z := by
  rw [← mul_smul, ← pow_two, J_sq, one_smul]

theorem originalHalfPlane_cross_iff (x y : originalBorderedHalfPlane) :
    x.val = J • y.val ↔ x = y ∧ x ∈ originalHalfPlaneBoundary := by
  constructor
  · intro h
    have hr : x.val.re = -y.val.re := by rw [h, originalHalfPlane_reflection_re]
    have hy : y.val.re = 0 := by linarith [x.property, y.property]
    have hxy : x.val = y.val := by rw [h, originalHalfPlane_reflection_fixed _ hy]
    exact ⟨Subtype.ext hxy, by change x.val.re = 0; rw [hxy, hy]⟩
  · rintro ⟨rfl, hx⟩
    exact (originalHalfPlane_reflection_fixed x.val hx).symm

/-- The two actual closed geodesic half-planes unfold by identity and reflection. -/
def originalHalfPlaneDoubleMap (p : Bool × originalBorderedHalfPlane) : ℍ :=
  if p.1 then p.2.val else J • p.2.val

theorem originalHalfPlaneDoubleMap_continuous : Continuous originalHalfPlaneDoubleMap := by
  apply continuous_prod_of_discrete_left.mpr
  intro b
  cases b
  · exact (realGL_isometry J).continuous.comp continuous_subtype_val
  · exact continuous_subtype_val

theorem originalHalfPlaneDoubleMap_eq_iff (p q : Bool × originalBorderedHalfPlane) :
    originalHalfPlaneDoubleMap p = originalHalfPlaneDoubleMap q ↔
      boundaryDoubleSetoid originalBorderedHalfPlane originalHalfPlaneBoundary p q := by
  rcases p with ⟨b, x⟩
  rcases q with ⟨c, y⟩
  cases b <;> cases c
  · change J • x.val = J • y.val ↔ x = y ∧ (false = false ∨ x ∈ originalHalfPlaneBoundary)
    simp only [(MulAction.injective J).eq_iff, Subtype.val_inj, true_or, and_true]
  · change J • x.val = y.val ↔ x = y ∧ (false = true ∨ x ∈ originalHalfPlaneBoundary)
    rw [eq_comm, originalHalfPlane_cross_iff]
    simp only [Bool.false_eq_true, false_or]
    exact ⟨fun h => ⟨h.1.symm, h.1 ▸ h.2⟩, fun h => ⟨h.1.symm, h.1 ▸ h.2⟩⟩
  · change x.val = J • y.val ↔ x = y ∧ (true = false ∨ x ∈ originalHalfPlaneBoundary)
    rw [originalHalfPlane_cross_iff]
    simp only [Bool.true_eq_false, false_or]
  · change x.val = y.val ↔ x = y ∧ (true = true ∨ x ∈ originalHalfPlaneBoundary)
    simp only [Subtype.val_inj, true_or, and_true]

theorem originalHalfPlaneDoubleMap_surjective : Function.Surjective originalHalfPlaneDoubleMap := by
  intro z
  by_cases hz : 0 ≤ z.re
  · exact ⟨(true, ⟨z, hz⟩), rfl⟩
  · have hJz : 0 ≤ (J • z).re := by rw [originalHalfPlane_reflection_re]; linarith
    exact ⟨(false, ⟨J • z, hJz⟩), originalHalfPlane_reflection_reflection z⟩

theorem originalHalfPlaneDoubleMap_isClosedMap : IsClosedMap originalHalfPlaneDoubleMap := by
  have hclosed : IsClosed {z : ℍ | 0 ≤ z.re} := isClosed_le continuous_const continuous_re
  have hinc : IsClosedEmbedding (Subtype.val : originalBorderedHalfPlane → ℍ) :=
    hclosed.isClosedEmbedding_subtypeVal
  have href : IsClosedEmbedding (fun z : originalBorderedHalfPlane => J • z.val) :=
    (realGL_isometry J).isClosedEmbedding.comp hinc
  intro C hC
  have himage : originalHalfPlaneDoubleMap '' C =
      (Subtype.val : originalBorderedHalfPlane → ℍ) '' (Prod.mk true ⁻¹' C) ∪
        (fun z : originalBorderedHalfPlane => J • z.val) '' (Prod.mk false ⁻¹' C) := by
    ext z
    constructor
    · rintro ⟨⟨b, x⟩, hx, rfl⟩
      cases b
      · exact Or.inr ⟨x, hx, rfl⟩
      · exact Or.inl ⟨x, hx, rfl⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact ⟨(true, x), hx, rfl⟩
      · exact ⟨(false, x), hx, rfl⟩
  rw [himage]
  exact (hinc.isClosedMap _ (hC.preimage (continuous_const.prodMk continuous_id))).union
    (href.isClosedMap _ (hC.preimage (continuous_const.prodMk continuous_id)))

/-- The literal closed-geodesic-half-plane double is the actual hyperbolic plane. -/
def originalHalfPlaneDoubleHomeomorph :
    BoundaryDouble originalBorderedHalfPlane originalHalfPlaneBoundary ≃ₜ ℍ := by
  let q : C(Bool × originalBorderedHalfPlane, ℍ) :=
    ⟨originalHalfPlaneDoubleMap, originalHalfPlaneDoubleMap_continuous⟩
  have hq : IsQuotientMap q := originalHalfPlaneDoubleMap_isClosedMap.isQuotientMap
    originalHalfPlaneDoubleMap_continuous originalHalfPlaneDoubleMap_surjective
  exact (Homeomorph.Quotient.congrRight (fun p q => (originalHalfPlaneDoubleMap_eq_iff p q).symm)).trans
    hq.homeomorph



variable {S : Type} [TopologicalSpace S] {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
  (input : OriginalGeodesicBoundaryInput U A)

theorem OriginalGeodesicBoundaryInput.chart_boundary_iff
    (e : OpenPartialHomeomorph S originalBorderedHalfPlane) (he : e ∈ input.charts)
    (x : S) (hx : x ∈ e.source) : x ∉ U ↔ e x ∈ originalHalfPlaneBoundary := by
  rw [input.interior_iff e he x hx]
  change ¬ 0 < (e x).val.re ↔ (e x).val.re = 0
  have hn := (e x).property
  constructor
  · intro h
    exact le_antisymm (not_lt.mp h) hn
  · intro h
    rw [h]
    exact lt_irrefl 0

def OriginalGeodesicBoundaryInput.doubleChartSource
    (_input : OriginalGeodesicBoundaryInput U A)
    (e : OpenPartialHomeomorph S originalBorderedHalfPlane) :
    TopologicalSpace.Opens (BoundaryDouble S (U : Set S)ᶜ) :=
  ⟨boundaryDoubleBase ⁻¹' e.source, e.open_source.preimage boundaryDoubleBase_continuous⟩

theorem OriginalGeodesicBoundaryInput.chart_boundary_source_target_iff
    (e : OpenPartialHomeomorph S originalBorderedHalfPlane) (he : e ∈ input.charts)
    (x : e.source) :
    x ∈ {x : e.source | x.val ∈ (U : Set S)ᶜ} ↔
      e.toHomeomorphSourceTarget x ∈ {y : e.target | y.val ∈ originalHalfPlaneBoundary} :=
  input.chart_boundary_iff e he x.val x.property

/-- Each actual geodesic boundary chart unfolds across the literal retained-boundary seam. -/
def OriginalGeodesicBoundaryInput.doubleChartCoordinate
    (e : OpenPartialHomeomorph S originalBorderedHalfPlane) (he : e ∈ input.charts) :
    input.doubleChartSource e → ℍ :=
  originalHalfPlaneDoubleHomeomorph ∘ boundaryDoubleInclusion e.target ∘
    boundaryDoubleCongr (B := {x : e.source | x.val ∈ (U : Set S)ᶜ})
      (C := {y : e.target | y.val ∈ originalHalfPlaneBoundary}) e.toHomeomorphSourceTarget
      (input.chart_boundary_source_target_iff e he) ∘
    (boundaryDoubleOpenHomeomorph (B := (U : Set S)ᶜ) e.open_source).symm

theorem OriginalGeodesicBoundaryInput.doubleChartCoordinate_isOpenEmbedding
    (e : OpenPartialHomeomorph S originalBorderedHalfPlane) (he : e ∈ input.charts) :
    IsOpenEmbedding (input.doubleChartCoordinate e he) :=
  originalHalfPlaneDoubleHomeomorph.isOpenEmbedding.comp
    ((boundaryDoubleInclusion_isOpenEmbedding (B := originalHalfPlaneBoundary) e.open_target).comp
      ((boundaryDoubleCongr (B := {x : e.source | x.val ∈ (U : Set S)ᶜ})
      (C := {y : e.target | y.val ∈ originalHalfPlaneBoundary}) e.toHomeomorphSourceTarget
        (input.chart_boundary_source_target_iff e he)).isOpenEmbedding.comp
        (boundaryDoubleOpenHomeomorph (B := (U : Set S)ᶜ) e.open_source).symm.isOpenEmbedding))

theorem OriginalGeodesicBoundaryInput.doubleChartSource_nonempty
    (e : OpenPartialHomeomorph S originalBorderedHalfPlane) (hne : e.source.Nonempty) :
    Nonempty (input.doubleChartSource e) := by
  obtain ⟨x, hx⟩ := hne
  exact ⟨⟨Quotient.mk (boundaryDoubleSetoid S (U : Set S)ᶜ) (true, x), hx⟩⟩

def OriginalGeodesicBoundaryInput.doubleChart
    (e : OpenPartialHomeomorph S originalBorderedHalfPlane) (he : e ∈ input.charts)
    (hne : e.source.Nonempty) : OpenPartialHomeomorph (BoundaryDouble S (U : Set S)ᶜ) ℍ :=
  ((input.doubleChartSource e).openPartialHomeomorphSubtypeCoe
    (input.doubleChartSource_nonempty e hne)).symm.trans
      (@Topology.IsOpenEmbedding.toOpenPartialHomeomorph
        (input.doubleChartSource e) ℍ _ _ (input.doubleChartCoordinate e he)
        (input.doubleChartCoordinate_isOpenEmbedding e he)
        (input.doubleChartSource_nonempty e hne))

theorem OriginalGeodesicBoundaryInput.doubleChart_source
    (e : OpenPartialHomeomorph S originalBorderedHalfPlane) (he : e ∈ input.charts)
    (hne : e.source.Nonempty) :
    (input.doubleChart e he hne).source = boundaryDoubleBase ⁻¹' e.source := by
  simp only [OriginalGeodesicBoundaryInput.doubleChart, OpenPartialHomeomorph.trans_source,
    OpenPartialHomeomorph.symm_source, TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target,
    Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source, Set.preimage_univ, Set.inter_univ]
  rfl

theorem OriginalGeodesicBoundaryInput.doubleChartCoordinate_apply
    (e : OpenPartialHomeomorph S originalBorderedHalfPlane) (he : e ∈ input.charts)
    (b : Bool) (x : S) (hx : x ∈ e.source) :
    input.doubleChartCoordinate e he
      ⟨Quotient.mk (boundaryDoubleSetoid S (U : Set S)ᶜ) (b, x), hx⟩ =
      originalHalfPlaneDoubleMap (b, e x) := by
  let H : BoundaryDouble e.source {p | p.val ∈ (U : Set S)ᶜ} ≃ₜ input.doubleChartSource e :=
    boundaryDoubleOpenHomeomorph (B := (U : Set S)ᶜ) e.open_source
  let z : BoundaryDouble e.source {p | p.val ∈ (U : Set S)ᶜ} :=
    Quotient.mk _ (b, ⟨x, hx⟩)
  have hH : H z = ⟨Quotient.mk (boundaryDoubleSetoid S (U : Set S)ᶜ) (b, x), hx⟩ := rfl
  change (originalHalfPlaneDoubleHomeomorph ∘ boundaryDoubleInclusion e.target ∘
    boundaryDoubleCongr (B := {x : e.source | x.val ∈ (U : Set S)ᶜ})
      (C := {y : e.target | y.val ∈ originalHalfPlaneBoundary}) e.toHomeomorphSourceTarget
      (input.chart_boundary_source_target_iff e he) ∘ H.symm) _ = _
  rw [← hH]
  simp only [Function.comp_apply, H.symm_apply_apply]
  rfl

theorem OriginalGeodesicBoundaryInput.doubleChart_apply
    (e : OpenPartialHomeomorph S originalBorderedHalfPlane) (he : e ∈ input.charts)
    (hne : e.source.Nonempty) (b : Bool) (x : S) (hx : x ∈ e.source) :
    input.doubleChart e he hne (Quotient.mk (boundaryDoubleSetoid S (U : Set S)ᶜ) (b, x)) =
      originalHalfPlaneDoubleMap (b, e x) := by
  let V := input.doubleChartSource e
  let j := V.openPartialHomeomorphSubtypeCoe (input.doubleChartSource_nonempty e hne)
  let z : V := ⟨Quotient.mk (boundaryDoubleSetoid S (U : Set S)ᶜ) (b, x), hx⟩
  have hj : j.symm (j z) = z := j.left_inv (mem_univ z)
  change input.doubleChartCoordinate e he (j.symm (j z)) = _
  rw [hj]
  exact input.doubleChartCoordinate_apply e he b x hx

/-- Every point, including every actual boundary seam point, has a genuine open
half-plane coordinate obtained from the original chart cover. -/
theorem OriginalGeodesicBoundaryInput.doubleChart_cover
    (z : BoundaryDouble S (U : Set S)ᶜ) :
    ∃ (e : OpenPartialHomeomorph S originalBorderedHalfPlane) (he : e ∈ input.charts)
      (hne : e.source.Nonempty), z ∈ (input.doubleChart e he hne).source := by
  obtain ⟨e, he, hz⟩ := input.cover (boundaryDoubleBase z)
  have hne : e.source.Nonempty := ⟨boundaryDoubleBase z, hz⟩
  refine ⟨e, he, hne, ?_⟩
  rw [input.doubleChart_source]
  exact hz

end LowDimensionalTopology.Geometry.Surfaces
