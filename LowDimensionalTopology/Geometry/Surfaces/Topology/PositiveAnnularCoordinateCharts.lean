module

public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.PositiveLocalWindingInverse
public import LowDimensionalTopology.Geometry.Surfaces.Topology.OriginalPositiveDehnTwist
public import Mathlib.Topology.UnitInterval

/-! Actual local coordinate homeomorphisms of the given positive annulus. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped unitInterval

namespace LowDimensionalTopology.Geometry.Surfaces
open Auxiliary.Analysis LiZhongQC

/-- The open transverse coordinates and the given local branch of the
circle exponential. -/
def originalAnnularCoordinateDomain (a : ℝ) : Set ℂ :=
  {z | 0 < z.re ∧ z.re < 1 ∧
    z.im ∈ (isLocalHomeomorph_circleExp.localInverseAt a).target}

theorem originalAnnularCoordinateDomain_isOpen (a : ℝ) :
    IsOpen (originalAnnularCoordinateDomain a) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt Complex.continuous_re continuous_const).inter
      ((isLocalHomeomorph_circleExp.localInverseAt a).open_target.preimage
        Complex.continuous_im))

theorem originalAnnularCoordinatePlane_continuous
    {X : Type} [TopologicalSpace X] {e : Circle × I → X} (he : Continuous e) :
    Continuous (originalAnnularCoordinatePlane e) :=
  he.comp ((Circle.exp.continuous.comp Complex.continuous_im).prodMk
    ((continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).comp
      Complex.continuous_re))

theorem originalAnnularCoordinatePlane_injOn
    {X : Type} [TopologicalSpace X] {e : Circle × I → X}
    (he : Function.Injective e) (a : ℝ) :
    InjOn (originalAnnularCoordinatePlane e) (originalAnnularCoordinateDomain a) := by
  intro z hz w hw heq
  have hp := he heq
  have hi : z.im = w.im :=
    isLocalHomeomorph_circleExp.injOn_localInverseAt_target hz.2.2 hw.2.2
      (congrArg Prod.fst hp)
  have hr : z.re = w.re := by
    have h := congrArg (fun p : Circle × I => (p.2 : ℝ)) hp
    simpa only [Set.projIcc_of_mem zero_le_one ⟨hz.1.le, hz.2.1.le⟩,
      Set.projIcc_of_mem zero_le_one ⟨hw.1.le, hw.2.1.le⟩] using h
  exact Complex.ext hr hi

/-- The same annular coordinate map in an actual ambient chart, with its
inverse defined on precisely the image of its open injective branch. -/
def originalAnnularCoordinateChart
    {X : Type} [TopologicalSpace X] (e : Circle × I → X)
    (he : Topology.IsClosedEmbedding e) (a : ℝ) (χ : OpenPartialHomeomorph X ℂ) :
    OpenPartialHomeomorph ℂ ℂ := by
  let H := originalAnnularCoordinatePlane e
  let V := originalAnnularCoordinateDomain a ∩ H ⁻¹' χ.source
  let f : ℂ → ℂ := fun z => χ (H z)
  have hH : Continuous H := originalAnnularCoordinatePlane_continuous he.continuous
  have hV : IsOpen V := (originalAnnularCoordinateDomain_isOpen a).inter
    (χ.open_source.preimage hH)
  have hc : ContinuousOn f V := χ.continuousOn.comp hH.continuousOn (fun _ hz => hz.2)
  have hi : InjOn f V := by
    intro z hz w hw heq
    exact originalAnnularCoordinatePlane_injOn he.isEmbedding.injective a hz.1 hw.1
      (χ.injOn hz.2 hw.2 heq)
  have ho : IsOpenMap (V.domRestrict f) := by
    intro T hT
    have hval : IsOpen ((Subtype.val : V → ℂ) '' T) :=
      hV.isOpenEmbedding_subtypeVal.isOpenMap T hT
    have hsub : (Subtype.val : V → ℂ) '' T ⊆ V := by
      rintro _ ⟨z, _hz, rfl⟩
      exact z.property
    have hfo := isOpen_image_of_continuousOn_injOn hval (hc.mono hsub) (hi.mono hsub)
    have himage : V.domRestrict f '' T = f '' ((Subtype.val : V → ℂ) '' T) := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z, ⟨z, hz, rfl⟩, rfl⟩
      · rintro ⟨z, ⟨v, hv, rfl⟩, rfl⟩
        exact ⟨v, hv, rfl⟩
    rw [himage]
    exact hfo
  exact OpenPartialHomeomorph.ofContinuousOpenRestrict (hi.toPartialEquiv f V) hc ho hV

@[simp] theorem originalAnnularCoordinateChart_source
    {X : Type} [TopologicalSpace X] (e : Circle × I → X)
    (he : Topology.IsClosedEmbedding e) (a : ℝ) (χ : OpenPartialHomeomorph X ℂ) :
    (originalAnnularCoordinateChart e he a χ).source =
      originalAnnularCoordinateDomain a ∩ originalAnnularCoordinatePlane e ⁻¹' χ.source := rfl

@[simp] theorem originalAnnularCoordinateChart_apply
    {X : Type} [TopologicalSpace X] (e : Circle × I → X)
    (he : Topology.IsClosedEmbedding e) (a : ℝ) (χ : OpenPartialHomeomorph X ℂ) (z : ℂ) :
    originalAnnularCoordinateChart e he a χ z = χ (originalAnnularCoordinatePlane e z) := rfl

/-- Positivity of the original annular chart gives positive winding on
each of these exact local branches. -/
theorem originalAnnularCoordinateChart_positiveLocalWinding
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (e : Circle × I → X) (he : Topology.IsClosedEmbedding e)
    (hpos : IsOriginalPositiveAnnularChart R e)
    (a : ℝ) (χ : OpenPartialHomeomorph X ℂ) (hχ : χ ∈ R.toRiemannAtlas.charts)
    (z : ℂ) (hz : z ∈ (originalAnnularCoordinateChart e he a χ).source) :
    HasPositiveLocalWindingAt (originalAnnularCoordinateChart e he a χ) z :=
  rc_hloc_of_sensePreserving (originalAnnularCoordinateChart e he a χ).open_source
    (originalAnnularCoordinateChart e he a χ).continuousOn
    (originalAnnularCoordinateChart e he a χ).injOn (hpos a χ hχ) hz

/-- The open annulus image together with the exterior of the closed image
is dense, even at the two original boundary circles. -/
theorem originalAnnulusInterior_union_exterior_dense
    {X : Type} [TopologicalSpace X] {e : Circle × I → X} (he : Continuous e) :
    Dense ((e '' {p : Circle × I | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}) ∪ (range e)ᶜ) := by
  let A : Set (Circle × I) := {p | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}
  have hA : closure A = univ := by
    have hAeq : A = univ ×ˢ Ioo (0 : I) 1 := by
      ext p
      simp only [A, mem_ofPred_eq, mem_prod, mem_univ, true_and, mem_Ioo,
        unitInterval.coe_pos, unitInterval.coe_lt_one]
    rw [hAeq]
    rw [closure_prod_eq, closure_univ, closure_Ioo (by norm_num : (0 : I) ≠ 1),
      ← unitInterval.univ_eq_Icc, univ_prod_univ]
  have hrange : range e ⊆ closure (e '' A) := by
    rintro _ ⟨p, rfl⟩
    apply image_closure_subset_closure_image he
    exact ⟨p, hA.symm ▸ mem_univ p, rfl⟩
  intro x
  by_cases hx : x ∈ range e
  · exact closure_mono subset_union_left (hrange hx)
  · exact subset_closure (Or.inr hx)

end LowDimensionalTopology.Geometry.Surfaces
