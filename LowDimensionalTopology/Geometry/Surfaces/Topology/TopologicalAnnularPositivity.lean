/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Topology.TopologicalAnnularOrientation
public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.ReflectedLocalWinding

/-! # Positive annular neighborhoods with the original parametrized core -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped unitInterval ComplexConjugate

namespace LowDimensionalTopology.Geometry.Surfaces
open Auxiliary.Analysis LiZhongQC

/-- Reverse the transverse height while retaining every circle parameter. -/
def originalAnnulusHeightReverse {X : Type} (e : Circle × I → X) : Circle × I → X :=
  fun p => e (p.1, unitInterval.symm p.2)

theorem originalAnnulusHeightReverse_closedEmbedding
    {X : Type} [TopologicalSpace X] (e : Circle × I → X)
    (he : Topology.IsClosedEmbedding e) :
    Topology.IsClosedEmbedding (originalAnnulusHeightReverse e) :=
  he.comp ((Homeomorph.refl Circle).prodCongr unitInterval.symmHomeomorph).isClosedEmbedding

theorem originalAnnulusHeightReverse_image_interior
    {X : Type} (e : Circle × I → X) :
    originalAnnulusHeightReverse e '' {p | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1} =
      e '' {p | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1} := by
  ext x
  constructor
  · rintro ⟨⟨z, t⟩, ht, rfl⟩
    refine ⟨(z, unitInterval.symm t), ?_, rfl⟩
    change 0 < (unitInterval.symm t : ℝ) ∧ (unitInterval.symm t : ℝ) < 1
    rw [unitInterval.coe_symm_eq]
    constructor <;> linarith [ht.1, ht.2]
  · rintro ⟨⟨z, t⟩, ht, rfl⟩
    refine ⟨(z, unitInterval.symm t), ?_, ?_⟩
    · change 0 < (unitInterval.symm t : ℝ) ∧ (unitInterval.symm t : ℝ) < 1
      rw [unitInterval.coe_symm_eq]
      constructor <;> linarith [ht.1, ht.2]
    · simp only [originalAnnulusHeightReverse, unitInterval.symm_symm]

theorem originalAnnulusHeightReverse_coordinate
    {X : Type} (e : Circle × I → X) (z : ℂ) (hz0 : 0 < z.re) (hz1 : z.re < 1) :
    originalAnnularCoordinatePlane (originalAnnulusHeightReverse e) z =
      originalAnnularCoordinatePlane e (1 - conj z) := by
  simp only [originalAnnularCoordinatePlane, originalAnnulusHeightReverse,
    Complex.sub_im, Complex.one_im, Complex.conj_im, zero_sub, neg_neg,
    Complex.sub_re, Complex.one_re, Complex.conj_re]
  apply congrArg e
  congr 1
  apply Subtype.ext
  simp only [unitInterval.coe_symm_eq,
    Set.projIcc_of_mem zero_le_one ⟨hz0.le, hz1.le⟩,
    Set.projIcc_of_mem zero_le_one
      (show 1 - z.re ∈ Icc (0 : ℝ) 1 by constructor <;> linarith)]

private theorem positiveChart_of_uniform_positive_winding
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (e : Circle × I → X) (he : Topology.IsClosedEmbedding e)
    (hw : ∀ p : ℂ, 0 < p.re → p.re < 1 →
      ∀ χ ∈ R.toRiemannAtlas.charts, originalAnnularCoordinatePlane e p ∈ χ.source →
        HasLocalWindingAt (χ ∘ originalAnnularCoordinatePlane e) p 1) :
    IsOriginalPositiveAnnularChart R e := by
  intro a
  dsimp only
  intro χ hχ
  let P := originalAnnularCoordinateChart e he a χ
  change IsSensePreserving P P.source
  apply isSensePreserving_of_positiveLocalWinding P.open_source P.continuousOn P.injOn
  intro p hp
  exact hasLocalWindingAt_one_iff.mp (hw p hp.1.1 hp.1.2.1 χ hχ hp.2)

private theorem reversed_positiveChart_of_uniform_negative_winding
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (e : Circle × I → X) (he : Topology.IsClosedEmbedding e)
    (hw : ∀ p : ℂ, 0 < p.re → p.re < 1 →
      ∀ χ ∈ R.toRiemannAtlas.charts, originalAnnularCoordinatePlane e p ∈ χ.source →
        HasLocalWindingAt (χ ∘ originalAnnularCoordinatePlane e) p (-1)) :
    IsOriginalPositiveAnnularChart R (originalAnnulusHeightReverse e) := by
  have he' := originalAnnulusHeightReverse_closedEmbedding e he
  intro a
  dsimp only
  intro χ hχ
  let P := originalAnnularCoordinateChart (originalAnnulusHeightReverse e) he' a χ
  change IsSensePreserving P P.source
  apply isSensePreserving_of_positiveLocalWinding P.open_source P.continuousOn P.injOn
  intro p hp
  have hp0 : 0 < p.re := hp.1.1
  have hp1 : p.re < 1 := hp.1.2.1
  let q := 1 - conj p
  have hq0 : 0 < q.re := by
    simp only [q, Complex.sub_re, Complex.one_re, Complex.conj_re]
    linarith
  have hq1 : q.re < 1 := by
    simp only [q, Complex.sub_re, Complex.one_re, Complex.conj_re]
    linarith
  have hqχ : originalAnnularCoordinatePlane e q ∈ χ.source := by
    rw [← originalAnnulusHeightReverse_coordinate e p hp0 hp1]
    exact hp.2
  let Q := originalAnnularCoordinateChart e he q.im χ
  have hqQ : q ∈ Q.source :=
    ⟨⟨hq0, hq1, isLocalHomeomorph_circleExp.self_mem_localInverseAt_target⟩, hqχ⟩
  have hwind : HasLocalWindingAt Q q (-1) := hw q hq0 hq1 χ hχ hqχ
  have hreflect := HasLocalWindingAt.precomp_heightReflection_positive (p := p) hqQ hwind
  apply hreflect.congr_on
    ((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)) ⟨hp0, hp1⟩
  intro z hz
  change χ (originalAnnularCoordinatePlane e (1 - conj z)) =
    χ (originalAnnularCoordinatePlane (originalAnnulusHeightReverse e) z)
  rw [originalAnnulusHeightReverse_coordinate e z hz.1 hz.2]

/-- Any actual closed annular neighborhood of a parametrized circle can
be made positive by choosing its transverse direction. The original
circle parameter is retained exactly. -/
theorem nonempty_positiveAnnularNeighborhood_of_closed_annulus
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (c : Circle → X) (e : Circle × I → X) (he : Topology.IsClosedEmbedding e)
    (ho : IsOpen (e '' {p | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}))
    (t : I) (ht : 0 < (t : ℝ) ∧ (t : ℝ) < 1)
    (hcore : ∀ z : Circle, e (z, t) = c z) :
    Nonempty (OriginalPositiveAnnularNeighborhood R c) := by
  obtain ⟨d, hd, hw⟩ := exists_uniform_annularWindingSign R e he
  rcases hd with rfl | rfl
  · exact ⟨⟨e, he, ho, t, ht, hcore, positiveChart_of_uniform_positive_winding R e he hw⟩⟩
  · refine ⟨⟨originalAnnulusHeightReverse e, originalAnnulusHeightReverse_closedEmbedding e he,
      ?_, unitInterval.symm t, ?_, ?_, reversed_positiveChart_of_uniform_negative_winding R e he hw⟩⟩
    · rw [originalAnnulusHeightReverse_image_interior]
      exact ho
    · rw [unitInterval.coe_symm_eq]
      constructor <;> linarith [ht.1, ht.2]
    · intro z
      simpa only [originalAnnulusHeightReverse, unitInterval.symm_symm] using hcore z

end LowDimensionalTopology.Geometry.Surfaces
