/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.RoundCoreDoubleOpenCharts
public import LowDimensionalTopology.Geometry.Surfaces.AnalyticSeamAtlas
public import LowDimensionalTopology.Geometry.Surfaces.ConjugateRiemannAtlas

/-! A complex atlas on the actual double of a core with analytic round collars. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ComplexConjugate
namespace LowDimensionalTopology.Geometry.Surfaces
namespace RoundCoreCollars
variable {X : Type} [TopologicalSpace X] [T2Space X] {K : Set X} (D : RoundCoreCollars K)

/-- The old positive sheet restricted to its actual interior. -/
def positiveChart (hne : (interior K).Nonempty) : OpenPartialHomeomorph X D.Double :=
  (D.exists_positive_chart hne).choose

theorem positiveChart_source (hne : (interior K).Nonempty) :
    (D.positiveChart hne).source = interior K := (D.exists_positive_chart hne).choose_spec.1

theorem positiveChart_apply (hne : (interior K).Nonempty) (x : K) (hx : x.val ∈ interior K) :
    D.positiveChart hne x.val = D.positive x := (D.exists_positive_chart hne).choose_spec.2 x hx

/-- The old negative sheet restricted to the same actual interior. -/
def negativeChart (hne : (interior K).Nonempty) : OpenPartialHomeomorph X D.Double :=
  (D.exists_negative_chart hne).choose

theorem negativeChart_source (hne : (interior K).Nonempty) :
    (D.negativeChart hne).source = interior K := (D.exists_negative_chart hne).choose_spec.1

theorem negativeChart_apply (hne : (interior K).Nonempty) (x : K) (hx : x.val ∈ interior K) :
    D.negativeChart hne x.val = D.negative x := (D.exists_negative_chart hne).choose_spec.2 x hx

/-- The actual annular chart crossing one seam. -/
def doubleChart (i : Fin D.count) : OpenPartialHomeomorph ℂ D.Double :=
  (D.exists_double_chart i).choose

theorem doubleChart_source (i : Fin D.count) : (D.doubleChart i).source = D.doubleAnnulus i :=
  (D.exists_double_chart i).choose_spec.1

theorem doubleChart_apply (i : Fin D.count) {z : ℂ} (hz : z ∈ (D.doubleChart i).source) :
    D.doubleChart i z = D.doublePatch i z := (D.exists_double_chart i).choose_spec.2 hz

theorem doubleChart_target (i : Fin D.count) :
    (D.doubleChart i).target = D.doublePatch i '' D.doubleAnnulus i := by
  rw [← (D.doubleChart i).image_source_eq_target]
  rw [D.doubleChart_source i]
  exact image_congr fun z hz => D.doubleChart_apply i ((D.doubleChart_source i).symm.subset hz)

theorem sheet_charts_disjoint (hne : (interior K).Nonempty) :
    Disjoint (D.positiveChart hne).target (D.negativeChart hne).target := by
  apply disjoint_left.mpr
  intro y hp hn
  let x := (D.positiveChart hne).symm y
  let z := (D.negativeChart hne).symm y
  have hx : x ∈ interior K := (D.positiveChart_source hne).subset
    ((D.positiveChart hne).map_target hp)
  have hz : z ∈ interior K := (D.negativeChart_source hne).subset
    ((D.negativeChart hne).map_target hn)
  have hpos : D.positive ⟨x, interior_subset hx⟩ = y :=
    (D.positiveChart_apply hne _ hx).symm.trans ((D.positiveChart hne).right_inv hp)
  have hneg : D.negative ⟨z, interior_subset hz⟩ = y :=
    (D.negativeChart_apply hne _ hz).symm.trans ((D.negativeChart hne).right_inv hn)
  exact (D.positive_mem_negative_iff_not_interior ⟨x, interior_subset hx⟩).mp
    ⟨_, hneg.trans hpos.symm⟩ hx

theorem double_charts_cover (hne : (interior K).Nonempty) (y : D.Double) :
    y ∈ (D.positiveChart hne).target ∨ y ∈ (D.negativeChart hne).target ∨
      ∃ i, y ∈ (D.doubleChart i).target := by
  have hy : y ∈ range D.positive ∪ range D.negative := D.positive_union_negative.symm ▸ mem_univ _
  rcases hy with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · by_cases hx : x.val ∈ interior K
    · exact Or.inl ((D.positiveChart_apply hne x hx) ▸
        (D.positiveChart hne).map_source ((D.positiveChart_source hne).symm.subset hx))
    · obtain ⟨z, hz⟩ := (D.positive_mem_negative_iff_not_interior x).mpr hx
      obtain ⟨⟨i, w⟩, he, _⟩ := (D.positive_eq_negative_iff x z).mp hz.symm
      refine Or.inr (Or.inr ⟨i, ?_⟩)
      rw [D.doubleChart_target]
      have ha : (w : ℂ) ∈ D.doubleAnnulus i := by
        constructor
        · simpa using (inv_lt_inv₀ (zero_lt_one.trans (D.one_lt i)) zero_lt_one).mpr (D.one_lt i)
        · simpa using D.one_lt i
      refine ⟨w, ha, ?_⟩
      rw [D.doublePatch_outer i (by simp) (by simpa using (D.one_lt i).le)]
      exact congrArg D.positive he
  · by_cases hx : x.val ∈ interior K
    · exact Or.inr (Or.inl ((D.negativeChart_apply hne x hx) ▸
        (D.negativeChart hne).map_source ((D.negativeChart_source hne).symm.subset hx)))
    · obtain ⟨z, hz⟩ := (D.negative_mem_positive_iff_not_interior x).mpr hx
      obtain ⟨⟨i, w⟩, _, he⟩ := (D.positive_eq_negative_iff z x).mp hz
      refine Or.inr (Or.inr ⟨i, ?_⟩)
      rw [D.doubleChart_target]
      have ha : (w : ℂ) ∈ D.doubleAnnulus i := by
        constructor
        · simpa using (inv_lt_inv₀ (zero_lt_one.trans (D.one_lt i)) zero_lt_one).mpr (D.one_lt i)
        · simpa using D.one_lt i
      refine ⟨w, ha, ?_⟩
      rw [D.doublePatch_inner i (by simp) (by simpa using (D.one_lt i).le)]
      apply Eq.trans _ (congrArg D.negative he)
      apply congrArg D.negative
      apply Subtype.ext
      exact congrArg (D.e i) (circleReflection_eq_self (by simp : ‖(w : ℂ)‖ = 1))

/-- Analyticity is checked in the original surface coordinates, on their true overlaps. -/
def AnalyticCollars (A : RiemannAtlas X) : Prop :=
  ∀ i, ∀ c ∈ A.charts, AnalyticOnNhd ℂ ((D.e i).trans c) ((D.e i).trans c).source

theorem positive_overlap_coordinates (hne : (interior K).Nonempty) (i : Fin D.count)
    {z : ℂ} (hz : z ∈ ((D.doubleChart i).trans (D.positiveChart hne).symm).source) :
    (D.positiveChart hne).symm (D.doubleChart i z) = D.e i z ∧ z ∈ (D.e i).source := by
  change z ∈ (D.doubleChart i).source ∧ D.doubleChart i z ∈ (D.positiveChart hne).target at hz
  let x := (D.positiveChart hne).symm (D.doubleChart i z)
  have hx : x ∈ interior K := (D.positiveChart_source hne).subset
    ((D.positiveChart hne).map_target hz.2)
  have hpatch : D.doublePatch i z = D.positive ⟨x, interior_subset hx⟩ :=
    (D.doubleChart_apply i hz.1).symm.trans
      (((D.positiveChart hne).right_inv hz.2).symm.trans (D.positiveChart_apply hne ⟨x, interior_subset hx⟩ hx))
  have ha : z ∈ D.doubleAnnulus i := (D.doubleChart_source i).subset hz.1
  obtain ⟨hn, he⟩ := (D.doublePatch_eq_positive_iff i (D.doubleAnnulus_subset i ha) _).mp hpatch
  exact ⟨he.symm, D.band i z hn ha.2.le⟩

theorem negative_overlap_coordinates (hne : (interior K).Nonempty) (i : Fin D.count)
    {z : ℂ} (hz : z ∈ ((D.doubleChart i).trans (D.negativeChart hne).symm).source) :
    (D.negativeChart hne).symm (D.doubleChart i z) = D.e i (circleReflection z) ∧
      circleReflection z ∈ (D.e i).source := by
  change z ∈ (D.doubleChart i).source ∧ D.doubleChart i z ∈ (D.negativeChart hne).target at hz
  let x := (D.negativeChart hne).symm (D.doubleChart i z)
  have hx : x ∈ interior K := (D.negativeChart_source hne).subset
    ((D.negativeChart hne).map_target hz.2)
  have hpatch : D.doublePatch i z = D.negative ⟨x, interior_subset hx⟩ :=
    (D.doubleChart_apply i hz.1).symm.trans
      (((D.negativeChart hne).right_inv hz.2).symm.trans (D.negativeChart_apply hne ⟨x, interior_subset hx⟩ hx))
  have ha : z ∈ D.doubleAnnulus i := (D.doubleChart_source i).subset hz.1
  obtain ⟨hn, he⟩ := (D.doublePatch_eq_negative_iff i (D.doubleAnnulus_subset i ha) _).mp hpatch
  exact ⟨he.symm, D.band i _ hn (D.circleReflection_mem_doubleAnnulus ha).2.le⟩

theorem positive_transition_analytic (hne : (interior K).Nonempty) (A : RiemannAtlas X)
    (hA : D.AnalyticCollars A) (i : Fin D.count) (c : OpenPartialHomeomorph X ℂ)
    (hc : c ∈ A.charts) :
    AnalyticOnNhd ℂ ((D.doubleChart i).trans ((D.positiveChart hne).symm.trans c))
      ((D.doubleChart i).trans ((D.positiveChart hne).symm.trans c)).source := by
  intro z hz
  have he := D.positive_overlap_coordinates hne i ⟨hz.1, hz.2.1⟩
  have hcs : D.e i z ∈ c.source := by rw [← he.1]; exact hz.2.2
  have ha := hA i c hc z ⟨he.2, hcs⟩
  apply ha.congr
  filter_upwards [((D.doubleChart i).trans ((D.positiveChart hne).symm.trans c)).open_source.mem_nhds hz]
    with w hw
  change c (D.e i w) = c ((D.positiveChart hne).symm (D.doubleChart i w))
  rw [(D.positive_overlap_coordinates hne i ⟨hw.1, hw.2.1⟩).1]

theorem negative_transition_analytic (hne : (interior K).Nonempty) (A : RiemannAtlas X)
    (hA : D.AnalyticCollars A) (i : Fin D.count) (c : OpenPartialHomeomorph X ℂ)
    (hc : c ∈ A.charts) :
    AnalyticOnNhd ℂ ((D.doubleChart i).trans
      ((D.negativeChart hne).symm.trans (RiemannAtlas.conjugateChart c)))
      ((D.doubleChart i).trans
        ((D.negativeChart hne).symm.trans (RiemannAtlas.conjugateChart c))).source := by
  apply DifferentiableOn.analyticOnNhd _ (OpenPartialHomeomorph.open_source _)
  intro z hz
  have he := D.negative_overlap_coordinates hne i ⟨hz.1, hz.2.1⟩
  have hcs : D.e i (circleReflection z) ∈ c.source := by rw [← he.1]; exact hz.2.2.1
  have ha := hA i c hc (circleReflection z) ⟨he.2, hcs⟩
  have hn : z ≠ 0 := D.doubleClosedAnnulus_ne_zero
    (D.doubleAnnulus_subset i ((D.doubleChart_source i).subset hz.1))
  have hd : DifferentiableAt ℂ (fun w => conj (c (D.e i (circleReflection w)))) z := by
    have hr := ha.differentiableAt.conj_conj
    have ht : DifferentiableAt ℂ (fun w => conj (c (D.e i (conj w)))) z⁻¹ := by
      simpa [OpenPartialHomeomorph.trans_apply, Function.comp_def, circleReflection] using hr
    simpa [Function.comp_def, circleReflection] using
      ht.comp z (differentiableAt_inv hn)
  apply (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [((D.doubleChart i).trans
    ((D.negativeChart hne).symm.trans (RiemannAtlas.conjugateChart c))).open_source.mem_nhds hz]
    with w hw
  change conj (c ((D.negativeChart hne).symm (D.doubleChart i w))) =
    conj (c (D.e i (circleReflection w)))
  rw [(D.negative_overlap_coordinates hne i ⟨hw.1, hw.2.1⟩).1]

/-- The two original sheets have opposite complex structures and actual analytic seams. -/
def doubleSeamAtlas (hne : (interior K).Nonempty) (A : RiemannAtlas X)
    (hA : D.AnalyticCollars A) : AnalyticSeamAtlas Bool (Fin D.count) X D.Double where
  atlas b := if b then A else A.conjugate
  sheet b := if b then D.positiveChart hne else D.negativeChart hne
  patch := D.doubleChart
  sheets_disjoint := by
    intro i j hij
    cases i <;> cases j
    · exact False.elim (hij rfl)
    · exact (D.sheet_charts_disjoint hne).symm
    · exact D.sheet_charts_disjoint hne
    · exact False.elim (hij rfl)
  patches_disjoint := by
    intro i j hij
    rw [D.doubleChart_target, D.doubleChart_target]
    exact D.doublePatch_images_disjoint hij
  cover y := by
    rcases D.double_charts_cover hne y with hp | hn | ⟨i, hi⟩
    · exact Or.inl ⟨true, hp⟩
    · exact Or.inl ⟨false, hn⟩
    · exact Or.inr ⟨i, hi⟩
  analytic := by
    intro i b c hc
    cases b with
    | false =>
      obtain ⟨d, hd, rfl⟩ := hc
      exact D.negative_transition_analytic hne A hA i d hd
    | true => exact D.positive_transition_analytic hne A hA i c hc

/-- The resulting analytic atlas is carried by the actual compact topological double. -/
def doubleAtlas (hne : (interior K).Nonempty) (A : RiemannAtlas X)
    (hA : D.AnalyticCollars A) : RiemannAtlas D.Double :=
  (D.doubleSeamAtlas hne A hA).glued

end RoundCoreCollars
end LowDimensionalTopology.Geometry.Surfaces
