module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalModuliTopologyProof

/-! Finite stabilizers and actual local quotient balls for the original mapping class action. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Metric
open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
variable {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)

include hg hgenus in
theorem mappingClass_finite_ball_transporter
    (a : TeichmullerSpace.{0, 0} R) (r : ℝ) :
    {χ : MappingClassGroup R | ∃ b : TeichmullerSpace.{0, 0} R,
      TeichmullerSpace.fromQCDistance R a b < r ∧
        TeichmullerSpace.fromQCDistance R a (χ • b) < r}.Finite := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  let := R.t2Space
  let := R.connectedSpace
  let := R.compactSpace
  obtain ⟨Γ, p, _hΓ, _hfree, hp⟩ :=
    LiZhongQC.s22hg_exists_fuchsian_uniformization hg (R.hasSourceGenus hgenus)
  have hF := SourceQCModular.finite_ball_transporter hg (R.hasSourceGenus hgenus)
    hp (TeichmullerSpace.toSource R a) (r / 2)
  apply (hF.preimage (MappingClassGroup.toQCModular_injective R).injOn).subset
  rintro χ ⟨b, hb, hχb⟩
  have hfirst : TeichmullerSpace.fromQCDistance R a b =
      2 * LiZhongQC.teichDistance (TeichmullerSpace.toSource R a)
        (TeichmullerSpace.toSource R b) := QCBookMetric.bookDistance_eq_two_mul _ _
  have hsecond : TeichmullerSpace.fromQCDistance R a (χ • b) =
      2 * LiZhongQC.teichDistance (TeichmullerSpace.toSource R a)
        (MappingClassGroup.toQCModular R χ • TeichmullerSpace.toSource R b) := by
    rw [← TeichmullerSpace.toSource_smul]
    exact QCBookMetric.bookDistance_eq_two_mul _ _
  exact ⟨TeichmullerSpace.toSource R b, by linarith, by linarith⟩

private theorem finite_positive_gap {A : Type*} (s : Finset A) (f : A → ℝ) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ a ∈ s, 0 < f a → 4 * r < f a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1 / 2, by norm_num, by norm_num, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨r, hr, hr1, hgap⟩ := ih
    by_cases hf : 0 < f a
    · refine ⟨min r (f a / 8), lt_min hr (div_pos hf (by norm_num)),
        (min_le_left _ _).trans hr1, ?_⟩
      intro b hb hfb
      rcases Finset.mem_insert.mp hb with hba | hb
      · subst b
        have h := min_le_right r (f a / 8)
        linarith
      · have h := min_le_left r (f a / 8)
        have h' := hgap b hb hfb
        linarith
    · refine ⟨r, hr, hr1, ?_⟩
      intro b hb hfb
      rcases Finset.mem_insert.mp hb with hba | hb
      · subst b
        exact (hf hfb).elim
      · exact hgap b hb hfb

/-- A small actual QC ball identifies points precisely by the finite
stabilizer of its center in the original mapping class group. -/
theorem exists_originalModuli_stabilizer_ball
    (a : TeichmullerSpace.{0, 0} R) :
    letI := TeichmullerSpace.fromQCMetricSpace R hg hgenus (canonicalHandleGroupPresentation g)
    ∃ r : ℝ, 0 < r ∧
      (MulAction.stabilizer (MappingClassGroup R) a : Set (MappingClassGroup R)).Finite ∧
      ∀ b ∈ ball a r, ∀ c ∈ ball a r,
        TeichmullerSpace.toCompactGenusModuli R hgenus b =
          TeichmullerSpace.toCompactGenusModuli R hgenus c ↔
        ∃ χ : MulAction.stabilizer (MappingClassGroup R) a, (χ : MappingClassGroup R) • b = c := by
  classical
  let mT := TeichmullerSpace.fromQCMetricSpace R hg hgenus (canonicalHandleGroupPresentation g)
  let : MetricSpace (TeichmullerSpace.{0, 0} R) := mT
  let S : Set (MappingClassGroup R) := {χ | ∃ b : TeichmullerSpace.{0, 0} R,
    dist a b < 1 ∧ dist a (χ • b) < 1}
  have hS : S.Finite := mappingClass_finite_ball_transporter R hg hgenus a 1
  have hstab : (MulAction.stabilizer (MappingClassGroup R) a : Set (MappingClassGroup R)).Finite := by
    apply hS.subset
    intro χ hχ
    change χ • a = a at hχ
    exact ⟨a, by simp, by rw [hχ]; simp⟩
  obtain ⟨r, hr, hr1, hgap⟩ := finite_positive_gap hS.toFinset (fun χ => dist a (χ • a))
  refine ⟨r, hr, hstab, ?_⟩
  intro b hb c hc
  constructor
  · intro hbc
    obtain ⟨χ, hχ⟩ := (TeichmullerSpace.toCompactGenusModuli_eq_iff_exists_mappingClass hgenus b c).mp hbc
    have hb' : dist a b < r := by simpa only [mem_ball, dist_comm] using hb
    have hc' : dist a c < r := by simpa only [mem_ball, dist_comm] using hc
    have hχS : χ ∈ S := ⟨b, hb'.trans_le hr1, by rw [hχ]; exact hc'.trans_le hr1⟩
    have hfix : χ • a = a := by
      by_contra hne
      have hd : 0 < dist a (χ • a) := dist_pos.mpr (Ne.symm hne)
      have hg := hgap χ (hS.mem_toFinset.mpr hχS) hd
      have hiso : dist (χ • b) (χ • a) = dist b a :=
        TeichmullerSpace.fromQCDistance_smul R χ b a
      have htri := dist_triangle a c (χ • a)
      have he : dist c (χ • a) = dist a b := by rw [← hχ, hiso, dist_comm]
      rw [he] at htri
      linarith
    exact ⟨⟨χ, hfix⟩, hχ⟩
  · rintro ⟨χ, hχ⟩
    exact (TeichmullerSpace.toCompactGenusModuli_eq_iff_exists_mappingClass hgenus b c).mpr
      ⟨χ.val, hχ⟩

theorem mappingClass_stabilizer_mapsTo_ball
    (a : TeichmullerSpace.{0, 0} R) (r : ℝ)
    (χ : MulAction.stabilizer (MappingClassGroup R) a) :
    letI := TeichmullerSpace.fromQCMetricSpace R hg hgenus (canonicalHandleGroupPresentation g)
    Set.MapsTo (fun b : TeichmullerSpace.{0, 0} R => (χ : MappingClassGroup R) • b)
      (ball a r) (ball a r) := by
  let := TeichmullerSpace.fromQCMetricSpace R hg hgenus (canonicalHandleGroupPresentation g)
  intro b hb
  have hfix : (χ : MappingClassGroup R) • a = a := χ.property
  have hiso := TeichmullerSpace.fromQCDistance_smul R χ.val b a
  change dist (χ.val • b) (χ.val • a) = dist b a at hiso
  rw [hfix] at hiso
  simpa only [mem_ball, hiso] using hb

/-- Every open QC ball maps onto its actual moduli image by an open quotient map. -/
theorem isOpenQuotientMap_originalModuli_ball_image
    (a : TeichmullerSpace.{0, 0} R) (r : ℝ) :
    letI mT := TeichmullerSpace.fromQCMetricSpace R hg hgenus (canonicalHandleGroupPresentation g)
    letI : TopologicalSpace (TeichmullerSpace.{0, 0} R) :=
      mT.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    letI : TopologicalSpace (CompactGenusModuliSpace g) := CompactGenusModuliSpace.qcTopology R hg hgenus
    IsOpenQuotientMap
      (fun b : ball a r =>
        (⟨TeichmullerSpace.toCompactGenusModuli R hgenus b,
          mem_image_of_mem _ b.property⟩ :
          TeichmullerSpace.toCompactGenusModuli R hgenus '' ball a r)) := by
  let mT := TeichmullerSpace.fromQCMetricSpace R hg hgenus (canonicalHandleGroupPresentation g)
  let : MetricSpace (TeichmullerSpace.{0, 0} R) := mT
  let : TopologicalSpace (TeichmullerSpace.{0, 0} R) :=
    mT.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let : TopologicalSpace (CompactGenusModuliSpace g) := CompactGenusModuliSpace.qcTopology R hg hgenus
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨m, b, hb, rfl⟩
    exact ⟨⟨b, hb⟩, rfl⟩
  · exact ((CompactGenusModuliSpace.isQuotientMap_toCompactGenusModuli R hg hgenus).continuous.comp
      continuous_subtype_val).subtype_mk _
  · exact ((isOpenMap_toCompactGenusModuli R hg hgenus).domRestrict isOpen_ball).codRestrict _

end LowDimensionalTopology.Geometry.Teichmuller
