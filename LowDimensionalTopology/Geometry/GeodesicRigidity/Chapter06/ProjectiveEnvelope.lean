module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter06.HeavyCarriers

/-! # Projection at every point from countably many analytic branches (`lem:FH-projective-envelope`) -/

@[expose] public section
noncomputable section

open Set Function Filter

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.Envelope

open AnalyticZeroLines StraightRestrictions CategorySlices ZeroCurvature

variable {S T : Type*} (K : Setting S T)

theorem Setting.bad_centers (X : Set Point) (b : Branch) :
    ∃ E : Set Point, E.Countable ∧ ∀ a ∈ K.U \ E,
      {L : AffineLine | a ∈ line L ∧ Heavy (K.agree X b) L ∧ ¬ ∃ A : Matrix3, b.realizes A}.Countable := by
  classical
  by_cases hproj : ∃ A : Matrix3, b.realizes A
  · refine ⟨∅, countable_empty, fun _ _ => countable_empty.mono ?_⟩
    exact fun _ h => False.elim (h.2.2 hproj)
  by_cases hflat : b.flatImage
  · refine ⟨∅, countable_empty, fun _ _ => (K.countable_flat_heavy (X := X) hflat).mono ?_⟩
    exact fun _ h => h.2.1
  by_cases hr : ∃ x ∈ b.domain, jacobian b.map x ≠ 0
  · have hn : ¬ ∃ A : Matrix3, ∀ x ∈ b.domain, ∃ t : ℝ, t ≠ 0 ∧
          A.val.mulVec (affineLift x) = t • affineLift (b.map x) := by
      rintro ⟨A, hA⟩
      apply hproj
      refine ⟨A, fun x hx => ?_⟩
      simpa only [ActsAt, lift, ContinuousLinearEquiv.symm_apply_apply] using hA x hx
    obtain ⟨E, _, hc, hE⟩ := countable_exceptional_centers (U := coords ⁻¹' K.U)
      b.isOpen b.connected b.analytic hr hn
    refine ⟨coords '' E, hc.image _, ?_⟩
    intro a ha
    have hpre : coords.symm a ∈ (coords ⁻¹' K.U) \ E := by
      refine ⟨?_, fun hz => ha.2 ⟨coords.symm a, hz, coords.apply_symm_apply a⟩⟩
      simpa only [mem_preimage, ContinuousLinearEquiv.apply_symm_apply] using ha.1
    apply (hE _ hpre).mono
    rintro L ⟨hL, hh, _⟩
    obtain ⟨N, I, hi, _, hseg, u, hu, _, _, _⟩ := K.heavy_segment hh
    exact ⟨by simpa only [ContinuousLinearEquiv.apply_symm_apply] using hL,
      Branch.straight_of_nonconstant_segment hi hseg hu⟩
  · refine ⟨∅, countable_empty, fun _ _ => countable_empty.mono ?_⟩
    rintro L ⟨_, hh, _⟩
    have hr0 (x) (hx : x ∈ b.domain) : jacobian b.map x = 0 := by
      by_contra h
      exact hr ⟨x, hx, h⟩
    exact False.elim (K.no_heavy_rank_one hr0 hflat L hh)

theorem Setting.point_of_many_formulas {P : Set Matrix3} (hc : P.Countable) {a : Point} (ha : a ∈ K.U)
    (hm : ¬ {L : AffineLine | a ∈ line L ∧ ∃ A ∈ P, K.formula A L}.Countable) :
    ∃ A ∈ P, a ∈ K.matrixAgree A := by
  classical
  let Y := {y ∈ K.D' | K.π' y = K.F a}
  let Z := ⋃ A ∈ P, pull A '' Y
  have hY : Y.Countable := K.target.fibers (K.F a)
  have hZ : Z.Countable := hc.biUnion fun A _ => hY.image (pull A)
  by_contra hn
  have hmiss (z) (hz : z ∈ Z) : ¬ ∃ t : ℝ, z = t • lift a := by
    obtain ⟨A, hA, y, hy, rfl⟩ := mem_iUnion₂.mp hz
    rintro ⟨t, ht⟩
    exact hn ⟨A, hA, ha, y, hy.1, acts_of_pull_smul ht, hy.2.symm⟩
  apply hm
  refine (hZ.biUnion fun z hz => (pencil_through_column a z (hmiss z hz)).countable).mono ?_
  rintro L ⟨hL, A, hA, M, _, hinc, he⟩
  have hval : K.F a ∈ carrier K.D' K.π' M := by
    rw [← he]
    exact ⟨K.π a, ⟨a, ⟨hL, K.subD ha⟩, rfl⟩, rfl⟩
  obtain ⟨y, hy, hπ⟩ := hval
  have hz : pull A y ∈ Z := mem_iUnion₂.mpr ⟨A, hA, y, ⟨hy.2, hπ⟩, rfl⟩
  exact mem_iUnion₂.mpr ⟨pull A y, hz, hL, (hinc y).mp hy.1⟩

theorem Setting.projective_envelope {ι : Type*} [Countable ι] (b : ι → Branch) {X : Set Point}
    (hres : (Subtype.val : K.U → Point) ⁻¹' X ∈ residual K.U)
    (hcov : K.U ∩ X ⊆ ⋃ i, K.agree X (b i)) :
    ∃ P : Set Matrix3, P.Countable ∧ (∀ A ∈ P, ∃ i, (b i).realizes A) ∧
      ∀ a ∈ K.U, ∃ A ∈ P, ∃ y ∈ K.D', ActsAt A a y ∧ K.F a = K.π' y := by
  classical
  let J := {i : ι | ∃ A : Matrix3, (b i).realizes A}
  let rep (i : J) : Matrix3 := i.2.choose
  let P := range rep
  have hp : P.Countable := countable_range _
  choose E hE hbad using fun i => K.bad_centers X (b i)
  let Eall := ⋃ i, E i
  have hEc : Eall.Countable := countable_iUnion hE
  have hgen (a : Point) (ha : a ∈ K.U \ Eall) : ∃ A ∈ P, a ∈ K.matrixAgree A := by
    apply K.point_of_many_formulas hp ha.1
    let B (i : ι) := {L : AffineLine | a ∈ line L ∧ Heavy (K.agree X (b i)) L ∧ ¬ ∃ A, (b i).realizes A}
    have hbc : (⋃ i, B i).Countable := countable_iUnion fun i =>
      hbad i a ⟨ha.1, fun h => ha.2 (mem_iUnion.mpr ⟨i, h⟩)⟩
    have hbig : ¬ {L : AffineLine | a ∈ line L ∧ Heavy (K.U ∩ X) L}.Countable :=
      uncountable_lines_of_residual_directions ((category_slices K.openU hres ha.1).mono
        fun d hd => ⟨center_mem_pencilLine a d, hd⟩)
    intro hg
    apply hbig
    refine (hg.union hbc).mono ?_
    rintro L ⟨hL, hh⟩
    obtain ⟨i, hi⟩ := heavy_of_cover hh hcov
    by_cases hj : i ∈ J
    · let j : J := ⟨i, hj⟩
      exact Or.inl ⟨hL, rep j, mem_range_self j, K.formula_of_heavy_branch j.2.choose_spec hi⟩
    · exact Or.inr (mem_iUnion.mpr ⟨i, hL, hi, hj⟩)
  have hform (L : AffineLine) (hn : (line L ∩ K.U).Nonempty) : ∃ A ∈ P, K.formula A L := by
    have h : Heavy (K.U \ Eall) L := by
      intro hc
      apply line_open_not_countable K.openU hn
      refine (hc.union hEc).mono ?_
      intro p hp
      by_cases he : p ∈ Eall
      · exact Or.inr he
      · exact Or.inl ⟨hp.1, hp.2, he⟩
    let : Countable P := hp
    have hc : K.U \ Eall ⊆ ⋃ A : P, K.matrixAgree A.1 := by
      intro p hp
      obtain ⟨A, hA, hy⟩ := hgen p hp
      exact mem_iUnion.mpr ⟨⟨A, hA⟩, hy⟩
    obtain ⟨A, hA⟩ := heavy_of_cover h hc
    exact ⟨A.1, A.2, K.formula_of_heavy_matrix hA⟩
  refine ⟨P, hp, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨i.1, i.2.choose_spec⟩
  · intro a ha
    have hbig : ¬ {L : AffineLine | a ∈ line L ∧ ∃ A ∈ P, K.formula A L}.Countable := by
      apply uncountable_lines_of_residual_directions (a := a)
      exact Eventually.of_forall fun d =>
        ⟨center_mem_pencilLine a d, hform _ ⟨a, center_mem_pencilLine a d, ha⟩⟩
    obtain ⟨A, hA, _, y, hy, hxy, he⟩ := K.point_of_many_formulas hp ha hbig
    exact ⟨A, hA, y, hy, hxy, he⟩

end LowDimensionalTopology.Geometry.GeodesicRigidity.Envelope
