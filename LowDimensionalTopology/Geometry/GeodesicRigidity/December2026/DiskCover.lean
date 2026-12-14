module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.December2026.DiskBranches

/-! # From countably many two-pencil branches to a projective disk cover -/

@[expose] public section
noncomputable section

open Set Function Filter
open scoped Matrix

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.December2026

open AnalyticZeroLines CategorySlices Envelope Collapse

theorem disk_projective_cover {T ι : Type*} [Countable ι] (K : LocalMap T)
    (N M : ι → Column →ₗ[ℝ] Column) (hd : ∀ i, PencilDichotomy (N i) (M i))
    {E : Set AffineLine} (hE : E.Countable)
    (hcov : ∀ x ∈ K.U, x ∉ ⋃ L ∈ E, line L →
      ∃ i, ∃ y ∈ K.D, Proportional (N i (lift x) ⨯₃ M i (lift x)) (lift y) ∧ K.F x = K.π y) :
    ∃ P : Set Matrix3, P.Countable ∧
      ∀ x ∈ K.U, ∃ A ∈ P, ∃ y ∈ K.D, ActsAt A x y ∧ K.F x = K.π y := by
  classical
  let J := {i : ι | PencilProjective (N i) (M i)}
  let rep (i : J) : Matrix3 := i.2.choose
  let P := range rep
  have hP : P.Countable := countable_range _
  choose Z hZ hn hbad using fun i => pencil_exceptional_columns K (hd i)
  let Zall := ⋃ i, Z i
  have hZa : Zall.Countable := countable_iUnion fun i => (hZ i).countable
  have hnz (z : Column) (hz : z ∈ Zall) : z ≠ 0 := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    exact hn i z hi
  let B := columnCenter '' Zall
  have hB : B.Countable := hZa.image columnCenter
  have hraw : K.U \ ⋃ L ∈ E, line L ⊆ ⋃ i, pencilAgreement K (N i) (M i) := by
    intro x hx
    obtain ⟨i, y, hy, hxy, hF⟩ := hcov x hx.1 hx.2
    exact mem_iUnion.mpr ⟨i, hx.1, y, hy, hxy, hF⟩
  have hgen (a : Point) (ha : a ∈ K.U \ B) : ∃ A ∈ P, a ∈ K.agrees A := by
    have hmiss (z : Column) (hz : z ∈ Zall) : ¬ ∃ t : ℝ, z = t • lift a := by
      intro hm
      exact ha.2 ⟨z, hz, columnCenter_of_multiple (hnz z hz) hm⟩
    let bad := {L : AffineLine | a ∈ line L ∧ ∃ z ∈ Zall, incidentForm L z = 0}
    have hb : bad.Countable := countable_pencil_columns hZa a hmiss
    apply point_of_many_certificates K hP ha.1
    intro hcert
    have hfull : {L : AffineLine | a ∈ line L}.Countable := by
      apply ((hE.union hb).union hcert).mono
      intro L hL
      by_cases hLE : L ∈ E
      · exact Or.inl (Or.inl hLE)
      by_cases hLB : L ∈ bad
      · exact Or.inl (Or.inr hLB)
      have hh := heavy_outside_countable_lines K.openU hE ⟨a, hL, ha.1⟩ hLE
      obtain ⟨i, hi⟩ := heavy_of_cover hh hraw
      have hj : i ∈ J := by
        rcases hbad i L hi with hp | ⟨z, hz, hinc⟩
        · exact hp
        · exact False.elim (hLB ⟨hL, z, mem_iUnion.mpr ⟨i, hz⟩, hinc⟩)
      let j : J := ⟨i, hj⟩
      have hsub : pencilAgreement K (N i) (M i) ⊆ K.agrees (rep j) :=
        pencil_agreement_subset K j.2.choose_spec
      have hag : Heavy (K.agrees (rep j)) L :=
        fun hc => hi (hc.mono (inter_subset_inter_right (line L) hsub))
      exact Or.inr ⟨hL, rep j, mem_range_self j, K.certificate_of_heavy hag⟩
    apply uncountable_lines_of_residual_directions (a := a) (S := {L : AffineLine | a ∈ line L})
      (Eventually.of_forall fun d => center_mem_pencilLine a d) hfull
  refine ⟨P, hP, fun x hx => ?_⟩
  obtain ⟨A, hA, hag⟩ := cover_of_countable_exception K hP hB hgen x hx
  exact ⟨A, hA, hag.2⟩

end LowDimensionalTopology.Geometry.GeodesicRigidity.December2026
