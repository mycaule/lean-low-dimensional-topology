module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.December2026.PencilData

/-! # Removing countably many lines and filling exceptional disk points -/

@[expose] public section
noncomputable section

open Set Function Filter

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.December2026

open AnalyticZeroLines CategorySlices Envelope Collapse

def columnCenter (z : Column) : Point := (z 0 / z 2, z 1 / z 2)

theorem columnCenter_of_multiple {z : Column} (hz : z ≠ 0) {a : Point}
    (hm : ∃ t : ℝ, z = t • lift a) : columnCenter z = a := by
  obtain ⟨t, rfl⟩ := hm
  have ht : t ≠ 0 := by
    intro ht
    exact hz (by rw [ht, zero_smul])
  apply Prod.ext <;> simp [columnCenter, lift, ZeroCurvature.affineLift,
    StraightRestrictions.coords, ht]

theorem countable_pencil_columns {Z : Set Column} (hZ : Z.Countable) (a : Point)
    (hmiss : ∀ z ∈ Z, ¬ ∃ t : ℝ, z = t • lift a) :
    {L : AffineLine | a ∈ line L ∧ ∃ z ∈ Z, incidentForm L z = 0}.Countable := by
  apply (hZ.biUnion fun z hz => (pencil_through_column a z (hmiss z hz)).countable).mono
  rintro L ⟨ha, z, hz, hL⟩
  exact mem_iUnion₂.mpr ⟨z, hz, ha, hL⟩

theorem heavy_outside_countable_lines {U : Set Point} (hU : IsOpen U)
    {E : Set AffineLine} (hE : E.Countable) {L : AffineLine}
    (hn : (line L ∩ U).Nonempty) (hL : L ∉ E) :
    Heavy (U \ ⋃ M ∈ E, line M) L := by
  have hr : (line L ∩ ⋃ M ∈ E, line M).Countable := by
    apply (hE.biUnion fun M hM =>
      (line_inter_subsingleton (L := L) (M := M) (fun h => hL (h.symm ▸ hM))).countable).mono
    rintro x ⟨hx, hrem⟩
    obtain ⟨M, hM, hxM⟩ := mem_iUnion₂.mp hrem
    exact mem_iUnion₂.mpr ⟨M, hM, hx, hxM⟩
  intro hc
  apply line_open_not_countable hU hn
  apply (hc.union hr).mono
  intro x hx
  by_cases he : x ∈ ⋃ M ∈ E, line M
  · exact Or.inr ⟨hx.1, he⟩
  · exact Or.inl ⟨hx.1, hx.2, he⟩

variable {T : Type*} (K : LocalMap T)

theorem point_of_many_certificates {P : Set Matrix3} (hP : P.Countable)
    {a : Point} (ha : a ∈ K.U)
    (hm : ¬ {L : AffineLine | a ∈ line L ∧ ∃ A ∈ P, K.certificate A L}.Countable) :
    ∃ A ∈ P, a ∈ K.agrees A := by
  by_contra! hn
  exact hm (K.countable_unavailable_pencil ha hP hn)

theorem cover_of_countable_exception {P : Set Matrix3} (hP : P.Countable)
    {E : Set Point} (hE : E.Countable)
    (hgen : ∀ a ∈ K.U \ E, ∃ A ∈ P, a ∈ K.agrees A) :
    ∀ a ∈ K.U, ∃ A ∈ P, a ∈ K.agrees A := by
  have hform (L : AffineLine) (hn : (line L ∩ K.U).Nonempty) :
      ∃ A ∈ P, K.certificate A L := by
    have hh : Heavy (K.U \ E) L := by
      intro hc
      apply line_open_not_countable K.openU hn
      apply (hc.union hE).mono
      intro p hp
      by_cases he : p ∈ E
      · exact Or.inr he
      · exact Or.inl ⟨hp.1, hp.2, he⟩
    let : Countable P := hP
    have hcov : K.U \ E ⊆ ⋃ A : P, K.agrees A.1 := by
      intro p hp
      obtain ⟨A, hA, hag⟩ := hgen p hp
      exact mem_iUnion.mpr ⟨⟨A, hA⟩, hag⟩
    obtain ⟨A, hA⟩ := heavy_of_cover hh hcov
    exact ⟨A.1, A.2, K.certificate_of_heavy hA⟩
  intro a ha
  apply point_of_many_certificates K hP ha
  apply uncountable_lines_of_residual_directions (a := a)
  exact Eventually.of_forall fun d =>
    ⟨center_mem_pencilLine a d, hform _ ⟨a, center_mem_pencilLine a d, ha⟩⟩

end LowDimensionalTopology.Geometry.GeodesicRigidity.December2026
