module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter07.ProjectiveCollapse
public import LowDimensionalTopology.Geometry.GeodesicRigidity.December2026.CoincidenceLines

/-! # From a countable projective cover to a single projectivity -/

@[expose] public section
noncomputable section

open Function Set Filter
open scoped Topology

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.December2026

open AnalyticZeroLines CategorySlices Envelope Collapse

/-- Outside the coincidence lines, the Baire incidence argument identifies
one label. At any remaining point every line of its pencil, except for
countably many, has uncountably many points with that label. -/
theorem single_projectivity {T : Type*} (K : LocalMap T)
    {P : Set Matrix3} (hP : P.Countable)
    (hcover : ∀ x ∈ K.U, ∃ A ∈ P, ∃ y ∈ K.D, ActsAt A x y ∧ K.F x = K.π y) :
    ∃ A : Matrix3, ∀ x ∈ K.U, ∃ y ∈ K.D, ActsAt A x y ∧ K.F x = K.π y := by
  by_cases hn : K.U.Nonempty
  · obtain ⟨E, hE, hreg⟩ := regular_off_lines K hP
    let Z := ⋃ L ∈ E, line L
    have hz : IsMeagre Z := isMeagre_biUnion hE fun L _ => meagre_line L
    obtain ⟨a, ha, hza⟩ := (dense_of_mem_residual (show Zᶜ ∈ residual Point from hz)).inter_open_nonempty
      K.U K.openU hn
    obtain ⟨A, hA, hag⟩ := hcover a ha
    have hc : K.U ⊆ ⋃ B ∈ P, K.agrees B := by
      intro b hb
      obtain ⟨B, hB, hbg⟩ := hcover b hb
      exact mem_iUnion₂.mpr ⟨B, hB, hb, hbg⟩
    have hgood : K.U \ Z ⊆ K.agrees A := by
      rintro b ⟨hb, hzb⟩
      obtain ⟨B, hB, hbg⟩ := hcover b hb
      rw [K.single_generic_label hP hc (hreg a hza) (hreg b hzb) hA hB ⟨ha, hag⟩ ⟨hb, hbg⟩]
      exact ⟨hb, hbg⟩
    refine ⟨A, fun x hx => ?_⟩
    suffices x ∈ K.agrees A from this.2
    by_contra hxA
    have hsmall := K.countable_unavailable_pencil hx (countable_singleton A)
      (fun B hB => (mem_singleton_iff.mp hB).symm ▸ hxA)
    have hall : {L : AffineLine | x ∈ line L}.Countable := by
      refine (hE.union hsmall).mono ?_
      intro L hL
      by_cases he : L ∈ E
      · exact Or.inl he
      have hh := heavy_outside_countable_lines K.openU hE ⟨x, hL, hx⟩ he
      have hg : Heavy (K.agrees A) L :=
        fun h => hh (h.mono (inter_subset_inter_right (line L) hgood))
      exact Or.inr ⟨hL, A, rfl, K.certificate_of_heavy hg⟩
    exact uncountable_lines_of_residual_directions (a := x) (S := {L : AffineLine | x ∈ line L})
      (Eventually.of_forall fun d => center_mem_pencilLine x d) hall
  exact ⟨1, fun x hx => (hn ⟨x, hx⟩).elim⟩

end LowDimensionalTopology.Geometry.GeodesicRigidity.December2026
