module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter07.CollapsePencils

/-! # Collapse of a pointwise projective cover (`lem:FH-projective-collapse`) -/

@[expose] public section
noncomputable section

open Set Function Filter

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.Collapse

open AnalyticZeroLines CategorySlices Envelope

private theorem join_exists (a p : Point) : ∃ L : AffineLine, a ∈ line L ∧ p ∈ line L := by
  by_cases h : p.1 = a.1
  · exact ⟨.inl a.1, ⟨a.2, Prod.ext rfl rfl⟩, ⟨p.2, Prod.ext h.symm rfl⟩⟩
  · let m := (p.2-a.2)/(p.1-a.1)
    have hm : m * (p.1-a.1) = p.2-a.2 := div_mul_cancel₀ _ (sub_ne_zero.mpr h)
    refine ⟨.inr (m,a.2-m*a.1), ⟨a.1, Prod.ext rfl ?_⟩, ⟨p.1, Prod.ext rfl ?_⟩⟩
    · change m*a.1+(a.2-m*a.1) = a.2
      ring
    · change m*p.1+(a.2-m*a.1) = p.2
      linear_combination hm

variable {T : Type*} (K : LocalMap T)

private theorem incidence_from_carrier {a p : Point} {A C : Matrix3} {L : AffineLine}
    (ha : a ∈ line L) (hp : p ∈ line L) (hC : p ∈ K.agrees C) (hh : Heavy (K.agrees A) L) :
    ∃ G ∈ K.deck.matrices, incidence a p (imageColumn ((G*A)⁻¹*C) p) = 0 := by
  obtain ⟨hpU, w, hw, hcw, hF⟩ := hC
  obtain ⟨v, hv, hπ, hinc⟩ := K.certificate_of_heavy hh p ⟨hpU,hp⟩
  obtain ⟨G, hG, hGw⟩ := K.deck.orbit v hv w hw (hπ.trans hF)
  have he := Proportional.mulVec (G*A)⁻¹ (Proportional.trans hcw (Proportional.symm hGw))
  have hs : Proportional (imageColumn ((G*A)⁻¹*C) p) (pull A v) := by
    change Proportional (((G*A)⁻¹*C).val.mulVec (lift p)) (A⁻¹.val.mulVec (lift v))
    change Proportional ((G*A)⁻¹.val.mulVec (C.val.mulVec (lift p)))
      ((G*A)⁻¹.val.mulVec (G.val.mulVec (lift v))) at he
    simpa only [column_mul, mul_inv_rev, column_cancel_left] using he
  obtain ⟨s, _, hs⟩ := hs
  refine ⟨G, hG, incidence_zero_of_on_line ha hp ?_⟩
  rw [hs, map_smul, hinc, smul_zero]

theorem LocalMap.single_generic_label {P : Set Matrix3} (hP : P.Countable)
    (hcover : K.U ⊆ ⋃ A ∈ P, K.agrees A) {a b : Point} (hra : K.regular P a) (hrb : K.regular P b)
    {A B : Matrix3} (hA : A ∈ P) (hB : B ∈ P) (ha : a ∈ K.agrees A) (hb : b ∈ K.agrees B) :
    K.agrees A = K.agrees B := by
  classical
  by_contra hne
  let badA := {L : AffineLine | a ∈ line L ∧ ¬ Heavy (K.agrees A) L}
  let badB := {L : AffineLine | b ∈ line L ∧ ¬ Heavy (K.agrees B) L}
  have hba : badA.Countable := K.countable_light_lines hP hcover hA ha hra
  have hbb : badB.Countable := K.countable_light_lines hP hcover hB hb hrb
  let E := (⋃ L ∈ badA, line L) ∪ (⋃ L ∈ badB, line L)
  have hE : IsMeagre E := (isMeagre_biUnion hba (fun L _ => meagre_line L)).union
    (isMeagre_biUnion hbb (fun L _ => meagre_line L))
  let : Countable P := hP
  let : Countable K.deck.matrices := K.deck.countable
  let Z (j : P × K.deck.matrices × K.deck.matrices) := {p : Point |
    incidence a p (imageColumn ((j.2.1.1*A)⁻¹*j.1.1) p) = 0 ∧
    incidence b p (imageColumn ((j.2.2.1*B)⁻¹*j.1.1) p) = 0}
  have hz (j) : IsMeagre (Z j) := by
    let C := j.1.1
    let G := j.2.1.1
    let H := j.2.2.1
    by_cases hx : ∀ p, incidence a p (imageColumn ((G*A)⁻¹*C) p) = 0
    · have hcA : K.agrees C = K.agrees A := K.equal_agreement j.2.1.2
        (hra C j.1.2 A hA G j.2.1.2 (coincidence_of_full_pencil hx))
      have hy : ¬ ∀ p, incidence b p (imageColumn ((H*B)⁻¹*C) p) = 0 := by
        intro hy
        have hcB : K.agrees C = K.agrees B := K.equal_agreement j.2.2.2
          (hrb C j.1.2 B hB H j.2.2.2 (coincidence_of_full_pencil hy))
        exact hne (hcA.symm.trans hcB)
      exact (meagre_analytic_zeros (analytic_incidence b _) hy).mono fun _ h => h.2
    · exact (meagre_analytic_zeros (analytic_incidence a _) hx).mono fun _ h => h.1
  apply not_isMeagre_of_isOpen K.openU ⟨a,ha.1⟩
  refine (hE.union (isMeagre_iUnion hz)).mono ?_
  intro p hp
  by_cases he : p ∈ E
  · exact Or.inl he
  obtain ⟨L, hal, hpl⟩ := join_exists a p
  obtain ⟨M, hbm, hpm⟩ := join_exists b p
  have hL : Heavy (K.agrees A) L := by
    by_contra hh
    exact he (Or.inl (mem_iUnion₂.mpr ⟨L,⟨hal,hh⟩,hpl⟩))
  have hM : Heavy (K.agrees B) M := by
    by_contra hh
    exact he (Or.inr (mem_iUnion₂.mpr ⟨M,⟨hbm,hh⟩,hpm⟩))
  obtain ⟨C, hC, hcp⟩ := mem_iUnion₂.mp (hcover hp)
  obtain ⟨G, hG, hg⟩ := incidence_from_carrier K hal hpl hcp hL
  obtain ⟨H, hH, hh⟩ := incidence_from_carrier K hbm hpm hcp hM
  exact Or.inr (mem_iUnion.mpr ⟨(⟨C,hC⟩,⟨G,hG⟩,⟨H,hH⟩), hg, hh⟩)

theorem LocalMap.projective_collapse {P : Set Matrix3} (hP : P.Countable) (hn : K.U.Nonempty)
    (hcover : K.U ⊆ ⋃ A ∈ P, K.agrees A) : ∃ A ∈ P, K.U ⊆ K.agrees A := by
  let R := {a : Point | K.regular P a}
  have hr : R ∈ residual Point := K.residual_regular hP
  obtain ⟨p, hpU, hpr⟩ := (dense_of_mem_residual hr).inter_open_nonempty K.U K.openU hn
  obtain ⟨A, hA, hpa⟩ := mem_iUnion₂.mp (hcover hpU)
  have hgeneric : K.U ∩ R ⊆ K.agrees A := by
    rintro b ⟨hb, hbr⟩
    obtain ⟨B, hB, hbb⟩ := mem_iUnion₂.mp (hcover hb)
    rw [K.single_generic_label hP hcover hpr hbr hA hB hpa hbb]
    exact hbb
  have hrelative : (Subtype.val : K.U → Point) ⁻¹' R ∈ residual K.U :=
    (tendsto_residual_of_isOpenMap (f := (Subtype.val : K.U → Point))
      continuous_subtype_val K.openU.isOpenMap_subtype_val).eventually hr
  refine ⟨A, hA, ?_⟩
  intro a ha
  by_contra hna
  have hsmall := K.countable_unavailable_pencil ha (countable_singleton A)
    (fun B hB => (mem_singleton_iff.mp hB).symm ▸ hna)
  have hlarge : ¬ {L : AffineLine | a ∈ line L ∧ ∃ B ∈ ({A} : Set Matrix3), K.certificate B L}.Countable := by
    apply uncountable_lines_of_residual_directions (a := a)
    filter_upwards [category_slices K.openU hrelative ha] with d h
    refine ⟨center_mem_pencilLine a d, A, rfl, K.certificate_of_heavy ?_⟩
    exact fun hc => h (hc.mono (inter_subset_inter_right (line (pencilLine a d)) hgeneric))
  exact hlarge hsmall

theorem LocalMap.exists_single_projectivity {P : Set Matrix3} (hP : P.Countable)
    (hcover : K.U ⊆ ⋃ A ∈ P, K.agrees A) :
    ∃ A : Matrix3, ∀ a ∈ K.U, ∃ y ∈ K.D, ActsAt A a y ∧ K.F a = K.π y := by
  by_cases hn : K.U.Nonempty
  · obtain ⟨A, _, ha⟩ := K.projective_collapse hP hn hcover
    exact ⟨A, fun _ h => (ha h).2⟩
  · exact ⟨1, fun a h => False.elim (hn ⟨a,h⟩)⟩

end LowDimensionalTopology.Geometry.GeodesicRigidity.Collapse
