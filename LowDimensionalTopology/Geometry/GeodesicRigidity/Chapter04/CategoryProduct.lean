module

public import Mathlib.Topology.Bases
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.GDelta.Basic

/-! # First-category sections of a product (`lem:category-product`) -/

@[expose] public section

open Filter Set TopologicalSpace

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.CategorySlices

variable {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q] [SecondCountableTopology Q]

private theorem residual_sections_of_dense_open {S : Set (P × Q)} (hSo : IsOpen S)
    (hSd : Dense S) : ∀ᶠ p in residual P, Prod.mk p ⁻¹' S ∈ residual Q := by
  let B := countableBasis Q
  have hb : IsTopologicalBasis B := isBasis_countableBasis Q
  have hit (v : Set Q) (hv : v ∈ B) : ∀ᶠ p in residual P, ∃ q ∈ v, (p, q) ∈ S := by
    have hvne : v.Nonempty := nonempty_iff_ne_empty.mpr <| by
      rintro rfl
      exact empty_notMem_countableBasis Q hv
    let D := S ∩ (Prod.snd ⁻¹' v)
    have ho : IsOpen (Prod.fst '' D) := isOpenMap_fst _
      (hSo.inter ((hb.isOpen hv).preimage continuous_snd))
    have hd : Dense (Prod.fst '' D) := by
      apply dense_iff_inter_open.mpr
      intro O hO hne
      obtain ⟨⟨p, q⟩, hpq, hS⟩ := hSd.inter_open_nonempty (O ×ˢ v)
        (hO.prod (hb.isOpen hv)) (hne.prod hvne)
      exact ⟨p, hpq.1, (p, q), ⟨hS, hpq.2⟩, rfl⟩
    filter_upwards [residual_of_dense_open ho hd] with p hp
    obtain ⟨⟨p', q⟩, hh, he⟩ := hp
    change p' = p at he
    subst p'
    exact ⟨q, hh.2, hh.1⟩
  have h : ∀ᶠ p in residual P, ∀ v ∈ B, ∃ q ∈ v, (p, q) ∈ S :=
    (eventually_countable_ball (countable_countableBasis Q)).mpr hit
  filter_upwards [h] with p hp
  refine residual_of_dense_open (hSo.preimage (continuous_const.prodMk continuous_id)) ?_
  exact hb.dense_iff.mpr fun v hv _ => hp v hv

theorem residual_sections {S : Set (P × Q)} (hS : S ∈ residual (P × Q)) :
    ∀ᶠ p in residual P, Prod.mk p ⁻¹' S ∈ residual Q := by
  obtain ⟨C, ho, hd, hC, hsub⟩ := mem_residual_iff.mp hS
  have h : ∀ᶠ p in residual P, ∀ T ∈ C, Prod.mk p ⁻¹' T ∈ residual Q :=
    (eventually_countable_ball hC).mpr fun T hT => residual_sections_of_dense_open (ho T hT) (hd T hT)
  filter_upwards [h] with p hp
  have hq : ∀ᶠ q in residual Q, ∀ T ∈ C, (p, q) ∈ T := (eventually_countable_ball hC).mpr hp
  exact hq.mono fun q hq => hsub (mem_sInter.mpr hq)

theorem meagre_sections {E : Set (P × Q)} (hE : IsMeagre E) :
    ∀ᶠ p in residual P, IsMeagre (Prod.mk p ⁻¹' E) := by
  simpa only [IsMeagre, preimage_compl] using (residual_sections (S := Eᶜ) hE)

end LowDimensionalTopology.Geometry.GeodesicRigidity.CategorySlices
