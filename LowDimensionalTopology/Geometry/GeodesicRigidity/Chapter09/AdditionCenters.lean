module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter09.ArithmeticCoordinates
public import Mathlib.Topology.Algebra.Module.Cardinality

@[expose] public section
noncomputable section

open Set Metric Matrix
open scoped UpperHalfPlane MatrixGroups

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.ArcReturn

open Hyperbolic Surfaces

private theorem avoiding_on_open {I : Set ℝ} (ho : IsOpen I) (hn : I.Nonempty) {A : Set I}
    (ha : A.Countable) : ∃ t : I, t ∉ A := by
  obtain ⟨t, ht, he⟩ := ((ha.image Subtype.val).dense_compl ℝ).inter_open_nonempty I ho hn
  exact ⟨⟨t, ht⟩, fun h => he ⟨⟨t, ht⟩, h, rfl⟩⟩

private theorem distinct_on_open {I : Set ℝ} (ho : IsOpen I) (hn : I.Nonempty) :
    ∃ x ∈ I, ∃ y ∈ I, x ≠ y := by
  obtain ⟨x, hx⟩ := hn
  obtain ⟨y, hy, hne⟩ := ((countable_singleton x).dense_compl ℝ).inter_open_nonempty I ho ⟨x, hx⟩
  exact ⟨x, hx, y, hy, fun h => hne h.symm⟩

variable {X : Type*} [TopologicalSpace X] {R : RiemannSurface X}

private theorem countable_incident_levels (S : HyperbolicSurfaceModel R) {I : Type*}
    (L : I → HalfPlaneLine) (hi : Function.Injective L) (o : ℍ) (ho : ∀ i, o ∈ (L i).carrier)
    (p : X) (hp : p ≠ S.halfPlaneCover o) :
    {i | p ∈ projectedCarrier S.halfPlaneCover (L i)}.Countable := by
  classical
  let B := {i | p ∈ projectedCarrier S.halfPlaneCover (L i)}
  choose w hw hπ using fun i : B =>
    (show ∃ w ∈ (L i).carrier, S.halfPlaneCover w = p from i.property)
  let F := S.halfPlaneCover ⁻¹' {p}
  let f : B → F := fun i => ⟨w i, hπ i⟩
  have inj : Function.Injective f := by
    intro i j h
    have he : w i = w j := congrArg Subtype.val h
    by_contra hn
    have hL : L i ≠ L j := hi.ne (fun h' => hn (Subtype.ext h'))
    have hwo : w i = o := HalfPlaneLine.inter_subsingleton hL
      ⟨hw i, he.symm ▸ hw j⟩ ⟨ho i, ho j⟩
    exact hp ((hπ i).symm.trans (congrArg S.halfPlaneCover hwo))
  let := S.halfPlaneDeckGroup_countable
  let : Countable F := (projectionFiber_countable S.halfPlaneCover_eq_iff_exists_deck p).to_subtype
  let : Countable B := inj.countable
  exact Set.to_countable B

theorem addition_rectangle (E : Plane ≃L[ℝ] Plane) {D : Set ℂ} (hD : IsOpen D)
    {J : Set ℝ} (hJ : IsOpen J) (h1 : (1 : ℝ) ∈ J)
    (h : E (base (param 1)) ∈ finiteOver D) :
    ∃ U V : Set ℝ, IsOpen U ∧ IsOpen V ∧ 1 ∈ U ∧ 0 ∈ V ∧ U ⊆ J ∧
      ∀ x ∈ U, ∀ y ∈ V, arithmeticColumn E x y ∈ finiteOver D := by
  have hc : Continuous fun p : ℝ × ℝ => arithmeticColumn E p.1 p.2 := by
    apply E.continuous.comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst
    · exact continuous_const
    · exact continuous_snd
  have hpre := ((isOpen_finiteOver hD).preimage hc).mem_nhds (x := ((1, 0) : ℝ × ℝ))
    (show arithmeticColumn E 1 0 ∈ finiteOver D from h)
  obtain ⟨U,V,hU,hu,hV,hv,hUV⟩ := mem_nhds_prod_iff'.mp hpre
  exact ⟨U ∩ J,V,hU.inter hJ,hV,⟨hu,h1⟩,hv,inter_subset_right,
    fun x hx y hy => @hUV (x, y) ⟨hx.1, hy⟩⟩

theorem choose_addition_centers (S : HyperbolicSurfaceModel R) (E : Plane ≃L[ℝ] Plane)
    (L : HalfPlaneLine) {D : Set ℂ} (hD : D ⊆ ball 0 1)
    (hπ : InjOn S.halfPlaneCover (halfPlaneKleinCoordinate ⁻¹' D))
    (ho : E (base ![1,0]) ∈ finiteOver D) {U V : Set ℝ} (hU : IsOpen U) (hV : IsOpen V)
    (hu : U.Nonempty) (hv : (0 : ℝ) ∈ V)
    (hrect : ∀ x ∈ U, ∀ y ∈ V, arithmeticColumn E x y ∈ finiteOver D) :
    ∃ x ∈ U, ∃ n ∈ V, ∃ m ∈ V, n ≠ 0 ∧ m ≠ 0 ∧ m ≠ n ∧ ∃ N K : HalfPlaneLine,
      IsLevelLine E true n N ∧ IsLevelLine E true m K ∧
      projectedCarrier S.halfPlaneCover N ≠ projectedCarrier S.halfPlaneCover L ∧
      projectedCarrier S.halfPlaneCover K ≠ projectedCarrier S.halfPlaneCover L ∧
      projectedCarrier S.halfPlaneCover K ≠ projectedCarrier S.halfPlaneCover N ∧
      S.halfPlaneCover (arithmeticPoint E x m) ∉
        projectedCarrier S.halfPlaneCover L ∪ projectedCarrier S.halfPlaneCover N ∧
      S.halfPlaneCover (arithmeticPoint E x n) ∉
        projectedCarrier S.halfPlaneCover L ∪ projectedCarrier S.halfPlaneCover K := by
  classical
  let C := projectedCarrier S.halfPlaneCover
  obtain ⟨x₁,hx₁,x₂,hx₂,hx⟩ := distinct_on_open hU hu
  obtain ⟨y₁,hy₁,y₂,hy₂,hy⟩ := distinct_on_open hV ⟨0,hv⟩
  choose vert hvert using fun x : U => exists_vertical_line E hD hy
    (hrect x x.property y₁ hy₁) (hrect x x.property y₂ hy₂)
  choose horiz hhoriz using fun y : V => exists_horizontal_line E hD hx
    (hrect x₁ hx₁ y y.property) (hrect x₂ hx₂ y y.property)
  have hvi : Function.Injective vert := by
    intro x x' he
    have hw := hrect x x.property y₁ hy₁
    have hp := (levelLine_at E hD (hvert x) hw).mpr rfl
    rw [he] at hp
    exact Subtype.ext ((levelLine_at E hD (hvert x') hw).mp hp)
  have hhi : Function.Injective horiz := by
    intro y y' he
    have hw := hrect x₁ hx₁ y y.property
    have hp := (levelLine_at E hD (hhoriz y) hw).mpr rfl
    rw [he] at hp
    exact Subtype.ext ((levelLine_at E hD (hhoriz y') hw).mp hp)
  obtain ⟨x, hxL⟩ := avoiding_on_open hU hu ((countable_native_lifts S L).preimage hvi)
  let H := vert x
  let p := fun y : V => arithmeticPoint E x y
  let s := fun y : V => S.halfPlaneCover (p y)
  have inh (y : V) : s y ∈ C H := mem_image_of_mem S.halfPlaneCover
    ((levelLine_at E hD (hvert x) (hrect x x.property y y.property)).mpr rfl)
  have hdisk (y : V) : halfPlaneKleinCoordinate (p y) ∈ D := by
    rw [show halfPlaneKleinCoordinate (p y) = affinePoint (arithmeticColumn E x y) from
      nativePoint_klein hD (hrect x x.property y y.property)]
    exact (hrect x x.property y y.property).2
  have hs : Function.Injective s := by
    intro y y' he
    exact Subtype.ext (arithmeticPoint_inj E hD (hrect x x.property y y.property)
      (hrect x x.property y' y'.property) (hπ (hdisk y) (hdisk y') he)).2
  have hit (A : HalfPlaneLine) (hA : C H ≠ C A) : {y : V | s y ∈ C A}.Countable := by
    apply ((model_projectedCarrier_inter_countable_of_ne S H A hA).preimage hs).mono
    exact fun y h => ⟨inh y,h⟩
  let same := fun A : HalfPlaneLine => {y : V | C (horiz y) = C A}
  have eqc (A : HalfPlaneLine) : (same A).Countable := (countable_native_lifts S A).preimage hhi
  let zero := {y : V | (y : ℝ) = 0}
  have hz : zero.Countable := (countable_singleton (0 : ℝ)).preimage Subtype.val_injective
  have hVL : C H ≠ C L := hxL
  obtain ⟨n, hnb⟩ := avoiding_on_open hV ⟨0,hv⟩
    (((hz.union (eqc L)).union (eqc H)).union (hit L hVL))
  have hn0 : (n : ℝ) ≠ 0 := fun he => hnb (Or.inl (Or.inl (Or.inl he)))
  have hnL : C (horiz n) ≠ C L := fun he => hnb (Or.inl (Or.inl (Or.inr he)))
  have hnH : C (horiz n) ≠ C H := fun he => hnb (Or.inl (Or.inr he))
  have hnpt : s n ∉ C L := fun he => hnb (Or.inr he)
  let o := nativePoint (E (base ![1,0]))
  have hod : halfPlaneKleinCoordinate o ∈ D := (nativePoint_klein hD ho).symm ▸ ho.2
  have hno : s n ≠ S.halfPlaneCover o := fun he => arithmetic_infty_ne E hD ho
    (hrect x x.property n n.property) (hπ hod (hdisk n) he.symm)
  have hthrough : {y : V | s n ∈ C (horiz y)}.Countable :=
    countable_incident_levels S horiz hhi o (fun y => horizontal_infty E hD ho (hhoriz y)) (s n) hno
  obtain ⟨m, hmb⟩ := avoiding_on_open hV ⟨0,hv⟩
    (((hz.union (eqc L)).union (eqc (horiz n))).union
      (((hit L hVL).union (hit (horiz n) hnH.symm)).union hthrough))
  have hm0 : (m : ℝ) ≠ 0 := fun he => hmb (Or.inl (Or.inl (Or.inl he)))
  have hmL : C (horiz m) ≠ C L := fun he => hmb (Or.inl (Or.inl (Or.inr he)))
  have hmN : C (horiz m) ≠ C (horiz n) := fun he => hmb (Or.inl (Or.inr he))
  have hmn : (m : ℝ) ≠ n := fun he => hmN (congrArg (C ∘ horiz) (Subtype.ext he))
  have hcam : s n ∉ C (horiz m) := fun he => hmb (Or.inr (Or.inr he))
  refine ⟨x, x.property, n, n.property, m, m.property, hn0, hm0, hmn, horiz n, horiz m,
    hhoriz n, hhoriz m, hnL, hmL, hmN, ?_, ?_⟩
  · exact fun h => hmb (Or.inr (Or.inl h))
  · exact fun h => h.elim hnpt hcam

end LowDimensionalTopology.Geometry.GeodesicRigidity.ArcReturn
