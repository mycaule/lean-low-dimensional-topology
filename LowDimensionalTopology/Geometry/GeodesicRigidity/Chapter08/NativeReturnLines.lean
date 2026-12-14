module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter02.ModelCarriers
public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter03.ProjectiveChordCrossRatio
public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter08.ReturnNeighborhood
public import Mathlib.Topology.Algebra.Module.Cardinality

@[expose] public section

open Set Metric Filter
open scoped UpperHalfPlane Topology

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.ArcReturn

open Hyperbolic Surfaces

noncomputable section

theorem column_eq_smul_affinePoint (v : Plane) (hv : v 2 ≠ 0) :
    v = v 2 • complexAffineLift (affinePoint v) := by
  funext i
  fin_cases i
  · change v 0 = v 2 * (v 0 / v 2)
    rw [mul_comm (v 2), div_mul_cancel₀ _ hv]
  · change v 1 = v 2 * (v 1 / v 2)
    rw [mul_comm (v 2), div_mul_cancel₀ _ hv]
  · change v 2 = v 2 * 1
    rw [mul_one]

def affineForm (a : ℂ) (r : ℝ) : Plane →ₗ[ℝ] ℝ :=
  a.re • LinearMap.proj 0 + a.im • LinearMap.proj 1 - r • LinearMap.proj 2

theorem affineForm_column (a x : ℂ) (r : ℝ) :
    affineForm a r (complexAffineLift x) = inner ℝ a x - r := by
  simp [affineForm, complexAffineLift, Complex.inner, Complex.mul_re]
  ring

private theorem affineForm_ne {a : ℂ} (ha : a ≠ 0) (r : ℝ) : affineForm a r ≠ 0 := by
  intro h
  apply ha
  apply Complex.ext
  · simpa [affineForm] using LinearMap.congr_fun h (![1, 0, 0] : Plane)
  · simpa [affineForm] using LinearMap.congr_fun h (![0, 1, 0] : Plane)

private theorem linear_on_side (c : Plane →ₗ[ℝ] ℝ) (i : Fin 2) (k : ℝ) (u : Line) :
    c (sideLift i k u) =
      u 0 * c (sideLift i k ![1, 0]) + u 1 * c (sideLift i k ![0, 1]) := by
  have he : sideLift i k u = u 0 • sideLift i k ![1, 0] + u 1 • sideLift i k ![0, 1] := by
    funext j
    fin_cases i <;> fin_cases j <;> simp [sideLift] <;> ring
  rw [he, map_add, map_smul, map_smul]
  rfl

private theorem split_side (i : Fin 2) (k : ℝ) (v : Plane) :
    v = sideLift i k ![v 0, v 1] + side i k v • vertex := by
  funext j
  fin_cases i <;> fin_cases j <;> simp [sideLift, side, height, vertex]

private theorem proportional_to_side {c : Plane →ₗ[ℝ] ℝ} (hc : c ≠ 0) (i : Fin 2) (k : ℝ)
    {s t : ℝ} (hst : s ≠ t) (hs : c (sideLift i k (param s)) = 0)
    (ht : c (sideLift i k (param t)) = 0) :
    c vertex ≠ 0 ∧ ∀ v, c v = side i k v * c vertex := by
  rw [linear_on_side] at hs ht
  dsimp [param] at hs ht
  have hmul : (s - t) * c (sideLift i k ![1, 0]) = 0 := by linear_combination hs - ht
  have h₀ := (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hst)
  have h₁ : c (sideLift i k ![0, 1]) = 0 := by simpa only [h₀, mul_zero, one_mul, zero_add] using hs
  have he (v : Plane) : c v = side i k v * c vertex := by
    conv_lhs => rw [split_side i k v, map_add, linear_on_side, map_smul, h₀, h₁]
    simp
  refine ⟨?_, he⟩
  intro hz
  apply hc
  apply LinearMap.ext
  intro v
  simpa only [hz, mul_zero, LinearMap.zero_apply] using he v

theorem native_side_line (E : Plane ≃L[ℝ] Plane) (i : Fin 2) (k : ℝ)
    {s t : ℝ} (hst : s ≠ t)
    (hs : E (sideLift i k (param s)) ∈ finiteOver (ball 0 1))
    (ht : E (sideLift i k (param t)) ∈ finiteOver (ball 0 1)) :
    ∃ L : HalfPlaneLine, ∀ z : ℍ, z ∈ L.carrier ↔
      side i k (E.symm (complexAffineLift (halfPlaneKleinCoordinate z))) = 0 := by
  let V := fun x => sideLift i k (param x)
  have liftAt (x : ℝ) (hx : E (V x) ∈ finiteOver (ball 0 1)) :
      ∃ z : ℍ, E (V x) = (E (V x)) 2 • complexAffineLift (halfPlaneKleinCoordinate z) := by
    have hx' := hx.2
    rw [← range_halfPlaneKleinCoordinate] at hx'
    obtain ⟨z, he⟩ := hx'
    refine ⟨z, ?_⟩
    rw [he]
    exact column_eq_smul_affinePoint (E (V x)) hx.1
  obtain ⟨z, hz⟩ := liftAt s hs
  obtain ⟨w, hw⟩ := liftAt t ht
  have hzw : z ≠ w := by
    intro hzw
    subst w
    have h : (E (V t)) 2 • V s = (E (V s)) 2 • V t := by
      apply E.injective
      rw [map_smul, map_smul]
      calc
        _ = (E (V t)) 2 • ((E (V s)) 2 • complexAffineLift (halfPlaneKleinCoordinate z)) :=
          congrArg ((E (V t)) 2 • ·) hz
        _ = (E (V s)) 2 • ((E (V t)) 2 • complexAffineLift (halfPlaneKleinCoordinate z)) :=
          smul_comm _ _ _
        _ = _ := congrArg ((E (V s)) 2 • ·) hw.symm
    have hden : (E (V t)) 2 = (E (V s)) 2 := by
      have h' := congrFun h (1 : Fin 3)
      change (E (V t)) 2 * 1 = (E (V s)) 2 * 1 at h'
      simpa only [mul_one] using h'
    rw [hden] at h
    exact hst (congrFun (smul_right_injective Plane hs.1 h) 0)
  obtain ⟨L, hzL, hwL⟩ := exists_halfPlaneLine_through z w hzw
  obtain ⟨a, r, ha, hL⟩ := L.klein_affine_equation
  let c := (affineForm a r).comp E.toLinearMap
  have hc : c ≠ 0 := by
    intro h
    apply affineForm_ne ha r
    apply LinearMap.ext
    intro v
    have he := LinearMap.congr_fun h (E.symm v)
    simpa [c] using he
  have hmem (y : ℍ) : y ∈ L.carrier ↔ affineForm a r
      (complexAffineLift (halfPlaneKleinCoordinate y)) = 0 := by
    rw [affineForm_column, sub_eq_zero, hL]
  have hs0 : c (V s) = 0 := by
    change affineForm a r (E (V s)) = 0
    rw [hz, map_smul, (hmem z).mp hzL, smul_zero]
  have ht0 : c (V t) = 0 := by
    change affineForm a r (E (V t)) = 0
    rw [hw, map_smul, (hmem w).mp hwL, smul_zero]
  obtain ⟨hcv, hcside⟩ := proportional_to_side hc i k hst hs0 ht0
  refine ⟨L, fun y => ?_⟩
  let v := complexAffineLift (halfPlaneKleinCoordinate y)
  have hcy : c (E.symm v) = affineForm a r v := by simp [c]
  rw [hmem]
  change affineForm a r v = 0 ↔ side i k (E.symm v) = 0
  rw [← hcy, hcside, mul_eq_zero, or_iff_left hcv]

theorem native_side_parameter_unique (E : Plane ≃L[ℝ] Plane) (i : Fin 2)
    {k l t : ℝ} (ht : param t i ≠ 0)
    (hx : E (sideLift i k (param t)) ∈ finiteOver (ball 0 1)) {L : HalfPlaneLine}
    (hk : ∀ z : ℍ, z ∈ L.carrier ↔ side i k
      (E.symm (complexAffineLift (halfPlaneKleinCoordinate z))) = 0)
    (hl : ∀ z : ℍ, z ∈ L.carrier ↔ side i l
      (E.symm (complexAffineLift (halfPlaneKleinCoordinate z))) = 0) : k = l := by
  let v := sideLift i k (param t)
  have hx' := hx.2
  rw [← range_halfPlaneKleinCoordinate] at hx'
  obtain ⟨z, hz⟩ := hx'
  have hv : E v = (E v) 2 • complexAffineLift (halfPlaneKleinCoordinate z) := by
    rw [hz]
    exact column_eq_smul_affinePoint _ hx.1
  have htest (b : ℝ) : side i b v = 0 ↔
      side i b (E.symm (complexAffineLift (halfPlaneKleinCoordinate z))) = 0 := by
    have he := congrArg (fun u => side i b (E.symm u)) hv
    simp only [E.symm_apply_apply, map_smul, smul_eq_mul] at he
    rw [he, mul_eq_zero, or_iff_right hx.1]
  have hzero : side i l v = 0 := (htest l).mpr ((hl z).mp ((hk z).mpr
    ((htest k).mp (sideLift_mem i k _))))
  have hprod : (k - l) * param t i = 0 := by
    fin_cases i <;> simpa [v, side, height, sideLift, sub_mul] using hzero
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right ht)

theorem countable_native_lifts {X : Type*} [TopologicalSpace X] {R : RiemannSurface X}
    (B : HyperbolicSurfaceModel R) (L : HalfPlaneLine) :
    {N : HalfPlaneLine | projectedCarrier B.halfPlaneCover N =
      projectedCarrier B.halfPlaneCover L}.Countable := by
  let := B.halfPlaneDeckGroup_countable
  let S := range fun g : B.halfPlaneDeckGroup => (g • · : ℍ → ℍ) '' L.carrier
  have hS : S.Countable := countable_range _
  apply (hS.preimage HalfPlaneLine.carrier_injective).mono
  intro N hN
  exact (model_projectedCarrier_eq_iff_exists_deck B N L).mp hN

private theorem continuous_side_parameter (i : Fin 2) (u : Line) :
    Continuous fun k => sideLift i k u := by
  apply continuous_pi
  intro j
  fin_cases j <;> dsimp [sideLift] <;> fun_prop

private theorem sideLift_zero (i : Fin 2) (u : Line) : sideLift i 0 u = base u := by
  funext j
  fin_cases j <;> simp [sideLift, base]

theorem exists_native_side_avoiding (E : Plane ≃L[ℝ] Plane) (i : Fin 2) {D : Set ℂ}
    (hD : IsOpen D) (hsub : D ⊆ ball 0 1) {t₀ : ℝ} (hx : E (base (param t₀)) ∈ finiteOver D)
    {F : Set HalfPlaneLine} (hF : F.Countable) :
    ∃ (k : ℝ) (L : HalfPlaneLine), k ≠ 0 ∧ L ∉ F ∧
      E (sideLift i k (param t₀)) ∈ finiteOver D ∧
      ∀ z : ℍ, z ∈ L.carrier ↔ side i k (E.symm (complexAffineLift (halfPlaneKleinCoordinate z))) =
        0 := by
  classical
  let V := (fun t => E (base (param t))) ⁻¹' finiteOver D
  have hV : IsOpen V := (isOpen_finiteOver hD).preimage
    (E.continuous.comp (continuous_base.comp continuous_param))
  have hpair : ({t₀, 0} : Set ℝ).Countable := (countable_singleton 0).insert t₀
  obtain ⟨s, hsV, hs⟩ := dense_iff_inter_open.mp (hpair.dense_compl ℝ) V hV ⟨t₀, hx⟩
  change E (base (param s)) ∈ finiteOver D at hsV
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hs
  have hsi : param s i ≠ 0 := by
    fin_cases i
    · exact hs.2
    · exact one_ne_zero
  let U := {k : ℝ | E (sideLift i k (param t₀)) ∈ finiteOver D ∧
    E (sideLift i k (param s)) ∈ finiteOver D}
  have hopen (u : Line) : IsOpen {k : ℝ | E (sideLift i k u) ∈ finiteOver D} :=
    (isOpen_finiteOver hD).preimage (E.continuous.comp (continuous_side_parameter i u))
  have hU : IsOpen U := (hopen _).inter (hopen _)
  have hu : (0 : ℝ) ∈ U := by
    change E (sideLift i 0 (param t₀)) ∈ _ ∧ E (sideLift i 0 (param s)) ∈ _
    simpa only [sideLift_zero] using And.intro hx hsV
  have hmono : finiteOver D ⊆ finiteOver (ball 0 1) := fun _ h => ⟨h.1, hsub h.2⟩
  have hlines (k : U) := native_side_line E i k.val (Ne.symm hs.1) (hmono k.2.1) (hmono k.2.2)
  choose N hN using hlines
  have hinj : Function.Injective N := by
    intro k l he
    apply Subtype.ext
    apply native_side_parameter_unique E i hsi (hmono k.2.2) (hN k)
    rw [he]
    exact hN l
  let bad : Set ℝ := insert 0 (Subtype.val '' (N ⁻¹' F))
  have hbad : bad.Countable := ((hF.preimage hinj).image Subtype.val).insert 0
  obtain ⟨k, hkU, hk⟩ := dense_iff_inter_open.mp (hbad.dense_compl ℝ) U hU ⟨0, hu⟩
  let j : U := ⟨k, hkU⟩
  refine ⟨k, N j, fun hk0 => hk (Or.inl hk0), ?_, hkU.1, hN j⟩
  exact fun he => hk (Or.inr ⟨j, he, rfl⟩)

theorem exists_distinct_carrier_sides {X : Type*} [TopologicalSpace X] {R : RiemannSurface X}
    (B : HyperbolicSurfaceModel R) (L : HalfPlaneLine) (E : Plane ≃L[ℝ] Plane) {D : Set ℂ}
    (hD : IsOpen D) (hsub : D ⊆ ball 0 1) {t₀ : ℝ} (hx : E (base (param t₀)) ∈ finiteOver D) :
    ∃ (k m : ℝ) (N₀ N₁ : HalfPlaneLine), k ≠ 0 ∧ m ≠ 0 ∧
      projectedCarrier B.halfPlaneCover N₀ ≠ projectedCarrier B.halfPlaneCover L ∧
      projectedCarrier B.halfPlaneCover N₁ ≠ projectedCarrier B.halfPlaneCover L ∧
      projectedCarrier B.halfPlaneCover N₁ ≠ projectedCarrier B.halfPlaneCover N₀ ∧
      E (sideLift 0 k (param t₀)) ∈ finiteOver D ∧ E (sideLift 1 m (param t₀)) ∈ finiteOver D ∧
      (∀ z : ℍ, z ∈ N₀.carrier ↔
        side 0 k (E.symm (complexAffineLift (halfPlaneKleinCoordinate z))) = 0) ∧
      (∀ z : ℍ, z ∈ N₁.carrier ↔
        side 1 m (E.symm (complexAffineLift (halfPlaneKleinCoordinate z))) = 0) := by
  let F := fun M : HalfPlaneLine => {N : HalfPlaneLine |
    projectedCarrier B.halfPlaneCover N = projectedCarrier B.halfPlaneCover M}
  have hc (M : HalfPlaneLine) : (F M).Countable := countable_native_lifts B M
  obtain ⟨k, N₀, hk, hn, h₀, he₀⟩ := exists_native_side_avoiding E 0 hD hsub hx (hc L)
  obtain ⟨m, N₁, hm, hn₁, h₁, he₁⟩ :=
    exists_native_side_avoiding E 1 hD hsub hx ((hc L).union (hc N₀))
  exact ⟨k, m, N₀, N₁, hk, hm, hn, fun h => hn₁ (Or.inl h),
    fun h => hn₁ (Or.inr h), h₀, h₁, he₀, he₁⟩

end

end LowDimensionalTopology.Geometry.GeodesicRigidity.ArcReturn
