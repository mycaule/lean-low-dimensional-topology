module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter09.AdditionCenters

@[expose] public section
noncomputable section

open Set Metric Matrix
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.ArcReturn

open Hyperbolic Surfaces

def basePoint (E : Plane ≃L[ℝ] Plane) (x t : ℝ) : ℍ := arithmeticPoint E (x+t) 0

def middlePoint (E : Plane ≃L[ℝ] Plane) (x n m b : ℝ) : ℍ :=
  arithmeticPoint E (x + ((m-n)/m)*b) n

def movingCenter (E : Plane ≃L[ℝ] Plane) (x n m a : ℝ) : ℍ :=
  arithmeticPoint E (x + (1-m/n)*a) m

def NativeProjectionAt (L N : HalfPlaneLine) (c u v : ℍ) : Prop :=
  u ∈ L.carrier ∧ v ∈ N.carrier ∧
    ∃ C : HalfPlaneLine, c ∈ C.carrier ∧ u ∈ C.carrier ∧ v ∈ C.carrier

variable {X : Type*} [TopologicalSpace X] {R : RiemannSurface X}

structure AdditionGeometry (S : HyperbolicSurfaceModel R) (E : Plane ≃L[ℝ] Plane)
    (L : HalfPlaneLine) (J : Set ℝ) where
  x : ℝ
  n : ℝ
  m : ℝ
  ε : ℝ
  pos : 0 < ε
  x_mem : x ∈ J
  middle : HalfPlaneLine
  centers : HalfPlaneLine
  inside : ∀ a ∈ ball (0 : ℝ) ε, ∀ b ∈ ball (0 : ℝ) ε, x+a ∈ J ∧ x+b ∈ J ∧ x+(a+b) ∈ J
  fixed_outside : S.halfPlaneCover (arithmeticPoint E x m) ∉
    projectedCarrier S.halfPlaneCover L ∪ projectedCarrier S.halfPlaneCover middle
  parameter_outside : S.halfPlaneCover (arithmeticPoint E x n) ∉
    projectedCarrier S.halfPlaneCover L ∪ projectedCarrier S.halfPlaneCover centers
  exceptional : {a : ball (0 : ℝ) ε | S.halfPlaneCover (movingCenter E x n m a) ∈
    projectedCarrier S.halfPlaneCover L ∪ projectedCarrier S.halfPlaneCover middle}.Countable
  parameter : ∀ a ∈ ball (0 : ℝ) ε, NativeProjectionAt L centers
    (arithmeticPoint E x n) (basePoint E x a) (movingCenter E x n m a)
  outward : ∀ b ∈ ball (0 : ℝ) ε, NativeProjectionAt L middle
    (arithmeticPoint E x m) (basePoint E x b) (middlePoint E x n m b)
  back : ∀ a ∈ ball (0 : ℝ) ε, ∀ b ∈ ball (0 : ℝ) ε, NativeProjectionAt middle L
    (movingCenter E x n m a) (middlePoint E x n m b) (basePoint E x (a+b))

theorem exists_additionGeometry (S : HyperbolicSurfaceModel R) (E : Plane ≃L[ℝ] Plane)
    (L : HalfPlaneLine) (hL : IsLevelLine E true 0 L) {D : Set ℂ} (hd : IsOpen D)
    (hD : D ⊆ ball 0 1) (hπ : InjOn S.halfPlaneCover (halfPlaneKleinCoordinate ⁻¹' D))
    (ho : E (base ![1,0]) ∈ finiteOver D) (hbase : E (base (param 1)) ∈ finiteOver D)
    {J : Set ℝ} (hJ : IsOpen J) (h1 : (1 : ℝ) ∈ J) : Nonempty (AdditionGeometry S E L J) := by
  classical
  obtain ⟨U,V,hu,hv,hu1,hv0,huJ,rect⟩ := addition_rectangle E hd hJ h1 hbase
  obtain ⟨x,hx,n,hn,m,hm,hn0,hm0,hmn,N,K,hN,hK,_,hKL,hKN,hp,hc⟩ :=
    choose_addition_centers S E L hD hπ ho hu hv ⟨1,hu1⟩ hv0 rect
  let α := (m-n)/m
  let β := 1-m/n
  have hβ : β ≠ 0 := by
    intro he
    apply hmn
    exact (div_eq_one_iff_eq hn0).mp (by dsimp [β] at he; linarith)
  let W := {p : ℝ × ℝ | x+p.1 ∈ U ∧ x+p.2 ∈ U ∧ x+(p.1+p.2) ∈ U ∧
    x+β*p.1 ∈ U ∧ x+α*p.2 ∈ U}
  have hw : IsOpen W := (hu.preimage (continuous_const.add continuous_fst)).inter
    ((hu.preimage (continuous_const.add continuous_snd)).inter
      ((hu.preimage (continuous_const.add (continuous_fst.add continuous_snd))).inter
        ((hu.preimage (continuous_const.add (continuous_const.mul continuous_fst))).inter
          (hu.preimage (continuous_const.add (continuous_const.mul continuous_snd))))))
  have hzero : (0, 0) ∈ W := by simp [W, hx]
  obtain ⟨U₁,V₁,hu₁,h₁,hv₁,h₂,hpair⟩ := mem_nhds_prod_iff'.mp (hw.mem_nhds hzero)
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp ((hu₁.inter hv₁).mem_nhds ⟨h₁,h₂⟩)
  have hxy (a : ℝ) (ha : a ∈ ball (0 : ℝ) r) (b : ℝ) (hb : b ∈ ball (0 : ℝ) r) :
      (a,b) ∈ W := hpair ⟨(hr' ha).1,(hr' hb).2⟩
  have hfq (a : ball (0 : ℝ) r) := rect _ (hxy a a.property 0 (mem_ball_self hr)).2.2.2.1 m hm
  have hqK (a : ball (0 : ℝ) r) : movingCenter E x n m a ∈ K.carrier :=
    (levelLine_at E hD hK (hfq a)).mpr rfl
  let q := fun a : ball (0 : ℝ) r => S.halfPlaneCover (movingCenter E x n m a)
  have hqi : Function.Injective q := by
    intro a b he
    have hmem (u : ball (0 : ℝ) r) : halfPlaneKleinCoordinate (movingCenter E x n m u) ∈ D := by
      rw [show halfPlaneKleinCoordinate (movingCenter E x n m u) =
        affinePoint (arithmeticColumn E (x+β*u) m) from nativePoint_klein hD (hfq u)]
      exact (hfq u).2
    have h := (arithmeticPoint_inj E hD (hfq a) (hfq b) (hπ (hmem a) (hmem b) he)).1
    exact Subtype.ext (mul_left_cancel₀ hβ (add_left_cancel h))
  have hbad (A : HalfPlaneLine)
      (hne : projectedCarrier S.halfPlaneCover K ≠ projectedCarrier S.halfPlaneCover A) :
      {a | q a ∈ projectedCarrier S.halfPlaneCover A}.Countable := by
    apply ((model_projectedCarrier_inter_countable_of_ne S K A hne).preimage hqi).mono
    exact fun a ha => ⟨mem_image_of_mem S.halfPlaneCover (hqK a),ha⟩
  refine ⟨⟨x,n,m,r,hr,huJ hx,N,K,?_,hp,hc,(hbad L hKL).union (hbad N hKN),?_,?_,?_⟩⟩
  · intro a ha b hb
    have h := hxy a ha b hb
    exact ⟨huJ h.1,huJ h.2.1,huJ h.2.2.1⟩
  · intro a ha
    have h := hxy a ha 0 (mem_ball_self hr)
    have hxA := rect _ h.1 0 hv0
    refine ⟨(levelLine_at E hD hL hxA).mpr rfl, hqK ⟨a,ha⟩, ?_⟩
    apply connector_of_arithmetic_collinear E hD (rect x hx n hn) hxA (hfq ⟨a,ha⟩)
      (fun he => hn0 (congrArg Prod.snd he)) (a := m/n) (b := β)
    funext i
    fin_cases i <;> simp [β] <;> field_simp [hn0]; ring
  · intro b hb
    have h := hxy 0 (mem_ball_self hr) b hb
    have h0 := rect _ h.2.1 0 hv0
    have hmid := rect _ h.2.2.2.2 n hn
    refine ⟨(levelLine_at E hD hL h0).mpr rfl,(levelLine_at E hD hN hmid).mpr rfl,?_⟩
    apply connector_of_arithmetic_collinear E hD (rect x hx m hm) h0 hmid
      (fun he => hm0 (congrArg Prod.snd he)) (a := n/m) (b := α)
    funext i
    fin_cases i <;> simp [α] <;> field_simp [hm0] <;> ring
  · intro a ha b hb
    have h := hxy a ha b hb
    have hmid := rect _ h.2.2.2.2 n hn
    have hout := rect _ h.2.2.1 0 hv0
    refine ⟨(levelLine_at E hD hN hmid).mpr rfl,(levelLine_at E hD hL hout).mpr rfl,?_⟩
    apply connector_of_arithmetic_collinear E hD (hfq ⟨a,ha⟩) hmid hout
      (fun he => hmn (congrArg Prod.snd he)) (a := n/(n-m)) (b := -m/(n-m))
    funext i
    fin_cases i <;> simp [α,β] <;> field_simp [hn0,hm0,sub_ne_zero.mpr hmn.symm] <;> ring

end LowDimensionalTopology.Geometry.GeodesicRigidity.ArcReturn
