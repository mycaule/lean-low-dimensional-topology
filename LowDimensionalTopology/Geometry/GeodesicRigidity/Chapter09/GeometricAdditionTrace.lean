module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter09.CenteredPencils

@[expose] public section
noncomputable section

open Set Metric Matrix Filter
open scoped UpperHalfPlane MatrixGroups Topology OnePoint

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.ArcReturn

open Hyperbolic Surfaces

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : RiemannSurface X} {R' : RiemannSurface Y}

structure GeometricAdditionTrace (S : HyperbolicSurfaceModel R) (T : HyperbolicSurfaceModel R')
    (f : X → Y) (L : HalfPlaneLine) (O : Set ℍ) where
  frame : Plane ≃L[ℝ] Plane
  origin : ℝ
  radius : ℝ
  radius_pos : 0 < radius
  ε : ℝ
  ε_pos : 0 < ε
  three_ε : 3*ε ≤ radius
  imageLine : HalfPlaneLine
  image_eq : f '' projectedCarrier S.halfPlaneCover L = projectedCarrier T.halfPlaneCover imageLine
  chart : NativeLineChart imageLine
  lift : ℝ → ℍ
  source_finite : ∀ t ∈ ball (0 : ℝ) radius,
    frame (base (param (origin+t))) ∈ finiteOver (ball 0 1)
  source_mem : ∀ t ∈ ball (0 : ℝ) radius, basePoint frame origin t ∈ L.carrier ∩ O
  source_inj : InjOn (fun t => S.halfPlaneCover (basePoint frame origin t)) (ball (0 : ℝ) radius)
  projected : ∀ t ∈ ball (0 : ℝ) radius, lift t ∈ imageLine.carrier ∧
    T.halfPlaneCover (lift t) = f (S.halfPlaneCover (basePoint frame origin t))
  trace_inj : InjOn (chart.coord ∘ lift) (ball (0 : ℝ) radius)
  returns : ∀ᶠ g : PSL(2, ℝ) in 𝓝 1, ReturnBranchesOn (chart.coord ∘ lift) (ball (0 : ℝ) radius) g
  field : Subfield ℝ
  field_countable : Countable field
  first : ℕ → Matrix (Fin 2) (Fin 2) field
  second : ℕ → Matrix (Fin 2) (Fin 2) field
  pencils : ∀ a ∈ ball (0 : ℝ) ε, ∀ b ∈ ball (0 : ℝ) ε, ∃ i : ℕ,
    RealizesRealPencil (field.subtype.mapMatrix (first i),field.subtype.mapMatrix (second i))
      (chart.coord (lift a)) (chart.coord (lift b)) (chart.coord (lift (a+b)))

theorem exists_geometric_addition_trace (S : HyperbolicSurfaceModel R)
    (T : HyperbolicSurfaceModel R')
    (f : X → Y) (hf : Function.Injective f) (hfull : ∀ L : HalfPlaneLine, ∃ M,
      f '' projectedCarrier S.halfPlaneCover L = projectedCarrier T.halfPlaneCover M)
    (L : HalfPlaneLine) {z₀ : ℍ} (hz : z₀ ∈ L.carrier) {O : Set ℍ} (hO : IsOpen O) (hzO : z₀ ∈ O) :
    Nonempty (GeometricAdditionTrace S T f L O) := by
  classical
  obtain ⟨d, hd, hD, hDO, hπ, E, k, m, s, r, N₀, N₁, G, hmark, hinfty, _, hL, hk, hm, h₀, h₁,
    _, _, _, hs, hr, hJ, hI, hemb, hG, h1, ret⟩ := arc_local_projectivities S L hz hO hzO
  let D := ball (halfPlaneKleinCoordinate z₀) d
  let I := ball (1 : ℝ) s
  let J := ball (1 : ℝ) r
  have hlevel : IsLevelLine E true 0 L := by
    intro z
    simpa [levelForm,height] using hL z
  have hbase : E (base (param 1)) ∈ finiteOver D := hI 1 (mem_ball_self hs)
  let A := (exists_additionGeometry S E L hlevel isOpen_ball hD hπ hinfty hbase
    (J := J) isOpen_ball (mem_ball_self hr)).some
  obtain ⟨M,hM⟩ := hfull L
  let c := (exists_nativeLineChart M).some
  have inD (t : ℝ) (ht : t ∈ I) : halfPlaneKleinCoordinate (arithmeticPoint E t 0) ∈ D := by
    rw [show halfPlaneKleinCoordinate (arithmeticPoint E t 0) = affinePoint (E (base (param t)))
      from nativePoint_klein hD (hI t ht)]
    exact (hI t ht).2
  have onL (t : ℝ) (ht : t ∈ I) : arithmeticPoint E t 0 ∈ L.carrier :=
    (levelLine_at E hD hlevel (hI t ht)).mpr rfl
  have srcI : InjOn (fun t => S.halfPlaneCover (arithmeticPoint E t 0)) I := by
    intro a ha b hb h
    exact (arithmeticPoint_inj E hD (hI a ha) (hI b hb) (hπ (inD a ha) (inD b hb) h)).1
  obtain ⟨w,hw⟩ := exists_image_trace S T f hM (fun t : I => arithmeticPoint E t 0)
    (fun t => onL _ t.property)
  let H := fun t : ℝ => if ht : t ∈ I then w ⟨t,ht⟩ else (default : ℍ)
  have hH (t : ℝ) (ht : t ∈ I) : H t ∈ M.carrier ∧
      T.halfPlaneCover (H t) = f (S.halfPlaneCover (arithmeticPoint E t 0)) := by
    simpa [H,ht] using hw ⟨t,ht⟩
  have hJI : J ⊆ I := ball_subset_closedBall.trans hJ
  have hret (g : PSL(2, ℝ)) (hg : g ∈ G) :
      ReturnBranchesOn (c.coord ∘ H) (closedBall (1 : ℝ) r) g := by
    obtain ⟨M', _, hoff, hsteps⟩ := ret g hg
    obtain ⟨P,hP,hact⟩ := branches_of_admissible_return S T f hf hfull E k m M' L N₀ N₁ M
      hL h₀ h₁ hk hm hoff hD hJ ⟨1,mem_closedBall_self hr.le⟩
      (fun t ht => (hsteps t ht).1) hM c H hH
    refine ⟨P,hP,fun t ht => ?_⟩
    exact ⟨returnParameter M' t,toPGL_apply_of_projective_parameter (hsteps t ht).2.1,hact ⟨t,ht⟩⟩
  obtain ⟨P,hP,hp⟩ := generic_addition_pencils S T f hf hfull E L A c hM H
    (fun t ht => hH t (hJI ht))
  obtain ⟨e,he,_,Q,hQ,hq⟩ := add_exceptional_branches (c.coord ∘ H) A.pos
    (fun b hb => ball_subset_closedBall (A.inside 0 (mem_ball_self A.pos) b hb).2.1)
    hG h1 hret A.exceptional hP (fun a ha b hb => hp a a.property ha b hb)
  have hnear : {u : ℝ | A.x+u ∈ J} ∈ 𝓝 0 :=
    (isOpen_ball.preimage (continuous_const.add continuous_id)).mem_nhds
      (by simpa [J] using A.x_mem)
  obtain ⟨ρ,hρ,hρJ⟩ := Metric.mem_nhds_iff.mp hnear
  have inI (u : ℝ) (hu : u ∈ ball (0 : ℝ) ρ) : A.x+u ∈ I := hJI (hρJ hu)
  have src : InjOn (fun t => S.halfPlaneCover (basePoint E A.x t)) (ball (0 : ℝ) ρ) := by
    intro u hu v hv heq
    exact add_left_cancel (srcI (inI u hu) (inI v hv) heq)
  let lift := fun u => H (A.x+u)
  have hlift (u : ℝ) (hu : u ∈ ball (0 : ℝ) ρ) : lift u ∈ M.carrier ∧
      T.halfPlaneCover (lift u) = f (S.halfPlaneCover (basePoint E A.x u)) := hH _ (inI u hu)
  have hseq : Q.Nonempty := by
    obtain ⟨p,hp,_⟩ := hq 0 (mem_ball_self he) 0 (mem_ball_self he)
    exact ⟨p,hp⟩
  obtain ⟨seq,hseq⟩ := hQ.exists_eq_range hseq
  obtain ⟨F,hF,hcoef⟩ := countable_pencil_coefficient_field Q hQ
  have hval (i : ℕ) : seq i ∈ Q := hseq.symm ▸ mem_range_self i
  let X₀ := fun i j k => (⟨(seq i).1 j k,(hcoef _ (hval i) j k).1⟩ : F)
  let Y₀ := fun i j k => (⟨(seq i).2 j k,(hcoef _ (hval i) j k).2⟩ : F)
  let ε := min e (ρ/3)
  have hε : 0 < ε := lt_min he (by positivity)
  refine ⟨⟨E,A.x,ρ,hρ,ε,hε,?_,M,hM,c,lift,?_,?_,src,hlift,?_,?_,F,hF,X₀,Y₀,?_⟩⟩
  · have hle : ε ≤ ρ/3 := min_le_right _ _
    linarith
  · intro t ht
    have h := hI (A.x+t) (inI t ht)
    exact ⟨h.1,hD h.2⟩
  · intro t ht
    exact ⟨onL _ (inI t ht),hDO (inD _ (inI t ht))⟩
  · intro a ha b hb heq
    apply src ha hb
    apply hf
    rw [← (hlift a ha).2,← (hlift b hb).2]
    exact congrArg T.halfPlaneCover (c.coord_injOn (hlift a ha).1 (hlift b hb).1 heq)
  · exact centered_return_branches (c.coord ∘ H) hG h1 hret A.x (ball 0 ρ)
      (fun t ht => ball_subset_closedBall (hρJ ht))
  · intro a ha b hb
    obtain ⟨p,hpq,hp'⟩ := hq a (ball_subset_ball (min_le_left _ _) ha) b
      (ball_subset_ball (min_le_left _ _) hb)
    rw [hseq] at hpq
    obtain ⟨i,rfl⟩ := hpq
    exact ⟨i,hp'⟩

end LowDimensionalTopology.Geometry.GeodesicRigidity.ArcReturn
