module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter08.FourNativeSteps

@[expose] public section
noncomputable section

open Set Metric Matrix
open scoped UpperHalfPlane MatrixGroups

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.ArcReturn

open Hyperbolic Surfaces

def CountableProjectiveBranches {I : Type*} (u v : I → ℝ) : Prop :=
  ∃ P : Set PGL(2, ℝ), P.Countable ∧ ∀ i, ∃ g ∈ P, g • (u i : OnePoint ℝ) = (v i : OnePoint ℝ)

theorem CountableProjectiveBranches.trans {I : Type*} {u v w : I → ℝ}
    (huv : CountableProjectiveBranches u v) (hvw : CountableProjectiveBranches v w) :
    CountableProjectiveBranches u w := by
  obtain ⟨P, hP, hp⟩ := huv
  obtain ⟨Q, hQ, hq⟩ := hvw
  let H := fun p : P × Q => p.2.val * p.1.val
  let := hP.to_subtype
  let := hQ.to_subtype
  refine ⟨range H, countable_range H, fun i => ?_⟩
  obtain ⟨g, hg, he⟩ := hp i
  obtain ⟨k, hk, hk'⟩ := hq i
  exact ⟨k*g, ⟨(⟨g,hg⟩, ⟨k,hk⟩), rfl⟩, by rw [mul_smul, he, hk']⟩

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : RiemannSurface X} {R' : RiemannSurface Y}

theorem exists_image_trace {ι : Type*} (S : HyperbolicSurfaceModel R)
    (T : HyperbolicSurfaceModel R') (f : X → Y) {L M : HalfPlaneLine}
    (h : f '' projectedCarrier S.halfPlaneCover L = projectedCarrier T.halfPlaneCover M)
    (u : ι → ℍ) (hu : ∀ i, u i ∈ L.carrier) :
    ∃ w : ι → ℍ, ∀ i, w i ∈ M.carrier ∧ T.halfPlaneCover (w i) = f (S.halfPlaneCover (u i)) := by
  have hv (i) : f (S.halfPlaneCover (u i)) ∈ projectedCarrier T.halfPlaneCover M := by
    rw [← h]
    exact mem_image_of_mem f (mem_image_of_mem S.halfPlaneCover (hu i))
  choose w hw using fun i => (show ∃ w ∈ M.carrier,
    T.halfPlaneCover w = f (S.halfPlaneCover (u i)) from hv i)
  exact ⟨w, hw⟩

theorem branches_of_admissible_return (S : HyperbolicSurfaceModel R) (T : HyperbolicSurfaceModel R')
    (f : X → Y) (hf : Function.Injective f) (hfull : ∀ L : HalfPlaneLine, ∃ M,
      f '' projectedCarrier S.halfPlaneCover L = projectedCarrier T.halfPlaneCover M)
    (E : Plane ≃L[ℝ] Plane) (k m : ℝ) (A : Mat) (L N₀ N₁ M : HalfPlaneLine)
    (hL : ∀ z, z ∈ L.carrier ↔ height (E.symm (pointColumn z)) = 0)
    (h₀ : ∀ z, z ∈ N₀.carrier ↔ side 0 k (E.symm (pointColumn z)) = 0)
    (h₁ : ∀ z, z ∈ N₁.carrier ↔ side 1 m (E.symm (pointColumn z)) = 0)
    (hk : k ≠ 0) (hm : m ≠ 0) (hoff : centersOffLines k m A)
    {D : Set ℂ} (hD : D ⊆ ball 0 1) {I J : Set ℝ} (hJI : J ⊆ I) (hJ : J.Nonempty)
    (hadm : ∀ t ∈ J, admissible E D I k m A t)
    (hM : f '' projectedCarrier S.halfPlaneCover L = projectedCarrier T.halfPlaneCover M)
    (c : NativeLineChart M) (h : ℝ → ℍ) (htrace : ∀ t ∈ I, h t ∈ M.carrier ∧
      T.halfPlaneCover (h t) = f (S.halfPlaneCover (nativePoint (E (base (param t)))))) :
    CountableProjectiveBranches (fun t : J => c.coord (h t))
      (fun t : J => c.coord (h (returnParameter A t))) := by
  classical
  obtain ⟨n₁, n₂, n₃, n₄⟩ := four_native_steps E k m A L N₀ N₁ hL h₀ h₁ hk hm hoff hD hJ
    (fun t ht => (hadm t ht).2.2.1)
  let z := fun i (t : J) => returnPoint E k m A i t
  obtain ⟨M₀, hm₀⟩ := hfull N₀
  obtain ⟨M₁, hm₁⟩ := hfull N₁
  let c₀ := (exists_nativeLineChart M₀).some
  let c₁ := (exists_nativeLineChart M₁).some
  obtain ⟨w₄, hw₄⟩ := exists_image_trace S T f hm₀ (z 4) n₁.some.output_mem
  obtain ⟨w₅, hw₅⟩ := exists_image_trace S T f hM (z 5) n₂.some.output_mem
  obtain ⟨w₆, hw₆⟩ := exists_image_trace S T f hm₁ (z 6) n₃.some.output_mem
  let w₃ := fun t : J => h t
  let w₇ := fun t : J => h (returnParameter A t)
  have hw₃ (t : J) : w₃ t ∈ M.carrier ∧ T.halfPlaneCover (w₃ t) = f (S.halfPlaneCover (z 3 t)) :=
    htrace t (hJI t.property)
  have hw₇ (t : J) : w₇ t ∈ M.carrier ∧ T.halfPlaneCover (w₇ t) = f (S.halfPlaneCover (z 7 t)) := by
    have ha := hadm t t.property
    change h (returnParameter A t) ∈ M.carrier ∧ T.halfPlaneCover (h (returnParameter A t)) =
      f (S.halfPlaneCover (returnPoint E k m A 7 t))
    rw [last_returnPoint E k m A t ha.1 ha.2.2.2.1]
    exact htrace _ ha.2.2.2.2
  have p₁ : CountableProjectiveBranches (c.coord ∘ w₃) (c₀.coord ∘ w₄) :=
    projectionStep_branches S T f hf hfull n₁.some c c₀ hM hm₀ w₃ w₄ hw₃ hw₄
  have p₂ : CountableProjectiveBranches (c₀.coord ∘ w₄) (c.coord ∘ w₅) :=
    projectionStep_branches S T f hf hfull n₂.some c₀ c hm₀ hM w₄ w₅ hw₄ hw₅
  have p₃ : CountableProjectiveBranches (c.coord ∘ w₅) (c₁.coord ∘ w₆) :=
    projectionStep_branches S T f hf hfull n₃.some c c₁ hM hm₁ w₅ w₆ hw₅ hw₆
  have p₄ : CountableProjectiveBranches (c₁.coord ∘ w₆) (c.coord ∘ w₇) :=
    projectionStep_branches S T f hf hfull n₄.some c₁ c hm₁ hM w₆ w₇ hw₆ hw₇
  exact ((p₁.trans p₂).trans p₃).trans p₄

theorem arc_countable_projective_branches (S : HyperbolicSurfaceModel R)
    (T : HyperbolicSurfaceModel R')
    (f : X → Y) (hf : Function.Injective f) (hfull : ∀ L : HalfPlaneLine, ∃ M,
      f '' projectedCarrier S.halfPlaneCover L = projectedCarrier T.halfPlaneCover M)
    (L : HalfPlaneLine) {z₀ : ℍ} (hz : z₀ ∈ L.carrier) {O : Set ℍ} (hO : IsOpen O) (hzO : z₀ ∈ O) :
    ∃ (E : Plane ≃L[ℝ] Plane) (s r : ℝ) (G : Set PSL(2, ℝ)),
      nativePoint (E (base (param 1))) = z₀ ∧ 0 < s ∧ 0 < r ∧ closedBall (1 : ℝ) r ⊆ ball 1 s ∧
      (∀ t ∈ ball (1 : ℝ) s, nativePoint (E (base (param t))) ∈ L.carrier ∩ O) ∧
      InjOn (fun t => S.halfPlaneCover (nativePoint (E (base (param t))))) (ball (1 : ℝ) s) ∧
      IsOpen G ∧ 1 ∈ G ∧ ∀ (M : HalfPlaneLine),
        f '' projectedCarrier S.halfPlaneCover L = projectedCarrier T.halfPlaneCover M →
        ∀ (c : NativeLineChart M) (h : ℝ → ℍ), (∀ t ∈ ball (1 : ℝ) s, h t ∈ M.carrier ∧
          T.halfPlaneCover (h t) = f (S.halfPlaneCover (nativePoint (E (base (param t)))))) →
        ∀ g ∈ G, ∃ A : SL(2, ℝ), (A : PSL(2, ℝ)) = g ∧
          (∀ t ∈ closedBall (1 : ℝ) r, g • parameterPoint t = parameterPoint (returnParameter A t) ∧
            returnParameter A t ∈ ball (1 : ℝ) s) ∧
          CountableProjectiveBranches (fun t : closedBall (1 : ℝ) r => c.coord (h t))
            (fun t : closedBall (1 : ℝ) r => c.coord (h (returnParameter A t))) := by
  obtain ⟨d, hd, hD, hDO, hem, E, k, m, s, r, N₀, N₁, G, hmark, _, _, hL, hk, hm, h₀, h₁,
    _, _, _, hs, hr, hJ, hI, hemb, ho, h1, hret⟩ := arc_local_projectivities S L hz hO hzO
  let D := ball (halfPlaneKleinCoordinate z₀) d
  let v := fun t => E (base (param t))
  have hkz (t : ℝ) (ht : t ∈ ball (1 : ℝ) s) :
      halfPlaneKleinCoordinate (nativePoint (v t)) = affinePoint (v t) :=
    nativePoint_klein hD (hI t ht)
  have hdisk (t : ℝ) (ht : t ∈ ball (1 : ℝ) s) :
      halfPlaneKleinCoordinate (nativePoint (v t)) ∈ D := by
    rw [hkz t ht]
    exact (hI t ht).2
  refine ⟨E, s, r, G, ?_, hs, hr, hJ, ?_, ?_, ho, h1, ?_⟩
  · rw [hmark, nativePoint_smul _ (by norm_num : (2 : ℝ) ≠ 0)]
    apply halfPlaneKleinCoordinate_injective
    simpa [affinePoint, complexAffineLift] using
      nativePoint_klein hD (finiteOver_lift (mem_ball_self hd))
  · intro t ht
    refine ⟨(hL _).mpr ?_, hDO (hdisk t ht)⟩
    have hv := congrArg (fun u => height (E.symm u)) (finite_column hD (hI t ht))
    change height (E.symm (E (base (param t)))) = height (E.symm (_ • _)) at hv
    rw [E.symm_apply_apply, map_smul, map_smul, smul_eq_mul] at hv
    exact (mul_eq_zero.mp (hv.symm.trans (base_mem (param t)))).resolve_left (hI t ht).1
  · intro t ht u hu he
    have hn := hem (hdisk t ht) (hdisk u hu) he
    have hp := (hkz t ht).symm.trans ((congrArg halfPlaneKleinCoordinate hn).trans (hkz u hu))
    have htu : (⟨t, ht⟩ : ball (1 : ℝ) s) = ⟨u, hu⟩ := hemb.injective hp
    exact congrArg Subtype.val htu
  · intro M hM c h htrace g hg
    obtain ⟨A, hA, hoff, hsteps⟩ := hret g hg
    exact ⟨A, hA, fun t ht => ⟨(hsteps t ht).2.1, (hsteps t ht).1.2.2.2.2⟩,
      branches_of_admissible_return S T f hf hfull E k m A L N₀ N₁ M hL h₀ h₁ hk hm hoff
        hD hJ ⟨1, mem_closedBall_self hr.le⟩ (fun t ht => (hsteps t ht).1) hM c h htrace⟩

end LowDimensionalTopology.Geometry.GeodesicRigidity.ArcReturn
