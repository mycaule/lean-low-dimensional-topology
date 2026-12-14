module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter14.SourcePencils
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.Dual

/-! # Intersection of two lifted connectors in homogeneous Klein coordinates -/

@[expose] public section
noncomputable section

open Function Set Matrix
open scoped UpperHalfPlane MatrixGroups

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.Assembly

open Hyperbolic Surfaces ArcReturn

private theorem cross_columns_ne {a b : ℍ} (h : a ≠ b) : pointColumn a ⨯₃ pointColumn b ≠ 0 := by
  intro he
  have h₀ := congrFun he (0 : Fin 3)
  have h₁ := congrFun he (1 : Fin 3)
  apply h
  apply halfPlaneKleinCoordinate_injective
  apply Complex.ext
  · change 1 * (halfPlaneKleinCoordinate b).re - (halfPlaneKleinCoordinate a).re * 1 = 0 at h₁
    linarith
  · change (halfPlaneKleinCoordinate a).im * 1 - 1 * (halfPlaneKleinCoordinate b).im = 0 at h₀
    linarith

theorem connector_normal {a b : ℍ} (hab : a ≠ b) {N : HalfPlaneLine}
    (ha : a ∈ N.carrier) (hb : b ∈ N.carrier) :
    ∀ z : ℍ, z ∈ N.carrier ↔ (pointColumn a ⨯₃ pointColumn b) ⬝ᵥ pointColumn z = 0 := by
  let n := pointColumn a ⨯₃ pointColumn b
  let d := dotProductEquiv ℝ (Fin 3) n
  have hd : d ≠ 0 := by
    intro h
    exact cross_columns_ne hab ((dotProductEquiv ℝ (Fin 3)).injective (h.trans (map_zero _).symm))
  have hdim := Module.Dual.finrank_ker_add_one_of_ne_zero hd
  rw [Module.finrank_fin_fun] at hdim
  have ha' : pointColumn a ∈ LinearMap.ker d := by
    change (pointColumn a ⨯₃ pointColumn b) ⬝ᵥ pointColumn a = 0
    rw [dotProduct_comm]
    exact dot_self_cross (pointColumn a) (pointColumn b)
  have hb' : pointColumn b ∈ LinearMap.ker d := by
    change (pointColumn a ⨯₃ pointColumn b) ⬝ᵥ pointColumn b = 0
    rw [dotProduct_comm]
    exact dot_cross_self (pointColumn a) (pointColumn b)
  obtain ⟨M,hM⟩ := exists_halfPlaneLine_of_kleinPlane (LinearMap.ker d) (by omega) hab ha' hb'
  have he := N.eq_of_two_points M hab ha hb ((hM a).mpr ha') ((hM b).mpr hb')
  exact he.symm ▸ hM

theorem cross_at_intersection {a b c d z : ℍ} {L M : HalfPlaneLine}
    (hab : a ≠ b) (hcd : c ≠ d) (hLM : L ≠ M)
    (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) (hc : c ∈ M.carrier) (hd : d ∈ M.carrier)
    (hz : z ∈ L.carrier) (hz' : z ∈ M.carrier) :
    Collapse.Proportional ((pointColumn a ⨯₃ pointColumn b) ⨯₃ (pointColumn c ⨯₃ pointColumn d))
      (pointColumn z) := by
  let n := pointColumn a ⨯₃ pointColumn b
  let m := pointColumn c ⨯₃ pointColumn d
  have hn : n ≠ 0 := cross_columns_ne hab
  have hm : m ≠ 0 := cross_columns_ne hcd
  have hl (w) : w ∈ L.carrier ↔ n ⬝ᵥ pointColumn w = 0 := connector_normal hab ha hb w
  have hk (w) : w ∈ M.carrier ↔ m ⬝ᵥ pointColumn w = 0 := connector_normal hcd hc hd w
  have hi : n ⨯₃ m ≠ 0 := by
    apply crossProduct_ne_zero_iff_linearIndependent.mpr
    apply (LinearIndependent.pair_iff' hn).mpr
    intro s he
    have hs : s ≠ 0 := fun h => hm (he.symm.trans (by rw [h,zero_smul]))
    apply hLM
    apply HalfPlaneLine.carrier_injective
    ext w
    rw [hl, hk, ← he, smul_dotProduct, smul_eq_mul, mul_eq_zero, or_iff_right hs]
  let x := (halfPlaneKleinCoordinate z).re
  let y := (halfPlaneKleinCoordinate z).im
  have h₁ : n 0*x + n 1*y + n 2 = 0 := by
    have h := (hl z).mp hz
    rw [vec3_dotProduct] at h
    change n 0*x + n 1*y + n 2*1 = 0 at h
    simpa only [mul_one] using h
  have h₂ : m 0*x + m 1*y + m 2 = 0 := by
    have h := (hk z).mp hz'
    rw [vec3_dotProduct] at h
    change m 0*x + m 1*y + m 2*1 = 0 at h
    simpa only [mul_one] using h
  have he : n ⨯₃ m = (n ⨯₃ m) 2 • pointColumn z := by
    funext i
    fin_cases i
    · change n 1*m 2 - n 2*m 1 = (n 0*m 1 - n 1*m 0)*x
      linear_combination n 1*h₂ - m 1*h₁
    · change n 2*m 0 - n 0*m 2 = (n 0*m 1 - n 1*m 0)*y
      linear_combination m 0*h₁ - n 0*h₂
    · exact (mul_one _).symm
  exact ⟨(n ⨯₃ m) 2, fun h => hi (he.trans (by rw [h,zero_smul])), he⟩

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : RiemannSurface X} {R' : RiemannSurface Y}

theorem realized_connectors (S : HyperbolicSurfaceModel R) (T : HyperbolicSurfaceModel R')
    (f : X ≃ Y) (hfull : ∀ L : HalfPlaneLine, ∃ M,
      f '' projectedCarrier S.halfPlaneCover L = projectedCarrier T.halfPlaneCover M)
    {L C D : HalfPlaneLine} {a b z u v A B w w' : ℍ}
    (ha : S.halfPlaneCover a ∉ projectedCarrier S.halfPlaneCover L)
    (hb : S.halfPlaneCover b ∉ projectedCarrier S.halfPlaneCover L)
    (hu : u ∈ L.carrier) (hv : v ∈ L.carrier)
    (haC : a ∈ C.carrier) (hzC : z ∈ C.carrier) (huC : u ∈ C.carrier)
    (hbD : b ∈ D.carrier) (hzD : z ∈ D.carrier) (hvD : v ∈ D.carrier)
    (hCD : projectedCarrier S.halfPlaneCover C ≠ projectedCarrier S.halfPlaneCover D)
    (hA : T.halfPlaneCover A = f (S.halfPlaneCover a)) (hB : T.halfPlaneCover B = f (S.halfPlaneCover b))
    (hw : T.halfPlaneCover w = f (S.halfPlaneCover u)) (hw' : T.halfPlaneCover w' = f (S.halfPlaneCover v)) :
    ∃ g j k : T.halfPlaneDeckGroup, ∃ t : ℍ, T.halfPlaneCover t = f (S.halfPlaneCover z) ∧
      Collapse.Proportional ((pointColumn A ⨯₃ pointColumn (g • w)) ⨯₃
        (pointColumn (j • B) ⨯₃ pointColumn (k • w'))) (pointColumn t) := by
  obtain ⟨M,hM⟩ := hfull C
  obtain ⟨N,hN⟩ := hfull D
  have point {K Q : HalfPlaneLine} (he : f '' projectedCarrier S.halfPlaneCover K =
      projectedCarrier T.halfPlaneCover Q) {x p : ℍ} (hx : x ∈ K.carrier)
      (hp : T.halfPlaneCover p = f (S.halfPlaneCover x)) :
      T.halfPlaneCover p ∈ projectedCarrier T.halfPlaneCover Q := by
    rw [hp,← he]
    exact mem_image_of_mem f (mem_image_of_mem S.halfPlaneCover hx)
  obtain ⟨M',hAM,hM'⟩ := lift_carrier_at T M (point hM haC hA)
  have heM := hM.trans hM'.symm
  obtain ⟨g,hg⟩ := deck_occurrence T M' (point heM huC hw)
  have hzMt : f (S.halfPlaneCover z) ∈ projectedCarrier T.halfPlaneCover M' :=
    heM ▸ mem_image_of_mem f (mem_image_of_mem S.halfPlaneCover hzC)
  obtain ⟨t,htM,ht⟩ := hzMt
  obtain ⟨N',htN,hN'⟩ := lift_carrier_at T N (point hN hzD ht)
  have heN := hN.trans hN'.symm
  obtain ⟨j,hj⟩ := deck_occurrence T N' (point heN hbD hB)
  obtain ⟨k,hk⟩ := deck_occurrence T N' (point heN hvD hw')
  have hneq : M' ≠ N' := by
    intro he
    exact hCD (f.injective.image_injective
      (heM.trans ((congrArg (projectedCarrier T.halfPlaneCover) he).trans heN.symm)))
  have deck (g : T.halfPlaneDeckGroup) (p : ℍ) := (T.mem_halfPlaneDeckGroup g.val).mp g.property p
  have haq : A ≠ g • w := by
    intro he
    have h := f.injective (hA.symm.trans ((congrArg T.halfPlaneCover he).trans ((deck g w).trans hw)))
    exact ha (h.symm ▸ mem_image_of_mem S.halfPlaneCover hu)
  have hbq : j • B ≠ k • w' := by
    intro he
    have h := f.injective (hB.symm.trans ((deck j B).symm.trans
      ((congrArg T.halfPlaneCover he).trans ((deck k w').trans hw'))))
    exact hb (h.symm ▸ mem_image_of_mem S.halfPlaneCover hv)
  exact ⟨g,j,k,t,ht,cross_at_intersection haq hbq hneq hAM hg hj hk htM htN⟩

end LowDimensionalTopology.Geometry.GeodesicRigidity.Assembly
