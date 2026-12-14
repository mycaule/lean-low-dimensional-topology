module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter08.CountableProjectiveReturns

@[expose] public section
noncomputable section

open Set Metric Matrix
open scoped UpperHalfPlane MatrixGroups

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.ArcReturn

open Hyperbolic Surfaces

def arithmeticColumn (E : Plane ≃L[ℝ] Plane) (x y : ℝ) : Plane := E ![x, 1, y]

def arithmeticPoint (E : Plane ≃L[ℝ] Plane) (x y : ℝ) : ℍ := nativePoint (arithmeticColumn E x y)

theorem arithmeticPoint_inj (E : Plane ≃L[ℝ] Plane) {D : Set ℂ} (hD : D ⊆ ball 0 1)
    {x y x' y' : ℝ} (h : arithmeticColumn E x y ∈ finiteOver D)
    (h' : arithmeticColumn E x' y' ∈ finiteOver D)
    (he : arithmeticPoint E x y = arithmeticPoint E x' y') : x = x' ∧ y = y' := by
  let v := arithmeticColumn E x y
  let w := arithmeticColumn E x' y'
  have hp : w 2 • v = v 2 • w := by
    calc
      _ = w 2 • (v 2 • pointColumn (arithmeticPoint E x y)) :=
        congrArg (w 2 • ·) (finite_column hD h)
      _ = v 2 • (w 2 • pointColumn (arithmeticPoint E x' y')) := by rw [he, smul_comm]
      _ = _ := congrArg (v 2 • ·) (finite_column hD h').symm
  have heq : w 2 • (![x,1,y] : Plane) = v 2 • ![x',1,y'] := by
    apply E.injective
    simpa only [map_smul, v, w, arithmeticColumn] using hp
  have hd : w 2 = v 2 := by simpa using congrFun heq (1 : Fin 3)
  rw [hd] at heq
  have hc := smul_right_injective Plane h.1 heq
  exact ⟨congrFun hc 0, congrFun hc 2⟩

def levelForm (horizontal : Bool) (a : ℝ) : Plane →ₗ[ℝ] ℝ :=
  LinearMap.proj (if horizontal then 2 else 0) - a • LinearMap.proj 1

def IsLevelLine (E : Plane ≃L[ℝ] Plane) (horizontal : Bool) (a : ℝ) (L : HalfPlaneLine) : Prop :=
  ∀ z, z ∈ L.carrier ↔ levelForm horizontal a (E.symm (pointColumn z)) = 0

theorem levelLine_at (E : Plane ≃L[ℝ] Plane) {D : Set ℂ} (hD : D ⊆ ball 0 1)
    {b : Bool} {k x y : ℝ} {L : HalfPlaneLine} (hL : IsLevelLine E b k L)
    (h : arithmeticColumn E x y ∈ finiteOver D) :
    arithmeticPoint E x y ∈ L.carrier ↔ (if b then y else x) = k := by
  have he := congrArg (fun u => levelForm b k (E.symm u)) (finite_column hD h)
  change levelForm b k (E.symm (E ![x,1,y])) = levelForm b k (E.symm
    ((arithmeticColumn E x y) 2 • pointColumn (arithmeticPoint E x y))) at he
  rw [E.symm_apply_apply, map_smul, map_smul, smul_eq_mul] at he
  rw [hL]
  calc
    _ ↔ levelForm b k ![x, 1, y] = 0 := by rw [he, mul_eq_zero, or_iff_right h.1]
    _ ↔ _ := by cases b <;> simp [levelForm, sub_eq_zero]

private theorem exists_levelLine (E : Plane ≃L[ℝ] Plane) (b : Bool) (k : ℝ)
    {D : Set ℂ} (hD : D ⊆ ball 0 1) {x y x' y' : ℝ}
    (h : arithmeticColumn E x y ∈ finiteOver D) (h' : arithmeticColumn E x' y' ∈ finiteOver D)
    (hn : (x,y) ≠ (x',y')) (hv : (if b then y else x) = k) (hv' : (if b then y' else x') = k) :
    ∃ L, IsLevelLine E b k L := by
  let f := (levelForm b k).comp E.symm.toLinearMap
  have hf : f ≠ 0 := by
    intro he
    have hh (x y : ℝ) := LinearMap.congr_fun he (E (![x,0,y] : Plane))
    cases b
    · have h := hh 1 0
      simp [f, levelForm] at h
    · have h := hh 0 1
      simp [f, levelForm] at h
  have hr := Module.Dual.finrank_ker_add_one_of_ne_zero hf
  rw [Module.finrank_fin_fun] at hr
  have hmem (u v : ℝ) (hc : arithmeticColumn E u v ∈ finiteOver D) (hk : (if b then v else u) = k) :
      pointColumn (arithmeticPoint E u v) ∈ LinearMap.ker f := by
    apply ((LinearMap.ker f).smul_mem_iff hc.1).mp
    change (arithmeticColumn E u v) 2 • pointColumn (nativePoint (arithmeticColumn E u v)) ∈ f.ker
    rw [← finite_column hD hc, LinearMap.mem_ker]
    change levelForm b k (E.symm (E ![u,1,v])) = 0
    cases b <;> simp_all [levelForm]
  obtain ⟨L, hL⟩ := exists_halfPlaneLine_of_kleinPlane (LinearMap.ker f) (Nat.succ.inj hr)
    (fun he => hn (Prod.ext (arithmeticPoint_inj E hD h h' he).1
      (arithmeticPoint_inj E hD h h' he).2)) (hmem _ _ h hv) (hmem _ _ h' hv')
  exact ⟨L,hL⟩

theorem exists_horizontal_line (E : Plane ≃L[ℝ] Plane) {D : Set ℂ} (hD : D ⊆ ball 0 1)
    {x x' y : ℝ} (hxx : x ≠ x') (h : arithmeticColumn E x y ∈ finiteOver D)
    (h' : arithmeticColumn E x' y ∈ finiteOver D) : ∃ L, IsLevelLine E true y L :=
  exists_levelLine E true y hD h h' (fun he => hxx (congrArg Prod.fst he)) rfl rfl

theorem exists_vertical_line (E : Plane ≃L[ℝ] Plane) {D : Set ℂ} (hD : D ⊆ ball 0 1)
    {x y y' : ℝ} (hyy : y ≠ y') (h : arithmeticColumn E x y ∈ finiteOver D)
    (h' : arithmeticColumn E x y' ∈ finiteOver D) : ∃ L, IsLevelLine E false x L :=
  exists_levelLine E false x hD h h' (fun he => hyy (congrArg Prod.snd he)) rfl rfl

theorem horizontal_infty (E : Plane ≃L[ℝ] Plane) {D : Set ℂ} (hD : D ⊆ ball 0 1)
    (h : E (base ![1,0]) ∈ finiteOver D) {k : ℝ} {L : HalfPlaneLine} (hL : IsLevelLine E true k L) :
    nativePoint (E (base ![1,0])) ∈ L.carrier := by
  have he := congrArg (fun v => levelForm true k (E.symm v)) (finite_column hD h)
  rw [E.symm_apply_apply, map_smul, map_smul, smul_eq_mul] at he
  apply (hL _).mpr
  have hh : (E (base ![1,0])) 2 * levelForm true k (E.symm (pointColumn
      (nativePoint (E (base ![1,0]))))) = 0 := he.symm.trans (by simp [levelForm,base])
  exact (mul_eq_zero.mp hh).resolve_left h.1

theorem arithmetic_infty_ne (E : Plane ≃L[ℝ] Plane) {D : Set ℂ} (hD : D ⊆ ball 0 1)
    (h : E (base ![1,0]) ∈ finiteOver D) {x y : ℝ} (hv : arithmeticColumn E x y ∈ finiteOver D) :
    nativePoint (E (base ![1,0])) ≠ arithmeticPoint E x y := by
  let v := E (base ![1,0])
  let w := arithmeticColumn E x y
  intro he
  have hcol : w 2 • v = v 2 • w := by
    calc
      _ = w 2 • (v 2 • pointColumn (nativePoint v)) := congrArg (w 2 • ·) (finite_column hD h)
      _ = v 2 • (w 2 • pointColumn (arithmeticPoint E x y)) := by rw [he,smul_comm]
      _ = _ := congrArg (v 2 • ·) (finite_column hD hv).symm
  have hh := congrArg (fun u => (E.symm u) 1) hcol
  have hz : w 2 * 0 = v 2 * 1 := by
    simpa only [v, w, arithmeticColumn, map_smul, Pi.smul_apply, smul_eq_mul,
      E.symm_apply_apply, base, Matrix.cons_val_one, Matrix.cons_val_zero] using hh
  exact h.1 (by simpa using hz.symm)

theorem connector_of_arithmetic_collinear (E : Plane ≃L[ℝ] Plane) {D : Set ℂ} (hD : D ⊆ ball 0 1)
    {x y u v r s : ℝ} (hB : arithmeticColumn E x y ∈ finiteOver D)
    (hU : arithmeticColumn E u v ∈ finiteOver D) (hV : arithmeticColumn E r s ∈ finiteOver D)
    (hn : (x,y) ≠ (u,v)) {a b : ℝ} (hv : (![r,1,s] : Plane) = a • ![x,1,y] + b • ![u,1,v]) :
    ∃ C : HalfPlaneLine, arithmeticPoint E x y ∈ C.carrier ∧ arithmeticPoint E u v ∈ C.carrier ∧
      arithmeticPoint E r s ∈ C.carrier := by
  have hu : arithmeticPoint E x y ≠ arithmeticPoint E u v := fun he =>
    hn (Prod.ext (arithmeticPoint_inj E hD hB hU he).1 (arithmeticPoint_inj E hD hB hU he).2)
  obtain ⟨C, hBC, hUC⟩ := exists_halfPlaneLine_through _ _ hu
  obtain ⟨P, _, hC⟩ := exists_kleinLinePlane C
  have hbP : arithmeticColumn E x y ∈ P := by
    rw [finite_column hD hB]
    exact P.smul_mem _ ((hC _).mp hBC)
  have huP : arithmeticColumn E u v ∈ P := by
    rw [finite_column hD hU]
    exact P.smul_mem _ ((hC _).mp hUC)
  refine ⟨C, hBC, hUC, (hC _).mpr (((P.smul_mem_iff hV.1).mp ?_))⟩
  change (arithmeticColumn E r s) 2 • pointColumn (nativePoint (arithmeticColumn E r s)) ∈ P
  rw [← finite_column hD hV]
  change E ![r,1,s] ∈ P
  rw [hv, map_add, map_smul, map_smul]
  exact P.add_mem (P.smul_mem _ hbP) (P.smul_mem _ huP)

end LowDimensionalTopology.Geometry.GeodesicRigidity.ArcReturn
