module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter08.ProjectionLoops
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.Algebra.Group.Quotient

@[expose] public section

open Set Filter Metric Matrix
open scoped Topology MatrixGroups

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.ArcReturn

noncomputable section

def affinePoint (v : Plane) : ℂ := ⟨v 0 / v 2, v 1 / v 2⟩

def finiteOver (D : Set ℂ) : Set Plane := {v | v 2 ≠ 0 ∧ affinePoint v ∈ D}

theorem continuousAt_affinePoint (v : Plane) (hv : v 2 ≠ 0) : ContinuousAt affinePoint v := by
  change ContinuousAt (fun w : Plane => (⟨w 0 / w 2, w 1 / w 2⟩ : ℂ)) v
  simp only [Complex.mk_eq_add_mul_I]
  fun_prop (disch := assumption)

theorem isOpen_finiteOver {D : Set ℂ} (hD : IsOpen D) : IsOpen (finiteOver D) := by
  apply isOpen_iff_mem_nhds.mpr
  intro v hv
  have hvd := hv.1
  filter_upwards [(isOpen_ne_fun (continuous_apply (2 : Fin 3)) continuous_const).mem_nhds hvd,
    (continuousAt_affinePoint v hvd).preimage_mem_nhds (hD.mem_nhds hv.2)] with w hwd hw
  exact ⟨hwd, hw⟩

def param (t : ℝ) : Line := ![t, 1]

def columns (k m : ℝ) (M : Mat) (t : ℝ) : Fin 8 → Plane :=
  let u := param t
  let v := (lower M).mulVec u
  ![vertex, zeroCenter k (lower M), infinityCenter m (upper M), base u,
    sideLift 0 k u, base v, sideLift 1 m v, base ((upper M).mulVec v)]

@[fun_prop] theorem continuous_param : Continuous param := by
  apply continuous_pi
  intro i
  fin_cases i <;> dsimp [param] <;> fun_prop

@[fun_prop] theorem continuous_base : Continuous base := by
  apply continuous_pi
  intro i
  fin_cases i <;> dsimp [base] <;> fun_prop

@[fun_prop] theorem continuous_sideLift (i : Fin 2) (k : ℝ) : Continuous (sideLift i k) := by
  apply continuous_pi
  intro j
  fin_cases j <;> dsimp [sideLift] <;> fun_prop

attribute [local fun_prop] continuous_lower continuous_upper continuous_zeroCenter
  continuous_infinityCenter

theorem continuous_column (k m : ℝ) (i : Fin 8) :
    Continuous fun p : Mat × ℝ => columns k m p.1 p.2 i := by
  fin_cases i <;> dsimp [columns] <;> fun_prop

def admissible (E : Plane ≃L[ℝ] Plane) (D : Set ℂ) (I : Set ℝ)
    (k m : ℝ) (M : Mat) (t : ℝ) : Prop :=
  M 1 1 ≠ 0 ∧ M.det ≠ 0 ∧
    (∀ i, E (columns k m M t i) ∈ finiteOver D) ∧
    M.mulVec (param t) 1 ≠ 0 ∧ M.mulVec (param t) 0 / M.mulVec (param t) 1 ∈ I

theorem exists_return_neighborhood (E : Plane ≃L[ℝ] Plane) {D : Set ℂ} (hD : IsOpen D)
    {I : Set ℝ} (hI : IsOpen I) {t₀ : ℝ} (ht : t₀ ∈ I) {k m : ℝ}
    (hp : E vertex ∈ finiteOver D) (hx : E (base (param t₀)) ∈ finiteOver D)
    (h₀ : E (sideLift 0 k (param t₀)) ∈ finiteOver D)
    (h₁ : E (sideLift 1 m (param t₀)) ∈ finiteOver D) :
    ∃ (G : Set PSL(2, ℝ)) (r : ℝ), IsOpen G ∧ 1 ∈ G ∧ 0 < r ∧ closedBall t₀ r ⊆ I ∧
      ∀ g ∈ G, ∃ M : SL(2, ℝ), (M : PSL(2, ℝ)) = g ∧
        ∀ t ∈ closedBall t₀ r, admissible E D I k m (M : Mat) t := by
  have hz (i : Fin 8) : E (columns k m 1 t₀ i) ∈ finiteOver D := by
    fin_cases i <;> simp [columns] <;> assumption
  have hall : ∀ᶠ p : Mat × ℝ in 𝓝 (1, t₀), ∀ i, E (columns k m p.1 p.2 i) ∈ finiteOver D :=
    eventually_all.mpr fun i => ((isOpen_finiteOver hD).preimage
      (E.continuous.comp (continuous_column k m i))).mem_nhds (hz i)
  let out := fun p : Mat × ℝ => p.1.mulVec (param p.2)
  have hout : Continuous out := continuous_fst.matrix_mulVec (continuous_param.comp continuous_snd)
  have h0 : out (1, t₀) 0 = t₀ := by simp [out, param]
  have h1 : out (1, t₀) 1 = 1 := by simp [out, param]
  have h1d : out (1, t₀) 1 ≠ 0 := h1.trans_ne one_ne_zero
  have ho (i : Fin 2) : Continuous fun p => out p i := (continuous_apply i).comp hout
  have hfin : ContinuousAt (fun p => out p 0 / out p 1) (1, t₀) :=
    (ho 0).continuousAt.div (ho 1).continuousAt h1d
  have hS : {p : Mat × ℝ | admissible E D I k m p.1 p.2} ∈ 𝓝 (1, t₀) := by
    have he : Continuous fun p : Mat × ℝ => p.1 1 1 := continuous_fst.matrix_elem 1 1
    have he' : (1 : Mat) 1 1 ≠ 0 := by simp
    have hdet : (1 : Mat).det ≠ 0 := by simp
    have hfinal : out (1, t₀) 0 / out (1, t₀) 1 ∈ I := by simpa only [h0, h1, div_one] using ht
    filter_upwards [(isOpen_ne_fun he continuous_const).mem_nhds he',
      (isOpen_ne_fun continuous_fst.matrix_det continuous_const).mem_nhds hdet,
      hall, (isOpen_ne_fun (ho 1) continuous_const).mem_nhds h1d,
      hfin.preimage_mem_nhds (hI.mem_nhds hfinal)] with p hd hdet' hcols hden him
    exact ⟨hd, hdet', hcols, hden, him⟩
  obtain ⟨U, V, hU, hone, hV, htV, hUV⟩ := mem_nhds_prod_iff'.mp hS
  obtain ⟨r, hr, hrV⟩ := nhds_basis_closedBall.mem_iff.mp ((hV.inter hI).mem_nhds ⟨htV, ht⟩)
  let W : Set SL(2, ℝ) := (fun M : SL(2, ℝ) => (M : Mat)) ⁻¹' U
  have hW : IsOpen W := hU.preimage continuous_subtype_val
  let q : SL(2, ℝ) → PSL(2, ℝ) := QuotientGroup.mk
  have hq : IsOpenMap q := QuotientGroup.isOpenMap_coe
  refine ⟨q '' W, r, hq W hW, ⟨1, hone, rfl⟩, hr, fun t ht' => (hrV ht').2, ?_⟩
  rintro _ ⟨M, hM, rfl⟩
  refine ⟨M, rfl, ?_⟩
  intro t ht'
  exact @hUV ((M : Mat), t) ⟨hM, (hrV ht').1⟩

end

end LowDimensionalTopology.Geometry.GeodesicRigidity.ArcReturn
