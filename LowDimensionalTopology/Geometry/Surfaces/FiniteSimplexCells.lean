/-
Copyright (c) 2026 gpt-lean-low-dimensional-topology contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology contributors
-/
module
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Topology.CWComplex.Classical.Finite
public import LowDimensionalTopology.External.TauCeti.Topology.CWComplex.Classical.FiniteCWType
public import LowDimensionalTopology.External.LeanPool.ClassificationOfSurfaces.Triangulation
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FunProp
/-!
# Finite barycentric realizations as classical finite CW complexes

The characteristic maps are constructed from actual cube-to-simplex homeomorphisms.
All nonempty subfaces are indexed by their cardinality. Open cells have exactly
that positive support; closed cells are the actual supported barycentric faces.
Thus their boundary maps land in lower-dimensional cells, and their finite union
is precisely the original realization. The final consumer applies the already
proved Moise triangulation to the same compact surface.

This constructs the Mathlib CW structure; no finite-CW certificate is supplied.
-/
@[expose] public section
noncomputable section
open Set Metric Topology
open scoped BigOperators
namespace LowDimensionalTopology.Geometry.Surfaces.SimplexCW

def coordinateSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}

def strictCoordinateSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 < x i) ∧ ∑ i, x i < 1}

theorem coordinateSimplex_isClosed (n : ℕ) : IsClosed (coordinateSimplex n) := by
  have h : coordinateSimplex n =
      (⋂ i, {x : Fin n → ℝ | 0 ≤ x i}) ∩ {x | ∑ i, x i ≤ 1} := by
    ext x
    simp [coordinateSimplex]
  rw [h]
  exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_le (by fun_prop) continuous_const)

theorem coordinateSimplex_isCompact (n : ℕ) : IsCompact (coordinateSimplex n) := by
  apply (isCompact_Icc : IsCompact (Icc (0 : Fin n → ℝ) 1)).of_isClosed_subset
    (coordinateSimplex_isClosed n)
  intro x hx
  refine ⟨hx.1, fun i => ?_⟩
  exact (Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)).trans hx.2

theorem coordinateSimplex_convex (n : ℕ) : Convex ℝ (coordinateSimplex n) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  calc
    a * ∑ i, x i + b * ∑ i, y i ≤ a * 1 + b * 1 :=
      add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
    _ = 1 := by simpa using hab

theorem strictCoordinateSimplex_isOpen (n : ℕ) : IsOpen (strictCoordinateSimplex n) := by
  have h : strictCoordinateSimplex n =
      (⋂ i, {x : Fin n → ℝ | 0 < x i}) ∩ {x | ∑ i, x i < 1} := by
    ext x
    simp [strictCoordinateSimplex]
  rw [h]
  exact (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)).inter
    (isOpen_lt (by fun_prop) continuous_const)

theorem coordinateSimplex_interior (n : ℕ) :
    interior (coordinateSimplex n) = strictCoordinateSimplex n := by
  apply Subset.antisymm
  · intro x hx
    refine ⟨fun i => ?_, ?_⟩
    · have hi := (isOpenMap_eval i).mapsTo_interior
        (s := coordinateSimplex n) (t := Ici (0 : ℝ)) (fun y hy => hy.1 i) hx
      simpa only [interior_Ici, mem_Ioi] using hi
    · cases n with
      | zero => simp
      | succ n =>
        let L : (Fin (n + 1) → ℝ) →L[ℝ] ℝ := ∑ i, ContinuousLinearMap.proj i
        have hL : Function.Surjective L := by
          intro r
          refine ⟨Pi.single 0 r, ?_⟩
          simp [L]
        have hi := L.toLinearMap.isOpenMap_of_finiteDimensional hL |>.mapsTo_interior
          (s := coordinateSimplex (n + 1)) (t := Iic (1 : ℝ))
          (fun y hy => by simpa [L] using hy.2) hx
        simpa [L] using hi
  · apply interior_maximal
    · intro x hx
      exact ⟨fun i => (hx.1 i).le, hx.2.le⟩
    · exact strictCoordinateSimplex_isOpen n

theorem coordinateSimplex_interior_nonempty (n : ℕ) :
    (interior (coordinateSimplex n)).Nonempty := by
  rw [coordinateSimplex_interior]
  refine ⟨fun _ => (1 : ℝ) / (n + 1), fun _ => by positivity, ?_⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn : (0 : ℝ) < n + 1 := by positivity
  rw [mul_one_div]
  exact (div_lt_one hn).2 (lt_add_one (n : ℝ))

/-- Actual ambient coordinates carrying the cube ball onto the full simplex. -/
theorem exists_coordinateSimplex_homeomorph (n : ℕ) :
    ∃ e : (Fin n → ℝ) ≃ₜ (Fin n → ℝ),
      e '' ball 0 1 = strictCoordinateSimplex n ∧
      e '' closedBall 0 1 = coordinateSimplex n := by
  obtain ⟨e, hi, hc, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (coordinateSimplex_convex n) (coordinateSimplex_interior_nonempty n)
    (coordinateSimplex_isCompact n).isBounded
  refine ⟨e.symm, ?_, ?_⟩
  · rw [← hi]
    simpa [image_image, Function.comp_def] using coordinateSimplex_interior n
  · rw [← hc]
    simpa [image_image, Function.comp_def] using (coordinateSimplex_isClosed n).closure_eq

def simplexAmbientHomeomorph (n : ℕ) : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) :=
  (exists_coordinateSimplex_homeomorph n).choose

theorem simplexAmbientHomeomorph_image_ball (n : ℕ) :
    simplexAmbientHomeomorph n '' ball 0 1 = strictCoordinateSimplex n :=
  (exists_coordinateSimplex_homeomorph n).choose_spec.1

theorem simplexAmbientHomeomorph_image_closedBall (n : ℕ) :
    simplexAmbientHomeomorph n '' closedBall 0 1 = coordinateSimplex n :=
  (exists_coordinateSimplex_homeomorph n).choose_spec.2

/-- The actual coordinate clamp; it fixes the entire closed cube. -/
def cubeClamp (n : ℕ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => max (-1) (min 1 (x i))

theorem cubeClamp_continuous (n : ℕ) : Continuous (cubeClamp n) := by
  apply continuous_pi
  intro i
  exact continuous_const.max (continuous_const.min (continuous_apply i))

theorem cubeClamp_mem (n : ℕ) (x : Fin n → ℝ) : cubeClamp n x ∈ closedBall 0 1 := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
  intro i
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem cubeClamp_eq (n : ℕ) {x : Fin n → ℝ} (hx : x ∈ closedBall 0 1) :
    cubeClamp n x = x := by
  have h := (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mp
    (mem_closedBall_zero_iff.mp hx)
  funext i
  have hi := abs_le.mp (show |x i| ≤ 1 from h i)
  change max (-1) (min 1 (x i)) = x i
  rw [min_eq_right hi.2, max_eq_right hi.1]

/-- The affine barycentric coordinates before reindexing the vertices. -/
def coordinateWeights (n : ℕ) (x : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.snoc x (1 - ∑ i, x i)

@[simp] theorem coordinateWeights_castSucc (n : ℕ) (x : Fin n → ℝ) (i : Fin n) :
    coordinateWeights n x i.castSucc = x i := by simp [coordinateWeights]

@[simp] theorem coordinateWeights_last (n : ℕ) (x : Fin n → ℝ) :
    coordinateWeights n x (Fin.last n) = 1 - ∑ i, x i := by simp [coordinateWeights]

theorem coordinateWeights_sum (n : ℕ) (x : Fin n → ℝ) :
    ∑ i, coordinateWeights n x i = 1 := by
  rw [Fin.sum_univ_castSucc]
  simp only [coordinateWeights_castSucc, coordinateWeights_last]
  exact add_sub_cancel _ _

theorem coordinateWeights_nonneg (n : ℕ) {x : Fin n → ℝ}
    (hx : x ∈ coordinateSimplex n) : ∀ i, 0 ≤ coordinateWeights n x i := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa using sub_nonneg.mpr hx.2
  · simpa using hx.1 j

theorem coordinateWeights_positive (n : ℕ) {x : Fin n → ℝ}
    (hx : x ∈ strictCoordinateSimplex n) : ∀ i, 0 < coordinateWeights n x i := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa using sub_pos.mpr hx.2
  · simpa using hx.1 j

set_option backward.isDefEq.respectTransparency false in
theorem coordinateWeights_continuous (n : ℕ) : Continuous (coordinateWeights n) := by
  apply continuous_pi
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [coordinateWeights_last]
    fun_prop
  · simpa only [coordinateWeights_castSucc] using continuous_apply j

def barycentricSimplex (V : Type*) [Fintype V] : Set (V → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

def simplexSmallCoordinates (n : ℕ) (y : ↥(barycentricSimplex (Fin (n + 1)))) : Fin n → ℝ :=
  fun i => y.val i.castSucc

theorem simplexSmallCoordinates_mem (n : ℕ) (y : ↥(barycentricSimplex (Fin (n + 1)))) :
    simplexSmallCoordinates n y ∈ coordinateSimplex n := by
  refine ⟨fun i => y.property.1 i.castSucc, ?_⟩
  have hsum := y.property.2
  rw [Fin.sum_univ_castSucc] at hsum
  have hy := y.property.1 (Fin.last n)
  change ∑ i : Fin n, y.val i.castSucc ≤ 1
  linarith

theorem simplexSmallCoordinates_positive (n : ℕ) (y : ↥(barycentricSimplex (Fin (n + 1))))
    (hy : ∀ i, 0 < y.val i) :
    simplexSmallCoordinates n y ∈ strictCoordinateSimplex n := by
  refine ⟨fun i => hy i.castSucc, ?_⟩
  have hsum := y.property.2
  rw [Fin.sum_univ_castSucc] at hsum
  have hlast := hy (Fin.last n)
  change ∑ i : Fin n, y.val i.castSucc < 1
  linarith

theorem coordinateWeights_smallCoordinates (n : ℕ)
    (y : ↥(barycentricSimplex (Fin (n + 1)))) :
    coordinateWeights n (simplexSmallCoordinates n y) = y.val := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [coordinateWeights_last]
    have hsum := y.property.2
    rw [Fin.sum_univ_castSucc] at hsum
    change 1 - ∑ j : Fin n, y.val j.castSucc = y.val (Fin.last n)
    linarith
  · rw [coordinateWeights_castSucc]
    rfl

/-- Total characteristic map; clamping only supplies legitimate values away from the closed cell. -/
def simplexCharacteristic (n : ℕ) (x : Fin n → ℝ) : ↥(barycentricSimplex (Fin (n + 1))) :=
  ⟨coordinateWeights n (simplexAmbientHomeomorph n (cubeClamp n x)),
    coordinateWeights_nonneg n (by
      rw [← simplexAmbientHomeomorph_image_closedBall]
      exact ⟨cubeClamp n x, cubeClamp_mem n x, rfl⟩), coordinateWeights_sum n _⟩

def simplexCharacteristicInverse (n : ℕ) (y : ↥(barycentricSimplex (Fin (n + 1)))) :
    Fin n → ℝ :=
  (simplexAmbientHomeomorph n).symm (simplexSmallCoordinates n y)

theorem simplexCharacteristic_inverse_mem (n : ℕ)
    (y : ↥(barycentricSimplex (Fin (n + 1)))) :
    simplexCharacteristicInverse n y ∈ closedBall 0 1 := by
  have hy := simplexSmallCoordinates_mem n y
  rw [← simplexAmbientHomeomorph_image_closedBall] at hy
  obtain ⟨x, hx, he⟩ := hy
  simpa [simplexCharacteristicInverse, ← he] using hx

theorem simplexCharacteristic_rightInverse (n : ℕ)
    (y : ↥(barycentricSimplex (Fin (n + 1)))) :
    simplexCharacteristic n (simplexCharacteristicInverse n y) = y := by
  apply Subtype.ext
  change coordinateWeights n
    (simplexAmbientHomeomorph n (cubeClamp n (simplexCharacteristicInverse n y))) = y.val
  rw [cubeClamp_eq n (simplexCharacteristic_inverse_mem n y)]
  simp only [simplexCharacteristicInverse, Homeomorph.apply_symm_apply]
  exact coordinateWeights_smallCoordinates n y

theorem simplexCharacteristic_leftInverse (n : ℕ) {x : Fin n → ℝ}
    (hx : x ∈ closedBall 0 1) :
    simplexCharacteristicInverse n (simplexCharacteristic n x) = x := by
  change (simplexAmbientHomeomorph n).symm
    (fun i => coordinateWeights n (simplexAmbientHomeomorph n (cubeClamp n x)) i.castSucc) = x
  simp only [coordinateWeights_castSucc]
  rw [cubeClamp_eq n hx, Homeomorph.symm_apply_apply]

set_option backward.isDefEq.respectTransparency false in
theorem simplexCharacteristic_continuous (n : ℕ) : Continuous (simplexCharacteristic n) :=
  ((coordinateWeights_continuous n).comp
    ((simplexAmbientHomeomorph n).continuous.comp (cubeClamp_continuous n))).subtype_mk _

set_option backward.isDefEq.respectTransparency false in
theorem simplexCharacteristicInverse_continuous (n : ℕ) :
    Continuous (simplexCharacteristicInverse n) := by
  apply (simplexAmbientHomeomorph n).symm.continuous.comp
  exact continuous_pi fun i => (continuous_apply i.castSucc).comp continuous_subtype_val

/-- A genuine open simplex cell with its full closed characteristic map. -/
def simplexCell (n : ℕ) : PartialEquiv (Fin n → ℝ) ↥(barycentricSimplex (Fin (n + 1))) where
  toFun := simplexCharacteristic n
  invFun := simplexCharacteristicInverse n
  source := ball 0 1
  target := {y | ∀ i, 0 < y.val i}
  map_source' := by
    intro x hx
    have hs : simplexAmbientHomeomorph n x ∈ strictCoordinateSimplex n := by
      rw [← simplexAmbientHomeomorph_image_ball]
      exact ⟨x, hx, rfl⟩
    change ∀ i, 0 < coordinateWeights n (simplexAmbientHomeomorph n (cubeClamp n x)) i
    rw [cubeClamp_eq n (ball_subset_closedBall hx)]
    exact coordinateWeights_positive n hs
  map_target' := by
    intro y hy
    have hs := simplexSmallCoordinates_positive n y hy
    rw [← simplexAmbientHomeomorph_image_ball] at hs
    obtain ⟨x, hx, he⟩ := hs
    simpa [simplexCharacteristicInverse, ← he] using hx
  left_inv' := fun _ hx => simplexCharacteristic_leftInverse n (ball_subset_closedBall hx)
  right_inv' := fun y _ => simplexCharacteristic_rightInverse n y

section FiniteFaces
variable {V : Type*} [Fintype V] [DecidableEq V]

def faceEmbedding {n : ℕ} (s : Finset V) (e : Fin (n + 1) ≃ ↥s)
    (a : Fin (n + 1) → ℝ) : V → ℝ :=
  fun v => if hv : v ∈ s then a (e.symm ⟨v, hv⟩) else 0

omit [Fintype V] in
@[simp] theorem faceEmbedding_vertex {n : ℕ} (s : Finset V)
    (e : Fin (n + 1) ≃ ↥s) (a : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    faceEmbedding s e a (e i).val = a i := by
  simp [faceEmbedding]

omit [Fintype V] in
theorem faceEmbedding_outside {n : ℕ} (s : Finset V)
    (e : Fin (n + 1) ≃ ↥s) (a : Fin (n + 1) → ℝ) {v : V} (hv : v ∉ s) :
    faceEmbedding s e a v = 0 := by simp [faceEmbedding, hv]

theorem faceEmbedding_sum {n : ℕ} (s : Finset V)
    (e : Fin (n + 1) ≃ ↥s) (a : Fin (n + 1) → ℝ) :
    ∑ v, faceEmbedding s e a v = ∑ i, a i := by
  calc
    ∑ v, faceEmbedding s e a v = ∑ v ∈ s, faceEmbedding s e a v := by
      exact (Finset.sum_subset (Finset.subset_univ s)
        (fun v _ hv => faceEmbedding_outside s e a hv)).symm
    _ = ∑ v : ↥s, faceEmbedding s e a v.val := (Finset.sum_attach s _).symm
    _ = ∑ i, a i := by
      rw [← e.sum_comp]
      simp only [faceEmbedding_vertex]

def faceClosed (s : Finset V) : Set (V → ℝ) :=
  {y | y ∈ barycentricSimplex V ∧ ∀ v ∉ s, y v = 0}

def faceOpen (s : Finset V) : Set (V → ℝ) :=
  {y | y ∈ barycentricSimplex V ∧ ∀ v, 0 < y v ↔ v ∈ s}

theorem faceEmbedding_mem_closed {n : ℕ} (s : Finset V)
    (e : Fin (n + 1) ≃ ↥s) (a : ↥(barycentricSimplex (Fin (n + 1)))) :
    faceEmbedding s e a.val ∈ faceClosed s := by
  refine ⟨⟨fun v => ?_, ?_⟩, fun v hv => faceEmbedding_outside s e a.val hv⟩
  · by_cases hv : v ∈ s
    · simpa [faceEmbedding, hv] using a.property.1 (e.symm ⟨v, hv⟩)
    · simp [faceEmbedding, hv]
  · rw [faceEmbedding_sum]
    exact a.property.2

theorem faceEmbedding_mem_open {n : ℕ} (s : Finset V)
    (e : Fin (n + 1) ≃ ↥s) (a : ↥(barycentricSimplex (Fin (n + 1))))
    (ha : ∀ i, 0 < a.val i) : faceEmbedding s e a.val ∈ faceOpen s := by
  refine ⟨(faceEmbedding_mem_closed s e a).1, fun v => ?_⟩
  by_cases hv : v ∈ s
  · simpa [faceEmbedding, hv] using ha (e.symm ⟨v, hv⟩)
  · simp [faceEmbedding, hv]

omit [Fintype V] in
theorem faceEmbedding_continuous {n : ℕ} (s : Finset V)
    (e : Fin (n + 1) ≃ ↥s) : Continuous (faceEmbedding s e) := by
  apply continuous_pi
  intro v
  by_cases hv : v ∈ s
  · simpa [faceEmbedding, hv] using continuous_apply (e.symm ⟨v, hv⟩)
  · simp only [faceEmbedding, dite_eq_right hv]
    exact continuous_const

omit [Fintype V] in
theorem faceEmbedding_reconstruct {n : ℕ} (s : Finset V)
    (e : Fin (n + 1) ≃ ↥s) {y : V → ℝ} (hy : ∀ v ∉ s, y v = 0) :
    faceEmbedding s e (fun i => y (e i).val) = y := by
  funext v
  by_cases hv : v ∈ s
  · simp [faceEmbedding, hv]
  · simpa [faceEmbedding, hv] using (hy v hv).symm

theorem faceCoordinates_mem_simplex {n : ℕ} (s : Finset V)
    (e : Fin (n + 1) ≃ ↥s) {y : V → ℝ} (hy : y ∈ faceClosed s) :
    (fun i => y (e i).val) ∈ barycentricSimplex (Fin (n + 1)) := by
  refine ⟨fun i => hy.1.1 _, ?_⟩
  rw [← faceEmbedding_sum s e (fun i => y (e i).val), faceEmbedding_reconstruct s e hy.2]
  exact hy.1.2

omit [DecidableEq V] in
theorem faceOpen_subset_closed (s : Finset V) : faceOpen s ⊆ faceClosed s := by
  intro y hy
  refine ⟨hy.1, fun v hv => ?_⟩
  exact le_antisymm (not_lt.mp (fun h => hv ((hy.2 v).mp h))) (hy.1.1 v)

def faceCharacteristic {n : ℕ} (s : Finset V) (e : Fin (n + 1) ≃ ↥s)
    (x : Fin n → ℝ) : V → ℝ :=
  faceEmbedding s e (simplexCharacteristic n x).val

def faceCharacteristicInverse {n : ℕ} (s : Finset V) (e : Fin (n + 1) ≃ ↥s)
    (y : V → ℝ) : Fin n → ℝ :=
  (simplexAmbientHomeomorph n).symm (fun i => y (e i.castSucc).val)

theorem faceCharacteristic_mem_closed {n : ℕ} (s : Finset V)
    (e : Fin (n + 1) ≃ ↥s) (x : Fin n → ℝ) :
    faceCharacteristic s e x ∈ faceClosed s := faceEmbedding_mem_closed s e _

omit [Fintype V] in
theorem faceCharacteristic_leftInverse {n : ℕ} (s : Finset V)
    (e : Fin (n + 1) ≃ ↥s) {x : Fin n → ℝ} (hx : x ∈ closedBall 0 1) :
    faceCharacteristicInverse s e (faceCharacteristic s e x) = x := by
  unfold faceCharacteristicInverse faceCharacteristic
  simp only [faceEmbedding_vertex]
  exact simplexCharacteristic_leftInverse n hx

theorem faceCharacteristic_rightInverse {n : ℕ} (s : Finset V)
    (e : Fin (n + 1) ≃ ↥s) {y : V → ℝ} (hy : y ∈ faceClosed s) :
    faceCharacteristic s e (faceCharacteristicInverse s e y) = y := by
  let a : ↥(barycentricSimplex (Fin (n + 1))) :=
    ⟨fun i => y (e i).val, faceCoordinates_mem_simplex s e hy⟩
  change faceEmbedding s e (simplexCharacteristic n (simplexCharacteristicInverse n a)).val = y
  rw [simplexCharacteristic_rightInverse]
  exact faceEmbedding_reconstruct s e hy.2

theorem faceCharacteristic_inverse_mem {n : ℕ} (s : Finset V)
    (e : Fin (n + 1) ≃ ↥s) {y : V → ℝ} (hy : y ∈ faceClosed s) :
    faceCharacteristicInverse s e y ∈ closedBall 0 1 := by
  let a : ↥(barycentricSimplex (Fin (n + 1))) :=
    ⟨fun i => y (e i).val, faceCoordinates_mem_simplex s e hy⟩
  exact simplexCharacteristic_inverse_mem n a

omit [Fintype V] in
theorem faceCharacteristic_continuous {n : ℕ} (s : Finset V)
    (e : Fin (n + 1) ≃ ↥s) : Continuous (faceCharacteristic s e) :=
  (faceEmbedding_continuous s e).comp
    (continuous_subtype_val.comp (simplexCharacteristic_continuous n))

omit [Fintype V] [DecidableEq V] in
theorem faceCharacteristicInverse_continuous {n : ℕ} (s : Finset V)
    (e : Fin (n + 1) ≃ ↥s) : Continuous (faceCharacteristicInverse s e) := by
  apply (simplexAmbientHomeomorph n).symm.continuous.comp
  exact continuous_pi fun i => continuous_apply (e i.castSucc).val

/-- The cell with exactly these positive barycentric coordinates, in the original ambient space. -/
def faceCell {n : ℕ} (s : Finset V) (e : Fin (n + 1) ≃ ↥s) :
    PartialEquiv (Fin n → ℝ) (V → ℝ) where
  toFun := faceCharacteristic s e
  invFun := faceCharacteristicInverse s e
  source := ball 0 1
  target := faceOpen s
  map_source' := by
    intro x hx
    exact faceEmbedding_mem_open s e _ ((simplexCell n).map_source hx)
  map_target' := by
    intro y hy
    let a : ↥(barycentricSimplex (Fin (n + 1))) :=
      ⟨fun i => y (e i).val, faceCoordinates_mem_simplex s e (faceOpen_subset_closed s hy)⟩
    exact (simplexCell n).map_target (show ∀ i, 0 < a.val i from
      fun i => (hy.2 _).mpr (e i).property)
  left_inv' := fun _ hx => faceCharacteristic_leftInverse s e (ball_subset_closedBall hx)
  right_inv' := fun _ hy => faceCharacteristic_rightInverse s e (faceOpen_subset_closed s hy)

theorem faceCell_image_closedBall {n : ℕ} (s : Finset V)
    (e : Fin (n + 1) ≃ ↥s) : faceCell s e '' closedBall 0 1 = faceClosed s := by
  apply Subset.antisymm
  · rintro _ ⟨x, _, rfl⟩
    exact faceCharacteristic_mem_closed s e x
  · intro y hy
    exact ⟨faceCharacteristicInverse s e y, faceCharacteristic_inverse_mem s e hy,
      faceCharacteristic_rightInverse s e hy⟩

theorem faceCell_image_ball {n : ℕ} (s : Finset V)
    (e : Fin (n + 1) ≃ ↥s) : faceCell s e '' ball 0 1 = faceOpen s :=
  (faceCell s e).image_source_eq_target

def complexRealization (F : Finset (Finset V)) : Set (V → ℝ) :=
  {y | y ∈ barycentricSimplex V ∧ ∃ s ∈ F, ∀ v ∉ s, y v = 0}

def ComplexCell (F : Finset (Finset V)) (n : ℕ) :=
  {s : Finset V // (∃ t ∈ F, s ⊆ t) ∧ s.card = n + 1}

instance complexCell_finite (F : Finset (Finset V)) (n : ℕ) : Finite (ComplexCell F n) := by
  unfold ComplexCell
  infer_instance

def complexCellEnum {F : Finset (Finset V)} {n : ℕ} (c : ComplexCell F n) :
    Fin (n + 1) ≃ ↥c.val :=
  Fintype.equivOfCardEq (by simpa using c.property.2.symm)

def complexCellMap {F : Finset (Finset V)} (n : ℕ) (c : ComplexCell F n) :
    PartialEquiv (Fin n → ℝ) (V → ℝ) :=
  faceCell c.val (complexCellEnum c)

def positiveSupport (y : V → ℝ) : Finset V := by
  classical
  exact Finset.univ.filter fun v => 0 < y v

omit [DecidableEq V] in
theorem positiveSupport_nonempty {y : V → ℝ} (hy : y ∈ barycentricSimplex V) :
    (positiveSupport y).Nonempty := by
  classical
  by_contra h
  have hz : ∀ v, y v = 0 := by
    intro v
    apply le_antisymm _ (hy.1 v)
    apply not_lt.mp
    intro hv
    exact h ⟨v, by simpa [positiveSupport] using hv⟩
  have hsum := hy.2
  simp [hz] at hsum

theorem positiveSupport_subset {s : Finset V} {y : V → ℝ} (hy : y ∈ faceClosed s) :
    positiveSupport y ⊆ s := by
  classical
  intro v hv
  have hp : 0 < y v := by simpa [positiveSupport] using hv
  by_contra hn
  rw [hy.2 v hn] at hp
  exact (lt_irrefl _ hp)

omit [DecidableEq V] in
theorem mem_faceClosed_positiveSupport {y : V → ℝ} (hy : y ∈ barycentricSimplex V) :
    y ∈ faceClosed (positiveSupport y) := by
  classical
  refine ⟨hy, fun v hv => ?_⟩
  apply le_antisymm _ (hy.1 v)
  apply not_lt.mp
  intro hp
  exact hv (by simpa [positiveSupport] using hp)

theorem complexCellMap_pairwiseDisjoint (F : Finset (Finset V)) :
    (univ : Set (Σ n, ComplexCell F n)).PairwiseDisjoint
      (fun ni => complexCellMap ni.1 ni.2 '' ball 0 1) := by
  rintro ⟨n, c⟩ _ ⟨m, d⟩ _ hne
  change Disjoint (faceCell c.val (complexCellEnum c) '' ball 0 1)
    (faceCell d.val (complexCellEnum d) '' ball 0 1)
  rw [faceCell_image_ball, faceCell_image_ball]
  apply disjoint_left.2
  intro y hy hd
  have hcd : c.val = d.val := by
    ext v
    exact (hy.2 v).symm.trans (hd.2 v)
  have hnm : n = m := by
    have hc := c.property.2
    have hd := d.property.2
    rw [hcd] at hc
    omega
  subst m
  exact hne (congrArg (Sigma.mk n) (Subtype.ext hcd))

theorem complexCellMap_mapsTo (F : Finset (Finset V)) (n : ℕ) (c : ComplexCell F n) :
    MapsTo (complexCellMap n c) (sphere 0 1)
      (⋃ (m < n) (d : ComplexCell F m), complexCellMap m d '' closedBall 0 1) := by
  classical
  intro x hx
  let y := complexCellMap n c x
  have hy : y ∈ faceClosed c.val := faceCharacteristic_mem_closed _ _ _
  have hs := positiveSupport_subset hy
  have hsn := positiveSupport_nonempty hy.1
  have hneq : positiveSupport y ≠ c.val := by
    intro he
    have hopen : y ∈ faceOpen c.val := by
      refine ⟨hy.1, fun v => ?_⟩
      simpa [positiveSupport] using (show v ∈ positiveSupport y ↔ v ∈ c.val by rw [he])
    have hpre : (complexCellMap n c).symm y ∈ ball 0 1 :=
      (complexCellMap n c).map_target hopen
    have hinv : (complexCellMap n c).symm y = x :=
      faceCharacteristic_leftInverse c.val (complexCellEnum c) (sphere_subset_closedBall hx)
    rw [hinv] at hpre
    exact (disjoint_left.mp sphere_disjoint_ball) hx hpre
  have hlt : (positiveSupport y).card < c.val.card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs, hneq⟩)
  let m := (positiveSupport y).card - 1
  have hmc : (positiveSupport y).card = m + 1 := by
    have := Finset.card_pos.mpr hsn
    dsimp [m]
    omega
  have hmn : m < n := by
    rw [c.property.2, hmc] at hlt
    omega
  let d : ComplexCell F m := ⟨positiveSupport y, by
    obtain ⟨t, ht, hct⟩ := c.property.1
    exact ⟨t, ht, hs.trans hct⟩, hmc⟩
  refine mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨hmn, mem_iUnion.mpr ⟨d, ?_⟩⟩⟩
  change y ∈ faceCell d.val (complexCellEnum d) '' closedBall 0 1
  rw [faceCell_image_closedBall]
  exact mem_faceClosed_positiveSupport hy.1

theorem complexCellMap_union (F : Finset (Finset V)) :
    ⋃ (n : ℕ) (c : ComplexCell F n), complexCellMap n c '' closedBall 0 1 =
      complexRealization F := by
  classical
  apply Subset.antisymm
  · intro y hy
    obtain ⟨n, hy⟩ := mem_iUnion.mp hy
    obtain ⟨c, hy⟩ := mem_iUnion.mp hy
    change y ∈ faceCell c.val (complexCellEnum c) '' closedBall 0 1 at hy
    rw [faceCell_image_closedBall] at hy
    refine ⟨hy.1, ?_⟩
    obtain ⟨t, ht, hct⟩ := c.property.1
    exact ⟨t, ht, fun v hv => hy.2 v (fun h => hv (hct h))⟩
  · rintro y ⟨hy, t, ht, hyt⟩
    let m := (positiveSupport y).card - 1
    have hmc : (positiveSupport y).card = m + 1 := by
      have := Finset.card_pos.mpr (positiveSupport_nonempty hy)
      dsimp [m]
      omega
    let c : ComplexCell F m :=
      ⟨positiveSupport y, ⟨t, ht, positiveSupport_subset ⟨hy, hyt⟩⟩, hmc⟩
    refine mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨c, ?_⟩⟩
    change y ∈ faceCell c.val (complexCellEnum c) '' closedBall 0 1
    rw [faceCell_image_closedBall]
    exact mem_faceClosed_positiveSupport hy

omit [DecidableEq V] in
theorem complexCell_eventually_empty (F : Finset (Finset V)) :
    ∀ᶠ n in Filter.atTop, IsEmpty (ComplexCell F n) := by
  filter_upwards [Filter.eventually_ge_atTop (Fintype.card V)] with n hn
  refine ⟨fun c => ?_⟩
  have h := Finset.card_le_univ c.val
  rw [c.property.2] at h
  omega

/-- The actual finite family of barycentric simplexes, with all its genuine faces, is a finite CW complex. -/
@[instance_reducible] def finiteGeometricCW (F : Finset (Finset V)) :
    Topology.CWComplex (complexRealization F) :=
  Topology.CWComplex.mkFinite _ (ComplexCell F) complexCellMap
    (complexCell_eventually_empty F) (fun _ => inferInstance)
    (fun _ _ => rfl)
    (fun _ c => (faceCharacteristic_continuous c.val (complexCellEnum c)).continuousOn)
    (fun _ c => (faceCharacteristicInverse_continuous c.val (complexCellEnum c)).continuousOn)
    (complexCellMap_pairwiseDisjoint F) (complexCellMap_mapsTo F) (complexCellMap_union F)

theorem finiteGeometricCW_finite (F : Finset (Finset V)) :
    let := finiteGeometricCW F
    Topology.RelCWComplex.Finite (complexRealization F) :=
  Topology.CWComplex.finite_mkFinite _ (ComplexCell F) complexCellMap
    (complexCell_eventually_empty F) (fun _ => inferInstance)
    (fun _ _ => rfl)
    (fun _ c => (faceCharacteristic_continuous c.val (complexCellEnum c)).continuousOn)
    (fun _ c => (faceCharacteristicInverse_continuous c.val (complexCellEnum c)).continuousOn)
    (complexCellMap_pairwiseDisjoint F) (complexCellMap_mapsTo F) (complexCellMap_union F)

/-- The finite CW structure is on the original Moise barycentric realization. -/
theorem geometricRealization_finiteCWType (F : Finset (Finset V)) :
    TauCeti.FiniteCWType
      ↥(LeanEval.Topology.ClassificationOfSurfaces.GeometricRealization V F) := by
  let := finiteGeometricCW F
  let := finiteGeometricCW_finite F
  change TauCeti.FiniteCWType ↥(complexRealization F)
  infer_instance

end FiniteFaces

/-- The actual triangulation homeomorphism carries the constructed finite CW type to its given surface. -/
theorem triangulatedSurface_finiteCWType {S : Type} [TopologicalSpace S]
    (T : LeanEval.Topology.ClassificationOfSurfaces.GeometricTriangulation S) :
    TauCeti.FiniteCWType S := by
  let := geometricRealization_finiteCWType T.faces
  exact T.homeo.symm.finiteCWType

open scoped Manifold in
/-- Compact connected topological surfaces, with their actual half-space charts, have finite CW type. -/
theorem compactSurface_finiteCWType (S : Type) [TopologicalSpace S] [T2Space S]
    [ConnectedSpace S] [CompactSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (modelWithCornersEuclideanHalfSpace 2) 0 S] : TauCeti.FiniteCWType S := by
  obtain ⟨T⟩ := LeanEval.Topology.ClassificationOfSurfaces.moise_triangulation S
  exact triangulatedSurface_finiteCWType T
end LowDimensionalTopology.Geometry.Surfaces.SimplexCW
