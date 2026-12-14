/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.MeasuredRadialProfileLimit

/-! Gluing the finite family of measured sheets without changing the underlying prong number. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller.Measured
open Surfaces Filter
open scoped ENNReal NNReal

open Metric

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
  {F : SingularMeasuredFoliation R}


open Complex
variable {m : ℕ} {A B : Sheet m} {d : ℝ} {h : OpenPartialHomeomorph X ℂ}
    {G : SingularMeasuredFoliation R}

structure Family (F G : SingularMeasuredFoliation R) (h : OpenPartialHomeomorph X ℂ)
    (m : ℕ) (d : ℝ) where
  pos : 0 < d
  fits : Sheet.Fits (m := m) h d
  first : Sheet m → Profile d
  second : Sheet m → Profile d
  real : ∀ A, Calibrated G (fun x => first A (A.read h x).re) (A.back h '' A.domain d)
  imag : ∀ A, Calibrated F (fun x => second A (A.read h x).im) (A.back h '' A.domain d)

namespace Family
variable (M : Family F G h m d)

def transform (A : Sheet m) := pair (M.first A) (M.second A)

theorem scaled_sector (A B : Sheet m) {v : ℂ} (hv : v ∈ square d)
    {s : ℝ} (hs : s = 1 ∨ s = -1) :
    s • M.transform B v ∈ A.sector ↔ s • v ∈ A.sector := by
  rcases hs with rfl | rfl
  · simp only [one_smul, Sheet.sector, Set.mem_ofPred_eq, transform, pair,
      (M.first B).mul_pos M.pos hv.1 A.real, (M.second B).mul_pos M.pos hv.2 A.imag]
  · have hr : -A.k.re = 1 ∨ -A.k.re = -1 := by rcases A.real with h | h <;> simp [h]
    have hi : -A.k.im = 1 ∨ -A.k.im = -1 := by rcases A.imag with h | h <;> simp [h]
    simp only [neg_smul, one_smul, Sheet.sector, Set.mem_ofPred_eq, neg_re, neg_im,
      mul_neg, ← neg_mul, transform, pair,
      (M.first B).mul_pos M.pos hv.1 hr, (M.second B).mul_pos M.pos hv.2 hi]

theorem sector {w : ℂ} (hw : w ∈ A.domain d) : M.transform A w ∈ A.sector := by
  simpa only [one_smul] using
    (M.scaled_sector A A hw.1 (s := 1) (Or.inl rfl)).mpr (by simpa using hw.2)

theorem transformed_sign {w v : ℂ} (hw : w ∈ A.domain d) (hv : v ∈ B.domain d)
    (he : A.map w = B.map v) {s : ℝ} (hs : s = 1 ∨ s = -1) (hsv : w = s • v) :
    M.transform A w = s • M.transform B v := by
  apply Complex.ext
  · rw [smul_re, smul_eq_mul]
    exact Sheet.radial_profile M.pos M.fits hw hv he reCLM
      (M.real A) (M.real B) (fun _ hz => hz.1) hs hsv
  · rw [smul_im, smul_eq_mul]
    exact Sheet.radial_profile M.pos M.fits hw hv he imCLM
      (M.imag A) (M.imag B) (fun _ hz => hz.2) hs hsv

theorem compare_sign {u v : ℂ} (hu : u ∈ A.sector) (hv : v ∈ B.sector)
    (he : A.map u = B.map v) : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ u = s • v := by
  have he' : u ^ 2 = v ^ 2 := by
    rw [← A.pow (A.sector_ne hu), he, B.pow (B.sector_ne hv)]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he' with h | h
  · exact ⟨1, Or.inl rfl, by simpa⟩
  · exact ⟨-1, Or.inr rfl, by simpa⟩

def chord (u v : ℂ) (t : ℝ) : ℂ := (1 - t) • u + t • v

theorem chord_mem {w : ℂ} (hw : w ∈ A.domain d) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    chord w (M.transform A w) t ∈ A.sector := by
  rcases hw.2 with h | h
  · have hp := Sheet.slide_pos h (((M.first A).mul_pos M.pos hw.1.1 A.real).mpr h)
      (⟨t, ht⟩ : unitInterval)
    left
    rw [chord, add_re, smul_re, smul_re]
    exact hp
  · have hp := Sheet.slide_pos h (((M.second A).mul_pos M.pos hw.1.2 A.imag).mpr h)
      (⟨t, ht⟩ : unitInterval)
    right
    rw [chord, add_im, smul_im, smul_im]
    exact hp

theorem glue {w v : ℂ} (hw : w ∈ A.domain d) (hv : v ∈ B.domain d)
    (he : A.map w = B.map v) :
    A.map (M.transform A w) = B.map (M.transform B v) := by
  obtain ⟨s, hs, hs'⟩ := compare_sign hw.2 hv.2 he
  have h' := M.transformed_sign hw hv he hs hs'
  have hp (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1) :
      chord w (M.transform A w) t ^ 2 = chord v (M.transform B v) t ^ 2 := by
    rw [chord, chord, h', hs']
    rcases hs with rfl | rfl
    · simp
    · simp only [neg_smul, one_smul, smul_neg, ← neg_add, neg_sq]
  have hsame := Sheet.compare_on (convex_Icc (0 : ℝ) 1).isPreconnected
    (u := chord w (M.transform A w)) (v := chord v (M.transform B v))
    (by unfold chord; fun_prop) (by unfold chord; fun_prop)
    (fun _ ht => M.chord_mem hw ht) (fun _ ht => M.chord_mem hv ht)
    hp (left_mem_Icc.mpr zero_le_one) (by simpa [chord]) 1 (right_mem_Icc.mpr zero_le_one)
  simpa [chord] using hsame


theorem sheet_unique {C : Sheet m} (hk : C.k = A.k) {z : ℂ}
    (h : A.map z = C.map z) : A = C := by
  have hc : A.c = C.c := by
    unfold Sheet.map sheet at h
    rw [hk] at h
    exact mul_right_cancel₀ (exp_ne_zero _) h
  cases A
  cases C
  simp_all

theorem separate {w v : ℂ} (hw : w ∈ A.domain d) (hv : v ∈ B.domain d)
    (he : A.map (M.transform A w) = B.map (M.transform B v)) :
    A.map w = B.map v := by
  obtain ⟨s, hs, hsgn⟩ := compare_sign (M.sector hw) (M.sector hv) he
  have hsA : s • v ∈ A.sector := (M.scaled_sector A B hv.1 hs).mp (hsgn ▸ M.sector hw)
  have hsB : s • v ∈ square d := by
    rcases hs with rfl | rfl
    · simpa only [one_smul] using hv.1
    · rw [neg_smul, one_smul]
      exact ⟨by simp only [neg_re]; constructor <;> linarith [hv.1.1.1, hv.1.1.2],
        by simp only [neg_im]; constructor <;> linarith [hv.1.2.1, hv.1.2.2]⟩
  have hpow : B.map v ^ (m + 2) = (s • v) ^ 2 := by
    rw [B.pow (B.sector_ne hv.2)]
    rcases hs with rfl | rfl <;> simp
  obtain ⟨C, hk, hC⟩ := Sheet.exists_at m (A.sector_ne hsA) hpow A.real A.imag
  have hC' : s • v ∈ C.domain d :=
    ⟨hsB, by unfold Sheet.sector; rw [hk]; exact hsA⟩
  have hval := M.transformed_sign hC' hv hC hs rfl
  have hmain : M.transform A w = M.transform C (s • v) := hsgn.trans hval.symm
  have hsame : A = C := by
    apply sheet_unique hk (z := M.transform A w)
    exact he.trans ((M.glue hC' hv hC).symm.trans (congrArg C.map hmain.symm))
  subst C
  have hwe : w = s • v := injOn_pair _ _ hw.1 hsB hmain
  rwa [hwe]

end Family

end LowDimensionalTopology.Geometry.Teichmuller.Measured
