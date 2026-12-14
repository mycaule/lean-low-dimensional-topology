/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.MeasuredProngContinuation

/-! On overlaps the two measured profile lengths agree all the way to the singularity. -/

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
namespace Sheet
variable {m : ℕ} {A B : Sheet m} {d : ℝ} {h : OpenPartialHomeomorph X ℂ}

theorem radial {w : ℂ} (hw : w ∈ A.domain d) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    t • w ∈ A.domain d := by
  have hs (x : ℝ) (hx : x ∈ Icc (-d) d) : t * x ∈ Icc (-d) d := by
    rw [mem_Icc] at hx
    apply abs_le.mp
    rw [abs_mul, abs_of_pos ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg x) ht.2).trans (abs_le.mpr hx)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simpa only [smul_re, smul_eq_mul] using hs _ hw.1.1
  · simpa only [smul_im, smul_eq_mul] using hs _ hw.1.2
  · change 0 < A.k.re * _ ∨ 0 < A.k.im * _
    rw [smul_re, smul_im, smul_eq_mul, smul_eq_mul, mul_left_comm, mul_left_comm A.k.im]
    exact hw.2.imp (mul_pos ht.1) (mul_pos ht.1)

theorem along_radius {w v : ℂ} (hw : w ∈ A.domain d) (hv : v ∈ B.domain d)
    (he : A.map w = B.map v) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    A.map (t • w) = B.map (t • v) := by
  have hpow : w ^ 2 = v ^ 2 := by
    rw [← A.pow (A.sector_ne hw.2), he, B.pow (B.sector_ne hv.2)]
  refine compare_on (convex_Ioc (0 : ℝ) 1).isPreconnected
    (u := fun t : ℝ => t • w) (v := fun t : ℝ => t • v) (by fun_prop) (by fun_prop)
    (fun _ hx => (radial hw hx).2) (fun _ hx => (radial hv hx).2) ?_
    (s := 1) ⟨zero_lt_one, le_rfl⟩ (by simpa using he) t ht
  intro x _
  rw [real_smul, real_smul, mul_pow, mul_pow, hpow]

theorem radial_mass (hfit : Fits (m := m) h d)
    {w v : ℂ} (hw : w ∈ A.domain d) (hv : v ∈ B.domain d)
    (he : A.map w = B.map v) (L : ℂ →L[ℝ] ℝ)
    {P Q : Profile d} (hP : Calibrated F (fun x => P (L (A.read h x))) (A.back h '' A.domain d))
    (hQ : Calibrated F (fun x => Q (L (B.read h x))) (B.back h '' B.domain d))
    (hL : ∀ z ∈ square d, L z ∈ Icc (-d) d)
    (hw' : L w ≠ 0) (hv' : L v ≠ 0)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    |P (L w) - P (r * L w)| = |Q (L v) - Q (r * L v)| := by
  let t := interpolation r 1
  have ht (s) : t s ∈ Ioc (0 : ℝ) 1 := by
    obtain ⟨hl, hu⟩ := interpolation_mem (left_mem_Icc.mpr hr.2.le)
      (right_mem_Icc.mpr hr.2.le) s
    exact ⟨hr.1.trans_le hl, hu⟩
  have hti : Function.Injective t := by
    intro s s' heq
    unfold t interpolation at heq
    exact Subtype.ext (mul_right_cancel₀ (sub_ne_zero.mpr hr.2.ne')
      (by linarith : (s : ℝ) * (1 - r) = (s' : ℝ) * (1 - r)))
  let c := fun s => A.back h (t s • w)
  have hc (s) : c s = B.back h (t s • v) := congrArg h.symm (along_radius hw hv he (ht s))
  have hc₀ : Continuous c := (A.frame hfit).continuous.comp_continuous
    (show Continuous fun s => t s • w by unfold t interpolation; fun_prop)
    (fun s => radial hw (ht s))
  have hA (s) : c s ∈ A.back h '' A.domain d := mem_image_of_mem _ (radial hw (ht s))
  have hB (s) : c s ∈ B.back h '' B.domain d := ⟨_, radial hv (ht s), (hc s).symm⟩
  have hPA (s) : L (A.read h (c s)) = t s * L w := by
    rw [show c s = A.back h (t s • w) from rfl, (A.frame hfit).inverse (radial hw (ht s)),
      map_smul, smul_eq_mul]
  have hQB (s) : L (B.read h (c s)) = t s * L v := by
    rw [hc, (B.frame hfit).inverse (radial hv (ht s)), map_smul, smul_eq_mul]
  have hi : Function.Injective ((fun x => P (L (A.read h x))) ∘ c) := by
    intro x y hxy
    have heq := P.mono.injOn (hL _ ((A.frame hfit).mem (hA x)).1)
      (hL _ ((A.frame hfit).mem (hA y)).1) hxy
    rw [hPA, hPA] at heq
    exact hti (mul_right_cancel₀ hw' heq)
  have hj : Function.Injective ((fun x => Q (L (B.read h x))) ∘ c) := by
    intro x y hxy
    have heq := Q.mono.injOn (hL _ ((B.frame hfit).mem (hB x)).1)
      (hL _ ((B.frame hfit).mem (hB y)).1) hxy
    rw [hQB, hQB] at heq
    exact hti (mul_right_cancel₀ hv' heq)
  obtain ⟨a, ha⟩ := hP.1.exists_arc c hc₀ hA hi
  have heq : (a.curve : unitInterval → X) = c := funext ha
  have h₁ := hP.2 a (heq.symm ▸ hA) (heq.symm ▸ hi)
  have h₂ := hQ.2 a (heq.symm ▸ hB) (heq.symm ▸ hj)
  have h₃ := h₁.symm.trans h₂
  simp only [heq, hPA, hQB] at h₃
  simpa [t, interpolation] using h₃

end Sheet

end LowDimensionalTopology.Geometry.Teichmuller.Measured
