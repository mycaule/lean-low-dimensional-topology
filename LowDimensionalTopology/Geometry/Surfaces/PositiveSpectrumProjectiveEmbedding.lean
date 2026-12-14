/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.PositiveSpectrumCoshRecurrences

/-! Actual nondegenerate four-class trace recurrences recover the
absolute positive scale continuously from the entire normalized spectrum.
Consequently any embedding by that entire spectrum remains an embedding
in the existing common-positive-scale quotient topology. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace LowDimensionalTopology.Geometry.Surfaces

open Auxiliary.Analysis

universe u v

variable {X : Type u} [TopologicalSpace X] {Y : Type v}

/-- The actual trace recurrence forbids different positive spectra
belonging to the same common-scale ray. -/
theorem projectivizePositiveSpectrum_injective_of_coshRecurrences
    (L : Y → PositiveSpectrum X) (hL : Function.Injective L)
    (hrec : PositiveSpectrumCoshRecurrences L) :
    Function.Injective (projectivizePositiveSpectrum ∘ L) := by
  intro p q hpq
  obtain ⟨s, hs, hscale⟩ := (projectivizePositiveSpectrum_eq_iff (L p) (L q)).mp hpq
  obtain ⟨a, b, c, d, hmean, hneq⟩ := hrec q
  have hbase : Real.cosh ((L q a : ℝ) / 2) + Real.cosh ((L q b : ℝ) / 2) =
      Real.cosh (((L q c : ℝ) + (L q d : ℝ)) / 2) +
        Real.cosh (((L q c : ℝ) - (L q d : ℝ)) / 2) := by
    have h := coshMeanDifference_half_eq (L q a) (L q b) (L q c) (L q d) 1
    simp only [coshMeanDifference, one_mul] at h
    linarith [hmean q]
  have hscaled : Real.cosh (s * ((L q a : ℝ) / 2)) + Real.cosh (s * ((L q b : ℝ) / 2)) =
      Real.cosh (s * (((L q c : ℝ) + (L q d : ℝ)) / 2)) +
        Real.cosh (s * (((L q c : ℝ) - (L q d : ℝ)) / 2)) := by
    have h : coshMeanDifference ((L q a : ℝ) / 2) ((L q b : ℝ) / 2)
        (((L q c : ℝ) + (L q d : ℝ)) / 2) (((L q c : ℝ) - (L q d : ℝ)) / 2) s = 0 := by
      rw [coshMeanDifference_half_eq, ← hscale a, ← hscale b, ← hscale c, ← hscale d]
      exact sub_eq_zero.mpr (hmean p)
    dsimp [coshMeanDifference] at h
    linarith
  have he : s = 1 := cosh_mean_scale_eq_one _ _ _ _ s hs hbase
    (coshMean_half_spread_ne _ _ _ _ (L q a).property.le (L q b).property.le
      (L q c).property.le (L q d).property.le hneq) hscaled
  apply hL
  funext e
  apply Subtype.ext
  simpa only [he, one_mul] using hscale e

/-- The same actual recurrences make the complete normalized positive
spectrum an embedding whenever the original complete spectrum is one. -/
theorem isEmbedding_normalizePositiveSpectrum_of_coshRecurrences
    [TopologicalSpace Y]
    (a₀ : EssentialSimpleFreeClass X) (L : Y → PositiveSpectrum X)
    (hL : IsEmbedding L) (hrec : PositiveSpectrumCoshRecurrences L) :
    IsEmbedding (normalizePositiveSpectrum a₀ ∘ L) := by
  let N := normalizePositiveSpectrum a₀ ∘ L
  have hN : Continuous N := (continuous_normalizePositiveSpectrum a₀).comp hL.continuous
  have hNinj : Function.Injective N := by
    intro p q hpq
    apply projectivizePositiveSpectrum_injective_of_coshRecurrences L hL.injective hrec
    exact (projectivize_normalizePositiveSpectrum a₀ (L p)).symm.trans
      ((congrArg projectivizePositiveSpectrum hpq).trans
        (projectivize_normalizePositiveSpectrum a₀ (L q)))
  let repr : range N → Y := fun p => Classical.choose p.property
  have hrepr (p : range N) : N (repr p) = p.val := Classical.choose_spec p.property
  let recover : range N → PositiveSpectrum X := fun p => L (repr p)
  let scale : range N → ℝ := fun p => (recover p a₀ : ℝ)
  have hscale (p : range N) : 0 < scale p := (recover p a₀).property
  have hval (p : range N) (e : EssentialSimpleFreeClass X) :
      (recover p e : ℝ) = scale p * (p.val e : ℝ) := by
    have h := congrArg (fun f : PositiveSpectrum X => (f e : ℝ)) (hrepr p)
    change (recover p e : ℝ) / scale p = (p.val e : ℝ) at h
    exact ((div_eq_iff (ne_of_gt (hscale p))).mp h).trans (mul_comm _ _)
  have hscaleCont : Continuous scale := by
    apply continuous_iff_continuousAt.mpr
    intro p
    obtain ⟨a, b, c, d, hmean, hneq⟩ := hrec (repr p)
    let A : range N → ℝ := fun q => (q.val a : ℝ) / 2
    let B : range N → ℝ := fun q => (q.val b : ℝ) / 2
    let C : range N → ℝ := fun q => ((q.val c : ℝ) + (q.val d : ℝ)) / 2
    let D : range N → ℝ := fun q => ((q.val c : ℝ) - (q.val d : ℝ)) / 2
    have hroot (q : range N) : coshMeanDifference (A q) (B q) (C q) (D q) (scale q) = 0 := by
      change coshMeanDifference ((q.val a : ℝ) / 2) ((q.val b : ℝ) / 2)
        (((q.val c : ℝ) + (q.val d : ℝ)) / 2) (((q.val c : ℝ) - (q.val d : ℝ)) / 2) (scale q) = 0
      rw [coshMeanDifference_half_eq]
      have hm := hmean (repr q)
      change Real.cosh ((recover q a : ℝ) / 2) + Real.cosh ((recover q b : ℝ) / 2) =
        2 * Real.cosh ((recover q c : ℝ) / 2) * Real.cosh ((recover q d : ℝ) / 2) at hm
      simp only [hval] at hm
      exact sub_eq_zero.mpr hm
    have hneq' : max (p.val a : ℝ) (p.val b : ℝ) ≠ (p.val c : ℝ) + (p.val d : ℝ) := by
      intro he
      apply hneq
      change max (recover p a : ℝ) (recover p b : ℝ) = (recover p c : ℝ) + (recover p d : ℝ)
      rw [hval, hval, hval, hval, ← mul_max_of_nonneg _ _ (hscale p).le, he, mul_add]
    have hcoord (e : EssentialSimpleFreeClass X) : Continuous (fun q : range N => (q.val e : ℝ)) :=
      continuous_subtype_val.comp ((continuous_apply e).comp continuous_subtype_val)
    apply continuousAt_coshMean_positive_root A B C D scale
      ((hcoord a).div_const 2) ((hcoord b).div_const 2)
      (((hcoord c).add (hcoord d)).div_const 2) (((hcoord c).sub (hcoord d)).div_const 2)
      hscale hroot p
    exact coshMean_half_spread_ne _ _ _ _ (p.val a).property.le (p.val b).property.le
      (p.val c).property.le (p.val d).property.le hneq'
  have hRecover : Continuous recover := by
    apply continuous_pi
    intro e
    apply Continuous.subtype_mk
    have hcoord : Continuous (fun p : range N => (p.val e : ℝ)) :=
      continuous_subtype_val.comp ((continuous_apply e).comp continuous_subtype_val)
    have hh : Continuous (fun p : range N => scale p * (p.val e : ℝ)) := hscaleCont.mul hcoord
    exact hh.congr (fun p => (hval p e).symm)
  let fN : Y → range N := fun y => ⟨N y, mem_range_self y⟩
  have hfN : Continuous fN := hN.subtype_mk _
  have hcomp : recover ∘ fN = L := by
    funext y
    apply congrArg L
    exact hNinj (hrepr (fN y))
  have hEmb : IsEmbedding fN := IsEmbedding.of_comp hfN hRecover (hcomp ▸ hL)
  exact IsEmbedding.subtypeVal.comp hEmb

/-- The unchanged full positive-spectrum embedding survives actual
positive projectivization whenever its original trace recurrences hold. -/
theorem isEmbedding_projectivizePositiveSpectrum_of_coshRecurrences
    [TopologicalSpace Y]
    (a₀ : EssentialSimpleFreeClass X) (L : Y → PositiveSpectrum X)
    (hL : IsEmbedding L) (hrec : PositiveSpectrumCoshRecurrences L) :
    IsEmbedding (projectivizePositiveSpectrum ∘ L) :=
  (isEmbedding_projectivizePositiveSpectrum_iff_normalize a₀ L hL.continuous).mpr
    (isEmbedding_normalizePositiveSpectrum_of_coshRecurrences a₀ L hL hrec)

end LowDimensionalTopology.Geometry.Surfaces
