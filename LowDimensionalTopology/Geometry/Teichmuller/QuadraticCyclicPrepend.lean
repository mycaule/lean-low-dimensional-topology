/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticCyclicAxis
public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticPathReversal

/-! A new copy of a path can be prepended to a locally minimizing periodic chain. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC Filter
open scoped ENNReal NNReal


namespace CyclicQuadratic
variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    {a b c d : S} {q : S → ℂ → ℂ}

def Short (q : S → ℂ → ℂ) (γ : Path a b) : Prop :=
  ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t →
    phiLengthOn q γ s t = phiDistRS q (γ.extend s) (γ.extend t)

theorem short_of_minimum [IsManifold 𝓘(ℂ) ω S] (hq : IsHolQuadDiff q) {γ : Path a b}
    (hf : phiLengthPath q γ < ⊤) (hm : ∀ η : Path a b, phiLengthPath q γ ≤ phiLengthPath q η) :
    Short q γ := by
  intro s hs t ht hst
  simpa only [γ.extend_apply hs, γ.extend_apply ht] using
    quadratic_finite_minimum_interval_eq_distance hq γ hf hm ⟨s, hs⟩ ⟨t, ht⟩ hst

theorem Short.seam {α : Path a b} {β : Path b c} (h : Short q (α.trans β))
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    phiDistRS q (α.extend s) (β.extend t) = phiLengthOn q α s 1 + phiLengthOn q β 0 t := by
  have h₁ : s / 2 ≤ 1 / 2 := by linarith [hs.2]
  have h₂ : 1 / 2 ≤ (t+1) / 2 := by linarith [ht.1]
  have hm := h (s/2) ⟨by linarith [hs.1], by linarith⟩ ((t+1)/2)
    ⟨by linarith, by linarith [ht.2]⟩ (h₁.trans h₂)
  rw [quadratic_lengthOn_trans_cross q α β h₁ h₂, Path.extend_trans_of_le_half α β h₁,
    Path.extend_trans_of_half_le α β h₂, show 2*(s/2) = s by ring,
    show 2*((t+1)/2)-1 = t by ring] at hm
  exact hm.symm

theorem Short.left {α : Path a b} {β : Path b c} (h : Short q (α.trans β)) :
    Short q α := by
  intro s hs t ht hst
  have h₁ : s / 2 ≤ 1 / 2 := by linarith [hs.2]
  have h₂ : t / 2 ≤ 1 / 2 := by linarith [ht.2]
  have h₃ : s / 2 ≤ t / 2 := by linarith
  have hm := h (s/2) ⟨by linarith [hs.1], by linarith⟩ (t/2)
    ⟨by linarith [ht.1], by linarith⟩ h₃
  rw [quadratic_lengthOn_trans_left q α β h₃ h₂, Path.extend_trans_of_le_half α β h₁,
    Path.extend_trans_of_le_half α β h₂, show 2*(s/2) = s by ring,
    show 2*(t/2) = t by ring] at hm
  exact hm

theorem prepend {α : Path a b} {β : Path b c} {γ : Path c d}
    (hab : Short q (α.trans β)) (hbc : Short q (β.trans γ)) :
    IsPhiGeodesicRS q (α.trans (β.trans γ)) := by
  apply isPhiGeodesicRS_trans_of_seam q α _ hab.left hbc (ε := 1/2) (by norm_num)
  intro s hs t ht _ h₁
  rw [Path.extend_trans_of_le_half β γ h₁,
    quadratic_lengthOn_trans_left q β γ ht.1 h₁, mul_zero]
  exact hab.seam hs ⟨by linarith [ht.1], by linarith⟩

end CyclicQuadratic

end LowDimensionalTopology.Geometry.Teichmuller
