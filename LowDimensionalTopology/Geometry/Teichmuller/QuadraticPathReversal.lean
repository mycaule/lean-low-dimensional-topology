/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticPiecewiseSmoothPath

/-! Path reversal preserves the Lipschitz chart definition of quadratic length. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC Filter
open scoped ENNReal NNReal

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {a b : X}
  (q : X → ℂ → ℂ)

private theorem reflected_integral (u : ℂ → ℝ≥0∞) (f : ℝ → ℂ) (s t : ℝ) :
    (∫⁻ x in Ioo (1 - t) (1 - s),
        u (f (1 - x)) * ‖deriv (fun y => f (1 - y)) x‖ₑ) =
      ∫⁻ x in Ioo s t, u (f x) * ‖deriv f x‖ₑ := by
  have hi : (fun x : ℝ => 1 - x) '' Ioo (1 - t) (1 - s) = Ioo s t := by
    ext x
    constructor
    · rintro ⟨y, ⟨h, h'⟩, rfl⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h, h'⟩
      exact ⟨1 - x, ⟨by linarith, by linarith⟩, by ring⟩
  have he : MeasurableEmbedding (fun x : ℝ => 1 - x) :=
    (Homeomorph.subLeft (1 : ℝ)).measurableEmbedding
  simp only [deriv_comp_const_sub, eNorm_neg]
  simpa only [hi] using (volume.measurePreserving_sub_left (1 : ℝ)).setLIntegral_comp_emb he
    (fun x => u (f x) * ‖deriv f x‖ₑ) (Ioo (1 - t) (1 - s))

theorem phiLengthOn_symm_le (γ : Path a b) (s t : ℝ) :
    phiLengthOn q γ.symm s t ≤ phiLengthOn q γ (1 - t) (1 - s) := by
  unfold phiLengthOn
  refine le_iInf fun n => le_iInf fun τ => le_iInf fun y => le_iInf fun h => ?_
  obtain ⟨h0, hn, hm, hpc⟩ := h
  let σ := fun i : Fin (n + 1) => 1 - τ i.rev
  have hσ : Monotone σ :=
    fun _ _ h => sub_le_sub_left (hm (Fin.rev_le_rev.mpr h)) _
  refine iInf_le_of_le n (iInf_le_of_le σ (iInf_le_of_le (fun i => y i.rev)
    (iInf_le_of_le ⟨by simp [σ, hn], by simp [σ, h0], hσ, ?_⟩ ?_)))
  · intro i
    obtain ⟨hc, K, hK⟩ := hpc i.rev
    simp only [σ, Fin.rev_castSucc, Fin.rev_succ, Path.extend_symm]
    have hs : MapsTo (fun x => 1 - x)
        (Icc (1 - τ i.rev.succ) (1 - τ i.rev.castSucc)) (Icc (τ i.rev.castSucc) (τ i.rev.succ)) :=
      fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩
    refine ⟨?_, K, LipschitzOnWith.of_dist_le_mul ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact hc (mem_image_of_mem _ (hs hx))
    · intro u hu v hv
      simpa only [dist_sub_left] using hK.dist_le_mul _ (hs hu) _ (hs hv)
  · refine le_of_eq ?_
    refine Fintype.sum_equiv Fin.revPerm _ _ ?_
    intro i
    simp only [σ, Path.extend_symm, Fin.rev_castSucc, Fin.rev_succ]
    exact reflected_integral (phiDensity (q (y i.rev)))
      (fun u => chartAt ℂ (y i.rev) (γ.extend u)) _ _

theorem phiLengthOn_symm (γ : Path a b) (s t : ℝ) :
    phiLengthOn q γ.symm s t = phiLengthOn q γ (1 - t) (1 - s) :=
  le_antisymm (phiLengthOn_symm_le q γ s t)
    (by simpa using phiLengthOn_symm_le q γ.symm (1 - t) (1 - s))

theorem phiLengthPath_symm (γ : Path a b) :
    phiLengthPath q γ.symm = phiLengthPath q γ := by
  simp only [phiLengthPath, phiLengthOn_symm, sub_self, sub_zero]

theorem phiDistRS_comm (x y : X) : phiDistRS q x y = phiDistRS q y x := by
  have aux (x y : X) : phiDistRS q x y ≤ phiDistRS q y x := by
    refine le_iInf fun γ => iInf_le_of_le γ.symm (phiLengthPath_symm q γ).le
  exact le_antisymm (aux x y) (aux y x)

theorem isPhiGeodesicRS_symm {γ : Path a b} (h : IsPhiGeodesicRS q γ) :
    IsPhiGeodesicRS q γ.symm := by
  have hrev (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : 1 - x ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩
  intro x hx
  obtain ⟨δ, hd, hm⟩ := h _ (hrev x hx)
  refine ⟨δ, hd, ?_⟩
  intro s hs t ht h₁ h₂ h₃
  rw [phiLengthOn_symm, Path.extend_symm, phiDistRS_comm]
  exact hm _ (hrev t ht) _ (hrev s hs) (by linarith) (by linarith) (by linarith)


end LowDimensionalTopology.Geometry.Teichmuller
