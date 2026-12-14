module

public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticConcatenationLength
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticLocalGeodesic

/-! Local minimization at actual cyclic path seams. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Teichmuller
open LiZhongQC

variable {X : Type} [TopologicalSpace X]

/-- Joining two original non-pausing clocks creates no constant interval. -/
theorem NativePathHasNoPause.trans {a b c : X} {α : Path a b} {β : Path b c}
    (hα : NativePathHasNoPause α) (hβ : NativePathHasNoPause β) :
    NativePathHasNoPause (α.trans β) := by
  intro s t hst
  by_contra h
  push Not at h
  have hstReal : (s : ℝ) < (t : ℝ) := hst
  let m : ℝ := ((s : ℝ) + t) / 2
  have hsm : (s : ℝ) < m := by dsimp only [m]; linarith
  have hmt : m < (t : ℝ) := by dsimp only [m]; linarith
  have he (u : ℝ) (hu : u ∈ Icc (s : ℝ) (t : ℝ)) :
      (α.trans β).extend u = (α.trans β) s := by
    have huI : u ∈ Icc (0 : ℝ) 1 := ⟨s.property.1.trans hu.1, hu.2.trans t.property.2⟩
    rw [Path.extend_apply _ huI]
    exact h ⟨u, huI⟩ hu
  by_cases hm : m ≤ 1 / 2
  · let a₀ : unitInterval := ⟨2 * (s : ℝ), by constructor <;> linarith [s.property.1]⟩
    let a₁ : unitInterval := ⟨2 * m, by constructor <;> linarith [s.property.1]⟩
    obtain ⟨v, hv, hne⟩ := hα a₀ a₁ (by change 2 * (s : ℝ) < 2 * m; linarith)
    have hv0 : (v : ℝ) / 2 ∈ Icc (s : ℝ) (t : ℝ) := by
      obtain ⟨hvL, hvR⟩ := hv
      change 2 * (s : ℝ) ≤ (v : ℝ) at hvL
      change (v : ℝ) ≤ 2 * m at hvR
      constructor <;> linarith
    have hh := (he ((v : ℝ) / 2) hv0).trans (he (s : ℝ) ⟨le_rfl, hst.le⟩).symm
    rw [Path.extend_trans_of_le_half α β (by have hh : (v : ℝ) ≤ 2 * m := hv.2; linarith),
      Path.extend_trans_of_le_half α β (by linarith)] at hh
    norm_num only [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hh
    rw [α.extend_apply v.property, α.extend_apply a₀.property] at hh
    exact hne hh
  · let b₀ : unitInterval := ⟨2 * m - 1, by constructor <;> linarith [t.property.2]⟩
    let b₁ : unitInterval := ⟨2 * (t : ℝ) - 1, by constructor <;> linarith [t.property.2]⟩
    obtain ⟨v, hv, hne⟩ := hβ b₀ b₁ (by change 2 * m - 1 < 2 * (t : ℝ) - 1; linarith)
    have hv0 : ((v : ℝ) + 1) / 2 ∈ Icc (s : ℝ) (t : ℝ) := by
      obtain ⟨hvL, hvR⟩ := hv
      change 2 * m - 1 ≤ (v : ℝ) at hvL
      change (v : ℝ) ≤ 2 * (t : ℝ) - 1 at hvR
      constructor <;> linarith
    have hh := (he (((v : ℝ) + 1) / 2) hv0).trans (he m ⟨hsm.le, hmt.le⟩).symm
    rw [Path.extend_trans_of_half_le α β (by linarith [v.property.1]),
      Path.extend_trans_of_half_le α β (by linarith)] at hh
    have hcancel : 2 * (((v : ℝ) + 1) / 2) - 1 = v := by ring
    rw [hcancel, β.extend_apply v.property, β.extend_apply b₀.property] at hh
    exact hne hh

/-- Exact minima on the two pieces and on sufficiently short crossing
intervals supply local minimization of their literal concatenation. -/
theorem isPhiGeodesicRS_trans_of_seam [ChartedSpace ℂ X]
    (q : X → ℂ → ℂ) {a b c : X} (α : Path a b) (β : Path b c)
    (hα : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t →
      phiLengthOn q α s t = phiDistRS q (α.extend s) (α.extend t))
    (hβ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t →
      phiLengthOn q β s t = phiDistRS q (β.extend s) (β.extend t))
    {ε : ℝ} (hε : 0 < ε)
    (hseam : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      1 - ε ≤ s → t ≤ ε →
      phiDistRS q (α.extend s) (β.extend t) =
        phiLengthOn q α s 1 + phiLengthOn q β 0 t) :
    IsPhiGeodesicRS q (α.trans β) := by
  intro τ _
  refine ⟨ε / 4, by positivity, ?_⟩
  intro s hs t ht h₁ h₂ h₃
  by_cases hleft : t ≤ 1 / 2
  · rw [quadratic_lengthOn_trans_left q α β h₂.le hleft,
      Path.extend_trans_of_le_half α β (h₂.le.trans hleft),
      Path.extend_trans_of_le_half α β hleft]
    exact hα _ ⟨by linarith [hs.1], by linarith⟩
      _ ⟨by linarith [ht.1], by linarith⟩ (by linarith)
  by_cases hright : 1 / 2 ≤ s
  · rw [quadratic_lengthOn_trans_right q α β h₂.le hright,
      Path.extend_trans_of_half_le α β hright,
      Path.extend_trans_of_half_le α β (hright.trans h₂.le)]
    exact hβ _ ⟨by linarith, by linarith [hs.2]⟩
      _ ⟨by linarith, by linarith [ht.2]⟩ (by linarith)
  rw [quadratic_lengthOn_trans_cross q α β (by linarith) (by linarith),
    Path.extend_trans_of_le_half α β (by linarith),
    Path.extend_trans_of_half_le α β (by linarith)]
  exact (hseam _ ⟨by linarith [hs.1], by linarith⟩
    _ ⟨by linarith, by linarith [ht.2]⟩ (by linarith) (by linarith)).symm

end LowDimensionalTopology.Geometry.Teichmuller
