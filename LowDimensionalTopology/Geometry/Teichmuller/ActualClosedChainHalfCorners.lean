/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import LowDimensionalTopology.Geometry.Teichmuller.ActualClosedChainPolygonCorners
public import LowDimensionalTopology.Geometry.Teichmuller.ActualClockPolygonCornerWithin

/-! All non-joining actual corners lie wholly in one half of the literal
concatenated path, in either selected orientation of its finite side family. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Topology
namespace LowDimensionalTopology.Geometry.Teichmuller
open LiZhongQC LowDimensionalTopology.Unproved.Teichmuller

open scoped Fin.CommRing in
/-- Literal actual side clocks imply the unchanged corner predicate at
all but the original closing vertex, for either positive orientation. -/
theorem actual_closed_chain_follows_polygon_half_corners
    {a b : UpperHalfPlane} {ψ : ℂ → ℂ} (γ : Path a b)
    (n : ℕ) (τ : Fin (n + 2) → unitInterval)
    (c : Fin (n + 1) → ℝ → ℂ) (σ : Fin (n + 1) → unitInterval → unitInterval)
    (hside : ∀ i, IsRegularQuadraticArc ψ (c i) ∧ Continuous (σ i) ∧ StrictMono (σ i) ∧
      σ i 0 = τ i.castSucc ∧ σ i 1 = τ i.succ ∧
      ∀ u : unitInterval, c i (u : ℝ) = (γ (σ i u) : ℂ))
    {φ : ℂ → ℂ} (P : PhiPolygon φ (n + 1)) (a₀ : ℂ) (r : ℝ)
    (hP : (∀ j t, a₀ + (r : ℂ) * P.side j t = c j t) ∨
      (∀ j t, a₀ + (r : ℂ) * P.side j t = reverseCornerLoop c j t)) :
    ∀ j : Fin (n + 1), j ≠ 0 →
      a₀ + (r : ℂ) * P.vert j ≠ (γ ⟨1 / 2, by norm_num⟩ : ℂ) →
      FollowsActualPolygonCorner γ 0 (1 / 2) a₀ r P j ∨
        FollowsActualPolygonCorner γ (1 / 2) 1 a₀ r P j := by
  have hstart (i : Fin (n + 1)) := (hside i).2.2.2.1
  have hend (i : Fin (n + 1)) := (hside i).2.2.2.2.1
  rcases hP with hP | hP
  · intro j hj haway
    exact followsActualPolygonCorner_in_one_half γ P j a₀ r
      (σ (j - 1)) (σ j) (hside (j - 1)).2.1 (hside j).2.1
      (hside (j - 1)).2.2.1 (hside j).2.2.1
      (actual_closed_chain_clock_join n τ σ hstart hend j hj)
      (fun u => (hP (j - 1) (u : ℝ)).trans ((hside (j - 1)).2.2.2.2.2 u))
      (fun u => (hP j (u : ℝ)).trans ((hside j).2.2.2.2.2 u)) haway
  · let ρ : Fin (n + 1) → unitInterval → unitInterval :=
      fun j u => unitInterval.symm (σ (-j - 1) (unitInterval.symm u))
    have hρc (j : Fin (n + 1)) : Continuous (ρ j) :=
      unitInterval.continuous_symm.comp ((hside (-j - 1)).2.1.comp unitInterval.continuous_symm)
    have hρm (j : Fin (n + 1)) : StrictMono (ρ j) := by
      intro u v huv
      exact unitInterval.strictAnti_symm ((hside (-j - 1)).2.2.1
        (unitInterval.strictAnti_symm huv))
    have hρpoint (j : Fin (n + 1)) (u : unitInterval) :
        a₀ + (r : ℂ) * P.side j (u : ℝ) = (γ.symm (ρ j u) : ℂ) := by
      rw [hP]
      change c (-j - 1) (1 - (u : ℝ)) = _
      have hh := (hside (-j - 1)).2.2.2.2.2 (unitInterval.symm u)
      simpa only [unitInterval.coe_symm_eq, Path.symm_apply, ρ, Function.comp_apply,
        unitInterval.symm_symm] using hh
    intro j hj haway
    have hjneg : -j ≠ 0 := by
      intro hh
      exact hj (neg_injective (hh.trans (neg_zero : -(0 : Fin (n + 1)) = 0).symm))
    have hρjoin : ρ (j - 1) 1 = ρ j 0 := by
      dsimp only [ρ]
      rw [unitInterval.symm_one, unitInterval.symm_zero]
      have hidx : -(j - 1) - 1 = -j := by abel
      rw [hidx]
      exact congrArg unitInterval.symm
        (actual_closed_chain_clock_join n τ σ hstart hend (-j) hjneg).symm
    have hhalf : γ.symm ⟨1 / 2, by norm_num⟩ = γ ⟨1 / 2, by norm_num⟩ := by
      change γ (unitInterval.symm ⟨1 / 2, by norm_num⟩) = _
      congr 1
      apply Subtype.ext
      norm_num [unitInterval.symm]
    have haway' : a₀ + (r : ℂ) * P.vert j ≠ (γ.symm ⟨1 / 2, by norm_num⟩ : ℂ) := by
      rwa [hhalf]
    have hcorner := followsActualPolygonCorner_in_one_half γ.symm P j a₀ r
      (ρ (j - 1)) (ρ j) (hρc (j - 1)) (hρc j) (hρm (j - 1)) (hρm j) hρjoin
      (hρpoint (j - 1)) (hρpoint j) haway'
    rcases hcorner with hleft | hright
    · right
      have hh := followsActualPolygonCorner_of_symm γ P j hleft
      norm_num at hh
      exact hh
    · left
      have hh := followsActualPolygonCorner_of_symm γ P j hright
      norm_num at hh
      exact hh

end LowDimensionalTopology.Geometry.Teichmuller
