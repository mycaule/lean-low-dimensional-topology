/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import LowDimensionalTopology.Geometry.Teichmuller.ActualPolygonCornerReversal
public import LowDimensionalTopology.Geometry.Teichmuller.RegularCornerLoopOrientation

/-! All non-closing vertices of the actual finite chain satisfy the exact
original polygon-corner trace definition, in either selected cyclic
orientation. The only possible exception is the original closing time. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Topology

namespace LowDimensionalTopology.Geometry.Teichmuller
open LiZhongQC LowDimensionalTopology.Unproved.Teichmuller

/-- Adjacent increasing original side clocks meet at the original cut,
except at the one cyclic closing vertex. -/
theorem actual_closed_chain_clock_join
    (n : ℕ) (τ : Fin (n + 2) → unitInterval)
    (σ : Fin (n + 1) → unitInterval → unitInterval)
    (hstart : ∀ i, σ i 0 = τ i.castSucc) (hend : ∀ i, σ i 1 = τ i.succ)
    (j : Fin (n + 1)) (hj : j ≠ 0) : σ (j - 1) 1 = σ j 0 := by
  rw [hend, hstart]
  congr 1
  apply Fin.ext
  simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_sub_one_of_ne_zero hj]
  have hjval : j.val ≠ 0 := by intro hh; exact hj (Fin.ext hh)
  omega

open scoped Fin.CommRing in
/-- Literal actual side clocks imply the unchanged corner predicate at
all but the original closing vertex, for either positive orientation. -/
theorem actual_closed_chain_follows_polygon_corners
    {a b : UpperHalfPlane} {ψ : ℂ → ℂ} (γ : Path a b)
    (n : ℕ) (τ : Fin (n + 2) → unitInterval)
    (c : Fin (n + 1) → ℝ → ℂ) (σ : Fin (n + 1) → unitInterval → unitInterval)
    (hside : ∀ i, IsRegularQuadraticArc ψ (c i) ∧ Continuous (σ i) ∧ StrictMono (σ i) ∧
      σ i 0 = τ i.castSucc ∧ σ i 1 = τ i.succ ∧
      ∀ u : unitInterval, c i (u : ℝ) = (γ (σ i u) : ℂ))
    {φ : ℂ → ℂ} (P : PhiPolygon φ (n + 1)) (a₀ : ℂ) (r : ℝ)
    (hP : (∀ j t, a₀ + (r : ℂ) * P.side j t = c j t) ∨
      (∀ j t, a₀ + (r : ℂ) * P.side j t = reverseCornerLoop c j t)) :
    ∀ j : Fin (n + 1), j ≠ 0 → FollowsActualPolygonCorner γ 0 1 a₀ r P j := by
  have hstart (i : Fin (n + 1)) := (hside i).2.2.2.1
  have hend (i : Fin (n + 1)) := (hside i).2.2.2.2.1
  rcases hP with hP | hP
  · intro j hj
    apply followsActualPolygonCorner_of_actual_clocks γ P j a₀ r
      (σ (j - 1)) (σ j) (hside (j - 1)).2.1 (hside j).2.1
      (hside (j - 1)).2.2.1 (hside j).2.2.1
      (actual_closed_chain_clock_join n τ σ hstart hend j hj)
    · intro u
      rw [hP]
      exact (hside (j - 1)).2.2.2.2.2 u
    · intro u
      rw [hP]
      exact (hside j).2.2.2.2.2 u
    · exact (σ (j - 1) 0).property.1
    · exact (σ j 1).property.2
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
    intro j hj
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
    have hcorner : FollowsActualPolygonCorner γ.symm 0 1 a₀ r P j :=
      followsActualPolygonCorner_of_actual_clocks γ.symm P j a₀ r
        (ρ (j - 1)) (ρ j) (hρc (j - 1)) (hρc j) (hρm (j - 1)) (hρm j) hρjoin
        (hρpoint (j - 1)) (hρpoint j) (ρ (j - 1) 0).property.1 (ρ j 1).property.2
    have hh := followsActualPolygonCorner_of_symm γ P j hcorner
    simpa only [sub_self, sub_zero] using hh

end LowDimensionalTopology.Geometry.Teichmuller
