/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import LowDimensionalTopology.Geometry.Teichmuller.RegularCornerLoopOrientation
public import LowDimensionalTopology.External.TauCeti.Analysis.Complex.Conformal.Jordan.Domain
public import LowDimensionalTopology.External.TauCeti.Analysis.Complex.PlaneSeparation.Inside
public import LowDimensionalTopology.External.TauCeti.Topology.JordanCurve.Basic

/-! Genuine Jordan interiors and positively oriented quadratic polygons.
The bounded Jordan region and the cyclic orientation are constructed from
the actual finite corner loop rather than supplied as analytic inputs. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Topology

namespace LowDimensionalTopology.Geometry.Teichmuller
open LiZhongQC

/-- A genuine finite-plane Jordan curve is the same actual Jordan curve
when included in the one-point plane used by the original book. -/
theorem tauCeti_isJordanCurve_toExt {C : Set ℂ} (hC : TauCeti.IsJordanCurve C) :
    LiZhongQC.IsJordanCurve (LiZhongQC.toExt C) := by
  obtain ⟨e⟩ := TauCeti.isJordanCurve_iff.mp hC
  let f : Circle → OnePoint ℂ := fun u => ((e.symm u : C) : ℂ)
  refine ⟨f, ?_, ?_, ?_⟩
  · exact OnePoint.continuous_coe.comp (continuous_subtype_val.comp e.symm.continuous)
  · exact OnePoint.coe_injective.comp (Subtype.val_injective.comp e.symm.injective)
  · ext z
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨((e.symm u : C) : ℂ), (e.symm u).property, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨e ⟨w, hw⟩, by simp only [f, e.symm_apply_apply]⟩

/-- The actual bounded inside of a Jordan curve satisfies the book's
Jordan-domain convention, including its finite-plane frontier. -/
theorem tauCeti_jordan_inside_book_domain {C : Set ℂ} (hC : TauCeti.IsJordanCurve C) :
    LiZhongQC.IsJordanDomain (TauCeti.filledHull C \ C) := by
  have hD := hC.isJordanDomain_filledHull_sdiff
  refine ⟨hD.isOpen, hD.isConnected, ?_⟩
  rw [frontier_toExt_of_isBounded hD.isBounded hD.isOpen, hC.frontier_filledHull_sdiff]
  exact tauCeti_isJordanCurve_toExt hC

/-- Finite actual regular straight sides with genuine Jordan trace inside
the unit disc supply an original `PhiPolygon`; a literal reversal selects
the positive orientation when necessary. -/
theorem exists_phiPolygon_of_regular_cornerLoop
    {φ : ℂ → ℂ} {n : ℕ} [NeZero n] {c : Fin n → ℝ → ℂ}
    (hc : b2_IsCornerLoop c) (hreg : ∀ j, IsRegularQuadraticArc φ (c j))
    (hC : TauCeti.IsJordanCurve (⋃ j, c j '' Icc 0 1))
    (hclosure : TauCeti.filledHull (⋃ j, c j '' Icc 0 1) ⊆ unitDisc) :
    ∃ P : PhiPolygon φ n,
      P.dom = TauCeti.filledHull (⋃ j, c j '' Icc 0 1) \ (⋃ j, c j '' Icc 0 1) ∧
      (P.side = c ∨ P.side = reverseCornerLoop c) := by
  let C := ⋃ j, c j '' Icc 0 1
  let dom := TauCeti.filledHull C \ C
  have hD := hC.isJordanDomain_filledHull_sdiff
  have hJ : LiZhongQC.IsJordanDomain dom := tauCeti_jordan_inside_book_domain hC
  have hfr : frontier dom = C := hC.frontier_filledHull_sdiff
  have hcl : closure dom ⊆ unitDisc := by rwa [hC.closure_filledHull_sdiff]
  have hext : IsConnected (closure dom)ᶜ := by
    rw [hC.closure_filledHull_sdiff]
    exact TauCeti.isConnected_compl_filledHull (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two)
      hC.isCompact.isBounded
  rcases exists_positive_regular_cornerLoop_orientation hc hreg hD.isOpen hD.isConnected
      hD.isBounded hext hfr with hp | hp
  · exact ⟨phiPolygonOfPositiveCornerLoop c hc dom hJ hp hcl (fun j => (hreg j).2.2.2), rfl, Or.inl rfl⟩
  · have hrev := reverseCornerLoop_isCornerLoop hc hreg
    have hstraight (j : Fin n) : IsPhiStraightArc φ (reverseCornerLoop c j) 0 1 := by
      open scoped Fin.CommRing in
      exact (hreg (-j - 1)).reverse.1.2.2.2
    exact ⟨phiPolygonOfPositiveCornerLoop (reverseCornerLoop c) hrev dom hJ hp hcl hstraight,
      rfl, Or.inr rfl⟩

end LowDimensionalTopology.Geometry.Teichmuller
