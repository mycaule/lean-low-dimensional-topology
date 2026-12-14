module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.December2026.DiskIncidence
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! # Coincidences of distinct projectivities lie in a finite union of lines -/

@[expose] public section
noncomputable section

open Function Set Filter
open scoped Topology

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.December2026

open AnalyticZeroLines CategorySlices Envelope Collapse

private theorem line_for_ratio (A B : Matrix3) (hn : ¬ GloballyProportional A B) (t : ℝ) :
    ∃ L : AffineLine, ∀ p, imageColumn A p = t • imageColumn B p → p ∈ line L := by
  by_cases hx : ∃ x, imageColumn A x = t • imageColumn B x
  · obtain ⟨x, hx⟩ := hx
    have ht : t ≠ 0 := fun he => column_ne_zero A x (hx.trans (by rw [he, zero_smul]))
    let f := A.val.mulVecLin - t • B.val.mulVecLin
    have h (p) (hp : imageColumn A p = t • imageColumn B p) : f (lift p) = 0 :=
      sub_eq_zero.mpr hp
    obtain ⟨i, hi⟩ : ∃ i : Fin 3, (LinearMap.proj i).comp f ≠ 0 := by
      by_contra! he
      apply hn
      intro p
      refine ⟨t, ht, sub_eq_zero.mp ?_⟩
      change f (lift p) = 0
      exact funext fun i => LinearMap.congr_fun (he i) (lift p)
    obtain ⟨L, hL⟩ := affine_kernel hi (z := x) (by rw [LinearMap.comp_apply, h x hx, map_zero])
    exact ⟨L, fun p hp => (hL p).mpr (by rw [LinearMap.comp_apply, h p hp, map_zero])⟩
  exact ⟨.inl 0, fun p hp => (hx ⟨p, hp⟩).elim⟩

theorem coincidence_lines (A B : Matrix3) : ∃ E : Set AffineLine, E.Finite ∧
    ∀ x, Proportional (imageColumn A x) (imageColumn B x) →
      x ∉ ⋃ L ∈ E, line L → GloballyProportional A B := by
  classical
  by_cases hn : GloballyProportional A B
  · exact ⟨∅, finite_empty, fun _ _ _ => hn⟩
  let f : Module.End ℝ Column := (B⁻¹*A).val.mulVecLin
  choose L hL using line_for_ratio A B hn
  refine ⟨L '' {t | f.HasEigenvalue t}, f.finite_hasEigenvalue.image L, ?_⟩
  rintro x ⟨t, _, he⟩ hnot
  have hv : f (lift x) = t • lift x := by
    change (B⁻¹*A).val.mulVec (lift x) = _
    rw [column_mul, show A.val.mulVec (lift x) = _ from he, Matrix.mulVec_smul, column_cancel_left]
  have ht : f.HasEigenvalue t := by
    intro hempty
    change f.eigenspace t = ⊥ at hempty
    have hm := Module.End.mem_eigenspace_iff.mpr hv
    rw [hempty, Submodule.mem_bot] at hm
    exact one_ne_zero (show (1 : ℝ) = 0 from congrFun hm 2)
  exact (hnot (mem_iUnion₂.mpr ⟨L t, ⟨t, ht, rfl⟩, hL t x he⟩)).elim

theorem regular_off_lines {T : Type*} (K : LocalMap T) {P : Set Matrix3} (hP : P.Countable) :
    ∃ E : Set AffineLine, E.Countable ∧ ∀ x, x ∉ ⋃ L ∈ E, line L → K.regular P x := by
  let : Countable P := hP
  let : Countable K.deck.matrices := K.deck.countable
  let J := P × P × K.deck.matrices
  choose E hE h using fun j : J => coincidence_lines j.1.1 (j.2.2.1 * j.2.1.1)
  refine ⟨⋃ j, E j, countable_iUnion fun j => (hE j).countable, ?_⟩
  intro x hx A ha B hb G hg he
  let j : J := (⟨A, ha⟩, ⟨B, hb⟩, ⟨G, hg⟩)
  apply h j x he
  intro hm
  obtain ⟨L, hl, hxl⟩ := mem_iUnion₂.mp hm
  exact hx (mem_iUnion₂.mpr ⟨L, mem_iUnion.mpr ⟨j, hl⟩, hxl⟩)

end LowDimensionalTopology.Geometry.GeodesicRigidity.December2026
