module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter12.GlobalInversionCover
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Tactic.ComputeDegree

public section

open Set Polynomial
open scoped MatrixGroups

namespace LowDimensionalTopology.Geometry.GeodesicRigidity

private noncomputable def mobiusRow (g : GL (Fin 2) ℝ) (shift : ℝ) (r : Fin 2) : ℝ[X] :=
  C (g r 0) * (X + C shift) + C (g r 1)

private noncomputable def squareRow (g h k : GL (Fin 2) ℝ) (c : ℝ) (r : Fin 2) : ℝ[X] :=
  C (k r 0) * (mobiusRow g 0 0 * mobiusRow h c 1 - mobiusRow h c 0 * mobiusRow g 0 1) +
    C (k r 1) * (mobiusRow g 0 1 * mobiusRow h c 1)

private theorem squareRow_natDegree_le_two (g h k : GL (Fin 2) ℝ) (c : ℝ) (r : Fin 2) :
    (squareRow g h k c r).natDegree ≤ 2 := by
  unfold squareRow mobiusRow
  compute_degree!

private theorem finite_mobius_value (g : GL (Fin 2) ℝ) {x v : ℝ}
    (hv : g • (x : OnePoint ℝ) = (v : OnePoint ℝ)) :
    g 1 0 * x + g 1 1 ≠ 0 ∧ g 0 0 * x + g 0 1 = v * (g 1 0 * x + g 1 1) := by
  by_cases h : g 1 0 * x + g 1 1 = 0
  · rw [OnePoint.smul_some_eq_ite, ite_eq_left h] at hv
    exact (OnePoint.infty_ne_coe v hv).elim
  · rw [OnePoint.smul_some_eq_ite, ite_eq_right h] at hv
    exact ⟨h, (div_eq_iff h).mp (OnePoint.coe_injective hv)⟩

private theorem squareRow_value (g h k : GL (Fin 2) ℝ) {c y z w v : ℝ}
    (hg : g • (y : OnePoint ℝ) = (z : OnePoint ℝ))
    (hh : h • ((y + c : ℝ) : OnePoint ℝ) = (w : OnePoint ℝ))
    (hk : k • ((z - w : ℝ) : OnePoint ℝ) = (v : OnePoint ℝ)) :
    (squareRow g h k c 1).eval y ≠ 0 ∧
      (squareRow g h k c 0).eval y = v * (squareRow g h k c 1).eval y := by
  obtain ⟨h₁, e₁⟩ := finite_mobius_value g hg
  obtain ⟨h₂, e₂⟩ := finite_mobius_value h hh
  obtain ⟨h₃, e₃⟩ := finite_mobius_value k hk
  have heval (r : Fin 2) : (squareRow g h k c r).eval y =
      (k r 0 * (z - w) + k r 1) * ((g 1 0 * y + g 1 1) * (h 1 0 * (y + c) + h 1 1)) := by
    simp only [squareRow, mobiusRow, eval_add, eval_sub, eval_mul, eval_C, eval_X, add_zero, e₁, e₂]
    ring
  rw [heval 1, heval 0, e₃]
  exact ⟨mul_ne_zero h₃ (mul_ne_zero h₁ h₂), by ring⟩

theorem exists_quadratic_fraction_cover_of_inversion (B : ℝ →+ ℝ) (hB : Function.Injective B)
    (M : ℕ → PGL(2, ℝ)) (hM : ∀ z : range (OnePoint.map B),
      ∃ i, M i • z.1 = (transportedInversion B hB z).1) :
    ∃ F : Set (ℝ[X] × ℝ[X]), F.Countable ∧
      (∀ p ∈ F, p.1.natDegree ≤ 2 ∧ p.2.natDegree ≤ 2 ∧ p.2 ≠ 0) ∧
      ∀ x : ℝ, ∃ p ∈ F, p.2.eval (B x) ≠ 0 ∧
        p.1.eval (B x) = B (x * (x + 1)) * p.2.eval (B x) := by
  classical
  choose g hg using fun i ↦ Matrix.ProjGenLinGroup.mk_surjective (M i)
  have hinv (x : ℝ) (hx : x ≠ 0) : ∃ i, g i • (B x : OnePoint ℝ) = (B x⁻¹ : OnePoint ℝ) := by
    obtain ⟨i, hi⟩ := hM ⟨OnePoint.map B (x : OnePoint ℝ), mem_range_self (x : OnePoint ℝ)⟩
    refine ⟨i, ?_⟩
    simpa only [reciprocalProjectivity_smul_coe hx, OnePoint.map_some, ← hg i,
      OnePoint.pglMk_smul] using hi.trans (transportedInversion_apply_map B hB (x : OnePoint ℝ))
  let row (n : ℕ × ℕ × ℕ) := squareRow (g n.1) (g n.2.1) (g n.2.2) (B 1)
  let frac (n : ℕ × ℕ × ℕ) := (row n 0, row n 1)
  let good := range frac ∩ {p : ℝ[X] × ℝ[X] | p.2 ≠ 0}
  let F := insert ((0, 1) : ℝ[X] × ℝ[X]) good
  have hc : good.Countable := (Set.countable_range frac).mono inter_subset_left
  refine ⟨F, hc.insert _, ?_, ?_⟩
  · intro p hp
    rcases mem_insert_iff.mp hp with rfl | h
    · simp
    · obtain ⟨⟨n, rfl⟩, hq⟩ := h
      exact ⟨squareRow_natDegree_le_two .., squareRow_natDegree_le_two .., hq⟩
  · intro x
    have hex (hx : x * (x + 1) = 0) : ∃ p ∈ F, p.2.eval (B x) ≠ 0 ∧
        p.1.eval (B x) = B (x * (x + 1)) * p.2.eval (B x) :=
      ⟨(0, 1), mem_insert _ _, by simp [hx]⟩
    by_cases hx : x = 0
    · exact hex (by simp [hx])
    by_cases hx' : x + 1 = 0
    · exact hex (by simp [hx'])
    have hdiff : x⁻¹ - (x + 1)⁻¹ = (x * (x + 1))⁻¹ := by
      simpa only [show x + 1 - x = 1 by ring, one_div] using inv_sub_inv hx hx'
    obtain ⟨i, hi⟩ := hinv x hx
    obtain ⟨j, hj⟩ := hinv (x + 1) hx'
    obtain ⟨l, hl⟩ := hinv (x⁻¹ - (x + 1)⁻¹) (hdiff.trans_ne (inv_ne_zero (mul_ne_zero hx hx')))
    rw [map_add] at hj
    rw [map_sub, hdiff, inv_inv] at hl
    obtain ⟨hden, hval⟩ := squareRow_value (g i) (g j) (g l) hi hj hl
    have hn : (frac (i, j, l)).2 ≠ 0 := fun h ↦ hden (by
      change (frac (i, j, l)).2.eval (B x) = 0
      rw [h, eval_zero])
    exact ⟨frac (i, j, l), mem_insert_of_mem _ ⟨⟨(i, j, l), rfl⟩, hn⟩, hden, hval⟩

end LowDimensionalTopology.Geometry.GeodesicRigidity
