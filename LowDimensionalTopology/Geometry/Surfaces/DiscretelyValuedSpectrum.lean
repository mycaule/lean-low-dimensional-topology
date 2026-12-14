module

public import LowDimensionalTopology.Geometry.Surfaces.SpectrumCones
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! A common positive real lattice for all simple-curve spectrum values,
and a single positive common denominator for finitely many rational data. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Surfaces

/-- All curve values lie in one common positive real cyclic subgroup. -/
def WDiscretelyValued {X : Type} [TopologicalSpace X] (f : NonnegativeSpectrum X) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ b, ∃ n : ℤ, (f b : ℝ) = (n : ℝ) * c

theorem WDiscretelyValued.of_quarter_values
    {X : Type} [TopologicalSpace X] {f : NonnegativeSpectrum X}
    (h : ∀ b, ∃ n : ℤ, (f b : ℝ) = (n : ℝ) / 4) : WDiscretelyValued f := by
  refine ⟨1 / 4, by norm_num, fun b => ?_⟩
  obtain ⟨n, hn⟩ := h b
  exact ⟨n, by rw [hn]; ring⟩

/-- A positive change of the spectrum scale preserves discrete values. -/
theorem WDiscretelyValued.of_positive_multiple
    {X : Type} [TopologicalSpace X] {f g : NonnegativeSpectrum X}
    (r : ℝ) (hr : 0 < r) (hfg : ∀ b, (g b : ℝ) = r * (f b : ℝ))
    (hg : WDiscretelyValued g) : WDiscretelyValued f := by
  obtain ⟨c, hc, h⟩ := hg
  refine ⟨c / r, div_pos hc hr, fun b => ?_⟩
  obtain ⟨n, hn⟩ := h b
  refine ⟨n, ?_⟩
  rw [hfg b] at hn
  apply mul_left_cancel₀ hr.ne'
  calc
    r * (f b : ℝ) = (n : ℝ) * c := hn
    _ = r * ((n : ℝ) * (c / r)) := by field_simp

/-- One strictly positive natural denominator clears an arbitrary finite
family of rational numbers, including negative and zero entries. -/
theorem exists_positive_common_rational_denominator
    {ι : Type*} [Fintype ι] (q : ι → ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∀ i, ∃ n : ℤ, (N : ℝ) * (q i : ℝ) = (n : ℝ) := by
  classical
  let N := ∏ i, (q i).den
  have hN : 0 < N := Finset.prod_pos (fun i _ => (q i).pos)
  refine ⟨N, hN, fun i => ?_⟩
  have hdiv : (q i).den ∣ N := Finset.dvd_prod_of_mem (fun i => (q i).den) (Finset.mem_univ i)
  obtain ⟨k, hk⟩ := hdiv
  refine ⟨(k : ℤ) * (q i).num, ?_⟩
  rw [hk, Rat.cast_def]
  push_cast
  field_simp [(show ((q i).den : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (q i).den_nz)]

end LowDimensionalTopology.Geometry.Surfaces
