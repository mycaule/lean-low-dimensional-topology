module

public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticPiecewiseSmoothPath
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Order.Fin.Basic

/-!
# Concatenating actual finite smooth chart subdivisions

The two old subdivision vectors are scaled onto the two halves of the
parameter interval, with their common joining cut occurring only once.
The proof uses the original selected charts and the literal `Path.trans`.
No equality of velocities at the joining point is required.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces

universe u
variable {X : Type u} [TopologicalSpace X]

/-- Concatenation retains a finite smooth subdivision in the same original
atlas, including when the two endpoint velocities differ. -/
theorem HasPiecewiseSmoothChartSubdivision.trans
    {R : RiemannSurface X} {a b c : X} {α : Path a b} {β : Path b c}
    (hα : HasPiecewiseSmoothChartSubdivision R α)
    (hβ : HasPiecewiseSmoothChartSubdivision R β) :
    HasPiecewiseSmoothChartSubdivision R (α.trans β) := by
  classical
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨n, τ, x, hτ0, hτ1, hτ, hαsrc, hαsm⟩ := hα
  obtain ⟨m, ρ, y, hρ0, hρ1, hρ, hβsrc, hβsm⟩ := hβ
  let σ : Fin (n + m + 1) → ℝ := fun i =>
    if hi : i.val < n then τ ⟨i.val, by omega⟩ / 2
    else (ρ ⟨i.val - n, by have := i.is_lt; omega⟩ + 1) / 2
  let z : Fin (n + m) → X := fun i =>
    if hi : i.val < n then x ⟨i.val, hi⟩
    else y ⟨i.val - n, by have := i.is_lt; omega⟩
  have hσleft (i : Fin (n + m + 1)) (hi : i.val ≤ n) :
      σ i = τ ⟨i.val, by omega⟩ / 2 := by
    by_cases hil : i.val < n
    · simp only [σ, dite_eq_left hil]
    · have hieq : i.val = n := by omega
      simp only [σ, dite_eq_right hil]
      have hρi : (⟨i.val - n, by have := i.is_lt; omega⟩ : Fin (m + 1)) = 0 := by
        apply Fin.ext
        simp only [Fin.val_zero, hieq, Nat.sub_self]
      have hτi : (⟨i.val, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext hieq
      rw [hρi, hτi, hρ0, hτ1]
      norm_num
  have hσright (i : Fin (n + m + 1)) (hi : n ≤ i.val) :
      σ i = (ρ ⟨i.val - n, by have := i.is_lt; omega⟩ + 1) / 2 := by
    simp only [σ, dite_eq_right (not_lt.mpr hi)]
  have hσ0 : σ 0 = 0 := by
    rw [hσleft 0 (by simp)]
    change τ 0 / 2 = 0
    rw [hτ0, zero_div]
  have hσ1 : σ (Fin.last (n + m)) = 1 := by
    rw [hσright (Fin.last (n + m)) (by simp)]
    have hi : (⟨(Fin.last (n + m)).val - n, by simp⟩ : Fin (m + 1)) =
        Fin.last m := by
      apply Fin.ext
      simp
    rw [hi, hρ1]
    norm_num
  have hσ : StrictMono σ := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    by_cases hi : i.val < n
    · rw [hσleft i.castSucc (by change i.val ≤ n; omega),
        hσleft i.succ (by change i.val + 1 ≤ n; omega)]
      apply div_lt_div_of_pos_right _ (by norm_num)
      apply hτ
      change i.val < i.val + 1
      omega
    · rw [hσright i.castSucc (by change n ≤ i.val; omega),
        hσright i.succ (by change n ≤ i.val + 1; omega)]
      apply div_lt_div_of_pos_right _ (by norm_num)
      rw [add_lt_add_iff_right]
      apply hρ
      change i.val - n < i.val + 1 - n
      omega
  have hpiece (i : Fin (n + m)) :
      (α.trans β).extend '' Icc (σ i.castSucc) (σ i.succ) ⊆ (chartAt ℂ (z i)).source ∧
      ContDiffOn ℝ ∞ (fun v : ℝ => chartAt ℂ (z i) ((α.trans β).extend v))
        (Icc (σ i.castSucc) (σ i.succ)) := by
    by_cases hi : i.val < n
    · let j : Fin n := ⟨i.val, hi⟩
      have hl : σ i.castSucc = τ j.castSucc / 2 :=
        hσleft i.castSucc (by change i.val ≤ n; omega)
      have hr : σ i.succ = τ j.succ / 2 :=
        hσleft i.succ (by change i.val + 1 ≤ n; omega)
      have hz : z i = x j := by simp only [z, dite_eq_left hi, j]
      rw [hl, hr, hz]
      have hmap : MapsTo (fun v : ℝ => 2 * v)
          (Icc (τ j.castSucc / 2) (τ j.succ / 2)) (Icc (τ j.castSucc) (τ j.succ)) := by
        intro v hv
        constructor <;> linarith only [hv.1, hv.2]
      have htime (v : ℝ) (hv : v ∈ Icc (τ j.castSucc / 2) (τ j.succ / 2)) :
          v ≤ 1 / 2 := by
        have hlast : τ j.succ ≤ 1 := by
          simpa only [hτ1] using hτ.monotone (Fin.le_last j.succ)
        linarith only [hv.2, hlast]
      have hext (v : ℝ) (hv : v ∈ Icc (τ j.castSucc / 2) (τ j.succ / 2)) :
          (α.trans β).extend v = α.extend (2 * v) :=
        Path.extend_trans_of_le_half α β (htime v hv)
      refine ⟨?_, ?_⟩
      · rintro _ ⟨v, hv, rfl⟩
        rw [hext v hv]
        exact hαsrc j ⟨2 * v, hmap hv, rfl⟩
      · have hsm : ContDiffOn ℝ ∞ (fun v : ℝ => chartAt ℂ (x j) (α.extend (2 * v)))
            (Icc (τ j.castSucc / 2) (τ j.succ / 2)) :=
          (hαsm j).comp (show ContDiff ℝ ∞ (fun v : ℝ => 2 * v) by fun_prop).contDiffOn hmap
        refine hsm.congr ?_
        intro v hv
        rw [hext v hv]
    · let j : Fin m := ⟨i.val - n, by have := i.is_lt; omega⟩
      have hl : σ i.castSucc = (ρ j.castSucc + 1) / 2 :=
        hσright i.castSucc (by change n ≤ i.val; omega)
      have hr : σ i.succ = (ρ j.succ + 1) / 2 := by
        rw [hσright i.succ (by change n ≤ i.val + 1; omega)]
        congr 2
        apply congrArg ρ
        apply Fin.ext
        dsimp only [j, Fin.val_succ]
        omega
      have hz : z i = y j := by simp only [z, dite_eq_right hi, j]
      rw [hl, hr, hz]
      have hmap : MapsTo (fun v : ℝ => 2 * v - 1)
          (Icc ((ρ j.castSucc + 1) / 2) ((ρ j.succ + 1) / 2))
          (Icc (ρ j.castSucc) (ρ j.succ)) := by
        intro v hv
        constructor <;> linarith only [hv.1, hv.2]
      have htime (v : ℝ)
          (hv : v ∈ Icc ((ρ j.castSucc + 1) / 2) ((ρ j.succ + 1) / 2)) :
          1 / 2 ≤ v := by
        have hfirst : 0 ≤ ρ j.castSucc := by
          simpa only [hρ0] using hρ.monotone (Fin.zero_le j.castSucc)
        linarith only [hv.1, hfirst]
      have hext (v : ℝ)
          (hv : v ∈ Icc ((ρ j.castSucc + 1) / 2) ((ρ j.succ + 1) / 2)) :
          (α.trans β).extend v = β.extend (2 * v - 1) :=
        Path.extend_trans_of_half_le α β (htime v hv)
      refine ⟨?_, ?_⟩
      · rintro _ ⟨v, hv, rfl⟩
        rw [hext v hv]
        exact hβsrc j ⟨2 * v - 1, hmap hv, rfl⟩
      · have hsm : ContDiffOn ℝ ∞
            (fun v : ℝ => chartAt ℂ (y j) (β.extend (2 * v - 1)))
            (Icc ((ρ j.castSucc + 1) / 2) ((ρ j.succ + 1) / 2)) :=
          (hβsm j).comp
            (show ContDiff ℝ ∞ (fun v : ℝ => 2 * v - 1) by fun_prop).contDiffOn hmap
        refine hsm.congr ?_
        intro v hv
        rw [hext v hv]
  exact ⟨n + m, σ, z, hσ0, hσ1, hσ,
    fun i => (hpiece i).1, fun i => (hpiece i).2⟩

end LowDimensionalTopology.Geometry.Teichmuller
