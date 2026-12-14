/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.AnalyticGermImplicit
public import LowDimensionalTopology.Geometry.Teichmuller.AnalyticFamilyRemainderDerivative
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Weierstrass preparation when the central one-variable germ is a power. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Finset
open scoped Topology ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.QuotientGerm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private def universalCoeff (d : ℕ) (i : ℕ) (p : E × (Fin d → ℂ)) : ℂ :=
  if h : i < d then p.2 ⟨i, h⟩ else if i = d then 1 else 0

private theorem universalCoeff_analytic (d i : ℕ) :
    AnalyticAt ℂ (universalCoeff (E := E) d i) 0 := by
  classical
  by_cases hi : i < d
  · have he : AnalyticAt ℂ (fun a : Fin d → ℂ => a ⟨i, hi⟩) 0 :=
      (contDiff_apply ℂ (n := ω) (fun _ : Fin d => ℂ) ⟨i, hi⟩).contDiffAt.analyticAt
    have hmap : AnalyticAt ℂ (fun p : E × (Fin d → ℂ) => p.2) 0 := analyticAt_snd
    have heq : universalCoeff (E := E) d i = fun p => p.2 ⟨i, hi⟩ := by
      funext p
      exact dite_eq_left hi
    rw [heq]
    exact he.comp_of_eq hmap rfl
  · have he : universalCoeff (E := E) d i = fun _ => if i = d then (1 : ℂ) else 0 := by
      funext p
      exact dite_eq_right hi
    rw [he]
    exact analyticAt_const

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
private theorem universalCoeff_poly (d : ℕ) (p : E × (Fin d → ℂ)) (t : ℂ) :
    AnalyticFamily.poly d (universalCoeff d) p t =
      t ^ d + ∑ i : Fin d, p.2 i * t ^ i.val := by
  classical
  unfold AnalyticFamily.poly
  rw [Finset.sum_range_succ]
  have hd : universalCoeff d d p = 1 := by simp [universalCoeff]
  rw [hd, one_mul, add_comm]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [show universalCoeff d i.val p = p.2 i from by
    simp only [universalCoeff, dite_eq_left i.isLt]]

/-- Universal monic-polynomial division and an analytic implicit function
choose exactly the coefficients that make the remainder vanish. -/
theorem analytic_weierstrass_preparation_normalized [FiniteDimensional ℂ E]
    {f : E × ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (d : ℕ)
    (hnorm : ∀ᶠ t in 𝓝 (0 : ℂ), f (0, t) = t ^ d) :
    ∃ (c : Fin d → E → ℂ) (u : E × ℂ → ℂ),
      (∀ i, AnalyticAt ℂ (c i) 0) ∧ (∀ i, c i 0 = 0) ∧
      AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧
      ∀ᶠ z in 𝓝 (0 : E × ℂ),
        f z = (z.2 ^ d + ∑ i : Fin d, c i z.1 * z.2 ^ i.val) * u z := by
  classical
  let := FiniteDimensional.completeSpace ℂ E
  let V := Fin d → ℂ
  let f' : (E × V) × ℂ → ℂ := fun p => f (p.1.1, p.2)
  have hf' : AnalyticAt ℂ f' 0 := hf.comp_of_eq
    ((analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd) rfl
  have hp (w : ℂ) (hw : w ≠ 0) :
      AnalyticFamily.poly d (universalCoeff d) (0 : E × V) w ≠ 0 := by
    rw [universalCoeff_poly]
    simpa only [Prod.snd_zero, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] using pow_ne_zero d hw
  obtain ⟨q, b, hq, hb, hdiv⟩ := AnalyticFamily.analytic_division d (universalCoeff_analytic d) hp hf'
  let q0 : V × ℂ → ℂ := fun p => q ((0, p.1), p.2)
  let b0 : Fin d → V → ℂ := fun i a => b i.val (0, a)
  have hq0 : AnalyticAt ℂ q0 0 := hq.comp_of_eq
    ((analyticAt_const.prod analyticAt_fst).prod analyticAt_snd) rfl
  have hb0 (i : Fin d) : AnalyticAt ℂ (b0 i) 0 :=
    (hb i.val).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have ht : Tendsto (fun p : V × ℂ => (((0 : E), p.1), p.2)) (𝓝 0) (𝓝 0) :=
    (continuous_const.prodMk continuous_fst |>.prodMk continuous_snd).continuousAt
  have hcentral : ∀ᶠ p in 𝓝 (0 : V × ℂ),
      p.2 ^ d = (p.2 ^ d + ∑ i : Fin d, p.1 i * p.2 ^ i.val) * q0 p +
        ∑ i : Fin d, b0 i p.1 * p.2 ^ i.val := by
    filter_upwards [ht.eventually hdiv, continuousAt_snd.tendsto.eventually hnorm] with p h hp
    dsimp only [f'] at h
    rw [universalCoeff_poly] at h
    rw [← Fin.sum_univ_eq_sum_range] at h
    exact hp.symm.trans h
  obtain ⟨hbzero, hqunit, hderiv⟩ := AnalyticFamily.remainder_derivative hq0 hb0 hcentral
  let B : E × V → V := fun p i => b i.val p
  have hB : AnalyticAt ℂ B 0 := AnalyticAt.pi fun i => hb i.val
  have hB0 : B 0 = 0 := funext hbzero
  have hL : HasFDerivAt (fun a : V => B (0, a))
      (ContinuousLinearEquiv.neg ℂ : V ≃L[ℂ] V).toContinuousLinearMap 0 := hderiv
  obtain ⟨a, ha, ha0, hBa⟩ := exists_analytic_implicit_zero hB hB0 (ContinuousLinearEquiv.neg ℂ) hL
  let σ : E × ℂ → (E × V) × ℂ := fun p => ((p.1, a p.1), p.2)
  have hσ : AnalyticAt ℂ σ 0 := by
    exact ((analyticAt_fst.prod (ha.comp (f := Prod.fst) analyticAt_fst)).prod analyticAt_snd)
  have hσ0 : σ 0 = 0 := by simp only [σ, ha0, Prod.zero_eq_mk]
  let u : E × ℂ → ℂ := q ∘ σ
  have hu : AnalyticAt ℂ u 0 := hq.comp_of_eq hσ hσ0
  refine ⟨fun i x => a x i, u, ?_, ?_, hu, ?_, ?_⟩
  · intro i
    exact ((contDiff_apply ℂ (n := ω) (fun _ : Fin d => ℂ) i).contDiffAt.analyticAt).comp ha
  · intro i
    exact congrFun ha0 i
  · have he : u 0 = 1 := by
      change q (σ 0) = 1
      rw [hσ0]
      exact hqunit
    rw [he]
    exact one_ne_zero
  · have hσt : Tendsto σ (𝓝 0) (𝓝 0) := by simpa only [hσ0] using hσ.continuousAt.tendsto
    filter_upwards [hσt.eventually hdiv, continuousAt_fst.tendsto.eventually hBa] with p hp hBp
    dsimp only [f', σ] at hp
    rw [universalCoeff_poly, ← Fin.sum_univ_eq_sum_range] at hp
    have hz (i : Fin d) : b i.val (p.1, a p.1) = 0 := congrFun hBp i
    simpa only [hz, zero_mul, Finset.sum_const_zero, add_zero, u, Function.comp_apply, σ] using hp

end LowDimensionalTopology.Geometry.Teichmuller.QuotientGerm
