/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.AnalyticGermAction
public import Mathlib.RingTheory.KrullDimension.Basic

/-! A strict chain of prime ideals of ordinary holomorphic germs from coordinate slices. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller.QuotientGerm
open Surfaces LiZhongQC Filter
open scoped ENNReal NNReal


variable {n : ℕ} (z : Fin n → ℂ)

private def slice (i : Fin (n+1)) (x : Fin n → ℂ) (k : Fin n) : ℂ :=
  if k.val < i.val then z k else x k

private theorem at_center (i : Fin (n+1)) : slice z i z = z := by
  ext k
  simp [slice]

private theorem slice_analytic (i : Fin (n+1)) : AnalyticAt ℂ (slice z i) z := by
  have hd : ContDiff ℂ ω (slice z i) := by
    apply contDiff_pi.mpr
    intro k
    by_cases h : k.val < i.val
    · simpa only [slice, ite_eq_left h] using
        (contDiff_const (𝕜 := ℂ) (n := ω) (E := Fin n → ℂ) (c := z k))
    · simpa only [slice, ite_eq_right h] using
        (contDiff_apply ℂ (n := ω) (fun _ : Fin n => ℂ) k)
  exact hd.contDiffAt.analyticAt

private theorem slice_tendsto (i : Fin (n+1)) :
    Tendsto (slice z i) (𝓝 z) (𝓝 z) := by
  simpa only [at_center] using (slice_analytic z i).continuousAt.tendsto

private def sliceHom (i : Fin (n+1)) : analyticGerms z →+* analyticGerms z :=
  ((pullHom _ (slice_tendsto z i)).comp
    (analyticGerms z).subtype).codRestrict (analyticGerms z) (by
      rintro ⟨x, hx⟩
      obtain ⟨f, hf, rfl⟩ := Subring.mem_map.mp hx
      change AnalyticAt ℂ f z at hf
      exact Subring.mem_map.mpr ⟨f ∘ slice z i, AnalyticAt.comp
        (show AnalyticAt ℂ f (slice z i z) by rw [at_center]; exact hf) (slice_analytic z i), rfl⟩)

private theorem mem_sliceKer (i : Fin (n+1)) (x : analyticGerms z) (f : (Fin n → ℂ) → ℂ)
    (hf : Germ.coeRingHom (𝓝 z) f = x.val) :
    x ∈ RingHom.ker (sliceHom z i) ↔ ∀ᶠ y in 𝓝 z, f (slice z i y) = 0 := by
  rw [RingHom.mem_ker, ← Subtype.val_inj]
  change x.val.compTendsto _ (slice_tendsto z i) = 0 ↔ _
  rw [← hf]
  exact Germ.coe_eq (g := (0 : (Fin n → ℂ) → ℂ))

private theorem ker_mono (i j : Fin (n+1)) (hij : i ≤ j) :
    RingHom.ker (sliceHom z i) ≤ RingHom.ker (sliceHom z j) := by
  rintro ⟨x, hx⟩
  obtain ⟨f, hf, rfl⟩ := Subring.mem_map.mp hx
  rw [mem_sliceKer z i _ f rfl, mem_sliceKer z j _ f rfl]
  intro h
  filter_upwards [(slice_tendsto z j).eventually h] with y hy
  have he : slice z i (slice z j y) = slice z j y := by
    funext k
    by_cases hk : k.val < i.val
    · simp only [slice, ite_eq_left hk, ite_eq_left (lt_of_lt_of_le hk hij)]
    · simp only [slice, ite_eq_right hk]
  rwa [he] at hy

private theorem ker_strict (i : Fin n) :
    RingHom.ker (sliceHom z i.castSucc) < RingHom.ker (sliceHom z i.succ) := by
  refine lt_of_le_not_ge (ker_mono z i.castSucc i.succ Fin.castSucc_lt_succ.le) ?_
  intro h
  let f : (Fin n → ℂ) → ℂ := fun x => x i - z i
  have hf : AnalyticAt ℂ f z :=
    ((contDiff_apply ℂ (n := ω) (fun _ : Fin n => ℂ) i).contDiffAt.analyticAt).sub analyticAt_const
  let a : analyticGerms z := ⟨Germ.coeRingHom (𝓝 z) f, Subring.mem_map.mpr ⟨f, hf, rfl⟩⟩
  have ha : a ∈ RingHom.ker (sliceHom z i.succ) := by
    rw [mem_sliceKer z _ a f rfl]
    exact Eventually.of_forall fun x => by simp [f, slice]
  have hb := (mem_sliceKer z i.castSucc a f rfl).mp (h ha)
  have ht : Tendsto (fun t : ℂ => z + t • (1 : Fin n → ℂ)) (𝓝 0) (𝓝 z) := by
    have hct : Continuous (fun t : ℂ => z + t • (1 : Fin n → ℂ)) := by fun_prop
    simpa using hct.tendsto 0
  have he : id =ᶠ[𝓝 (0 : ℂ)] fun _ => (0 : ℂ) := by
    filter_upwards [ht.eventually hb] with t ht'
    simpa [slice, f] using ht'
  have hd := he.deriv_eq
  simp at hd

/-- Successive restrictions freezing one more coordinate yield a prime
chain of length exactly the number of complex coordinates. -/
theorem coordinate_count_le_analyticGerm_krullDim :
    (n : WithBot ℕ∞) ≤ ringKrullDim (analyticGerms z) := by
  let P : Fin (n+1) → PrimeSpectrum (analyticGerms z) := fun i =>
    ⟨RingHom.ker (sliceHom z i), RingHom.ker_isPrime _⟩
  have hs : StrictMono P := Fin.strictMono_iff_lt_succ.mpr fun i =>
    (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mp (ker_strict z i)
  let L : LTSeries (PrimeSpectrum (analyticGerms z)) := LTSeries.mk n P hs
  exact le_iSup (fun l : LTSeries (PrimeSpectrum (analyticGerms z)) =>
    (l.length : WithBot ℕ∞)) L

end LowDimensionalTopology.Geometry.Teichmuller.QuotientGerm
