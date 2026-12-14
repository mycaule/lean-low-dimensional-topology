module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalDiscConjugateReflection
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Conjugate reflection of the actual source harmonic transport

The unchanged source harmonic kernel commutes with conjugation. Combined
with the actual normalized right-translation identity, this gives the
reflection law for the projected direction at every admissible coefficient.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Complex Set MeasureTheory Filter
open scoped ComplexConjugate

namespace LowDimensionalTopology.Geometry.Teichmuller.SourceDiscReflection

open LiZhongQC TakhtajanTeo

/-- Conjugation commutes with the literal disc harmonic projector. The
identity also respects the totalized integral outside its integrable case. -/
theorem harmonicProjD_conjugateReflection (μ : ℂ → ℂ) (z : ℂ) :
    harmonicProjD (conjugateReflection μ) (conj z) = conj (harmonicProjD μ z) := by
  have hchange := conj_measurePreserving_unitDisc.integral_comp
    Complex.conjLIE.toHomeomorph.measurableEmbedding
    (fun u : ℂ => conj (μ u / (1 - u * conj z) ^ 4))
  have hkernel :
      (∫ u in unitDisc, conjugateReflection μ u / (1 - u * conj (conj z)) ^ 4) =
        conj (∫ u in unitDisc, μ u / (1 - u * conj z) ^ 4) := by
    calc
      _ = ∫ u in unitDisc, conj (μ (conj u) / (1 - conj u * conj z) ^ 4) := by
        apply integral_congr_ae
        filter_upwards with u
        simp only [conjugateReflection, map_div₀, map_pow, map_sub, map_one,
          map_mul, Complex.conj_conj]
      _ = ∫ u in unitDisc, conj (μ u / (1 - u * conj z) ^ 4) := hchange
      _ = _ := integral_conj
  unfold harmonicProjD
  rw [hkernel]
  simp only [Complex.norm_conj, map_mul, map_div₀, map_ofNat, map_pow,
    map_sub, map_one, Complex.conj_ofReal]

/-- The same admissible coefficient and direction satisfy the exact source
reflection formula after the actual normalized translation and projector. -/
theorem harmonicProjD_RnmD_conjugateReflection {κ : ℂ → ℂ} {k : ℝ}
    (hk0 : 0 ≤ k) (hk1 : k < 1) (hκ : IsBeltramiCoeff κ unitDisc k)
    (μ : ℂ → ℂ) (z : ℂ) :
    harmonicProjD (RnmD (conjugateReflection μ) (conjugateReflection κ)) (conj z) =
      conj (harmonicProjD (RnmD μ κ) z) := by
  rw [RnmD_conjugateReflection hk0 hk1 hκ μ]
  exact harmonicProjD_conjugateReflection (RnmD μ κ) z

end LowDimensionalTopology.Geometry.Teichmuller.SourceDiscReflection
