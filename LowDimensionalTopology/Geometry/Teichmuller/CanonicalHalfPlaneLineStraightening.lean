/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalProperLineStraightening
public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalDiscIsotopyTransport

/-! Boundary-fixed straightening in the actual upper half-plane, retaining
the exact positive clock on the whole original proper line. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric
open scoped UpperHalfPlane unitInterval OnePoint

namespace LowDimensionalTopology.Geometry.Teichmuller
open Hyperbolic TauCeti CanonicalAxisSeparation

/-- The exact height coordinate of a point with its supplied real Cayley coordinate. -/
theorem halfPlane_coordinates_of_cayley_diameter
    (w : ℍ) (t : I) (ht : t ∈ Ioo (0 : I) 1)
    (hw : (cayleyHomeomorph w : ℂ) = canonicalDiscDiameter t) :
    w.re = 0 ∧ w.im = (t : ℝ) / (1 - (t : ℝ)) := by
  have hd := cayley_denom_ne_zero w
  change ((w : ℂ) - Complex.I) / ((w : ℂ) + Complex.I) =
    ((2 * (t : ℝ) - 1 : ℝ) : ℂ) at hw
  have he := (div_eq_iff hd).mp hw
  have hre := congrArg Complex.re he
  have him := congrArg Complex.im he
  simp only [Complex.sub_re, Complex.I_re, Complex.add_re, Complex.sub_im,
    Complex.I_im, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    add_zero, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at hre him
  have ht1 : (t : ℝ) < 1 := ht.2
  have hne : 1 - (t : ℝ) ≠ 0 := by linarith
  refine ⟨by nlinarith, ?_⟩
  apply (eq_div_iff hne).mpr
  nlinarith

/-- A genuine injective half-plane line with its specified Cayley limits
is straightened by an actual full ambient isotopy. The final height is
`t / (1-t)` at exactly the original increasing compactification clock. -/
theorem exists_canonical_halfPlane_line_straightening
    (a : ℝ → ℍ) (hc : Continuous a) (hi : Function.Injective a)
    (hbot : Tendsto (fun r => (cayleyHomeomorph (a r) : ℂ)) atBot (𝓝 (-1)))
    (htop : Tendsto (fun r => (cayleyHomeomorph (a r) : ℂ)) atTop (𝓝 1)) :
    ∃ Φ : AmbientIsotopy (closedBall (0 : ℂ) 1),
      ∃ hfix : ∀ s : I, ∀ u : closedBall (0 : ℂ) 1,
        ‖(u : ℂ)‖ = 1 → Φ.toContinuousMap (s, u) = u,
      ∀ t : I, ∀ _ht : t ∈ Ioo (0 : I) 1,
        let w := (canonicalDiscIsotopyToHalfPlane Φ hfix).finalHomeomorph
          (a (canonicalCrosscutClock t))
        w.re = 0 ∧ w.im = (t : ℝ) / (1 - (t : ℝ)) := by
  let G : ℝ → ℂ := fun r => (cayleyHomeomorph (a r) : ℂ)
  have hG : Continuous G := Complex.UnitDisc.continuous_coe.comp
    (cayleyHomeomorph.continuous.comp hc)
  have hGi : Function.Injective G := fun r s h => hi
    (cayleyHomeomorph.injective (Complex.UnitDisc.coe_injective h))
  have hball (r : ℝ) : G r ∈ ball (0 : ℂ) 1 :=
    mem_ball_zero_iff.mpr (cayleyHomeomorph (a r)).norm_lt_one
  obtain ⟨Φ, hfix, htrack⟩ := exists_canonical_line_straightening G hG hGi hball hbot htop
  refine ⟨Φ, hfix, ?_⟩
  intro t ht
  apply halfPlane_coordinates_of_cayley_diameter _ t ht
  rw [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply]
  rw [canonicalDiscIsotopyToHalfPlane_cayley]
  simpa only [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply, G] using htrack t ht

/-- The native extended-plane endpoint labels give the actual finite Cayley limits. -/
theorem canonicalLine_cayley_limits_of_native
    (a : ℝ → ℍ)
    (hbot : Tendsto (fun r => ((a r : ℂ) : OnePoint ℂ)) atBot (𝓝 ((0 : ℂ) : OnePoint ℂ)))
    (htop : Tendsto (fun r => ((a r : ℂ) : OnePoint ℂ)) atTop (𝓝 ∞)) :
    Tendsto (fun r => (cayleyHomeomorph (a r) : ℂ)) atBot (𝓝 (-1)) ∧
      Tendsto (fun r => (cayleyHomeomorph (a r) : ℂ)) atTop (𝓝 1) := by
  have hcoe {l : Filter ℝ} {p : OnePoint ℂ}
      (h : Tendsto (fun r => ((a r : ℂ) : OnePoint ℂ)) l (𝓝 p)) :
      Tendsto (fun r => ((cayleyHomeomorph (a r) : ℂ) : OnePoint ℂ)) l
        (𝓝 (extendedCayley p)) := by
    have hh := (extendedCayley.continuous.tendsto p).comp h
    exact hh.congr fun r => extendedCayley_coe _ (cayley_denom_ne_zero (a r))
  have h0 : extendedCayley ((0 : ℂ) : OnePoint ℂ) = ((-1 : ℂ) : OnePoint ℂ) := by
    rw [extendedCayley_coe _ (by simp)]
    congr 1
    simp [cayleyFormula]
  constructor
  · have hh := hcoe hbot
    rw [h0] at hh
    exact OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff.mpr hh
  · have hh := hcoe htop
    rw [extendedCayley_infty] at hh
    exact OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff.mpr hh

/-- The whole original line is carried onto the full imaginary axis,
with a strictly increasing actual height clock and its center anchored at `I`. -/
theorem exists_canonical_halfPlane_straightening_full
    (a : ℝ → ℍ) (hc : Continuous a) (hi : Function.Injective a)
    (hbot : Tendsto (fun r => ((a r : ℂ) : OnePoint ℂ)) atBot (𝓝 ((0 : ℂ) : OnePoint ℂ)))
    (htop : Tendsto (fun r => ((a r : ℂ) : OnePoint ℂ)) atTop (𝓝 ∞)) :
    ∃ Φ : AmbientIsotopy (closedBall (0 : ℂ) 1),
      ∃ hfix : ∀ s : I, ∀ u : closedBall (0 : ℂ) 1,
        ‖(u : ℂ)‖ = 1 → Φ.toContinuousMap (s, u) = u,
      let F := (canonicalDiscIsotopyToHalfPlane Φ hfix).finalHomeomorph
      F (a 0) = UpperHalfPlane.I ∧
        range (F ∘ a) = {w : ℍ | w.re = 0} ∧
        StrictMono (fun r => (F (a r)).im) := by
  obtain ⟨hcm, hcp⟩ := canonicalLine_cayley_limits_of_native a hbot htop
  obtain ⟨Φ, hfix, htrack⟩ := exists_canonical_halfPlane_line_straightening a hc hi hcm hcp
  let F := (canonicalDiscIsotopyToHalfPlane Φ hfix).finalHomeomorph
  have haxis (r : ℝ) : (F (a r)).re = 0 := by
    obtain ⟨t, ht, hr⟩ := canonicalCrosscutClock_surjective r
    let tt : I := ⟨t, ht.1.le, ht.2.le⟩
    have htt : tt ∈ Ioo (0 : I) 1 := ⟨ht.1, ht.2⟩
    have hh := (htrack tt htt).1
    change (F (a (canonicalCrosscutClock t))).re = 0 at hh
    rwa [hr] at hh
  refine ⟨Φ, hfix, ?_, ?_, ?_⟩
  · have ht : (⟨1 / 2, by norm_num, by norm_num⟩ : I) ∈ Ioo (0 : I) 1 := by
      exact ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩
    have hh := htrack _ ht
    have hclock : canonicalCrosscutClock (1 / 2) = 0 := by
      unfold canonicalCrosscutClock
      rw [show Real.pi * (1 / 2) - Real.pi / 2 = 0 by ring, Real.tan_zero]
    simp only [hclock] at hh
    apply UpperHalfPlane.ext
    apply Complex.ext
    · exact hh.1
    · change (F (a 0)).im = 1
      calc
        _ = (1 / 2 : ℝ) / (1 - 1 / 2) := hh.2
        _ = 1 := by norm_num
  · ext w
    constructor
    · rintro ⟨r, rfl⟩
      exact haxis r
    · intro hw
      let t := w.im / (w.im + 1)
      have hp : 0 < w.im + 1 := by linarith [w.im_pos]
      have ht : t ∈ Ioo (0 : ℝ) 1 := by
        refine ⟨div_pos w.im_pos hp, ?_⟩
        exact (div_lt_one hp).mpr (by linarith)
      let tt : I := ⟨t, ht.1.le, ht.2.le⟩
      have htt : tt ∈ Ioo (0 : I) 1 := ⟨ht.1, ht.2⟩
      refine ⟨canonicalCrosscutClock t, ?_⟩
      apply UpperHalfPlane.ext
      apply Complex.ext
      · exact (htrack tt htt).1.trans hw.symm
      · have hh := (htrack tt htt).2
        change (F (a (canonicalCrosscutClock t))).im = t / (1 - t) at hh
        change (F (a (canonicalCrosscutClock t))).im = w.im
        rw [hh]
        dsimp only [t]
        field_simp
        ring
  · intro r s hrs
    obtain ⟨t, ht, hr⟩ := canonicalCrosscutClock_surjective r
    obtain ⟨u, hu, hs⟩ := canonicalCrosscutClock_surjective s
    have htu : t < u := (canonicalCrosscutClock_strictMonoOn.lt_iff_lt ht hu).mp
      (by rwa [hr, hs])
    let tt : I := ⟨t, ht.1.le, ht.2.le⟩
    let uu : I := ⟨u, hu.1.le, hu.2.le⟩
    have htt : tt ∈ Ioo (0 : I) 1 := ⟨ht.1, ht.2⟩
    have huu : uu ∈ Ioo (0 : I) 1 := ⟨hu.1, hu.2⟩
    have hht := (htrack tt htt).2
    have hhu := (htrack uu huu).2
    change (F (a r)).im < (F (a s)).im
    rw [← hr, ← hs, hht, hhu]
    change t / (1 - t) < u / (1 - u)
    apply (div_lt_div_iff₀ (by linarith [ht.2] : 0 < 1 - t)
      (by linarith [hu.2] : 0 < 1 - u)).mpr
    nlinarith

end LowDimensionalTopology.Geometry.Teichmuller
