/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.SignedCanonicalChordStraightening
public import LowDimensionalTopology.Geometry.Hyperbolic.Isometry.HyperbolicAxes

/-! An actual future point on the right of the straightened first chord
forces the original labelled alpha endpoint to be positive. This is the
whole-curve and native-boundary consumer of the remaining local fan lemma;
the local orientation-to-right-side assertion is not assumed proved here. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric
open scoped UpperHalfPlane OnePoint unitInterval

namespace LowDimensionalTopology.Geometry.Teichmuller
open Hyperbolic Mobius TauCeti

/-- A continuous curve avoiding the imaginary axis at every positive time
has one fixed strict real side on the entire positive half-line. -/
theorem positive_time_real_pos_of_one_value
    (γ : ℝ → ℍ) (hc : Continuous γ)
    (hne : ∀ t, 0 < t → (γ t).re ≠ 0)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (hp : 0 < (γ t₀).re) :
    ∀ t, 0 < t → 0 < (γ t).re := by
  let f : ℝ → ℝ := fun t => (γ t).re
  have hf : Continuous f := UpperHalfPlane.continuous_re.comp hc
  have hconn : IsPreconnected (f '' Ioi (0 : ℝ)) := isPreconnected_Ioi.image f hf.continuousOn
  have hsub : f '' Ioi (0 : ℝ) ⊆ Iio 0 ∪ Ioi 0 := by
    rintro _ ⟨t, ht, rfl⟩
    exact lt_or_gt_of_ne (hne t ht)
  have hdis : Disjoint (Iio (0 : ℝ)) (Ioi 0) :=
    disjoint_left.mpr (fun _ hn hp' => lt_asymm hn hp')
  rcases hconn.subset_or_subset isOpen_Iio isOpen_Ioi hdis hsub with hn | hp'
  · exact False.elim (lt_asymm (hn (mem_image_of_mem f ht₀)) hp)
  · intro t ht
    exact hp' (mem_image_of_mem f ht)

/-- A finite native real endpoint of a curve lying on the right at all
positive times is nonnegative. Both the curve and its native limit are retained. -/
theorem native_real_endpoint_nonneg_of_positive_time
    (γ : ℝ → ℍ) {x : ℝ}
    (hlim : Tendsto (fun t => ((γ t : ℂ) : ExtendedComplex)) atTop (𝓝 ((x : ℂ) : ExtendedComplex)))
    (hp : ∀ t, 0 < t → 0 < (γ t).re) : 0 ≤ x := by
  have hc : Tendsto (fun t => (γ t : ℂ)) atTop (𝓝 (x : ℂ)) :=
    OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff.mpr hlim
  have hr : Tendsto (fun t => (γ t).re) atTop (𝓝 x) :=
    Complex.continuous_re.continuousAt.tendsto.comp hc
  exact ge_of_tendsto hr (eventually_atTop.mpr ⟨1, fun t ht => (hp t (by linarith)).le⟩)

end LowDimensionalTopology.Geometry.Teichmuller

namespace LowDimensionalTopology.Geometry.Teichmuller.SignedCanonicalFuchsianModel
open Surfaces Surfaces.HandlePresentation Surfaces.HandleChord Hyperbolic Mobius TauCeti

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X} {g : ℕ}
variable {hg : 1 < g} {e : X ≃ₜ PolygonQuotient g} {m : MarkedRiemannSurface.{0, 0} R}

/-- Once an actual positive-time point of the unchanged second chord is
on the right, the full original ordered signed model has sign exactly one.
The only local hypothesis is that displayed geometric point inequality. -/
theorem sign_eq_one_of_straightened_future_point
    (P : SignedCanonicalFuchsianModel hg e m) (a b : C(ℝ, ℍ))
    (Φ : AmbientIsotopy CanonicalClosedDisc)
    (hfix : ∀ s : I, ∀ u : CanonicalClosedDisc,
      ‖(u : ℂ)‖ = 1 → Φ.toContinuousMap (s, u) = u)
    (haxis : let F := (canonicalDiscIsotopyToHalfPlane Φ hfix).finalHomeomorph
      range (F ∘ a) = {w : ℍ | w.re = 0})
    (hmeet : ∀ s t, a s = b t → s = 0 ∧ t = 0)
    (hbp : Tendsto (fun t => ((b t : ℂ) : ExtendedComplex)) atTop
      (𝓝 ((realSLMobius (P.matrices (finalHandle hg, 1))).val (P.sign : ℂ))))
    {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hp : ((canonicalDiscIsotopyToHalfPlane Φ hfix).finalHomeomorph (b t₀)).re > 0) :
    P.sign = 1 := by
  let F := (canonicalDiscIsotopyToHalfPlane Φ hfix).finalHomeomorph
  let γ : ℝ → ℍ := F ∘ b
  have hc : Continuous γ := F.continuous.comp b.continuous
  have hne : ∀ t, 0 < t → (γ t).re ≠ 0 := by
    intro t ht hzero
    have hm : F (b t) ∈ range (F ∘ a) := by
      rw [haxis]
      exact hzero
    obtain ⟨s, hs⟩ := hm
    have ht0 := (hmeet s t (F.injective hs)).2
    exact ht.ne' ht0
  have hpos := positive_time_real_pos_of_one_value γ hc hne ht₀ hp
  let B := P.matrices (finalHandle hg, (1 : Fin 2))
  obtain ⟨k, hk, hscale⟩ := realSLMobius_zero_infty_dilation B
    P.beta_attracting_repelling.2.2.1 P.beta_attracting_repelling.2.1
  have hBreal : (realSLMobius B).val (P.sign : ℂ) =
      (((k * P.sign : ℝ) : ℂ) : ExtendedComplex) := by
    rw [hscale, mobiusScaling_coe]
    congr 1
    exact (Complex.ofReal_mul k P.sign).symm
  have hbound : (((k * P.sign : ℝ) : ℂ) : ExtendedComplex) ∈ halfPlaneIdealBoundary := by
    simp [coe_mem_halfPlaneIdealBoundary]
  have hlim := canonicalDiscIsotopyToHalfPlane_preserves_ideal_limit Φ hfix b
    (show (realSLMobius B).val (P.sign : ℂ) ∈ halfPlaneIdealBoundary by
      rw [hBreal]; exact hbound) hbp
  rw [hBreal] at hlim
  have hn : 0 ≤ k * P.sign := native_real_endpoint_nonneg_of_positive_time γ hlim hpos
  rcases P.sign_eq with hh | hh
  · exact hh
  · rw [hh] at hn
    nlinarith

end LowDimensionalTopology.Geometry.Teichmuller.SignedCanonicalFuchsianModel
