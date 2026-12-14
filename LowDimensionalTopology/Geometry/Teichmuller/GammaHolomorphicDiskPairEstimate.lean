/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import LowDimensionalTopology.Geometry.Teichmuller.GammaHolomorphicDiskCenteredEstimate
public import Mathlib.Analysis.SpecialFunctions.Artanh

/-! The unconditional local factor-three bound for arbitrary original
disk endpoints. The small parameter is expressed through the actual
Poincare path distance, with the same full-log normalization. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Metric Topology
open scoped UpperHalfPlane Manifold ContDiff Complex.UnitDisc ComplexConjugate

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
open Surfaces LiZhongQC GammaMeasurableBeltrami Hyperbolic

private theorem tanh_half_eq_exp_fraction (d : ℝ) :
    Real.tanh (d / 2) = (Real.exp d - 1) / (Real.exp d + 1) := by
  rw [Real.tanh_eq, Real.exp_neg]
  have he : Real.exp d = Real.exp (d / 2) * Real.exp (d / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he]
  have hc : 0 < Real.exp (d / 2) := Real.exp_pos _
  have hden : Real.exp (d / 2) * Real.exp (d / 2) + 1 ≠ 0 := by positivity
  field_simp [hc.ne', hden]

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hR : R.HasGenus g)
    {Γ : Subgroup Deck} (hΓ : IsFuchsian Γ) {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)

local notation "hfree" => s27g_actsFreely hp
local notation "Z" => Fin (3 * g - 3) → ℂ
local notation "Δ" => extendedUnitDisc

/-- The exact local estimate on every original holomorphic disk and every
pair of its original endpoints. Its only size condition is `r < 1/3`,
where `r` is the stated function of the actual disk path distance. -/
theorem gamma_holomorphicDisk_pair_local_three_bound :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isManifold
    let := R.t2Space
    let := R.connectedSpace
    let := R.compactSpace
    let := gammaQCMetricSpace R hg hR hΓ hfree hp
    let := gammaBersChartedSpace R hg hR hΓ hfree hp
    let := gammaBers_isManifold R hg hR hΓ hfree hp
    let := discRiemannSurface.toRiemannAtlas.toChartedSpace
    ∀ (f : Δ → TeichGamma Γ), ContMDiff 𝓘(ℂ) 𝓘(ℂ, Z) ω f → ∀ a b : Δ,
      let d := discPathDist (discFiniteHomeomorph a) (discFiniteHomeomorph b)
      let r := (Real.exp d - 1) / (Real.exp d + 1)
      r < 1 / 3 → 2 * teichDistanceGamma (f a) (f b) ≤
        Real.log ((1 + 3 * r) / (1 - 3 * r)) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  let := R.t2Space
  let := R.connectedSpace
  let := R.compactSpace
  let := gammaQCMetricSpace R hg hR hΓ hfree hp
  let := gammaBersChartedSpace R hg hR hΓ hfree hp
  let := gammaBers_isManifold R hg hR hΓ hfree hp
  let := discRiemannSurface.toRiemannAtlas.toChartedSpace
  let : IsManifold 𝓘(ℂ) ω Δ := discRiemannSurface.toRiemannAtlas.isManifold
  dsimp only
  intro f hf a b
  let A : 𝔻 := discFiniteHomeomorph a
  let B : 𝔻 := discFiniteHomeomorph b
  let d := discPathDist A B
  let r := (Real.exp d - 1) / (Real.exp d + 1)
  intro hr
  let v : ℂ := blaschke (A : ℂ) (B : ℂ)
  have hcomm : discPathDist B A = discPathDist A B := by
    rw [discPathDist_eq_halfPlane, discPathDist_eq_halfPlane, dist_comm]
  have hv : ‖v‖ = r := by
    have h := disc_tanh_half_distance_eq_blaschke B A
    rw [hcomm, tanh_half_eq_exp_fraction] at h
    exact h.symm
  have hAn : ‖(A : ℂ)‖ < 1 := mem_ball_zero_iff.mp A.property
  have hBn : ‖(B : ℂ)‖ < 1 := mem_ball_zero_iff.mp B.property
  let q : ℂ → Δ := fun z => discFiniteChart.symm (blaschke (-(A : ℂ)) z)
  have hmap : MapsTo (blaschke (-(A : ℂ))) (ball 0 1) (ball 0 1) := by
    intro z hz
    exact mem_ball_zero_iff.mpr (blaschke_mem_unitDisc (by simpa using hAn)
      (mem_ball_zero_iff.mp hz))
  have hmem : discFiniteChart ∈ atlas ℂ Δ := discFiniteChart_mem
  have hinv : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω discFiniteChart.symm (ball 0 1) := by
    simpa only [discFiniteChart_target] using
      contMDiffOn_symm_of_mem_maximalAtlas
        (I := 𝓘(ℂ)) (n := ω) (IsManifold.subset_maximalAtlas hmem)
  have hq : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω q (ball 0 1) :=
    hinv.comp ((differentiableOn_blaschke (by simpa using hAn)).contDiffOn
      isOpen_ball).contMDiffOn hmap
  have hq0 : q 0 = a := by
    have hb0 : blaschke (-(A : ℂ)) 0 = (A : ℂ) := by simp [blaschke]
    change discFiniteChart.symm (blaschke (-(A : ℂ)) 0) = a
    rw [hb0]
    exact discFiniteChart.left_inv (by rw [discFiniteChart_source]; trivial)
  have hqv : q v = b := by
    have hb : blaschke (-(A : ℂ)) v = (B : ℂ) := blaschke_neg_blaschke hAn hBn
    change discFiniteChart.symm (blaschke (-(A : ℂ)) v) = b
    rw [hb]
    exact discFiniteChart.left_inv (by rw [discFiniteChart_source]; trivial)
  have he := gamma_holomorphicDisk_local_three_bound R hg hR hΓ hp
    (f ∘ q) (hf.comp_contMDiffOn hq) v (hv ▸ hr)
  change 2 * teichDistanceGamma (f (q 0)) (f (q v)) ≤ _ at he
  rw [hq0, hqv, hv] at he
  exact he

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
