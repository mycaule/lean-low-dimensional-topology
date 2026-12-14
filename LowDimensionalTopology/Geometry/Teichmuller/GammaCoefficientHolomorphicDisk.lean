/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeGammaHolomorphicCoordinates
public import LowDimensionalTopology.Geometry.Teichmuller.LiteralKobayashiAxioms
public import LowDimensionalTopology.Geometry.Teichmuller.GammaCoefficientEncoding
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Analysis.Complex.CauchyIntegral

/-! Actual coefficient disks project holomorphically to the original Gamma
Bers manifold on their entire unit disk. This uses the already proved
Fréchet derivative at every original coefficient, without extrapolating
a local Ahlfors-Weill section to a global section.

The underlying normalized projection and Bers APIs are due to Wu Xiaobin's
Li-Zhong-QC-formalization, Apache-2.0; see THIRD_PARTY_NOTICES.md. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Metric Filter Topology
open scoped UpperHalfPlane Manifold ContDiff Complex.UnitDisc ENNReal

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
open Surfaces Hyperbolic GammaMeasurableBeltrami KobayashiCore NormalizedCoefficientTransport

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hR : R.HasGenus g)
    {Γ : Subgroup Deck} (hΓ : LiZhongQC.IsFuchsian Γ) {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)

local notation "hfree" => LiZhongQC.s27g_actsFreely hp
local notation "hP" => canonicalHandleGroupPresentation g
local notation "Z" => Fin (3 * g - 3) → ℂ
local notation "Δ" => extendedUnitDisc
local notation "G" => gammaBersCoordinates R hg hR hΓ hfree hp
local notation "W" => weightedLinearBersCoordinates R hg hR hP hΓ hp

theorem norm_disc_smul_lt_one (η : Space Γ) (hη : ‖η‖ ≤ 1) (z : Δ) :
    ‖discFiniteChart z • η‖ < 1 := by
  have hz : ‖discFiniteChart z‖ < 1 := mem_ball_zero_iff.mp (discFiniteHomeomorph z).property
  rw [norm_smul]
  exact (mul_le_mul_of_nonneg_left hη (norm_nonneg _)).trans_lt (by simpa using hz)

/-- The actual class of the coefficient `z η`, with the original disk clock. -/
def gammaCoefficientDisk (η : Space Γ) (hη : ‖η‖ ≤ 1) (z : Δ) : LiZhongQC.TeichGamma Γ :=
  Quotient.mk _ (toSourceGamma ⟨discFiniteChart z • η,
    mem_ball_zero_iff.mpr (norm_disc_smul_lt_one η hη z)⟩)

theorem gammaCoefficientDisk_coordinates (η : Space Γ) (hη : ‖η‖ ≤ 1) (z : Δ) :
    let := R.toRiemannAtlas.toChartedSpace
    G (gammaCoefficientDisk η hη z) = W (BersWeighted.automorphicProjection hΓ
      (discFiniteChart z • η)) := by
  let := R.toRiemannAtlas.toChartedSpace
  exact coefficientProjectionBall_coordinates R hg hR hP hΓ hfree hp _

private theorem finiteChart_holomorphic :
    let := discRiemannSurface.toRiemannAtlas.toChartedSpace
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω discFiniteChart := by
  let := discRiemannSurface.toRiemannAtlas.toChartedSpace
  let : IsManifold 𝓘(ℂ) ω Δ := discRiemannSurface.toRiemannAtlas.isManifold
  have hmem : discFiniteChart ∈ atlas ℂ Δ := discFiniteChart_mem
  dsimp only
  intro z
  exact contMDiffAt_of_mem_maximalAtlas
    (I := 𝓘(ℂ)) (n := ω) (IsManifold.subset_maximalAtlas hmem)
    (by rw [discFiniteChart_source]; trivial)

/-- Holomorphicity on the entire original disk follows from the true
all-coefficient Bers derivative and the original global Bers chart. -/
theorem gammaCoefficientDisk_contMDiff (η : Space Γ) (hη : ‖η‖ ≤ 1) :
    let := R.toRiemannAtlas.toChartedSpace
    let := gammaQCMetricSpace R hg hR hΓ hfree hp
    let := gammaBersChartedSpace R hg hR hΓ hfree hp
    let := gammaBers_isManifold R hg hR hΓ hfree hp
    let := discRiemannSurface.toRiemannAtlas.toChartedSpace
    ContMDiff 𝓘(ℂ) 𝓘(ℂ, Z) ω (gammaCoefficientDisk η hη) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := gammaQCMetricSpace R hg hR hΓ hfree hp
  let := gammaBersChartedSpace R hg hR hΓ hfree hp
  let := gammaBers_isManifold R hg hR hΓ hfree hp
  let := discRiemannSurface.toRiemannAtlas.toChartedSpace
  let : Nonempty (LiZhongQC.TeichGamma Γ) := ⟨LiZhongQC.TeichGamma.origin Γ⟩
  let H : ℂ → Z := fun z => W (BersWeighted.automorphicProjection hΓ (z • η))
  have hd : DifferentiableOn ℂ H (ball (0 : ℂ) 1) := by
    intro z hz
    have hzη : ‖z • η‖ < 1 := by
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_left hη (norm_nonneg z)).trans_lt
        (by simpa only [mul_one] using mem_ball_zero_iff.mp hz)
    have hβ := (hasFDerivAt_automorphicProjection_nonzero R hp hg hR hΓ
      ⟨z • η, mem_ball_zero_iff.mpr hzη⟩).differentiableAt
    exact ((W).toContinuousLinearMap.differentiableAt.comp z
      (hβ.comp z (differentiableAt_id.smul_const η))).differentiableWithinAt
  have hc : ContMDiff 𝓘(ℂ) 𝓘(ℂ, Z) ω (H ∘ discFiniteChart) := by
    apply contMDiffOn_univ.mp
    exact (hd.contDiffOn isOpen_ball).contMDiffOn.comp
      finiteChart_holomorphic.contMDiffOn (fun z _ =>
        (discFiniteHomeomorph z).property)
  have hcomp : ContMDiff 𝓘(ℂ) 𝓘(ℂ, Z) ω (G ∘ gammaCoefficientDisk η hη) :=
    hc.congr (fun z => gammaCoefficientDisk_coordinates R hg hR hΓ hp η hη z)
  exact hcomp.of_comp_isOpenEmbedding
    (gammaBersCoordinates_isOpenEmbedding R hg hR hΓ hfree hp)

/-- The genuine coefficient disk gives the sharp full-log radial
Kobayashi upper bound between its actual endpoint classes. -/
theorem gammaCoefficientDisk_kobayashi_bound (η : Space Γ) (hη : ‖η‖ ≤ 1)
    {k : ℝ} (hk : 0 ≤ k) (hk1 : k < 1) :
    let := R.toRiemannAtlas.toChartedSpace
    let := gammaQCMetricSpace R hg hR hΓ hfree hp
    let := gammaBersChartedSpace R hg hR hΓ hfree hp
    let := gammaBers_isManifold R hg hR hΓ hfree hp
    let b : 𝔻 := ⟨(k : ℂ), by simpa only [Subsemigroup.mem_unitBall,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hk] using hk1⟩
    kobayashiEDist (d := 3 * g - 3)
      (gammaCoefficientDisk η hη (discFiniteHomeomorph.symm 0))
      (gammaCoefficientDisk η hη (discFiniteHomeomorph.symm b)) ≤
        ENNReal.ofReal (Real.log ((1 + k) / (1 - k))) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := gammaQCMetricSpace R hg hR hΓ hfree hp
  let := gammaBersChartedSpace R hg hR hΓ hfree hp
  let := gammaBers_isManifold R hg hR hΓ hfree hp
  let := discRiemannSurface.toRiemannAtlas.toChartedSpace
  dsimp only
  let b : 𝔻 := ⟨(k : ℂ), by simpa only [Subsemigroup.mem_unitBall,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hk] using hk1⟩
  let a₀ : Δ := discFiniteHomeomorph.symm 0
  let b₀ : Δ := discFiniteHomeomorph.symm b
  have hκ : kobayashiEDist (d := 3 * g - 3)
      (gammaCoefficientDisk η hη a₀) (gammaCoefficientDisk η hη b₀) ≤
      oneDiskEDist (d := 3 * g - 3)
        (gammaCoefficientDisk η hη a₀) (gammaCoefficientDisk η hη b₀) := by
    exact (iInf_le (fun n => finiteChainEDist (d := 3 * g - 3) n _ _) 0).trans_eq
      (finiteChainEDist_zero _ _)
  have hdisk := oneDiskEDist_le (gammaCoefficientDisk_contMDiff R hg hR hΓ hp η hη) a₀ b₀
  have hcost : discPathEDist (discFiniteHomeomorph a₀) (discFiniteHomeomorph b₀) =
      ENNReal.ofReal (Real.log ((1 + k) / (1 - k))) := by
    have ha : discFiniteHomeomorph a₀ = (0 : 𝔻) := discFiniteHomeomorph.apply_symm_apply 0
    have hb : discFiniteHomeomorph b₀ = b := discFiniteHomeomorph.apply_symm_apply b
    rw [ha, hb]
    have he : discPathEDist 0 b = ENNReal.ofReal (discPathDist 0 b) := by
      exact (ENNReal.ofReal_toReal (by
        rw [discPathEDist_eq_halfPlane, piecewisePathEDist_eq_metric]
        exact ENNReal.ofReal_ne_top)).symm
    have hnorm : ‖(b : ℂ)‖ = k := by
      change ‖(k : ℂ)‖ = k
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hk]
    rw [he, disc_radial_distance, hnorm]
  exact hκ.trans (hdisk.trans_eq hcost)

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
