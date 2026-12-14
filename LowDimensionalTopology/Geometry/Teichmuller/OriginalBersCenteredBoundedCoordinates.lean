/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeBersTranslationGlobalInverseAnalytic
public import LowDimensionalTopology.Geometry.Teichmuller.NativeGammaHolomorphicCoordinates

/-! Bounded actual global coordinates centered at each original Bers
point. Their range contains the entire weighted half-unit ball, with an
analytic inverse there and a genuine left inverse on the whole domain.
The targets are the original weighted automorphic normed spaces; no
finite-dimensionality of those targets is assumed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Metric Filter Topology
open scoped UpperHalfPlane Manifold ContDiff ENNReal

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
open Surfaces GammaMeasurableBeltrami NormalizedCoefficientTransport

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hR : R.HasGenus g)
    {Γ : Subgroup Deck} (hΓ : LiZhongQC.IsFuchsian Γ) {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)

local notation "hfree" => LiZhongQC.s27g_actsFreely hp
local notation "hP" => canonicalHandleGroupPresentation g
local notation "Z" => Fin (3 * g - 3) → ℂ
local notation "BC" => gammaBersCoordinates R hg hR hΓ hfree hp
local notation "W" => weightedLinearBersCoordinates R hg hR hP hΓ hp
local notation "U" => Set.range BC

/-- The finite Bers image has exactly its original weighted coefficient
image under the genuine complex-linear coordinates. -/
theorem gammaBersImage_weighted_iff (z : Z) :
    let := R.toRiemannAtlas.toChartedSpace
    z ∈ U ↔ (W).symm z ∈ coefficientBersImage hΓ := by
  let := R.toRiemannAtlas.toChartedSpace
  constructor
  · rintro ⟨a, rfl⟩
    apply (mem_coefficientBersImage_iff_sourcePoint hΓ _).mpr
    refine ⟨a, ?_⟩
    have he := weightedBersEmbedding_toSource R hg hR hΓ hfree hp
      ((gammaEquiv R hg hR hP hΓ hfree hp).symm a)
    rw [Equiv.apply_symm_apply] at he
    exact he.symm
  · intro hz
    obtain ⟨μ, hμ⟩ := (mem_coefficientBersImage_iff_coefficient hΓ _).mp hz
    refine ⟨gammaCoefficientProjectionBall μ, ?_⟩
    have he := coefficientProjectionBall_coordinates R hg hR hP hΓ hfree hp μ
    change BC (gammaCoefficientProjectionBall μ) = W (BersWeighted.automorphicProjection hΓ μ.val)
      at he
    exact he.trans ((congrArg W hμ).trans ((W).apply_symm_apply z))

private theorem halfBall_subset_coefficientBersImage {H : Subgroup Deck}
    (hH : LiZhongQC.IsFuchsian H) :
    ball (0 : BersWeighted.Automorphic H) (1 / 2) ⊆ coefficientBersImage hH := by
  intro φ hφ
  have hn : ‖φ‖ < 1 / 2 := mem_ball_zero_iff.mp hφ
  have hμ : ‖BersWeighted.ahlforsWeill φ‖ < 1 :=
    (BersWeighted.norm_ahlforsWeill_le φ).trans_lt (by linarith)
  apply (mem_coefficientBersImage_iff_coefficient hH φ).mpr
  refine ⟨⟨BersWeighted.ahlforsWeill φ, mem_ball_zero_iff.mpr hμ⟩, ?_⟩
  exact BersWeighted.automorphicProjection_ahlforsWeill hH φ hn

private theorem norm_bersTranslation_le (ν : Ball Γ) (φ : BersWeighted.Automorphic Γ) :
    ‖bersTranslation hΓ ν φ‖ ≤ (3 / 2 : ℝ) := by
  apply BersWeighted.Automorphic.norm_le_of_bersNormL_le _ (by norm_num)
  rw [bersTranslation_toSource]
  exact sourceBersTranslation_bersBound ν φ

/-- Each actual original Bers point has uniformly bounded global
coordinates centered there, containing the full half-unit ball. Both
inverse identities retain the original whole Bers domain. -/
theorem exists_centered_bounded_bersCoordinates :
    let := R.toRiemannAtlas.toChartedSpace
    ∀ a ∈ U, ∃ H : Subgroup Deck,
      ∃ (F : Z → BersWeighted.Automorphic H) (G : BersWeighted.Automorphic H → Z),
        AnalyticOnNhd ℂ F U ∧
        (∀ z ∈ U, ‖F z‖ ≤ (3 / 2 : ℝ)) ∧ F a = 0 ∧
        DifferentiableOn ℂ G (ball 0 (1 / 2)) ∧
        (∀ y ∈ ball 0 (1 / 2), G y ∈ U ∧ F (G y) = y) ∧
        (∀ z ∈ U, G (F z) = z) := by
  let := R.toRiemannAtlas.toChartedSpace
  dsimp only
  intro a ha
  obtain ⟨ν, hν⟩ := (mem_coefficientBersImage_iff_coefficient hΓ _).mp
    ((gammaBersImage_weighted_iff R hg hR hΓ hp a).mp ha)
  let H := deformedGroup hΓ ν
  have hH : LiZhongQC.IsFuchsian H := (deformedGroup_spec hΓ ν).1
  let F : Z → BersWeighted.Automorphic H := fun z => bersTranslation hΓ ν ((W).symm z)
  let G : BersWeighted.Automorphic H → Z := fun y => W (inverseBersTranslation hΓ ν y)
  have hU (z : Z) (hz : z ∈ U) : (W).symm z ∈ coefficientBersImage hΓ :=
    (gammaBersImage_weighted_iff R hg hR hΓ hp z).mp hz
  have hFGana := bersTranslation_analytic_bothDirections R hp hg hR hΓ ν
  have hF : AnalyticOnNhd ℂ F U := by
    intro z hz
    exact (hFGana.1 ((W).symm z) (hU z hz)).comp
      ((W).symm.toContinuousLinearMap.analyticAt z)
  have hG : DifferentiableOn ℂ G (ball 0 (1 / 2)) := by
    intro y hy
    exact ((W).toContinuousLinearMap.differentiableAt.comp y
      ((hFGana.2 y (halfBall_subset_coefficientBersImage hH hy)).differentiableAt)).differentiableWithinAt
  have hFcenter : F a = 0 := by
    change bersTranslation hΓ ν ((W).symm a) = 0
    rw [← hν]
    exact bersTranslation_base hΓ ν
  let T := coefficientBersTranslationEquiv hΓ ν
  have hinverse (y : coefficientBersImage hH) :
      inverseBersTranslation hΓ ν y.val = (T.symm y).val :=
    inverseBersTranslation_eq_equiv_symm hΓ ν y
  have hGF (z : Z) (hz : z ∈ U) : G (F z) = z := by
    let φ : coefficientBersImage hΓ := ⟨(W).symm z, hU z hz⟩
    have he := hinverse (T φ)
    have hc : inverseBersTranslation hΓ ν (bersTranslation hΓ ν ((W).symm z)) =
        (W).symm z := by
      simpa only [T, coefficientBersTranslationEquiv_apply, φ] using
        he.trans (congrArg Subtype.val (T.symm_apply_apply φ))
    change W (inverseBersTranslation hΓ ν (bersTranslation hΓ ν ((W).symm z))) = z
    rw [hc, (W).apply_symm_apply]
  have hFG (y : BersWeighted.Automorphic H) (hy : y ∈ ball 0 (1 / 2)) :
      G y ∈ U ∧ F (G y) = y := by
    let ψ : coefficientBersImage hH := ⟨y, halfBall_subset_coefficientBersImage hH hy⟩
    have hi := hinverse ψ
    have hmem : inverseBersTranslation hΓ ν y ∈ coefficientBersImage hΓ := by
      rw [hi]
      exact (T.symm ψ).property
    constructor
    · apply (gammaBersImage_weighted_iff R hg hR hΓ hp (G y)).mpr
      change (W).symm (W (inverseBersTranslation hΓ ν y)) ∈ coefficientBersImage hΓ
      rw [(W).symm_apply_apply]
      exact hmem
    · change bersTranslation hΓ ν ((W).symm (W (inverseBersTranslation hΓ ν y))) = y
      rw [(W).symm_apply_apply, hi]
      simpa only [T, coefficientBersTranslationEquiv_apply, ψ] using
        congrArg Subtype.val (T.apply_symm_apply ψ)
  exact ⟨H, F, G, hF, fun z _ => norm_bersTranslation_le hΓ ν ((W).symm z),
    hFcenter, hG, hFG, hGF⟩

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
