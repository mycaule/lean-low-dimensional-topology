module

public import LowDimensionalTopology.External.TakhtajanTeo.Ch1.DiscPeterssonPairing
public import LowDimensionalTopology.Geometry.Teichmuller.NativeHarmonicCayleyIdentification
public import LowDimensionalTopology.Geometry.Teichmuller.NativeWeilPeterssonDiscGroup

/-! # Source automorphy of the original pointwise harmonic disc directions

The squared-derivative identity of the existing actual Cayley group transports
the original quadratic tensor equation. The source SU(1,1) density identity
then gives its unchanged pointwise Beltrami invariance predicate.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set
open scoped UpperHalfPlane ComplexConjugate Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.NativeHarmonicBeltrami

open Surfaces QuadraticBergman Hyperbolic WeightedQuadraticBergman WeilPetersson

universe u
variable {X : Type u} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup GammaMeasurableBeltrami.Deck} (p : ℍ → X)
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)

private theorem cayleyPullback_cayleyQuadratic
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) {z : ℂ} (hz : 0 < z.im) :
    cayleyPullback (cayleyQuadratic R p q) z = uniformizedQuadratic R p q z / 4 := by
  change (uniformizedQuadratic R p q (inverseCayleyFormula (cayleyFormula z)) *
      inverseCayleyDerivative (cayleyFormula z) ^ 2 / 4) * cayleyDerivative z ^ 2 = _
  rw [inverseCayley_cayley hz]
  calc
    _ = uniformizedQuadratic R p q z / 4 *
        (inverseCayleyDerivative (cayleyFormula z) * cayleyDerivative z) ^ 2 := by ring
    _ = _ := by rw [inverseCayleyDerivative_cayley hz]; ring

include hp in
private theorem cayleyQuadratic_action_automorphic
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    (h : DiskPoincare.discGroup Γ) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    cayleyQuadratic R p q (DiskPoincare.action Γ h w) *
        deriv (DiskPoincare.action Γ h) w ^ 2 = cayleyQuadratic R p q w := by
  obtain ⟨g, rfl⟩ := (DiskPoincare.cayleyGroupEquiv Γ).surjective h
  obtain ⟨a, rfl⟩ := ProjectivePoincare.imageHom_surjective Γ g
  have hz : 0 < (inverseCayleyFormula w).im := inverseCayley_mapsTo hw
  have hzU : inverseCayleyFormula w ∈ LiZhongQC.upperHalf := hz
  have hγz : 0 < (LiZhongQC.h36p_m a.val (inverseCayleyFormula w)).im :=
    LiZhongQC.h36p_m_mem a.val hzU
  have hauto := uniformizedQuadratic_automorphic R p hp q a.val a.property
    (inverseCayleyFormula w) hz
  have ht : ProjectivePoincare.term Γ (cayleyPullback (cayleyQuadratic R p q))
      (ProjectivePoincare.imageHom Γ a) (inverseCayleyFormula w) =
        uniformizedQuadratic R p q (inverseCayleyFormula w) / 4 := by
    rw [ProjectivePoincare.term_image Γ _ a hzU,
      cayleyPullback_cayleyQuadratic R p q hγz]
    calc
      _ = (uniformizedQuadratic R p q (LiZhongQC.h36p_m a.val (inverseCayleyFormula w)) /
          ((a.val 1 0 : ℂ) * inverseCayleyFormula w + a.val 1 1) ^ 4) / 4 := by ring
      _ = _ := by
        simpa only [LiZhongQC.h36p_m] using congrArg (fun u : ℂ => u / 4) hauto
  change DiskPoincare.term Γ (cayleyQuadratic R p q)
    (DiskPoincare.cayleyGroupEquiv Γ (ProjectivePoincare.imageHom Γ a)) w = _
  rw [DiskPoincare.term_equiv Γ _ _ hw, ht]
  unfold cayleyQuadratic inverseCayleyPullback
  ring

include hp in
/-- The exact original pointwise coefficient satisfies the source tensor
law for every matrix in the full lifted group, including both signs. -/
theorem isGammaInvD_cayleyBeltrami_coefficient
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) :
    TakhtajanTeo.IsGammaInvD (DiskPoincare.liftedDiscGroup Γ)
      (cayleyBeltrami (coefficient R p q)) := by
  intro A hA w hw
  let a : DiskPoincare.liftedDiscGroup Γ := ⟨A, hA⟩
  have hSU := DiskPoincare.liftedDiscGroup_isSU11 Γ A hA
  have hAw : TakhtajanTeo.mob A w ∈ LiZhongQC.unitDisc :=
    mem_ball_zero_iff.mpr (TakhtajanTeo.fdD_mob_lt hSU (mem_ball_zero_iff.mp hw))
  have hden := TakhtajanTeo.fdD_denom_ne hSU (mem_ball_zero_iff.mp hw)
  have hd : deriv (TakhtajanTeo.mob A) w ≠ 0 := by
    rw [TakhtajanTeo.gam_mob_deriv hden]
    exact one_div_ne_zero (pow_ne_zero 2 hden)
  have hmob : TakhtajanTeo.mob A =
      DiskPoincare.action Γ (DiskPoincare.liftedDiscProjection Γ a) :=
    funext (DiskPoincare.liftedDiscGroup_mob_eq_action Γ a)
  have hauto : cayleyQuadratic R p q (TakhtajanTeo.mob A w) *
      deriv (TakhtajanTeo.mob A) w ^ 2 = cayleyQuadratic R p q w := by
    rw [hmob]
    exact cayleyQuadratic_action_automorphic R p hp q _ hw
  have hwgt : (1 - ‖TakhtajanTeo.mob A w‖ ^ 2) ^ 2 =
      (1 - ‖w‖ ^ 2) ^ 2 * ‖deriv (TakhtajanTeo.mob A) w‖ ^ 2 := by
    rw [TakhtajanTeo.su11_one_sub_norm_mob A hSU w hden,
      TakhtajanTeo.gam_mob_deriv hden, norm_div, norm_one, norm_pow]
    simp only [div_pow, one_div, inv_pow]
    ring
  have hwgtC := congrArg (fun x : ℝ => (x : ℂ)) hwgt
  push_cast at hwgtC
  have hnorm : (‖deriv (TakhtajanTeo.mob A) w‖ : ℂ) ^ 2 =
      deriv (TakhtajanTeo.mob A) w * conj (deriv (TakhtajanTeo.mob A) w) :=
    (Complex.mul_conj' _).symm
  rw [hnorm] at hwgtC
  have hcauto := congrArg conj hauto
  simp only [map_mul, map_pow] at hcauto
  rw [cayleyBeltrami_coefficient R p q hAw, cayleyBeltrami_coefficient R p q hw, hwgtC]
  calc
    _ = (1 - (‖w‖ : ℂ) ^ 2) ^ 2 *
        (conj (cayleyQuadratic R p q (TakhtajanTeo.mob A w)) *
          conj (deriv (TakhtajanTeo.mob A) w) ^ 2) := by field_simp [hd]
    _ = _ := by rw [hcauto]

end LowDimensionalTopology.Geometry.Teichmuller.NativeHarmonicBeltrami
