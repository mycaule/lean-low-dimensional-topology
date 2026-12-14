module

public import LowDimensionalTopology.Geometry.Teichmuller.MeasuredOrientedRawCharts
public import LowDimensionalTopology.Geometry.Teichmuller.MeasuredAnalyticInverse
public import LowDimensionalTopology.Geometry.Teichmuller.MeasuredSignedChangesOrientation

/-! Oriented measured raw charts have analytic transitions and the exact quadratic law. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Complex Set Filter Topology
open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.Measured
open Surfaces LiZhongQC TauCeti
variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
  {F G : SingularMeasuredFoliation R}

theorem RawChart.natural_deriv_ne {e : OpenPartialHomeomorph X ℂ} {Q : ℂ → ℂ}
    (he : RawChart F G e Q) {p : X} (hp : p ∈ e.source) (hreg : p ∉ F.atlas.singular)
    {d : OpenPartialHomeomorph ℂ ℂ}
    (hsq : ∀ᶠ z in 𝓝 (e p), deriv (d : ℂ → ℂ) z ^ 2 = Q z) :
    deriv (d : ℂ → ℂ) (e p) ≠ 0 := by
  intro hzero
  have hq := hsq.self_of_nhds
  rw [hzero, zero_pow two_ne_zero] at hq
  exact hreg ((he.2.1 p hp).mp hq.symm)

theorem preservesHomologicalOrientationAt_refl (p : X) :
    PreservesHomologicalOrientationAt R (Homeomorph.refl X) p := by
  let := R.t2Space
  let := R.toRiemannAtlas.toChartedSpace
  change IsOpenEmbedding.id.localOrientationEquiv p 2 _ = _
  rw [IsOpenEmbedding.localOrientationEquiv_id]
  rfl

/-- At each regular point the signed measured transition is a complex
translation or its negative, so the original coefficient transforms quadratically. -/
theorem raw_transition_regular
    (hdc : ∀ p e d, ReadsPair F G p e → ReadsPair F G p d →
      SignedChange p e d (Homeomorph.refl X) 1 1)
    {e d : OpenPartialHomeomorph X ℂ} {Q T : ℂ → ℂ}
    (he : RawChart F G e Q) (hd : RawChart F G d T)
    (hep : PositiveChart R e) (hdp : PositiveChart R d)
    {p : X} (hp : p ∈ e.source) (hpd : p ∈ d.source) (hreg : p ∉ F.atlas.singular) :
    AnalyticAt ℂ (e.symm.trans d) (e p) ∧
      Q (e p) = T (d p) * deriv (e.symm.trans d : ℂ → ℂ) (e p) ^ 2 := by
  obtain ⟨a, ha, haa, hasq⟩ := he.2.2 p hp hreg
  obtain ⟨b, hb, hba, hbsq⟩ := hd.2.2 p hpd hreg
  have hane := he.natural_deriv_ne hp hreg hasq
  have hbne := hd.natural_deriv_ne hpd hreg hbsq
  have hpa := positiveChartAt_trans_analytic R hp ha.1.2 (hep.at R p hp) haa hane
  have hpb := positiveChartAt_trans_analytic R hpd hb.1.2 (hdp.at R p hpd) hba hbne
  obtain ⟨s, hs, hchange⟩ := signedChange_common_sign R ha.1 hb.1 hpa hpb
    (preservesHomologicalOrientationAt_refl p) zero_lt_one zero_lt_one (hdc p _ _ ha hb)
  let A : ℂ → ℂ := e.symm.trans d
  have hcenter : A (e p) = d p := congrArg d (e.left_inv hp)
  have hcont : ContinuousAt A (e p) :=
    (e.symm.trans d).continuousAt ⟨e.map_source hp, by
      change e.symm (e p) ∈ d.source
      rwa [e.left_inv hp]⟩
  let c : ℂ := b (d p) - (s : ℂ) * a (e p)
  have hrel : ∀ᶠ z in 𝓝 (e p), b (A z) = (s : ℂ) * a z + c := by
    filter_upwards [(e.tendsto_symm hp).eventually hchange,
      e.eventually_right_inverse' hp] with z hz hez
    change (b (d (e.symm z)) - b (d p)).re =
        s * 1 * (a (e (e.symm z)) - a (e p)).re ∧
      (b (d (e.symm z)) - b (d p)).im =
        s * 1 * (a (e (e.symm z)) - a (e p)).im at hz
    rw [hez] at hz
    simp only [Complex.sub_re, Complex.sub_im, mul_one] at hz
    apply eq_add_of_sub_eq
    change b (d (e.symm z)) - c = (s : ℂ) * a z
    apply Complex.ext <;> simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      c] <;> linarith [hz.1, hz.2]
  have hF : AnalyticAt ℂ (fun z => (s : ℂ) * a z + c) (e p) :=
    (analyticAt_const.mul haa).add analyticAt_const
  have hA : AnalyticAt ℂ A (e p) := analyticAt_of_comp_coordinate hcont
    (by rw [hcenter]; exact hba) (by rw [hcenter]; exact hbne) hF hrel
  have hbd : DifferentiableAt ℂ (b : ℂ → ℂ) (A (e p)) := by
    rw [hcenter]
    exact hba.differentiableAt
  have hder : deriv (b : ℂ → ℂ) (d p) * deriv A (e p) = (s : ℂ) * deriv (a : ℂ → ℂ) (e p) := by
    have hh := Filter.EventuallyEq.deriv_eq hrel
    change deriv ((b : ℂ → ℂ) ∘ A) (e p) =
      deriv (fun z => (s : ℂ) * a z + c) (e p) at hh
    rw [deriv_comp (e p) hbd hA.differentiableAt, hcenter, deriv_add_const,
      deriv_const_mul_field'] at hh
    exact hh
  have hsign : (s : ℂ) ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsq := congrArg (fun z : ℂ => z ^ 2) hder
  rw [mul_pow, mul_pow, hsign, one_mul, hasq.self_of_nhds, hbsq.self_of_nhds] at hsq
  exact ⟨hA, hsq.symm⟩

end LowDimensionalTopology.Geometry.Teichmuller.Measured
