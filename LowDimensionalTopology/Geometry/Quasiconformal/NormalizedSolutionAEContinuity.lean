/-
Copyright (c) 2026 Wu Xiaobin.
This convergence assembly reuses and adapts the quotient, holomorphic-limit,
and normalized-family proofs from Li-Zhong-QC-formalization, fixed commit
1c0d5473c020b66ed5106331a38a61536760b9b2, original files
LiZhongQC/Ch02/S13_Representation.lean and
LiZhongQC/Ch05/S21_UniversalTeichmuller.lean.
Released under Apache 2.0 license as described in the file LICENSE.
See THIRD_PARTY_NOTICES.md and the retained LiZhongQC license.
-/
module

public import LowDimensionalTopology.External.LiZhongQC.Ch05.S21_UniversalTeichmuller
public import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# Almost-everywhere continuity of the actual normalized solutions

The existing quotient formula reduces the original coefficient convergence
to dilatations tending to zero. Existing normal-family compactness and the
proved holomorphic-limit theorem identify every subsequential limit as the
identity. This retains the original normalized maps and gives locally
uniform convergence, without an L-infinity convergence hypothesis.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter Topology MeasureTheory Metric Complex
open scoped ComplexConjugate

namespace LowDimensionalTopology.Geometry.Quasiconformal

open LiZhongQC LiZhongQC.UniversalTeichmuller

private theorem normalized_isKQC_of_bound
    {f μ : ℂ → ℂ} {k : ℝ} (hk₀ : 0 ≤ k) (hk : k < 1)
    (hμ : IsBeltramiCoeff μ univ k) (hf : IsNormalizedSolution f μ) :
    IsKQC f univ ((1 + k) / (1 - k)) := by
  obtain ⟨g, _, hg, huniq⟩ := thm13_7_normalized_existence hk₀ hk hμ
  rw [huniq f hf]
  exact hg

private theorem normalized_tendstoLocallyUniformly_id_of_dilatation_ae
    {F : ℕ → ℂ → ℂ} {K : ℝ}
    (hF : ∀ n, IsKQCNormalizedPlane (F n) K)
    (hμ : ∀ᵐ z, Tendsto (fun n => complexDilatation (F n) z) atTop (𝓝 0)) :
    TendstoLocallyUniformly F (id : ℂ → ℂ) atTop := by
  let FC : ℕ → C(ℂ, ℂ) := fun n =>
    ⟨F n, continuousOn_univ.mp (hF n).1.2.2.1.1⟩
  have hFC : Tendsto FC atTop (𝓝 (ContinuousMap.id ℂ)) := by
    apply Filter.tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨σ, hσ, G, hGlim⟩ := ut2_nf_extract (fun n => hF (ns n))
    have hG := ut2_nf_limit (fun n => hF (ns (σ n))) hGlim
    have hμsub : ∀ᵐ z,
        Tendsto (fun n => complexDilatation (F (ns (σ n))) z) atTop (𝓝 0) :=
      hμ.mono fun z hz => hz.comp (hns.comp hσ.tendsto_atTop)
    have hGhol : Differentiable ℂ G := by
      intro z
      let r : ℝ := ‖z‖ + 1
      have hr : 0 < r := by dsimp [r]; positivity
      have hz : z ∈ ball (0 : ℂ) r := by
        rw [mem_ball_zero_iff]
        dsimp [r]
        linarith
      have hlocal : DifferentiableOn ℂ G (ball (0 : ℂ) r) :=
        ab_limit_holomorphic isOpen_ball isBounded_ball
          (fun n => nx_isKQC_restrict (hF (ns (σ n))).1 isOpen_ball (subset_univ _))
          ⟨lambdaInv (K * quadLambda r), fun n w hw =>
            ut2_nb_upper (hF (ns (σ n))) hr (mem_ball_zero_iff.mp hw).le⟩
          hGlim.tendstoLocallyUniformlyOn (ae_restrict_of_ae hμsub)
      exact hlocal.differentiableAt (isOpen_ball.mem_nhds hz)
    obtain ⟨a, _, ha⟩ := nxU_entire_linear
      ⟨hGhol.differentiableOn, hG.1.2.2.1.2.1, hG.2.1⟩ hG.2.2.1
    have ha1 : a = 1 := by
      have h := ha 1
      rw [hG.2.2.2, mul_one] at h
      exact h.symm
    have hGid : G = id := by
      funext z
      simpa only [ha1, one_mul, id_eq] using ha z
    refine ⟨σ, ?_⟩
    apply ContinuousMap.tendsto_of_tendstoLocallyUniformly
    change TendstoLocallyUniformly (fun n => F (ns (σ n))) (id : ℂ → ℂ) atTop
    rwa [hGid] at hGlim
  exact ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hFC

/-- Uniformly bounded coefficients converging a.e. give locally uniform
convergence of their same actual normalized plane solutions. -/
theorem normalizedSolutions_tendstoLocallyUniformly_of_ae
    {μn : ℕ → ℂ → ℂ} {μ : ℂ → ℂ} {k : ℝ}
    (hk₀ : 0 ≤ k) (hk : k < 1)
    (hμn : ∀ n, IsBeltramiCoeff (μn n) univ k)
    (hμ : IsBeltramiCoeff μ univ k)
    (hconv : ∀ᵐ z, Tendsto (fun n => μn n z) atTop (𝓝 (μ z)))
    {Fn : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hFn : ∀ n, IsNormalizedSolution (Fn n) (μn n))
    (hf : IsNormalizedSolution f μ) :
    TendstoLocallyUniformly Fn f atTop := by
  have hFnK := fun n => normalized_isKQC_of_bound hk₀ hk (hμn n) (hFn n)
  have hfK := normalized_isKQC_of_bound hk₀ hk hμ hf
  let Q : ℕ → ℂ → ℂ := fun n => Fn n ∘ Function.invFunOn f univ
  let k' : ℝ := 2 * k / (1 + k ^ 2)
  have hk'₀ : 0 ≤ k' := by dsimp [k']; positivity
  have hk' : k' < 1 := by
    dsimp [k']
    apply (div_lt_one (by positivity : 0 < 1 + k ^ 2)).mpr
    nlinarith [sq_pos_of_pos (sub_pos.mpr hk)]
  have hQ := fun n => ah_quotient hk₀ hk (hμn n) hμ (hFn n) hf
  have hQK : ∀ n, IsKQCNormalizedPlane (Q n) ((1 + k') / (1 - k')) := by
    intro n
    exact ⟨normalized_isKQC_of_bound hk'₀ hk' (hQ n).2 (hQ n).1,
      (hQ n).1.2.1, (hQ n).1.2.2.1, (hQ n).1.2.2.2.1⟩
  have hbound : ∀ᵐ z, ‖μ z‖ ≤ k := by
    simpa only [Measure.restrict_univ] using hμ.2
  have hchain : ∀ n, ∀ᵐ z,
      complexDilatation (Q n) (f z) =
        (complexDilatation (Fn n) z - complexDilatation f z) /
            (1 - conj (complexDilatation f z) * complexDilatation (Fn n) z) *
          (dz f z / conj (dz f z)) := by
    intro n
    simpa only [Measure.restrict_univ] using ahQ_comp_inv_dilatation (hFnK n) hfK
  have hlocal : ∀ᵐ z,
      Tendsto (fun n => complexDilatation (Q n) (f z)) atTop (𝓝 0) := by
    filter_upwards [hconv, hbound, hf.2.2.2.2,
      ae_all_iff.mpr (fun n => (hFn n).2.2.2.2), ae_all_iff.mpr hchain]
      with z hz hb hfz hFnz hcz
    have hnorm : ‖conj (μ z) * μ z‖ < 1 := by
      rw [norm_mul, Complex.norm_conj]
      have hlt : ‖μ z‖ < 1 := hb.trans_lt hk
      nlinarith [norm_nonneg (μ z)]
    have hden : 1 - conj (μ z) * μ z ≠ 0 := by
      intro h
      have he : conj (μ z) * μ z = 1 := (sub_eq_zero.mp h).symm
      rw [he, norm_one] at hnorm
      exact (lt_irrefl (1 : ℝ)) hnorm
    have heq : (fun n => complexDilatation (Q n) (f z)) =
        fun n => (μn n z - μ z) / (1 - conj (μ z) * μn n z) *
          (dz f z / conj (dz f z)) := by
      funext n
      rw [hcz n, hFnz n, hfz]
    rw [heq]
    have hquot := ((hz.sub_const (μ z)).div
      (tendsto_const_nhds.sub (hz.const_mul (conj (μ z)))) hden).mul_const
        (dz f z / conj (dz f z))
    simpa only [Pi.div_apply, sub_self, zero_div, zero_mul] using hquot
  have hQμ : ∀ᵐ w,
      Tendsto (fun n => complexDilatation (Q n) w) atTop (𝓝 0) := by
    have h := abT_ae_image hfK
      (p := fun w : ℂ => Tendsto (fun n => complexDilatation (Q n) w) atTop (𝓝 0))
      (show ∀ᵐ z ∂(volume.restrict univ),
        Tendsto (fun n => complexDilatation (Q n) (f z)) atTop (𝓝 0) by
          simpa only [Measure.restrict_univ] using hlocal)
    simpa only [hf.2.1, Measure.restrict_univ] using h
  have hQlim := normalized_tendstoLocallyUniformly_id_of_dilatation_ae hQK hQμ
  have h := hQlim.comp f (continuousOn_univ.mp hfK.2.2.1.1)
  have hleft := hfK.2.2.1.2.1.leftInvOn_invFunOn
  have heq : (fun n => Q n ∘ f) = Fn := by
    funext n z
    change Fn n (Function.invFunOn f univ (f z)) = Fn n z
    rw [hleft (mem_univ z)]
  rw [heq, Function.id_comp] at h
  exact h

/-- The canonical asymmetric normalized solutions retain their actual values.
The common bound and a.e. convergence concern the same original coefficients. -/
theorem normalizedSolution_tendstoLocallyUniformly_of_ae
    {μn : ℕ → BeltramiH} {μ : BeltramiH} {k : ℝ}
    (hk₀ : 0 ≤ k) (hk : k < 1)
    (hμn : ∀ n, IsBeltramiCoeff (μn n).val univ k)
    (hμ : IsBeltramiCoeff μ.val univ k)
    (hconv : ∀ᵐ z, Tendsto (fun n => (μn n).val z) atTop (𝓝 (μ.val z))) :
    TendstoLocallyUniformly (fun n => normalizedSolution (μn n).val)
      (normalizedSolution μ.val) atTop :=
  normalizedSolutions_tendstoLocallyUniformly_of_ae hk₀ hk hμn hμ hconv
    (fun n => ut_spec (μn n)) (ut_spec μ)

end LowDimensionalTopology.Geometry.Quasiconformal
