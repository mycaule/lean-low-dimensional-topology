/-
Adapted from wr_ns_qc, wr_ns2_luc, and wr_ns2_cont in
xiaodaonaoyangyang-prog/takhtajan_teo_wp, TakhtajanTeo/Ch1/WRegFoundation.lean,
commit 8f343944cb72613d5e5b76e23e6717ee06079637 (Apache-2.0).
The source credits these Part C proofs to 下属5. The normal-family argument
is instantiated for the literal finite complexification; its pointwise
continuity is supplied by the proved finite-family analyticity.
No spatial-derivative or integrated-density regularity is assumed or asserted.
-/
module

public import LowDimensionalTopology.External.TakhtajanTeo.Ch1.FiniteHarmonicSolutionAnalytic

@[expose] public section
noncomputable section
set_option autoImplicit false

open Complex Set MeasureTheory Filter Metric Topology
open scoped ComplexConjugate BigOperators

namespace TakhtajanTeo
open LiZhongQC

/-- The same actual normalized solution is jointly continuous in all finite
parameters and the spatial point, on the explicit coefficient ball. -/
theorem finiteHarmonicComplexCoefficient_solution_continuousOn {d : ℕ}
    (a φ : Fin d → ℂ → ℂ) (ha : ∀ i, IsHarmonicU (a i) (φ i))
    (C : Fin d → ℝ) (hC0 : ∀ i, 0 ≤ C i)
    (hC : ∀ i u, u ∈ upperHalf → ‖a i u‖ ≤ C i) :
    ContinuousOn
      (fun q : ((Fin d → ℂ) × (Fin d → ℂ)) × ℂ =>
        normalizedSolution (finiteHarmonicComplexCoefficient a q.1) q.2)
      (ball 0 (1 / ((∑ i, C i) + 1)) ×ˢ univ) := by
  let U : Set ((Fin d → ℂ) × (Fin d → ℂ)) := ball 0 (1 / ((∑ i, C i) + 1))
  let k : ℝ := (∑ i, C i) / ((∑ i, C i) + 1)
  have hM : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ => hC0 i
  have hk0 : 0 ≤ k := by dsimp [k]; positivity
  have hk1 : k < 1 := by
    dsimp [k]
    exact (div_lt_one (by positivity)).2 (by linarith)
  have hB : ∀ Q ∈ U,
      IsBeltramiCoeff (finiteHarmonicComplexCoefficient a Q) univ k := by
    intro Q hQ
    have hb := finiteHarmonicComplexCoefficient_isBeltramiCoeff a φ ha C hC0 hC Q
    refine ⟨hb.1, hb.2.mono fun u hu => hu.trans ?_⟩
    calc
      ‖Q‖ * ∑ i, C i ≤ (1 / ((∑ i, C i) + 1)) * ∑ i, C i :=
        mul_le_mul_of_nonneg_right (mem_ball_zero_iff.mp hQ).le hM
      _ = k := by dsimp [k]; ring
  have hQC : ∀ Q ∈ U, IsKQCNormalizedPlane
      (normalizedSolution (finiteHarmonicComplexCoefficient a Q)) ((1 + k) / (1 - k)) := by
    intro Q hQ
    obtain ⟨f, hf, hfK, -⟩ := thm13_7_normalized_existence hk0 hk1 (hB Q hQ)
    rw [QCV.qcv_ns_eq hk0 hk1 (hB Q hQ) hf]
    exact ⟨hfK, hf.2.1, hf.2.2.1, hf.2.2.2.1⟩
  have hpt : ∀ z : ℂ, ∀ Q ∈ U, ContinuousAt
      (fun P => normalizedSolution (finiteHarmonicComplexCoefficient a P) z) Q :=
    fun z Q hQ =>
      (finiteHarmonicComplexCoefficient_solution_analyticOnNhd a φ ha C hC0 hC z Q hQ).continuousAt
  have hlu : ∀ Q₀ ∈ U, ∀ Qs : ℕ → (Fin d → ℂ) × (Fin d → ℂ),
      Tendsto Qs atTop (𝓝 Q₀) →
      TendstoLocallyUniformly
        (fun n => normalizedSolution (finiteHarmonicComplexCoefficient a (Qs n)))
        (normalizedSolution (finiteHarmonicComplexCoefficient a Q₀)) atTop := by
    intro Q₀ hQ₀ Qs hlim
    have hpoint : ∀ z : ℂ, Tendsto
        (fun n => normalizedSolution (finiteHarmonicComplexCoefficient a (Qs n)) z) atTop
        (𝓝 (normalizedSolution (finiteHarmonicComplexCoefficient a Q₀) z)) :=
      fun z => (hpt z Q₀ hQ₀).tendsto.comp hlim
    have hqc : ∀ᶠ n in atTop, IsKQCNormalizedPlane
        (normalizedSolution (finiteHarmonicComplexCoefficient a (Qs n)))
        ((1 + k) / (1 - k)) := by
      filter_upwards [hlim.eventually (isOpen_ball.mem_nhds hQ₀)] with n hn
      exact hQC (Qs n) hn
    rw [tendstoLocallyUniformly_iff_forall_isCompact]
    intro S hS
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    by_contra hcon
    rw [not_eventually] at hcon
    obtain ⟨N, hN⟩ := eventually_atTop.1 hqc
    obtain ⟨ψ, hψ, hbad⟩ :=
      extraction_of_frequently_atTop (hcon.and_eventually (eventually_ge_atTop N))
    have hK : ∀ n, IsKQCNormalizedPlane
        (normalizedSolution (finiteHarmonicComplexCoefficient a (Qs (ψ n))))
        ((1 + k) / (1 - k)) := fun n => hN _ (hbad n).2
    obtain ⟨χ, hχ, G, hG⟩ := UniversalTeichmuller.ut2_nf_extract hK
    have hGeq : G = normalizedSolution (finiteHarmonicComplexCoefficient a Q₀) := by
      funext z
      exact tendsto_nhds_unique
        ((tendstoLocallyUniformly_iff_forall_isCompact.1 hG {z} isCompact_singleton).tendsto_at
          (mem_singleton z))
        ((hpoint z).comp (hψ.tendsto_atTop.comp hχ.tendsto_atTop))
    rw [hGeq] at hG
    have hgood := Metric.tendstoUniformlyOn_iff.1
      (tendstoLocallyUniformly_iff_forall_isCompact.1 hG S hS) ε hε
    obtain ⟨n, hn⟩ := hgood.exists
    exact (hbad (χ n)).1 hn
  rintro ⟨Q₀, z₀⟩ ⟨hQ₀, -⟩
  show Tendsto _ (𝓝[U ×ˢ univ] (Q₀, z₀)) _
  rw [Filter.tendsto_iff_seq_tendsto]
  intro x hx
  have hx' := tendsto_nhdsWithin_iff.mp hx
  have h1 : Tendsto (fun n => (x n).1) atTop (𝓝 Q₀) :=
    (continuous_fst.tendsto _).comp hx'.1
  have h2 : Tendsto (fun n => (x n).2) atTop (𝓝 z₀) :=
    (continuous_snd.tendsto _).comp hx'.1
  have hL := hlu Q₀ hQ₀ (fun n => (x n).1) h1
  have hc : Continuous (normalizedSolution (finiteHarmonicComplexCoefficient a Q₀)) :=
    continuousOn_univ.1 (hQC Q₀ hQ₀).1.2.2.1.1
  exact hL.tendsto_comp hc.continuousAt h2

/-- Harmonicity provides one positive parameter ball with joint continuity.
On every smaller closed parameter ball, the same normalized family is uniformly
bounded on each compact spatial set. This is an image bound, not a density bound. -/
theorem finiteHarmonicComplexCoefficient_solution_compact_bounds {d : ℕ}
    (a φ : Fin d → ℂ → ℂ) (ha : ∀ i, IsHarmonicU (a i) (φ i)) :
    ∃ r : ℝ, 0 < r ∧
      ContinuousOn
        (fun q : ((Fin d → ℂ) × (Fin d → ℂ)) × ℂ =>
          normalizedSolution (finiteHarmonicComplexCoefficient a q.1) q.2)
        (ball 0 r ×ˢ univ) ∧
      ∀ S : Set ℂ, IsCompact S → ∀ ρ : ℝ, ρ < r → ∃ M : ℝ,
        ∀ Q ∈ closedBall (0 : (Fin d → ℂ) × (Fin d → ℂ)) ρ, ∀ z ∈ S,
          ‖normalizedSolution (finiteHarmonicComplexCoefficient a Q) z‖ ≤ M := by
  choose C hC0 hC using fun i => harmonicU_bounded (ha i)
  have hM : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ => hC0 i
  have hc := finiteHarmonicComplexCoefficient_solution_continuousOn a φ ha C hC0 hC
  refine ⟨1 / ((∑ i, C i) + 1), by positivity, hc, ?_⟩
  intro S hS ρ hρ
  have hcompact := (isCompact_closedBall (0 : (Fin d → ℂ) × (Fin d → ℂ)) ρ).prod hS
  obtain ⟨M, hbound⟩ := hcompact.exists_bound_of_continuousOn
    (hc.mono (prod_mono (closedBall_subset_ball hρ) (subset_univ S)))
  exact ⟨M, fun Q hQ z hz => hbound (Q, z) ⟨hQ, hz⟩⟩

end TakhtajanTeo
