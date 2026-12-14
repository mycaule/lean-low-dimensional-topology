module

public import LowDimensionalTopology.Geometry.Teichmuller.ComplexQuasiconformalKnownGenus
public import LowDimensionalTopology.Geometry.Teichmuller.ComplexQuotientTopology

/-!
# The actual QC metric and coefficient quotient for a known reference genus

The given genus witness transports through every native marking. The proved
quantitative smoothing construction then supplies the close representatives
needed by the quotient universal property on these same marked surfaces.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Topology
open scoped ContDiff Manifold

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces

universe u

namespace MarkedRiemannSurface

variable {X : Type u} [TopologicalSpace X] {R : ClosedRiemannSurface X}

/-- A sufficiently small actual QC metric displacement has a realized smooth
coefficient close to the original actual marking. -/
theorem exists_close_coefficient_of_distance_lt_of_hasGenus
    {g : ℕ} (hgenus : R.HasGenus g)
    (M : MarkedRiemannSurface.{u, u} R) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ q : TeichmullerSpace.{u, u} R,
      TeichmullerSpace.fromQCDistance R (TeichmullerSpace.mk M) q < δ →
        ∃ P : MarkedRiemannSurface.{u, u} R,
          TeichmullerSpace.mk P = q ∧
          ‖P.beltramiCoefficient - M.beltramiCoefficient‖ < ε := by
  let r : ℝ := min (1 / 4) (ε / 8)
  have hr : 0 < r := lt_min (by norm_num) (by linarith)
  have hrquarter : r ≤ 1 / 4 := min_le_left _ _
  have hreps : r ≤ ε / 8 := min_le_right _ _
  have hr1 : r < 1 := lt_of_le_of_lt hrquarter (by norm_num)
  let δ : ℝ := Real.log ((1 + r / 2) / (1 - r / 2))
  have hden : 0 < 1 - r / 2 := by linarith
  have hfrac : 1 < (1 + r / 2) / (1 - r / 2) := by
    rw [one_lt_div hden]
    linarith
  have hδ : 0 < δ := Real.log_pos hfrac
  refine ⟨δ, hδ, fun q => ?_⟩
  refine Quotient.inductionOn q (fun N hq => ?_)
  obtain ⟨f, K, hK, hf, hlog, hhom⟩ := exists_quasiconformal_map_of_distance_lt M N hq
  have hKfrac : K < (1 + r / 2) / (1 - r / 2) := by
    have h := (Real.log_lt_iff_lt_exp (lt_of_lt_of_le zero_lt_one hK)).1 hlog
    rwa [Real.exp_log (lt_trans zero_lt_one hfrac)] at h
  have hk : (K - 1) / (K + 1) < r / 2 := by
    have hc := (lt_div_iff₀ hden).1 hKfrac
    rw [div_lt_iff₀ (by linarith : 0 < K + 1)]
    nlinarith
  have hk0 : 0 ≤ (K - 1) / (K + 1) :=
    div_nonneg (sub_nonneg.mpr hK) (by linarith)
  have hs : (K - 1) / (K + 1) + r / 2 < r := by linarith
  obtain ⟨P, hP, hnorm⟩ := exists_close_marking_of_hasGenus
    hgenus M N f hK hf hhom (by linarith : 0 < r / 2) (hs.trans hr1)
  refine ⟨P, hP, hnorm.trans_lt ?_⟩
  have hrat : 2 * ((K - 1) / (K + 1) + r / 2) /
      (1 - ((K - 1) / (K + 1) + r / 2)) ≤ 2 * r / (1 - r) := by
    rw [div_le_div_iff₀ (by linarith : 0 < 1 - ((K - 1) / (K + 1) + r / 2))
      (sub_pos.mpr hr1)]
    nlinarith
  refine hrat.trans_lt ?_
  rw [div_lt_iff₀ (sub_pos.mpr hr1)]
  nlinarith [mul_le_mul_of_nonneg_left hrquarter hε.le]

end MarkedRiemannSurface

namespace TeichmullerSpace

variable {X : Type u} [TopologicalSpace X] (R : ClosedRiemannSurface X)

/-- The actual reference genus makes the identity from the QC metric to the
realized-coefficient quotient continuous. -/
theorem continuous_fromQC_to_beltrami {g : ℕ} (hg : 1 < g)
    (hgenus : R.HasGenus g) (hPresentation : Unproved.HandleGroupPresentation g) :
    @Continuous (TeichmullerSpace.{u, u} R) (TeichmullerSpace.{u, u} R)
      (fromQCMetricSpace R hg hgenus hPresentation).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (beltramiTopology R) id := by
  let : MetricSpace (TeichmullerSpace.{u, u} R) :=
    fromQCMetricSpace R hg hgenus hPresentation
  apply continuous_def.2
  intro U hU
  apply Metric.isOpen_iff.2
  intro q hq
  obtain ⟨M, rfl⟩ := Quotient.exists_rep q
  have hpre : IsOpen ((RealizedBeltramiCoefficients.beta :
      RealizedBeltramiCoefficients.{u, u} R → TeichmullerSpace.{u, u} R) ⁻¹' U) :=
    hU.preimage RealizedBeltramiCoefficients.continuous_beta
  have hM : RealizedBeltramiCoefficients.ofMarked M ∈
      (RealizedBeltramiCoefficients.beta : RealizedBeltramiCoefficients.{u, u} R →
        TeichmullerSpace.{u, u} R) ⁻¹' U := by
    change RealizedBeltramiCoefficients.beta (RealizedBeltramiCoefficients.ofMarked M) ∈ U
    rw [RealizedBeltramiCoefficients.beta_ofMarked]
    change mk M ∈ U at hq
    exact hq
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hpre _ hM
  obtain ⟨δ, hδ, hrep⟩ :=
    MarkedRiemannSurface.exists_close_coefficient_of_distance_lt_of_hasGenus hgenus M hε
  refine ⟨δ, hδ, fun p hp => ?_⟩
  have hp' : fromQCDistance R (mk M) p < δ := by
    change dist p (mk M) < δ at hp
    rw [dist_comm] at hp
    exact hp
  obtain ⟨P, hP, hnorm⟩ := hrep p hp'
  have hclose : RealizedBeltramiCoefficients.ofMarked P ∈
      Metric.ball (RealizedBeltramiCoefficients.ofMarked M) ε := by
    change dist P.beltramiCoefficient M.beltramiCoefficient < ε
    rwa [dist_eq_norm]
  have hin := hball hclose
  change RealizedBeltramiCoefficients.beta (RealizedBeltramiCoefficients.ofMarked P) ∈ U at hin
  rw [RealizedBeltramiCoefficients.beta_ofMarked, hP] at hin
  exact hin

/-- The realized-coefficient quotient topology is the actual QC metric
topology for a closed reference surface of genus greater than one. -/
theorem beltramiTopology_eq_fromQC {g : ℕ} (hg : 1 < g)
    (hgenus : R.HasGenus g) (hPresentation : Unproved.HandleGroupPresentation g) :
    beltramiTopology R =
      (fromQCMetricSpace R hg hgenus hPresentation).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
  apply le_antisymm
  · exact continuous_id_iff_le.mp
      (continuous_beltrami_to_fromQC R hg hgenus hPresentation)
  · exact continuous_id_iff_le.mp
      (continuous_fromQC_to_beltrami R hg hgenus hPresentation)

end TeichmullerSpace
end LowDimensionalTopology.Geometry.Teichmuller
