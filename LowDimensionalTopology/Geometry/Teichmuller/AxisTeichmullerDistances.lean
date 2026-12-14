module

public import LowDimensionalTopology.Geometry.Teichmuller.AxisTeichmullerDeformations
public import LowDimensionalTopology.Geometry.Teichmuller.BookTeichmullerMetric

/-! Exact full-log distances for actual signed axis maps. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Complex Set Filter Topology
open scoped Manifold ContDiff ComplexConjugate

namespace LowDimensionalTopology.Geometry.Teichmuller
open LiZhongQC
universe u v
variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace ℂ Y]

theorem IsAxisTeichmullerMap.log_maxDilatation_of_one_le
    {f : X ≃ₜ Y} {q : X → ℂ → ℂ} {r : Y → ℂ → ℂ} {K : ℝ}
    [ConnectedSpace X] (hf : IsAxisTeichmullerMap f q r K) (hK : 1 ≤ K) :
    Real.log (maxDilatationRS f).toReal = Real.log K := by
  have hden : 0 < K + 1 := by linarith
  have hratio : (1 + (K - 1) / (K + 1)) / (1 - (K - 1) / (K + 1)) = K := by
    field_simp
    ring
  rw [(teichmullerMap_beltrami (hf.to_teichmuller hK)).2, hratio,
    ENNReal.toReal_ofReal hf.factor_pos.le]

/-- In the full-log convention the signed axis factor gives distance `|log K|`. -/
theorem IsAxisTeichmullerMap.log_maxDilatation
    {f : X ≃ₜ Y} {q : X → ℂ → ℂ} {r : Y → ℂ → ℂ} {K : ℝ}
    [ConnectedSpace X] (hf : IsAxisTeichmullerMap f q r K) :
    Real.log (maxDilatationRS f).toReal = |Real.log K| := by
  by_cases hK : 1 ≤ K
  · rw [hf.log_maxDilatation_of_one_le hK, abs_of_nonneg (Real.log_nonneg hK)]
  · have hKle : K ≤ 1 := le_of_lt (lt_of_not_ge hK)
    have hinv : 1 ≤ K⁻¹ := (one_le_inv₀ hf.factor_pos).mpr hKle
    rw [hf.rotate.log_maxDilatation_of_one_le hinv, Real.log_inv,
      abs_of_nonpos (Real.log_nonpos hf.factor_pos.le hKle)]

theorem IsAxisTeichmullerMap.isExtremal
    [T2Space X] [ConnectedSpace X] [IsManifold 𝓘(ℂ) ω X]
    [T2Space Y] [ConnectedSpace Y] [IsManifold 𝓘(ℂ) ω Y]
    {f : X ≃ₜ Y} {q : X → ℂ → ℂ} {r : Y → ℂ → ℂ} {K : ℝ}
    (hf : IsAxisTeichmullerMap f q r K) {g : ℕ} (hg : 1 < g)
    (hX : HasGenus X g) (hY : HasGenus Y g) : IsExtremalInHomotopyClass f := by
  by_cases hK : 1 ≤ K
  · exact (teichmullerMap_isExtremal hg hX hY (hf.to_teichmuller hK)).1
  · have hinv : 1 ≤ K⁻¹ := (one_le_inv₀ hf.factor_pos).mpr (le_of_lt (lt_of_not_ge hK))
    exact (teichmullerMap_isExtremal hg hX hY (hf.rotate.to_teichmuller hinv)).1

section Marked
variable [T2Space X] [ConnectedSpace X] [IsManifold 𝓘(ℂ) ω X] [CompactSpace X]

/-- Every actual extremal map computes the metric between compatible marked representatives. -/
theorem bookDistance_eq_log_of_extremal {g : ℕ} (hg : 1 < g) (hX : HasGenus X g)
    (m n : MarkedRS X) (f : m.X.carrier ≃ₜ n.X.carrier)
    (hf : IsExtremalInHomotopyClass f)
    (hhom : ContinuousMap.Homotopic ((m.marking.trans f : X ≃ₜ n.X.carrier) : C(X, n.X.carrier))
      (n.marking : C(X, n.X.carrier))) :
    QCBookMetric.bookDistance (Quot.mk _ m) (Quot.mk _ n) =
      Real.log (maxDilatationRS f).toReal := by
  obtain ⟨F, hF, _, hFhom, hd⟩ := teichDistance_attained hg hX m n
  have hcancel : ContinuousMap.Homotopic (f : C(m.X.carrier, n.X.carrier))
      (F : C(m.X.carrier, n.X.carrier)) := by
    have hh := (hhom.trans hFhom.symm).comp
      (ContinuousMap.Homotopic.refl (m.marking.symm : C(m.X.carrier, X)))
    have he (G : m.X.carrier ≃ₜ n.X.carrier) :
        ((m.marking.trans G : X ≃ₜ n.X.carrier) : C(X, n.X.carrier)).comp
          (m.marking.symm : C(m.X.carrier, X)) = (G : C(m.X.carrier, n.X.carrier)) := by
      ext x
      exact congrArg G (m.marking.apply_symm_apply x)
    simpa only [he] using hh
  have heq : maxDilatationRS F = maxDilatationRS f :=
    le_antisymm (hF.2 f hf.1 hcancel.symm) (hf.2 F hF.1 hcancel)
  calc
    _ = 2 * teichDistance (Quot.mk _ m : TeichSpace X) (Quot.mk _ n) :=
      QCBookMetric.bookDistance_eq_two_mul _ _
    _ = 2 * ((1 / 2) * Real.log (maxDilatationRS F).toReal) := congrArg (fun d : ℝ => 2 * d) hd
    _ = Real.log (maxDilatationRS f).toReal := by rw [heq]; ring

theorem bookDistance_eq_abs_log_of_axis {g : ℕ} (hg : 1 < g) (hX : HasGenus X g)
    (m n : MarkedRS X) (f : m.X.carrier ≃ₜ n.X.carrier)
    {q : m.X.carrier → ℂ → ℂ} {r : n.X.carrier → ℂ → ℂ} {K : ℝ}
    (hf : IsAxisTeichmullerMap f q r K)
    (hhom : ContinuousMap.Homotopic ((m.marking.trans f : X ≃ₜ n.X.carrier) : C(X, n.X.carrier))
      (n.marking : C(X, n.X.carrier))) :
    QCBookMetric.bookDistance (Quot.mk _ m) (Quot.mk _ n) = |Real.log K| := by
  rw [bookDistance_eq_log_of_extremal hg hX m n f
    (hf.isExtremal hg (hasGenus_of_homeomorph hX m.marking)
      (hasGenus_of_homeomorph hX n.marking)) hhom]
  exact hf.log_maxDilatation

end Marked
end LowDimensionalTopology.Geometry.Teichmuller
