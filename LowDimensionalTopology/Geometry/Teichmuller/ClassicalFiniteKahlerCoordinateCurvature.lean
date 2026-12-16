module

public import LowDimensionalTopology.Geometry.Teichmuller.FiniteKahlerCurvatureReality
public import LowDimensionalTopology.Geometry.Teichmuller.FiniteKahlerCurvatureTraces

/-!
# The original finite Kähler curvature contract

The original real Koszul connection, its curvature, and its real traces
satisfy every clause of the registered comparison. Each component below
is derived from the same smooth positive closed metric on its open domain.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter Topology
open scoped ComplexConjugate ComplexOrder ContDiff Matrix.Norms.Elementwise

namespace LowDimensionalTopology.Geometry.Teichmuller

open Geometry.Teichmuller.FiniteKahlerCoordinateContract

/-- The unchanged, fully quantified classical finite-coordinate theorem.
No curvature identity or connection property is an additional premise. -/
theorem classicalFiniteKahlerCoordinateCurvature :
    ∀ (n : ℕ) (domain : Set (E n)) (H : Coeff n),
      IsOpen domain →
      ContDiffOn ℝ ∞ H domain →
      (∀ x ∈ domain, (H x).PosDef) →
      (∀ x ∈ domain, ∀ u v w : E n,
        fderiv ℝ (fun t => omega H t v w) x u -
          fderiv ℝ (fun t => omega H t u w) x v +
          fderiv ℝ (fun t => omega H t u v) x w = 0) →
      (∀ u v : E n, ContDiffOn ℝ ∞ (fun t => koszul H t u v) domain) ∧
      ∀ x ∈ domain,
        (∀ u v : E n, koszul H x u v = koszul H x v u) ∧
        (∀ u v w : E n,
          fderiv ℝ (fun t => metric H t v w) x u =
            metric H x (koszul H x u v) w + metric H x v (koszul H x u w)) ∧
        (∀ u v : E n, koszul H x u (Complex.I • v) =
          Complex.I • koszul H x u v) ∧
        (∀ (u v : E n) (j : Fin n),
          koszul H x u v j = ∑ k, ∑ l, gamma H x j k l * v k * u l) ∧
        (∀ (u v w : E n) (j : Fin n),
          realCurvature H x u v w j = ∑ k, ∑ l, ∑ m,
            mixed H x j k l m * w k * (u l * conj (v m) - v l * conj (u m))) ∧
        (∀ u v : E n, (lower4 H x u u v v).im = 0) ∧
        (∀ v : E n, (ricciQ H x v).im = 0 ∧
          realRicci H x v v = 2 * (ricciQ H x v).re) ∧
        ((bookScalar H x).im = 0 ∧ realScalar H x = 2 * (bookScalar H x).re) ∧
        (∀ v : E n, v ≠ 0 →
          metric H x (realCurvature H x v (Complex.I • v) (Complex.I • v)) v /
            (metric H x v v * metric H x (Complex.I • v) (Complex.I • v) -
              (metric H x v (Complex.I • v)) ^ 2) =
          -(lower4 H x v v v v).re / (hermitian H x v v).re ^ 2) := by
  intro n domain H hopen hH hpos hclosed
  refine ⟨contDiffOn_koszul domain H hopen hH hpos hclosed, ?_⟩
  intro x hx
  have hmem : ∀ᶠ y in 𝓝 x, y ∈ domain := hopen.mem_nhds hx
  have hHerm : ∀ᶠ y in 𝓝 x, (H y).IsHermitian :=
    hmem.mono fun y hy => (hpos y hy).isHermitian
  have hmetric : DifferentiableAt ℝ (metricOperator H) x :=
    ((contDiffOn_metricOperator H domain hH).contDiffAt
      (hopen.mem_nhds hx)).differentiableAt (by simp)
  have hcurv := realCurvature_eq_mixed domain H hopen hH hpos hclosed x hx
  refine ⟨?_, ?_, ?_, ?_, hcurv, ?_, ?_, ?_, ?_⟩
  · exact fun u v => koszul_comm H x hHerm u v
  · exact fun u v w =>
      koszul_metric_compatibility_at H x (hpos x hx).isUnit hmetric hHerm u v w
  · exact fun u v =>
      koszul_complex_smul_right domain H hopen hH hpos hclosed x hx u v Complex.I
  · exact koszul_eq_gamma_sum domain H hopen hH hpos hclosed x hx
  · exact lower4_self_im_zero domain H hopen hH hpos hclosed x hx
  · intro v
    exact ⟨ricciQ_im_zero domain H hopen hH hpos hclosed x hx v,
      realRicci_self_of_componentFormula H x hcurv v⟩
  · exact ⟨bookScalar_im_zero domain H hopen hH hpos hclosed x hx,
      realScalar_of_componentFormula H x hcurv (hpos x hx).isHermitian⟩
  · intro v _
    exact holomorphicPlane_quotient domain H hopen hH hpos hclosed x hx v

end LowDimensionalTopology.Geometry.Teichmuller
