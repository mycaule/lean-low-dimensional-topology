module

public import LowDimensionalTopology.Geometry.Teichmuller.FiniteKahlerRealMetricDuality
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# The existing real Koszul connection pairs to its metric formula

Bundling the original `metric` as a continuous real bilinear map permits
differentiation in the operator norm.  The resulting covector is the one
already used by `koszul`, so metric duality applies without a classical
curvature-comparison or connection-naturality assumption.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology
open scoped ComplexConjugate Matrix

namespace LowDimensionalTopology.Unproved.Teichmuller.FiniteKahlerCoordinateContract

theorem metric_add_left {n : ℕ} (H : Coeff n) (x u v w : E n) :
    metric H x (u + v) w = metric H x u w + metric H x v w := by
  classical
  simp [metric, hermitian, add_mul, Finset.sum_add_distrib, mul_add]

theorem metric_add_right {n : ℕ} (H : Coeff n) (x u v w : E n) :
    metric H x u (v + w) = metric H x u v + metric H x u w := by
  classical
  simp [metric, hermitian, mul_add, Finset.sum_add_distrib]

theorem metric_smul_left {n : ℕ} (H : Coeff n) (x u v : E n) (r : ℝ) :
    metric H x (r • u) v = r * metric H x u v := by
  classical
  have hh : hermitian H x (r • u) v = (r : ℂ) * hermitian H x u v := by
    unfold hermitian
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    change ((r : ℂ) * u j) * H x j k * conj (v k) =
      (r : ℂ) * (u j * H x j k * conj (v k))
    ring
  unfold metric
  rw [hh, Complex.mul_re]
  simp
  ring

theorem metric_smul_right {n : ℕ} (H : Coeff n) (x u v : E n) (r : ℝ) :
    metric H x u (r • v) = r * metric H x u v := by
  classical
  have hh : hermitian H x u (r • v) = (r : ℂ) * hermitian H x u v := by
    unfold hermitian
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    change u j * H x j k * conj ((r : ℂ) * v k) =
      (r : ℂ) * (u j * H x j k * conj (v k))
    rw [map_mul, Complex.conj_ofReal]
    ring
  unfold metric
  rw [hh, Complex.mul_re]
  simp
  ring

/-- The actual finite real metric, packaged in its normed bilinear-operator
space. Its values are definitionally the contract's existing metric. -/
def metricOperator {n : ℕ} (H : Coeff n) (x : E n) :
    E n →L[ℝ] E n →L[ℝ] ℝ :=
  (LinearMap.mk₂ ℝ (metric H x)
    (fun u v w => metric_add_left H x u v w)
    (fun r u v => metric_smul_left H x u v r)
    (fun u v w => metric_add_right H x u v w)
    (fun r u v => metric_smul_right H x u v r)).toContinuousBilinearMap

@[simp] theorem metricOperator_apply {n : ℕ} (H : Coeff n) (x u v : E n) :
    metricOperator H x u v = metric H x u v := rfl

theorem metric_symm {n : ℕ} (H : Coeff n) (x u v : E n)
    (hH : (H x).IsHermitian) : metric H x u v = metric H x v u := by
  classical
  have hh : conj (hermitian H x v u) = hermitian H x u v := by
    unfold hermitian
    simp only [map_sum, map_mul, starRingEnd_self_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    rw [show conj (H x k j) = H x j k from hH.apply j k]
    ring
  simpa only [metric, Complex.conj_re] using
    (congrArg (fun z : ℂ => 2 * z.re) hh).symm

/-- Fixed-vector derivatives are evaluations of the derivative of the same
entire real metric operator. -/
theorem fderiv_metric {n : ℕ} (H : Coeff n) (x : E n)
    (hH : DifferentiableAt ℝ (metricOperator H) x) (u v w : E n) :
    fderiv ℝ (fun t => metric H t v w) x u =
      fderiv ℝ (metricOperator H) x u v w := by
  have hd := (hH.hasFDerivAt.clm_apply (hasFDerivAt_const v x)).clm_apply
    (hasFDerivAt_const w x)
  simpa only [metricOperator_apply, ContinuousLinearMap.comp_zero,
    zero_add, ContinuousLinearMap.flip_apply] using
    congrArg (fun L : E n →L[ℝ] ℝ => L u) hd.fderiv

/-- Pairing the existing Koszul vector gives the real metric Koszul formula.
This establishes the metric-dual step directly, before any complex Γ formula. -/
theorem metric_koszul {n : ℕ} (H : Coeff n) (x : E n)
    (hunit : IsUnit (H x)) (hH : DifferentiableAt ℝ (metricOperator H) x)
    (u v w : E n) :
    metric H x (koszul H x u v) w =
      (fderiv ℝ (fun t => metric H t v w) x u +
        fderiv ℝ (fun t => metric H t u w) x v -
        fderiv ℝ (fun t => metric H t u v) x w) / 2 := by
  let D := fderiv ℝ (metricOperator H) x
  let a : E n →L[ℝ] ℝ :=
    (1 / 2 : ℝ) • (D u v + D v u - (D.flip u).flip v)
  have ha (z : E n) : a z =
      (fderiv ℝ (fun t => metric H t v z) x u +
        fderiv ℝ (fun t => metric H t u z) x v -
        fderiv ℝ (fun t => metric H t u v) x z) / 2 := by
    rw [fderiv_metric H x hH, fderiv_metric H x hH, fderiv_metric H x hH]
    simp only [a, D, smul_apply, add_apply, sub_apply,
      ContinuousLinearMap.flip_apply, smul_eq_mul]
    ring
  have hk : koszul H x u v = sharp H x a := by
    unfold koszul
    exact congrArg (sharp H x) (funext fun z => (ha z).symm)
  rw [hk]
  have hm := metric_sharp H x hunit a.toLinearMap w
  simp only [ContinuousLinearMap.coe_coe] at hm
  exact hm.trans (ha w)

/-- Torsion vanishes for the existing Koszul expression whenever the same
metric is symmetric in a neighborhood. No curvature comparison is assumed. -/
theorem koszul_comm {n : ℕ} (H : Coeff n) (x : E n)
    (hH : ∀ᶠ t in 𝓝 x, (H t).IsHermitian) (u v : E n) :
    koszul H x u v = koszul H x v u := by
  have he : (fun t => metric H t u v) =ᶠ[𝓝 x] (fun t => metric H t v u) :=
    hH.mono fun t ht => metric_symm H t u v ht
  have hd := he.fderiv_eq (𝕜 := ℝ)
  unfold koszul
  apply congrArg (sharp H x)
  funext w
  rw [hd]
  ring

end LowDimensionalTopology.Unproved.Teichmuller.FiniteKahlerCoordinateContract
