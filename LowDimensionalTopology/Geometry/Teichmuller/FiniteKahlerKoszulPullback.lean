module

public import LowDimensionalTopology.Geometry.Teichmuller.FiniteKahlerKoszulMetric
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Transformation of the original real Koszul connection

The real metric pullback is differentiated directly. Symmetry of the genuine
second derivative cancels the extra terms in the Koszul formula. The result
concerns exactly the `koszul` appearing in the existing curvature contract.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff ComplexConjugate Matrix Matrix.Norms.Elementwise

namespace LowDimensionalTopology.Geometry.Teichmuller.FiniteKahlerCoordinateContract

theorem contDiffOn_metricOperator {n : ℕ} (H : Coeff n) (s : Set (E n))
    (hH : ContDiffOn ℝ ∞ H s) : ContDiffOn ℝ ∞ (metricOperator H) s := by
  classical
  apply contDiffOn_clm_apply.mpr
  intro u
  apply contDiffOn_clm_apply.mpr
  intro v
  change ContDiffOn ℝ ∞ (fun x => 2 * (hermitian H x u v).re) s
  apply contDiffOn_const.mul
  apply Complex.reCLM.contDiff.comp_contDiffOn
  apply ContDiffOn.sum
  intro j _
  apply ContDiffOn.sum
  intro k _
  exact (contDiffOn_const.mul ((contDiffOn_pi.mp (contDiffOn_pi.mp hH j)) k)).mul
    contDiffOn_const

theorem fderiv_metric_pullback {n : ℕ} (K : Coeff n) (f : E n → E n) (x : E n)
    (hK : DifferentiableAt ℝ (metricOperator K) (f x))
    (hf : ContDiffAt ℝ ∞ f x) (u v w : E n) :
    fderiv ℝ (fun t => metric K (f t)
      (fderiv ℝ f t v) (fderiv ℝ f t w)) x u =
      fderiv ℝ (metricOperator K) (f x)
          (fderiv ℝ f x u) (fderiv ℝ f x v) (fderiv ℝ f x w) +
        metric K (f x) (fderiv ℝ (fderiv ℝ f) x u v) (fderiv ℝ f x w) +
        metric K (f x) (fderiv ℝ f x v) (fderiv ℝ (fderiv ℝ f) x u w) := by
  have hJ : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  let J : E n →L[ℝ] E n := fderiv ℝ f x
  let D : E n →L[ℝ] E n →L[ℝ] E n := fderiv ℝ (fderiv ℝ f) x
  let G : E n →L[ℝ] E n →L[ℝ] ℝ := metricOperator K (f x)
  let A : E n →L[ℝ] E n →L[ℝ] E n →L[ℝ] ℝ :=
    (fderiv ℝ (metricOperator K) (f x)).comp J
  have hkf : HasFDerivAt (fun t => metricOperator K (f t)) A x := by
    exact HasFDerivAt.comp (𝕜 := ℝ) (E := E n) (F := E n)
      (G := E n →L[ℝ] E n →L[ℝ] ℝ) (f := f) (g := metricOperator K) x
      hK.hasFDerivAt (hf.differentiableAt (by simp)).hasFDerivAt
  have hv : HasFDerivAt (fun t => fderiv ℝ f t v) (D.flip v) x := by
    simpa only [ContinuousLinearMap.comp_zero, zero_add] using
      hJ.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
  have hw : HasFDerivAt (fun t => fderiv ℝ f t w) (D.flip w) x := by
    simpa only [ContinuousLinearMap.comp_zero, zero_add] using
      hJ.hasFDerivAt.clm_apply (hasFDerivAt_const w x)
  have hfirst : HasFDerivAt
      (fun t => metricOperator K (f t) (fderiv ℝ f t v))
      (G.comp (D.flip v) + A.flip (J v)) x := hkf.clm_apply hv
  have hd : HasFDerivAt
      (fun t => metricOperator K (f t) (fderiv ℝ f t v) (fderiv ℝ f t w))
      ((G (J v)).comp (D.flip w) +
        (G.comp (D.flip v) + A.flip (J v)).flip (J w)) x := hfirst.clm_apply hw
  have he := congrArg (fun L : E n →L[ℝ] ℝ => L u) hd.fderiv
  simp only [J, D, G, A, metricOperator_apply, ContinuousLinearMap.comp_apply,
    add_apply, ContinuousLinearMap.flip_apply] at he
  rw [he]
  ring

/-- The actual real Koszul vector transforms with the actual second
derivative of the coordinate map. The hypotheses are local smooth metric
data and a genuine metric pullback; no connection or curvature law is assumed. -/
theorem koszul_map {n : ℕ} (H K : Coeff n) (f : E n → E n) (x : E n)
    (hHu : IsUnit (H x)) (hKu : IsUnit (K (f x)))
    (hH : DifferentiableAt ℝ (metricOperator H) x)
    (hK : DifferentiableAt ℝ (metricOperator K) (f x))
    (hKs : (K (f x)).IsHermitian)
    (hf : ContDiffAt ℝ ∞ f x)
    (hpull : ∀ᶠ t in 𝓝 x, ∀ a b,
      metric H t a b = metric K (f t) (fderiv ℝ f t a) (fderiv ℝ f t b))
    (hsurj : Function.Surjective (fderiv ℝ f x)) (u v : E n) :
    fderiv ℝ f x (koszul H x u v) =
      fderiv ℝ (fderiv ℝ f) x u v +
        koszul K (f x) (fderiv ℝ f x u) (fderiv ℝ f x v) := by
  have hs := hf.isSymmSndFDerivAt (by simp)
  have h0 := hpull.self_of_nhds
  have hd (a b c : E n) :
      fderiv ℝ (fun t => metric H t b c) x a =
        fderiv ℝ (metricOperator K) (f x)
            (fderiv ℝ f x a) (fderiv ℝ f x b) (fderiv ℝ f x c) +
          metric K (f x) (fderiv ℝ (fderiv ℝ f) x a b) (fderiv ℝ f x c) +
          metric K (f x) (fderiv ℝ f x b) (fderiv ℝ (fderiv ℝ f) x a c) := by
    have he : (fun t => metric H t b c) =ᶠ[𝓝 x]
        (fun t => metric K (f t) (fderiv ℝ f t b) (fderiv ℝ f t c)) :=
      hpull.mono fun t ht => ht b c
    rw [he.fderiv_eq (𝕜 := ℝ)]
    exact fderiv_metric_pullback K f x hK hf a b c
  apply eq_of_metric_eq K (f x) hKu
  intro z
  obtain ⟨w, rfl⟩ := hsurj z
  rw [← h0 (koszul H x u v) w, metric_koszul H x hHu hH,
    metric_add_left, metric_koszul K (f x) hKu hK]
  rw [hd u v w, hd v u w, hd w u v]
  rw [fderiv_metric K (f x) hK, fderiv_metric K (f x) hK,
    fderiv_metric K (f x) hK]
  rw [hs v u, hs w u, hs w v]
  rw [metric_symm K (f x) (fderiv ℝ f x v)
    (fderiv ℝ (fderiv ℝ f) x u w) hKs]
  ring

end LowDimensionalTopology.Geometry.Teichmuller.FiniteKahlerCoordinateContract
