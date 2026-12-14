module

public import LowDimensionalTopology.Geometry.Teichmuller.RawMetricGramSmooth
public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.Conformal

/-!
# Area densities of the same original smooth metric

The positive square root of the original chart Gram determinant transforms by
the actual real Jacobian. No compatibility of the metric with the reference
complex structure is assumed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter Topology
open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces
universe u
variable {X : Type u} [TopologicalSpace X] {R : RiemannSurface X}

/-- The positive Gram area density in an actual original complex chart. -/
def metricAreaDensity (g : SmoothSurfaceMetric R) (e : OriginalComplexChart R) (z : ℂ) : ℝ :=
  let B := metricGramInChart g e (e.val.symm z)
  Real.sqrt (B 1 1 * B Complex.I Complex.I - (B 1 Complex.I) ^ 2)

theorem metricAreaDensity_nonneg (g : SmoothSurfaceMetric R)
    (e : OriginalComplexChart R) (z : ℂ) : 0 ≤ metricAreaDensity g e z :=
  Real.sqrt_nonneg _

theorem metricAreaDensity_pos (g : SmoothSurfaceMetric R)
    (e : OriginalComplexChart R) (z : ℂ) (hz : z ∈ e.val.target) :
    0 < metricAreaDensity g e z := by
  unfold metricAreaDensity
  rw [metricGramInChart_eq g e _ (e.val.map_target hz)]
  exact Real.sqrt_pos.mpr (metricGram_positive g e _ (e.val.map_target hz)).2.2

theorem metricAreaDensity_continuousOn (g : SmoothSurfaceMetric R)
    (e : OriginalComplexChart R) : ContinuousOn (metricAreaDensity g e) e.val.target := by
  let := R.toRiemannAtlas.toChartedSpace
  intro z hz
  have hB : ContinuousAt (fun w => metricGramInChart g e (e.val.symm w)) z :=
    ((metricGramInChart_contMDiffOn g e).continuousOn.continuousAt
      (e.val.open_source.mem_nhds (e.val.map_target hz))).comp
      (e.val.symm.continuousOn.continuousAt (e.val.open_target.mem_nhds hz))
  have hc (a b : ℂ) :
      ContinuousAt (fun w => metricGramInChart g e (e.val.symm w) a b) z :=
    (hB.clm_apply (continuousAt_const (y := a))).clm_apply (continuousAt_const (y := b))
  exact (Real.continuous_sqrt.continuousAt.comp
    (((hc 1 1).mul (hc Complex.I Complex.I)).sub ((hc 1 Complex.I).pow 2))).continuousWithinAt

private theorem complexGram_det_mul (B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ)
    (hs : ∀ a b, B a b = B b a) (c : ℂ) :
    B c c * B (c * Complex.I) (c * Complex.I) - (B c (c * Complex.I)) ^ 2 =
      Complex.normSq c ^ 2 * (B 1 1 * B Complex.I Complex.I - (B 1 Complex.I) ^ 2) := by
  have hexpand (a b : ℂ) : B a b =
      B 1 1 * a.re * b.re + B 1 Complex.I * (a.re * b.im + a.im * b.re) +
        B Complex.I Complex.I * a.im * b.im := by
    have ha : a = a.re • (1 : ℂ) + a.im • Complex.I := by
      apply Complex.ext <;> simp
    have hb : b = b.re • (1 : ℂ) + b.im • Complex.I := by
      apply Complex.ext <;> simp
    calc
      B a b = B (a.re • (1 : ℂ) + a.im • Complex.I)
          (b.re • (1 : ℂ) + b.im • Complex.I) := congrArg₂ (fun v w => B v w) ha hb
      _ = _ := by
        simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hs Complex.I 1]
        ring
  rw [hexpand c c, hexpand (c * Complex.I) (c * Complex.I), hexpand c (c * Complex.I)]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_sub, add_zero, Complex.normSq_apply]
  ring

private theorem metricGramForm_change_coordinates
    (g : SmoothSurfaceMetric R) (e f : OriginalComplexChart R)
    (x : X) (he : x ∈ e.val.source) (hf : x ∈ f.val.source) (a b : ℂ) :
    metricGramForm g e x he a b = metricGramForm g f x hf
      (deriv (e.val.symm.trans f.val) (e.val x) * a)
      (deriv (e.val.symm.trans f.val) (e.val x) * b) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isRealManifold
  let D := SmoothSurfaceEquiv.originalChartDifferentialEquiv e x he
  let E := SmoothSurfaceEquiv.originalChartDifferentialEquiv f x hf
  have hz : e.val x ∈ (e.val.symm.trans f.val).source := by
    refine ⟨e.val.map_source he, ?_⟩
    change e.val.symm (e.val x) ∈ f.val.source
    rwa [e.val.left_inv he]
  have hd := (R.toRiemannAtlas.compatible e.val e.property f.val f.property
    (e.val x) hz).differentiableAt
  have hD (v : ℂ) : E (D.symm v) = deriv (e.val.symm.trans f.val) (e.val x) * v := by
    have h := (SmoothSurfaceEquiv.refl R).chartDifferential_intertwines
      e f x he hf (D.symm v)
    rw [surfaceDifferential_refl_apply] at h
    change fderiv ℝ (e.val.symm.trans f.val) (e.val x) (D (D.symm v)) = E (D.symm v) at h
    rw [D.apply_symm_apply, hd.fderiv_restrictScalars ℝ] at h
    change (fderiv ℂ (e.val.symm.trans f.val) (e.val x)) v = E (D.symm v) at h
    rw [fderiv_eq_deriv_mul] at h
    exact h.symm
  have hinv (v : ℂ) : E.symm (deriv (e.val.symm.trans f.val) (e.val x) * v) = D.symm v := by
    apply E.injective
    rw [E.apply_symm_apply, hD]
  change g.inner x (D.symm a) (D.symm b) =
    g.inner x (E.symm _) (E.symm _)
  rw [hinv a, hinv b]

/-- The raw Gram density has the genuine Jacobian transformation law on
every overlap of original charts, for the same arbitrary smooth metric. -/
theorem metricAreaDensity_change_coordinates
    (g : SmoothSurfaceMetric R) (e f : OriginalComplexChart R)
    (z : ℂ) (hz : z ∈ (e.val.symm.trans f.val).source) :
    metricAreaDensity g e z =
      metricAreaDensity g f ((e.val.symm.trans f.val) z) *
        |(fderiv ℝ (e.val.symm.trans f.val) z).det| := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isRealManifold
  let x := e.val.symm z
  have he : x ∈ e.val.source := e.val.map_target hz.1
  have hf : x ∈ f.val.source := hz.2
  let B := metricGramForm g f x hf
  let c := deriv (e.val.symm.trans f.val) z
  have hB (a b : ℂ) : metricGramInChart g e x a b = B (c * a) (c * b) := by
    rw [metricGramInChart_eq g e x he]
    have h := metricGramForm_change_coordinates g e f x he hf a b
    have hex : e.val x = z := e.val.right_inv hz.1
    rw [hex] at h
    exact h
  have hinv : f.val.symm ((e.val.symm.trans f.val) z) = x := f.val.left_inv hf
  have hs (a b : ℂ) : B a b = B b a := g.symm x _ _
  have hd := (R.toRiemannAtlas.compatible e.val e.property f.val f.property z hz).differentiableAt
  have hdet : (fderiv ℝ (e.val.symm.trans f.val) z).det = Complex.normSq c :=
    Auxiliary.Analysis.complex_real_fderiv_det hd
  change Real.sqrt
      (metricGramInChart g e x 1 1 * metricGramInChart g e x Complex.I Complex.I -
        (metricGramInChart g e x 1 Complex.I) ^ 2) =
    Real.sqrt
      (metricGramInChart g f (f.val.symm ((e.val.symm.trans f.val) z)) 1 1 *
        metricGramInChart g f (f.val.symm ((e.val.symm.trans f.val) z)) Complex.I Complex.I -
        (metricGramInChart g f (f.val.symm ((e.val.symm.trans f.val) z)) 1 Complex.I) ^ 2) *
      |(fderiv ℝ (e.val.symm.trans f.val) z).det|
  rw [hinv, metricGramInChart_eq g f x hf, hB 1 1, hB Complex.I Complex.I, hB 1 Complex.I]
  simp only [mul_one]
  rw [complexGram_det_mul B hs c, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
    abs_of_nonneg (Complex.normSq_nonneg c), hdet, abs_of_nonneg (Complex.normSq_nonneg c)]
  exact mul_comm _ _

end LowDimensionalTopology.Geometry.Teichmuller
