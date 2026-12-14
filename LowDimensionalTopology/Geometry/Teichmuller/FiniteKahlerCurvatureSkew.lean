module

public import LowDimensionalTopology.Geometry.Teichmuller.FiniteKahlerKoszulOperator
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Tactic.Linarith

/-!
# Metric skewness of the actual finite Koszul curvature

Differentiating the metric compatibility of the original Koszul expression
twice cancels the second metric derivatives and the two crossed connection
terms. The calculation uses the existing finite operator packaging only.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter Topology
open scoped ContDiff ComplexConjugate ComplexOrder Matrix.Norms.Elementwise

namespace LowDimensionalTopology.Unproved.Teichmuller.FiniteKahlerCoordinateContract

local instance curvatureSkewRealDualNorm {n : ℕ} : NormedAddCommGroup (E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
    (σ₁₂ := RingHom.id ℝ) (E := E n) (F := ℝ)
local instance curvatureSkewRealBilinearNorm {n : ℕ} : NormedAddCommGroup (E n →L[ℝ] E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
    (σ₁₂ := RingHom.id ℝ) (E := E n) (F := E n →L[ℝ] ℝ)
local instance curvatureSkewRealTrilinearNorm {n : ℕ} : NormedAddCommGroup (E n →L[ℝ] E n →L[ℝ] E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
    (σ₁₂ := RingHom.id ℝ) (E := E n) (F := E n →L[ℝ] E n →L[ℝ] ℝ)
local instance curvatureSkewRealDualSpace {n : ℕ} : NormedSpace ℝ (E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
    (σ₁₂ := RingHom.id ℝ) (E := E n) (F := ℝ) (𝕜' := ℝ)
local instance curvatureSkewRealBilinearSpace {n : ℕ} : NormedSpace ℝ (E n →L[ℝ] E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
    (σ₁₂ := RingHom.id ℝ) (E := E n) (F := E n →L[ℝ] ℝ) (𝕜' := ℝ)
local instance curvatureSkewRealTrilinearSpace {n : ℕ} : NormedSpace ℝ (E n →L[ℝ] E n →L[ℝ] E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
    (σ₁₂ := RingHom.id ℝ) (E := E n) (F := E n →L[ℝ] E n →L[ℝ] ℝ) (𝕜' := ℝ)
local instance curvatureSkewEndNorm {n : ℕ} : NormedAddCommGroup (E n →L[ℝ] E n) :=
  ContinuousLinearMap.toNormedAddCommGroup
    (σ₁₂ := RingHom.id ℝ) (E := E n) (F := E n)
local instance curvatureSkewBilinearEndNorm {n : ℕ} : NormedAddCommGroup (E n →L[ℝ] E n →L[ℝ] E n) :=
  ContinuousLinearMap.toNormedAddCommGroup
    (σ₁₂ := RingHom.id ℝ) (E := E n) (F := E n →L[ℝ] E n)
local instance curvatureSkewTrilinearEndNorm {n : ℕ} : NormedAddCommGroup (E n →L[ℝ] E n →L[ℝ] E n →L[ℝ] E n) :=
  ContinuousLinearMap.toNormedAddCommGroup
    (σ₁₂ := RingHom.id ℝ) (E := E n) (F := E n →L[ℝ] E n →L[ℝ] E n)
local instance curvatureSkewEndSpace {n : ℕ} : NormedSpace ℝ (E n →L[ℝ] E n) :=
  ContinuousLinearMap.toNormedSpace
    (σ₁₂ := RingHom.id ℝ) (E := E n) (F := E n) (𝕜' := ℝ)
local instance curvatureSkewBilinearEndSpace {n : ℕ} : NormedSpace ℝ (E n →L[ℝ] E n →L[ℝ] E n) :=
  ContinuousLinearMap.toNormedSpace
    (σ₁₂ := RingHom.id ℝ) (E := E n) (F := E n →L[ℝ] E n) (𝕜' := ℝ)
local instance curvatureSkewTrilinearEndSpace {n : ℕ} : NormedSpace ℝ (E n →L[ℝ] E n →L[ℝ] E n →L[ℝ] E n) :=
  ContinuousLinearMap.toNormedSpace
    (σ₁₂ := RingHom.id ℝ) (E := E n) (F := E n →L[ℝ] E n →L[ℝ] E n) (𝕜' := ℝ)

/-- The original Koszul vector satisfies the real metric compatibility
identity whenever that metric is differentiable and locally Hermitian. -/
theorem koszul_metric_compatibility_at {n : ℕ} (H : Coeff n) (x : E n)
    (hunit : IsUnit (H x)) (hH : DifferentiableAt ℝ (metricOperator H) x)
    (hHerm : ∀ᶠ y in 𝓝 x, (H y).IsHermitian) (u v w : E n) :
    fderiv ℝ (fun t => metric H t v w) x u =
      metric H x (koszul H x u v) w + metric H x v (koszul H x u w) := by
  have he : (fun t => metric H t v w) =ᶠ[𝓝 x] (fun t => metric H t w v) :=
    hHerm.mono fun t ht => metric_symm H t v w ht
  have hd := congrArg (fun L : E n →L[ℝ] ℝ => L u) (he.fderiv_eq (𝕜 := ℝ))
  rw [metric_symm H x v (koszul H x u w) hHerm.self_of_nhds,
    metric_koszul H x hunit hH, metric_koszul H x hunit hH, ← hd]
  ring

private theorem operator_curvature_metric_skew {n : ℕ}
    (G : E n → E n →L[ℝ] E n →L[ℝ] ℝ)
    (B : E n → E n →L[ℝ] E n →L[ℝ] E n) (x : E n)
    (hG : ContDiffAt ℝ ∞ G x) (hB : DifferentiableAt ℝ B x)
    (hcompat : ∀ᶠ t in 𝓝 x, ∀ a b c : E n,
      fderiv ℝ G t a b c = G t (B t a b) c + G t b (B t a c))
    (u v w z : E n) :
    G x (fderiv ℝ B x u v w - fderiv ℝ B x v u w +
        B x u (B x v w) - B x v (B x u w)) z +
      G x w (fderiv ℝ B x u v z - fderiv ℝ B x v u z +
        B x u (B x v z) - B x v (B x u z)) = 0 := by
  have hGd := hG.differentiableAt (by simp)
  have hDG := (hG.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hs := hG.isSymmSndFDerivAt (by simp)
  have h0 := hcompat.self_of_nhds
  have hd (a b c d : E n) :
      fderiv ℝ (fderiv ℝ G) x a b c d =
        G x (fderiv ℝ B x a b c) d + fderiv ℝ G x a (B x b c) d +
          G x c (fderiv ℝ B x a b d) + fderiv ℝ G x a c (B x b d) := by
    have he : (fun t => fderiv ℝ G t b c d) =ᶠ[𝓝 x]
        (fun t => G t (B t b c) d + G t c (B t b d)) :=
      hcompat.mono fun t ht => ht b c d
    have hleft := ((hDG.hasFDerivAt.clm_apply (hasFDerivAt_const b x)).clm_apply
      (hasFDerivAt_const c x)).clm_apply (hasFDerivAt_const d x)
    have hbc := (hB.hasFDerivAt.clm_apply (hasFDerivAt_const b x)).clm_apply
      (hasFDerivAt_const c x)
    have hbd := (hB.hasFDerivAt.clm_apply (hasFDerivAt_const b x)).clm_apply
      (hasFDerivAt_const d x)
    have hright := ((hGd.hasFDerivAt.clm_apply hbc).clm_apply
      (hasFDerivAt_const d x)).add
        ((hGd.hasFDerivAt.clm_apply (hasFDerivAt_const c x)).clm_apply hbd)
    have hh := congrArg (fun L : E n →L[ℝ] ℝ => L a)
      (hleft.unique (hright.congr_of_eventuallyEq he))
    simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.comp_apply,
      add_apply, ContinuousLinearMap.flip_apply] at hh
    have hadd (p q r s : ℝ) : (p + q) + (r + s) = p + q + r + s := by ring
    exact hh.trans (hadd _ _ _ _)
  have hfirst := hd u v w z
  have hsecond := hd v u w z
  rw [h0 u (B x v w) z, h0 u w (B x v z)] at hfirst
  rw [h0 v (B x u w) z, h0 v w (B x u z)] at hsecond
  have hswap : fderiv ℝ (fderiv ℝ G) x u v w z =
      fderiv ℝ (fderiv ℝ G) x v u w z :=
    congrArg (fun A : E n →L[ℝ] E n →L[ℝ] ℝ => A w z) (hs u v)
  rw [hswap] at hfirst
  simp only [map_sub, map_add, sub_apply, add_apply]
  linarith [hfirst, hsecond]

/-- The curvature of the actual finite Koszul connection is skew with
respect to the same original metric. Only smoothness and positivity of
that metric on its open domain are required. -/
theorem realCurvature_metric_skew {n : ℕ} (domain : Set (E n)) (H : Coeff n)
    (hopen : IsOpen domain) (hH : ContDiffOn ℝ ∞ H domain)
    (hpos : ∀ x ∈ domain, (H x).PosDef) (x : E n) (hx : x ∈ domain)
    (u v w z : E n) :
    metric H x (realCurvature H x u v w) z +
      metric H x w (realCurvature H x u v z) = 0 := by
  have hG := contDiffOn_metricOperator H domain hH
  have hDg (y : E n) (hy : y ∈ domain) : DifferentiableAt ℝ (metricOperator H) y :=
    (hG.contDiffAt (hopen.mem_nhds hy)).differentiableAt (by simp)
  have hB := contDiffOn_koszulOperator H domain hopen hH fun y hy => (hpos y hy).isUnit
  have hBd : DifferentiableAt ℝ (koszulOperator H) x :=
    (hB.contDiffAt (hopen.mem_nhds hx)).differentiableAt (by simp)
  have hB0 (y : E n) (hy : y ∈ domain) (a b : E n) :
      koszulOperator H y a b = koszul H y a b := koszulOperator_apply H y (hDg y hy) a b
  have hDB (a b c : E n) : fderiv ℝ (koszulOperator H) x a b c =
      fderiv ℝ (fun y => koszul H y b c) x a := by
    have he : (fun y => koszul H y b c) =ᶠ[𝓝 x] (fun y => koszulOperator H y b c) := by
      filter_upwards [hopen.mem_nhds hx] with y hy
      exact (hB0 y hy b c).symm
    have hd := ((hBd.hasFDerivAt.clm_apply (hasFDerivAt_const b x)).clm_apply
      (hasFDerivAt_const c x)).congr_of_eventuallyEq he
    simpa only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply] using
      (congrArg (fun L : E n →L[ℝ] E n => L a) hd.fderiv).symm
  have hcompat : ∀ᶠ y in 𝓝 x, ∀ a b c : E n,
      fderiv ℝ (metricOperator H) y a b c =
        metricOperator H y (koszulOperator H y a b) c +
          metricOperator H y b (koszulOperator H y a c) := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    intro a b c
    rw [← fderiv_metric H y (hDg y hy), hB0 y hy, hB0 y hy]
    apply koszul_metric_compatibility_at H y (hpos y hy).isUnit (hDg y hy)
    filter_upwards [hopen.mem_nhds hy] with t ht
    exact (hpos t ht).isHermitian
  have hskew := operator_curvature_metric_skew (metricOperator H) (koszulOperator H) x
    (hG.contDiffAt (hopen.mem_nhds hx)) hBd hcompat u v w z
  simpa only [metricOperator_apply, hDB, hB0 x hx, realCurvature] using hskew

end LowDimensionalTopology.Unproved.Teichmuller.FiniteKahlerCoordinateContract
