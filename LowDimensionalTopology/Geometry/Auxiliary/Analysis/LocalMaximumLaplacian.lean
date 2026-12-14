module

public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.ConformalLaplacian
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The planar Laplacian at a local maximum

The one-variable second-derivative test gives the sign along each coordinate
line. No subharmonic or global maximum-principle result is needed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology InnerProductSpace

namespace LowDimensionalTopology.Geometry.Auxiliary.Analysis

private theorem deriv_deriv_nonpos_of_localMax {f : ℝ → ℝ} {x : ℝ}
    (hm : IsLocalMax f x) (hc : ContinuousAt f x) : deriv (deriv f) x ≤ 0 := by
  by_contra! hp
  have hn := isLocalMin_of_deriv_deriv_pos hp hm.deriv_eq_zero hc
  have he : f =ᶠ[𝓝 x] (fun _ => f x) := by
    filter_upwards [hm, hn] with y hy₁ hy₂
    exact le_antisymm hy₁ hy₂
  have hz : deriv (deriv f) x = 0 := by
    simpa only [deriv_const'] using he.deriv.deriv_eq
  exact hp.ne' hz

private theorem second_partial_nonpos_of_localMax {f : ℂ → ℝ} {z : ℂ}
    (hm : IsLocalMax f z) (hf : ContDiffAt ℝ 2 f z) (v : ℂ) :
    fderiv ℝ (fun w => fderiv ℝ f w v) z v ≤ 0 := by
  let γ : ℝ → ℂ := fun t => z + t • v
  have hγ (t : ℝ) : HasDerivAt γ v t := by
    simpa only [γ, id_eq, one_smul] using ((hasDerivAt_id t).smul_const v).const_add z
  have hγcont : ContinuousAt γ 0 := (hγ 0).continuousAt
  have ht : Tendsto γ (𝓝 0) (𝓝 z) := by
    simpa only [γ, zero_smul, add_zero] using hγcont.tendsto
  have hmγ : IsLocalMax (f ∘ γ) 0 := by
    apply IsLocalMax.comp_continuous (g := γ) (b := 0) _ hγcont
    simpa only [γ, zero_smul, add_zero] using hm
  have hfγ : ContinuousAt (f ∘ γ) 0 := by
    change Tendsto (f ∘ γ) (𝓝 0) (𝓝 (f (γ 0)))
    simpa only [γ, zero_smul, add_zero] using hf.continuousAt.tendsto.comp ht
  have hnear : deriv (f ∘ γ) =ᶠ[𝓝 0]
      (fun t => fderiv ℝ f (γ t) v) := by
    filter_upwards [ht (hf.eventually (by simp))] with t hft
    change ContDiffAt ℝ 2 f (γ t) at hft
    exact ((hft.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt t (hγ t)).deriv
  have hD : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hpart : DifferentiableAt ℝ (fun w => fderiv ℝ f w v) z :=
    hD.clm_apply (differentiableAt_const v)
  have hpartγ : HasDerivAt (fun t => fderiv ℝ f (γ t) v)
      (fderiv ℝ (fun w => fderiv ℝ f w v) z v) 0 := by
    exact hpart.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hγ 0)
      (by simp only [γ, zero_smul, add_zero])
  calc
    fderiv ℝ (fun w => fderiv ℝ f w v) z v =
        deriv (fun t => fderiv ℝ f (γ t) v) 0 := hpartγ.deriv.symm
    _ = deriv (deriv (f ∘ γ)) 0 := hnear.deriv_eq.symm
    _ ≤ 0 := deriv_deriv_nonpos_of_localMax hmγ hfγ

/-- A twice continuously differentiable real function on the complex plane
has nonpositive Euclidean Laplacian at a local maximum. -/
theorem laplacian_nonpos_of_localMax {f : ℂ → ℝ} {z : ℂ}
    (hm : IsLocalMax f z) (hf : ContDiffAt ℝ 2 f z) :
    Laplacian.laplacian f z ≤ 0 := by
  rw [laplacian_eq_coordinate_second_partials hf]
  exact add_nonpos (second_partial_nonpos_of_localMax hm hf 1)
    (second_partial_nonpos_of_localMax hm hf Complex.I)

end LowDimensionalTopology.Geometry.Auxiliary.Analysis
