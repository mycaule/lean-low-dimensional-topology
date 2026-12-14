module

public import LowDimensionalTopology.Geometry.Surfaces.Riemann.HolomorphicQuadraticDifferential
public import LowDimensionalTopology.External.LiZhongQC.Ch07.S26_TeichmullerUniqueness

/-!
# Invariant quadratic length under the same invertible monotone clock

Composition with an endpoint-preserving monotone homeomorphism merely
changes the admissible clocks in the original `phiLengthPathInv` infimum.
The two inverse compositions give equality without any finite-length or
regularity assumption on the original path.

The shortening consumer keeps the same original map and the same constant.
An actual clock is an input; no smooth carrier or clock is constructed here.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC

universe u

private theorem invariantLength_le_reparam
    {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]
    (q : X → ℂ → ℂ) {a b : X} (γ : Path a b)
    (σ : unitInterval → unitInterval) (hσ : Continuous σ)
    (hσ0 : σ 0 = 0) (hσ1 : σ 1 = 1) (hσmono : Monotone σ) :
    phiLengthPathInv q γ ≤ phiLengthPathInv q (γ.reparam σ hσ hσ0 hσ1) := by
  unfold phiLengthPathInv
  refine le_iInf fun τ => le_iInf fun hτ => le_iInf fun hτ0 =>
    le_iInf fun hτ1 => le_iInf fun hτmono => ?_
  have hcomp0 : (σ ∘ τ) 0 = 0 := by rw [Function.comp_apply, hτ0, hσ0]
  have hcomp1 : (σ ∘ τ) 1 = 1 := by rw [Function.comp_apply, hτ1, hσ1]
  refine iInf_le_of_le (σ ∘ τ) (iInf_le_of_le (hσ.comp hτ)
    (iInf_le_of_le hcomp0 (iInf_le_of_le hcomp1
      (iInf_le_of_le (hσmono.comp hτmono) ?_))))
  have hpath : γ.reparam (σ ∘ τ) (hσ.comp hτ) hcomp0 hcomp1 =
      (γ.reparam σ hσ hσ0 hσ1).reparam τ hτ hτ0 hτ1 := by
    apply Path.ext
    funext t
    rfl
  rw [hpath]

/-- The original invariant length is unchanged by an actual endpoint-fixed
monotone homeomorphism of the parameter interval. -/
theorem native_quadratic_phiLengthPathInv_reparam_homeomorph
    {X : Type u} [TopologicalSpace X] (R : RiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    (e : unitInterval ≃ₜ unitInterval) (he : Monotone e)
    (he0 : e 0 = 0) (he1 : e 1 = 1) :
    letI := R.toRiemannAtlas.toChartedSpace
    ∀ {a b : X} (γ : Path a b),
      phiLengthPathInv (q : X → ℂ → ℂ) (γ.reparam e e.continuous he0 he1) =
        phiLengthPathInv (q : X → ℂ → ℂ) γ := by
  let := R.toRiemannAtlas.toChartedSpace
  intro a b γ
  have hstrict : StrictMono e := he.strictMono_of_injective e.injective
  have hsymm : Monotone e.symm := by
    intro s t hst
    apply hstrict.le_iff_le.mp
    simpa only [e.apply_symm_apply] using hst
  have hsymm0 : e.symm 0 = 0 := by
    apply e.injective
    rw [e.apply_symm_apply, he0]
  have hsymm1 : e.symm 1 = 1 := by
    apply e.injective
    rw [e.apply_symm_apply, he1]
  apply le_antisymm
  · have hback := invariantLength_le_reparam (q : X → ℂ → ℂ)
      (γ.reparam e e.continuous he0 he1) e.symm e.symm.continuous
      hsymm0 hsymm1 hsymm
    have hpath : (γ.reparam e e.continuous he0 he1).reparam
        e.symm e.symm.continuous hsymm0 hsymm1 = γ := by
      apply Path.ext
      funext t
      change γ (e (e.symm t)) = γ t
      rw [e.apply_symm_apply]
    simpa only [hpath] using hback
  · exact invariantLength_le_reparam (q : X → ℂ → ℂ)
      γ e e.continuous he0 he1 he

/-- A shortening inequality before and after the same invertible monotone
clock is equivalent, for the same original map and the very same constant. -/
theorem native_quadratic_shortening_iff_reparam_homeomorph
    {X : Type u} [TopologicalSpace X] (R : RiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    (e : unitInterval ≃ₜ unitInterval) (he : Monotone e)
    (he0 : e 0 = 0) (he1 : e 1 = 1) :
    letI := R.toRiemannAtlas.toChartedSpace
    ∀ {a b : X} (γ : Path a b) (f : C(X, X)) (M : ℝ),
      (phiLengthPathInv (q : X → ℂ → ℂ) (γ.reparam e e.continuous he0 he1) ≤
        phiLengthPathInv (q : X → ℂ → ℂ)
          ((γ.reparam e e.continuous he0 he1).map f.continuous) + ENNReal.ofReal M) ↔
      (phiLengthPathInv (q : X → ℂ → ℂ) γ ≤
        phiLengthPathInv (q : X → ℂ → ℂ) (γ.map f.continuous) + ENNReal.ofReal M) := by
  let := R.toRiemannAtlas.toChartedSpace
  intro a b γ f M
  have hmap : (γ.reparam e e.continuous he0 he1).map f.continuous =
      (γ.map f.continuous).reparam e e.continuous he0 he1 := by
    apply Path.ext
    funext t
    rfl
  rw [hmap,
    native_quadratic_phiLengthPathInv_reparam_homeomorph R q e he he0 he1 γ,
    native_quadratic_phiLengthPathInv_reparam_homeomorph R q e he he0 he1
      (γ.map f.continuous)]

end LowDimensionalTopology.Geometry.Teichmuller
