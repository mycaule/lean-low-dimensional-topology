module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeBersFiniteEvaluations

/-!
# Convergence from actual Bers point evaluations

The existing lower-plane evaluations span the dual of the original finite
dimensional weighted automorphic space. Taking limits through those finite
linear combinations and its continuous basis equivalence proves convergence
in the same weighted supremum norm. The group and actual source functions
are unchanged; no coefficient-norm convergence is assumed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller.BersWeighted

open GammaMeasurableBeltrami Surfaces

variable {Γ : Subgroup Deck}

/-- Convergence of every actual point evaluation gives convergence of every
linear coordinate, by the already proved finite-span statement. -/
theorem tendsto_linearFunctional_of_lowerEvaluations
    [FiniteDimensional ℂ (Automorphic Γ)]
    {ι : Type*} {l : Filter ι} {F : ι → Automorphic Γ} {φ : Automorphic Γ}
    (hF : ∀ z : Lower, Tendsto (fun i => lowerEvaluationLinear z (F i)) l
      (𝓝 (lowerEvaluationLinear z φ)))
    (K : Automorphic Γ →ₗ[ℂ] ℂ) :
    Tendsto (fun i => K (F i)) l (𝓝 (K φ)) := by
  have hK := linearFunctional_mem_span_lowerEvaluations K
  induction hK using Submodule.span_induction with
  | mem L hL =>
    obtain ⟨z, rfl⟩ := hL
    exact hF z
  | zero =>
    simpa only [LinearMap.zero_apply] using
      (tendsto_const_nhds (x := (0 : ℂ)))
  | add _ _ _ _ h₁ h₂ =>
    simpa only [LinearMap.add_apply, Pi.add_apply] using h₁.add h₂
  | smul c _ _ hL =>
    simpa only [LinearMap.smul_apply, Pi.smul_apply] using hL.const_smul c

/-- Actual pointwise convergence implies convergence in the original weighted
norm whenever the same automorphic space is finite dimensional. -/
theorem tendsto_of_lowerEvaluations [FiniteDimensional ℂ (Automorphic Γ)]
    {ι : Type*} {l : Filter ι} {F : ι → Automorphic Γ} {φ : Automorphic Γ}
    (hF : ∀ z : Lower, Tendsto (fun i => lowerEvaluationLinear z (F i)) l
      (𝓝 (lowerEvaluationLinear z φ))) :
    Tendsto F l (𝓝 φ) := by
  let e := (Module.finBasis ℂ (Automorphic Γ)).equivFunL
  have hcoords : Tendsto (fun i => e (F i)) l (𝓝 (e φ)) := by
    apply tendsto_pi_nhds.mpr
    intro j
    have hj := tendsto_linearFunctional_of_lowerEvaluations hF
      ((LinearMap.proj j).comp e.toContinuousLinearMap.toLinearMap)
    simpa only [LinearMap.comp_apply, LinearMap.proj_apply,
      ContinuousLinearMap.coe_coe, ContinuousLinearEquiv.coe_coe] using hj
  have hback := e.symm.continuous.continuousAt.tendsto.comp hcoords
  have hfun : e.symm ∘ (fun i => e (F i)) = F := by
    funext i
    exact e.symm_apply_apply (F i)
  rw [hfun, e.symm_apply_apply] at hback
  exact hback

/-- This version evaluates the literal lower-plane functions, including the
same canonical extension used by the native Bers model. -/
theorem tendsto_of_pointwise [FiniteDimensional ℂ (Automorphic Γ)]
    {ι : Type*} {l : Filter ι} {F : ι → Automorphic Γ} {φ : Automorphic Γ}
    (hF : ∀ z ∈ LiZhongQC.lowerHalf,
      Tendsto (fun i => ((F i).toSource : ℂ → ℂ) z) l
        (𝓝 ((φ.toSource : ℂ → ℂ) z))) :
    Tendsto F l (𝓝 φ) := by
  apply tendsto_of_lowerEvaluations
  intro z
  simpa only [lowerEvaluationLinear_apply] using hF z z.property

universe u

/-- The original closed uniformization supplies finite dimension, so this
consumer has no separate finite-dimensional or boundedness premise. -/
theorem tendsto_of_pointwise_of_uniformization
    {X : Type u} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (hΓ : LiZhongQC.IsFuchsian Γ) {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)
    {ι : Type*} {l : Filter ι} {F : ι → Automorphic Γ} {φ : Automorphic Γ}
    (hF : ∀ z ∈ LiZhongQC.lowerHalf,
      Tendsto (fun i => ((F i).toSource : ℂ → ℂ) z) l
        (𝓝 ((φ.toSource : ℂ → ℂ) z))) :
    Tendsto F l (𝓝 φ) := by
  let e := TeichmullerSpace.weightedLinearBersEquiv R hg hgenus
    (canonicalHandleGroupPresentation g) hΓ hp
  let : FiniteDimensional ℂ (Automorphic Γ) :=
    FiniteDimensional.of_injective e.toLinearMap e.injective
  exact tendsto_of_pointwise hF

end LowDimensionalTopology.Geometry.Teichmuller.BersWeighted
