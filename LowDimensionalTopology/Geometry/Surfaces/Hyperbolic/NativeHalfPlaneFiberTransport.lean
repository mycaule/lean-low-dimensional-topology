/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.NativeHalfPlaneFiberGerms

/-! A single actual native covering square supplies matrix transport for
all original lifts, by genuine deck matrices on both sides. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane MatrixGroups
namespace LowDimensionalTopology.Geometry.Surfaces

variable {I : Type} {X : I → Type} [∀ i, TopologicalSpace (X i)]
    {R : ∀ i, RiemannSurface (X i)} (M : ∀ i, HyperbolicSurfaceModel (R i))
    {Y : Type} (p : (Σ i, X i) → Y)

/-- One actual lift square suffices, with every alternate lift supplied
by the unchanged source and target deck groups. -/
theorem NativeHalfPlaneFiberGerm.of_one_lift {x y : Σ i, X i}
    (u₀ : ℍ) (hu₀ : (M x.1).halfPlaneCover u₀ = x.2)
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hv₀ : (M y.1).halfPlaneCover (A • u₀) = y.2)
    (hg : (fun w : ℍ => p ⟨y.1, (M y.1).halfPlaneCover (A • w)⟩) =ᶠ[𝓝 u₀]
      (fun w : ℍ => p ⟨x.1, (M x.1).halfPlaneCover w⟩)) :
    NativeHalfPlaneFiberGerm M p x y := by
  intro u hu v hv
  obtain ⟨D, hD⟩ := ((M x.1).halfPlaneCover_eq_iff_exists_deck u u₀).mp (hu.trans hu₀.symm)
  obtain ⟨E, hE⟩ := ((M y.1).halfPlaneCover_eq_iff_exists_deck (A • u₀) v).mp (hv₀.trans hv.symm)
  change D.val • u = u₀ at hD
  change E.val • (A • u₀) = v at hE
  refine ⟨E.val * A * D.val, ?_, ?_⟩
  · rw [mul_smul, mul_smul, hD]
    exact hE
  · have hcont : Tendsto (fun t : ℍ => D.val • t) (𝓝 u) (𝓝 u₀) := by
      rw [← hD]
      exact (continuous_const_smul D.val).continuousAt
    filter_upwards [hcont.eventually hg] with t ht
    rw [mul_smul, mul_smul,
      ((M y.1).mem_halfPlaneDeckGroup E.val).mp E.property]
    exact ht.trans (congrArg (fun z => p ⟨x.1, z⟩)
      (((M x.1).mem_halfPlaneDeckGroup D.val).mp D.property t))

/-- The original matrix square is reversible on its actual open germ. -/
theorem NativeHalfPlaneFiberGerm.symm {x y : Σ i, X i}
    (hxy : NativeHalfPlaneFiberGerm M p x y) : NativeHalfPlaneFiberGerm M p y x := by
  intro u hu v hv
  obtain ⟨A, hA, hg⟩ := hxy v hv u hu
  have hi : A⁻¹ • u = v := by rw [← hA, inv_smul_smul]
  refine ⟨A⁻¹, hi, ?_⟩
  have hc : Tendsto (fun w : ℍ => A⁻¹ • w) (𝓝 u) (𝓝 v) := by
    rw [← hi]
    exact (continuous_const_smul A⁻¹).continuousAt
  filter_upwards [hc.eventually hg] with w hw
  simpa only [smul_inv_smul] using hw.symm

/-- The actual off-axis covering square and original quotient face
identity give native transport on an entire neighborhood of the seam. -/
theorem nativeHalfPlaneFiberGerm_eventually_of_covering_square
    (a b : I) (F : X a → X b) (u₀ : ℍ)
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hsquare : (fun w : ℍ => F ((M a).halfPlaneCover w)) =ᶠ[𝓝 u₀]
      (fun w : ℍ => (M b).halfPlaneCover (A • w)))
    (hstep : (fun z : X a => p ⟨b, F z⟩) =ᶠ[𝓝 ((M a).halfPlaneCover u₀)]
      (fun z : X a => p ⟨a, z⟩)) :
    ∀ᶠ z in 𝓝 ((M a).halfPlaneCover u₀),
      NativeHalfPlaneFiberGerm M p ⟨a, z⟩ ⟨b, F z⟩ := by
  have hproj : (fun w : ℍ => p ⟨b, (M b).halfPlaneCover (A • w)⟩) =ᶠ[𝓝 u₀]
      (fun w : ℍ => p ⟨a, (M a).halfPlaneCover w⟩) := by
    filter_upwards [hsquare,
      (M a).halfPlaneCover_covering.continuous.continuousAt.eventually hstep] with w hw hs
    exact (congrArg (fun z => p ⟨b, z⟩) hw.symm).trans hs
  apply (OAI.Yamabe.Manifolds.LocalHomeomorphismAt.eventually_iff
    ((M a).halfPlaneCover_covering.isLocalHomeomorph u₀)).mpr
  filter_upwards [hsquare, hproj.eventually_nhds] with w hw hg
  exact NativeHalfPlaneFiberGerm.of_one_lift M p w rfl A hw.symm hg

end LowDimensionalTopology.Geometry.Surfaces
