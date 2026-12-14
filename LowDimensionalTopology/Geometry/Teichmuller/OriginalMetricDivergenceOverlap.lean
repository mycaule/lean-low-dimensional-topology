module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalMetricDivergenceFlux
public import Mathlib.Geometry.Manifold.BumpFunction

/-!
# The original local divergence overlap law

A native smooth vector field can have any prescribed value at a point,
using a local bundle extension and a scalar bump function. Testing the
already intrinsic local contractions on these fields gives the actual
covector transformation law for the original divergence coefficients.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Bundle Set Filter Topology
open scoped Manifold ContDiff BigOperators

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces OriginalMetricGreen
universe u
variable {X : Type u} [TopologicalSpace X] (R : ClosedRiemannSurface X)

/-- A native smooth vector field realizes any vector in the same original
tangent fibre. -/
theorem exists_native_smoothVectorField_value (x : X)
    (v : RealSurfaceTangent R.toRiemannSurface x) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isRealManifold
    ∃ V : FormInterior.SmoothVectorField 𝓘(ℝ, ℂ) (M := X), V.toFun x = v := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isRealManifold
  let : T2Space X := R.toRiemannSurface.t2Space
  dsimp only
  let v' : TangentSpace 𝓘(ℝ, ℂ) x := v
  obtain ⟨s, hs, hσ⟩ := FiberBundle.exists_contMDiffOn_extend
    (V := fun y : X => TangentSpace 𝓘(ℝ, ℂ) y) (k := ∞) 𝓘(ℝ, ℂ) ℂ v'
  obtain ⟨b, _, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, ℂ)) x).mem_iff.mp
    (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hs))
  let σ : (y : X) → TangentSpace 𝓘(ℝ, ℂ) y := FiberBundle.extend ℂ v'
  refine ⟨⟨fun y => b y • σ y,
    ContMDiffOn.smul_section_of_tsupport b.contMDiff.contMDiffOn
      isOpen_interior hb (hσ.mono interior_subset)⟩, ?_⟩
  change b x • FiberBundle.extend ℂ v' x = v'
  simp only [SmoothBumpFunction.eq_one, FiberBundle.extend_apply_self, one_smul]

private theorem vectorCoefficient_chart
    (e : OriginalComplexChart R.toRiemannSurface) (x : X)
    (hx : x ∈ e.val.source) (i : Fin 2) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isRealManifold
    ∀ V : FormInterior.SmoothVectorField 𝓘(ℝ, ℂ) (M := X),
      vectorCoefficient R.toRiemannSurface e V (e.val x) i =
        Complex.basisOneI.repr
          (originalChartDifferential R.toRiemannSurface e x (V.toFun x)) i := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isRealManifold
  dsimp only
  intro V
  let F : X → ℂ := fun y => originalChartDifferential R.toRiemannSurface e y (V.toFun y)
  have hpoint : F (e.val.symm (e.val x)) = F x := congrArg F (e.val.left_inv hx)
  have hcoord : vectorCoordinates R.toRiemannSurface e V (e.val x) = F x := by
    unfold vectorCoordinates
    rw [dite_eq_left (e.val.map_source hx),
      SmoothSurfaceEquiv.originalChartDifferentialEquiv_apply]
    exact hpoint
  exact (vectorCoefficient_eq R.toRiemannSurface e V (e.val x) i).trans
    (congrArg (fun z : ℂ => Complex.basisOneI.repr z i) hcoord)

/-- The local formulas give the same covector value on every original
tangent vector at an overlap point. -/
theorem metricTensorDivergenceLocalCoefficient_pairing_overlap
    (g : SmoothSurfaceMetric R.toRiemannSurface) (h : SmoothSymmetricTwoTensor R)
    (e f : OriginalComplexChart R.toRiemannSurface) (x : X)
    (he : x ∈ e.val.source) (hf : x ∈ f.val.source)
    (v : RealSurfaceTangent R.toRiemannSurface x) :
    (∑ i : Fin 2, metricTensorDivergenceLocalCoefficient R g h e i (e.val x) *
      Complex.basisOneI.repr
        (SmoothSurfaceEquiv.originalChartDifferentialEquiv e x he v) i) =
    ∑ i : Fin 2, metricTensorDivergenceLocalCoefficient R g h f i (f.val x) *
      Complex.basisOneI.repr
        (SmoothSurfaceEquiv.originalChartDifferentialEquiv f x hf v) i := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isRealManifold
  obtain ⟨V, hV⟩ := exists_native_smoothVectorField_value R x v
  have hp := localCoefficient_pairing_chart_independent R g h e f V x he hf
  simp only [vectorCoefficient_chart R e x he, vectorCoefficient_chart R f x hf, hV] at hp
  simpa only [SmoothSurfaceEquiv.originalChartDifferentialEquiv_apply] using hp

/-- The exact real Jacobian covector law on an overlap of original complex
charts, for the same arbitrary metric and symmetric tensor. -/
theorem metricTensorDivergenceLocalCoefficient_change_coordinates
    (g : SmoothSurfaceMetric R.toRiemannSurface) (h : SmoothSymmetricTwoTensor R)
    (e f : OriginalComplexChart R.toRiemannSurface) (x : X)
    (he : x ∈ e.val.source) (hf : x ∈ f.val.source) (i : Fin 2) :
    metricTensorDivergenceLocalCoefficient R g h e i (e.val x) =
      ∑ k : Fin 2,
        Complex.basisOneI.repr
          (fderiv ℝ (e.val.symm.trans f.val) (e.val x) (Complex.basisOneI i)) k *
        metricTensorDivergenceLocalCoefficient R g h f k (f.val x) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isRealManifold
  let D := SmoothSurfaceEquiv.originalChartDifferentialEquiv e x he
  let E := SmoothSurfaceEquiv.originalChartDifferentialEquiv f x hf
  have hp := metricTensorDivergenceLocalCoefficient_pairing_overlap R g h e f x he hf
    (D.symm (Complex.basisOneI i))
  have hleft :
      (∑ j : Fin 2, metricTensorDivergenceLocalCoefficient R g h e j (e.val x) *
        Complex.basisOneI.repr (D (D.symm (Complex.basisOneI i))) j) =
      metricTensorDivergenceLocalCoefficient R g h e i (e.val x) := by
    rw [D.apply_symm_apply, Complex.basisOneI.repr_self i]
    simp only [Finsupp.single_apply, mul_ite, mul_one, mul_zero]
    exact Fintype.sum_ite_eq i
      (fun j : Fin 2 => metricTensorDivergenceLocalCoefficient R g h e j (e.val x))
  rw [hleft] at hp
  have htrans :
      fderiv ℝ (e.val.symm.trans f.val) (e.val x) (Complex.basisOneI i) =
        E (D.symm (Complex.basisOneI i)) := by
    have ht := (SmoothSurfaceEquiv.refl R.toRiemannSurface).chartDifferential_intertwines
      e f x he hf (D.symm (Complex.basisOneI i))
    rw [surfaceDifferential_refl_apply] at ht
    change fderiv ℝ (e.val.symm.trans f.val) (e.val x)
      (D (D.symm (Complex.basisOneI i))) = E (D.symm (Complex.basisOneI i)) at ht
    simpa only [D.apply_symm_apply] using ht
  rw [htrans]
  exact hp.trans (Finset.sum_congr rfl fun k _ => mul_comm _ _)

end LowDimensionalTopology.Geometry.Teichmuller
