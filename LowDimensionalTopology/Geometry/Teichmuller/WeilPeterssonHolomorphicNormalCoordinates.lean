module

public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonSmoothForm
public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonSmoothRealMetric
public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonChristoffelTorsion
public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticHermitianDerivative

/-!
# Holomorphic normal coordinates for the original WP metric

At each point of the actual Bers target, the positive Hermitian matrix is
normalized by an invertible complex frame. Closedness makes the raised
first derivative symmetric, so its quadratic correction is holomorphic
and cancels the whole real first derivative of the transported metric.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter Topology
open scoped UpperHalfPlane Manifold ContDiff ComplexConjugate ComplexOrder

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
open Surfaces GammaMeasurableBeltrami HolomorphicNormalCoordinates

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (hΓ : LiZhongQC.IsFuchsian Γ) (hfree : LiZhongQC.ActsFreely Γ)

local notation "I" => Fin (3*g-3)
local notation "E" => I → ℂ
local notation "TI" => 𝓘(ℂ, E)
local notation "C" => canonicalComplexChartedSpace R hg hgenus
  hΓ hfree hp
local notation "chart" => nativeWeilPeterssonCoordinateChart R hp hg hgenus hΓ hfree
local notation "K" => nativeWeilPeterssonCoordinateEquiv R hp hg hgenus hΓ hfree
local notation "H" => nativeWeilPeterssonCore R hp hg hgenus hΓ hfree
local notation "coeff" => nativeWeilPeterssonLocalCoefficient R hp hg hgenus hΓ hfree
local notation "M" => nativeWeilPeterssonCoefficientMatrix R hp hg hgenus hΓ hfree

/-- The complex finite pairing evaluates the unchanged original WP Core
on the actual inverse Bers differential. -/
theorem nativeWeilPeterssonComplexCoordinatePairing_eq_sum
    (a : TeichmullerSpace.{0,0} R) (v w t : E) :
    letI := C
    let q := (chart a).symm t
    (H q).inner ((K q).symm w) ((K q).symm v) = pairing (M a t) v w := by
  classical
  let := C
  let q := (chart a).symm t
  let c := H q
  let L := K q
  let : InnerProductSpace.Core ℂ (TangentSpace TI q) := c
  have hleft (s : Finset I) (f : I → TangentSpace TI q) (y : TangentSpace TI q) :
      c.inner (∑ i ∈ s, f i) y = ∑ i ∈ s, c.inner (f i) y := by
    let A : TangentSpace TI q →+ ℂ :=
      { toFun := fun x => c.inner x y
        map_zero' := InnerProductSpace.Core.inner_zero_left y
        map_add' := fun x z => c.add_left x z y }
    exact map_sum A f s
  have hright (s : Finset I) (f : I → TangentSpace TI q) (x : TangentSpace TI q) :
      c.inner x (∑ i ∈ s, f i) = ∑ i ∈ s, c.inner x (f i) := by
    calc
      c.inner x (∑ i ∈ s, f i) = conj (c.inner (∑ i ∈ s, f i) x) :=
        (c.conj_inner_symm x _).symm
      _ = conj (∑ i ∈ s, c.inner (f i) x) := congrArg conj (hleft s f x)
      _ = ∑ i ∈ s, c.inner x (f i) := by
        rw [map_sum]
        exact Finset.sum_congr rfl (fun i _ => c.conj_inner_symm x (f i))
  have hdecomp (z : E) : L.symm z = ∑ j, z j • L.symm (Pi.single j 1) := by
    calc
      L.symm z = L.symm (∑ j, z j • Pi.single j 1) := congrArg L.symm (pi_eq_sum_univ' z)
      _ = ∑ j, z j • L.symm (Pi.single j 1) := by simp only [map_sum, map_smul]
  change c.inner (L.symm w) (L.symm v) =
    ∑ j, ∑ k, v j * conj (w k) * c.inner
      (L.symm (Pi.single k 1)) (L.symm (Pi.single j 1))
  rw [hdecomp w, hdecomp v, hright]
  apply Finset.sum_congr rfl
  intro j _
  rw [hleft]
  apply Finset.sum_congr rfl
  intro k _
  rw [c.smul_left, InnerProductSpace.Core.inner_smul_right]
  ring

/-- Smoothness and closedness imply the exact original holomorphic
normal-coordinate proposition, including the factor two and zero real
first derivative of the actual transported native metric. -/
theorem weilPeterssonHolomorphicNormalCoordinates :
    letI := C
    let U := (chart (basePoint R)).target
    let coefficient (χ : OpenPartialHomeomorph E E) (x : E) (j k : I) : ℂ :=
      let q := (chart (basePoint R)).symm (χ x)
      let L := K q
      let A := fderiv ℂ (χ : E → E) x
      (H q).inner (L.symm (A (Pi.single k 1))) (L.symm (A (Pi.single j 1)))
    ∀ t ∈ U, ∃ χ : OpenPartialHomeomorph E E,
      0 ∈ χ.source ∧ χ 0 = t ∧ χ.target ⊆ U ∧
      DifferentiableOn ℂ (χ : E → E) χ.source ∧
      DifferentiableOn ℂ (χ.symm : E → E) χ.target ∧
      ∀ j k : I,
        2 * coefficient χ 0 j k = (if j = k then 1 else 0) ∧
        HasFDerivAt (fun x : E => 2 * coefficient χ x j k) (0 : E →L[ℝ] ℂ) 0 := by
  classical
  let := C
  dsimp only
  intro t ht
  let a := basePoint R
  let N := M a
  let D (j k : I) := fderiv ℝ (fun x => N x j k) t
  let Γc (r j l : I) := nativeWeilPeterssonChristoffelExpression
    R hp hg hgenus hΓ hfree a r j l t
  let B := connectionBilinear Γc
  have hN : (N t).PosDef :=
    nativeWeilPeterssonCoefficientMatrix_posDef R hp hg hgenus hΓ hfree a t
  have hdiff (j k : I) : DifferentiableAt ℝ (fun x => N x j k) t :=
    ((nativeWeilPeterssonLocalCoefficientSmoothness R hp hg hgenus hΓ hfree a j k).contDiffAt
      ((chart a).open_target.mem_nhds ht)).differentiableAt (by simp)
  have hD (j k : I) (w : E) : D k j w = conj (D j k w) := by
    have hfun : (fun x => conj (coeff a j k x)) = coeff a k j :=
      funext (nativeWeilPeterssonLocalCoefficient_conj
        R hp hg hgenus hΓ hfree a j k)
    change fderiv ℝ (coeff a k j) t w = conj (fderiv ℝ (coeff a j k) t w)
    rw [← hfun]
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] using
      congrArg (fun L : E →L[ℝ] ℂ => L w)
        (Complex.conjCLE.comp_fderiv (f := coeff a j k) (x := t))
  have hcontract (j l k : I) :
      (∑ r, Γc r j l * N t r k) = holSlot (D j k) l :=
    nativeWeilPeterssonChristoffelExpression_contract
      R hp hg hgenus hΓ hfree a j l k t
  have hΓsymm (r j l : I) : Γc r j l = Γc r l j := by
    dsimp only [Γc, nativeWeilPeterssonChristoffelExpression]
    apply Finset.sum_congr rfl
    intro q _
    rw [nativeWeilPeterssonCoefficientDz_symm_of_closed
      R hp hg hgenus hΓ hfree t ht
      (nativeWeilPeterssonCoordinateForm_closed_of_harmonicVariation
        R hp hg hgenus hΓ hfree t ht) j l q]
  have hB (u v : E) : B u v = B v u := connectionBilinear_symm Γc hΓsymm u v
  have hcompat (w u v : E) :
      (∑ j, ∑ k, u j * conj (v k) * fderiv ℝ (fun x => N x j k) t w) =
        pairing (N t) (B w u) v + pairing (N t) u (B w v) :=
    connectionBilinear_metricCompatible (N t) hN.isHermitian D hD Γc hcontract w u v
  obtain ⟨L, hL⟩ := exists_normalizingFrame (N t) hN
  obtain ⟨χ, hχ, hzero, hcenter, htarget, hhol, hinv⟩ :=
    quadraticMap_localBiholomorph t B hB L (chart a).open_target ht
  refine ⟨χ, hzero, hcenter, htarget, hhol, hinv, ?_⟩
  intro j k
  simp_rw [nativeWeilPeterssonComplexCoordinatePairing_eq_sum
    R hp hg hgenus hΓ hfree (basePoint R), hχ]
  constructor
  · simpa only [N, a, quadraticMap_zero,
      (quadraticMap_hasFDerivAt_zero t B hB L).fderiv,
      ContinuousLinearEquiv.coe_coe] using hL j k
  · have hzeroDerivative : (2 : ℂ) • (0 : E →L[ℝ] ℂ) = 0 := by
      ext w
      change (2 : ℂ) * 0 = 0
      exact mul_zero _
    simpa only [N, a, hzeroDerivative] using
      (quadraticMap_pairing_hasFDerivAt_zero N t hdiff B hB L hcompat
        (Pi.single j 1) (Pi.single k 1)).const_mul (2 : ℂ)

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
