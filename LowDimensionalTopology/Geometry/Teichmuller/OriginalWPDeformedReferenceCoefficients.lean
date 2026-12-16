module

public import LowDimensionalTopology.Geometry.Teichmuller.WPReferenceCoefficientFormula
import all LowDimensionalTopology.Geometry.Teichmuller.WPReferenceCoefficientFormula

public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonLocalCoefficientSmoothnessProof
public import LowDimensionalTopology.Geometry.Teichmuller.DeformedReferenceWPAllPoints
public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonRealCoefficients
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Tactic.Ring

/-!
# The actual native coefficient matrix under inverse reference change

The genuine analytic inverse transports the same original Hermitian tensor.
Its finite coefficient formula transfers local smoothness from the fixed
original surface to the actual deformed reference, without a second input.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane Manifold ContDiff ComplexConjugate

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace

open Surfaces GammaMeasurableBeltrami NormalizedCoefficientTransport

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (hΓ : LiZhongQC.IsFuchsian Γ) (hfree : LiZhongQC.ActsFreely Γ)

local notation "I" => Fin (3 * g - 3)
local notation "E" => I → ℂ
local notation "TI" => 𝓘(ℂ, E)
local notation "C" => canonicalComplexChartedSpace R hg hgenus hΓ hfree hp
local notation "BC" => bersCoordinates R hg hgenus hΓ hfree hp
local notation "H" => nativeWeilPeterssonCore R hp hg hgenus hΓ hfree
local notation "K" => nativeWeilPeterssonCoordinateEquiv R hp hg hgenus hΓ hfree
local notation "chart" => nativeWeilPeterssonCoordinateChart R hp hg hgenus hΓ hfree
local notation "U" => PartialEquiv.target (PartialHomeomorph.toPartialEquiv
  (OpenPartialHomeomorph.toPartialHomeomorph (chart (basePoint R))))
local notation "coeff" => nativeWeilPeterssonLocalCoefficient R hp hg hgenus hΓ hfree

variable (ν : Ball Γ)

local notation "Y" => deformedNativeSurface R hgenus hΓ hp ν
local notation "hY" => deformedNativeSurface_hasGenus R hgenus hΓ hp ν
local notation "hpY" => deformedNativeSurface_uniformization R hgenus hΓ hp ν
local notation "Δ" => deformedGroup hΓ ν
local notation "hΔ" => And.left (deformedGroup_spec hΓ ν)
local notation "hfY" => deformedNativeSurface_actsFreely R hgenus hΓ hp ν
local notation "CY" => canonicalComplexChartedSpace Y hg hY hΔ hfY hpY
local notation "BCY" => bersCoordinates Y hg hY hΔ hfY hpY
local notation "HY" => nativeWeilPeterssonCore Y hpY hg hY hΔ hfY
local notation "KY" => nativeWeilPeterssonCoordinateEquiv Y hpY hg hY hΔ hfY
local notation "chartY" => nativeWeilPeterssonCoordinateChart Y hpY hg hY hΔ hfY
local notation "UY" => PartialEquiv.target (PartialHomeomorph.toPartialEquiv
  (OpenPartialHomeomorph.toPartialHomeomorph (chartY (basePoint Y))))
local notation "coeffY" => nativeWeilPeterssonLocalCoefficient Y hpY hg hY hΔ hfY
local notation "A" => deformedReferenceChangeEquiv R hp hg hgenus hΓ ν
local notation "f" => deformedReferenceWeilPeterssonCoordinateMap R hp hg hgenus hΓ ν
local notation "q" => deformedReferenceWeilPeterssonInverseCoordinateMap R hp hg hgenus hΓ ν

include hfree in
/-- Local smoothness of the fixed original matrix transports to the same
actual deformed reference through its established analytic inverse. -/
theorem nativeWeilPeterssonLocalCoefficientSmoothness_deformedReference :
    ∀ (a : Geometry.Teichmuller.TeichmullerSpace.{0,0} Y) (j k : Fin (3*g-3)),
      ContDiffOn ℝ ∞
        (nativeWeilPeterssonLocalCoefficient Y hpY hg hY hΔ hfY a j k)
        (nativeWeilPeterssonCoordinateChart Y hpY hg hY hΔ hfY a).target := by
  intro a j k
  change ContDiffOn ℝ ∞ (coeffY (basePoint Y) j k) UY
  apply (chartY (basePoint Y)).open_target.contDiffOn_iff.mpr
  intro y hy
  have ha := deformedReferenceWeilPeterssonCoordinateMap_analytic
    R hp hg hgenus hΓ hfree ν
  have hqU := (deformedReferenceWeilPeterssonCoordinateMap_domains
    R hp hg hgenus hΓ hfree ν).2.1
  have hq : ContDiffAt ℝ ∞ q y := (ha.2 y hy).restrictScalars.contDiffAt
  have hdq : ContDiffAt ℝ ∞ (fderiv ℝ q) y := hq.fderiv_right (by simp)
  have hentry (c r : I) :
      ContDiffAt ℝ ∞ (fun x => (fderiv ℝ q x (Pi.single c 1)) r) y := by
    have hv : ContDiffAt ℝ ∞ (fun x => fderiv ℝ q x (Pi.single c 1)) y :=
      hdq.clm_apply contDiffAt_const
    exact contDiffAt_pi.mp hv r
  have hc (c r : I) :
      ContDiffAt ℝ ∞ (fun x => coeff (basePoint R) c r (q x)) y :=
    (((TeichmullerSpace.nativeWeilPeterssonLocalCoefficientSmoothness
      R hp hg hgenus hΓ hfree) (basePoint R) c r).contDiffAt
      ((chart (basePoint R)).open_target.mem_nhds (hqU hy))).comp y hq
  have hsum : ContDiffAt ℝ ∞
      (fun x => ∑ c, ∑ r, (fderiv ℝ q x (Pi.single j 1)) c *
        conj ((fderiv ℝ q x (Pi.single k 1)) r) * coeff (basePoint R) c r (q x)) y := by
    exact ContDiffAt.sum fun c _ => ContDiffAt.sum fun r _ =>
      ((hentry j c).mul (Complex.conjCLE.contDiff.comp_contDiffAt y (hentry k r))).mul (hc c r)
  apply hsum.congr_of_eventuallyEq
  filter_upwards [(chartY (basePoint Y)).open_target.mem_nhds hy] with x hx
  exact nativeWeilPeterssonDeformedCoefficient_eq_inverse_reference_sum
    R hp hg hgenus hΓ hfree ν x hx j k

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
