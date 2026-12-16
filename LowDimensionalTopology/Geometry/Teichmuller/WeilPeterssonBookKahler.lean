module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalQuasiconformalSmoothing
public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonLocalCoefficientSmoothnessProof
public import LowDimensionalTopology.Geometry.Teichmuller.DeformedReferenceHarmonicNaturalityProof
public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonCoordinateClosedness
public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonSmoothRealMetric

/-!
# The book's Kähler definition for the same original native WP family

The actual positive smooth metric and actual smooth fundamental form retain
their original Hermitian value. Closedness is expressed in their actual full
Bers chart, including the genuine tangent-bundle coordinate identity.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Bundle Set
open scoped UpperHalfPlane Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
open Surfaces GammaMeasurableBeltrami NormalizedCoefficientTransport

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (hΓ : LiZhongQC.IsFuchsian Γ) (hfree : LiZhongQC.ActsFreely Γ)

local notation "E" => Fin (3*g-3) → ℂ
local notation "TI" => 𝓘(ℂ, E)
local notation "RI" => 𝓘(ℝ, E)
local notation "C" => canonicalComplexChartedSpace R hg hgenus hΓ hfree hp
local notation "BC" => bersCoordinates R hg hgenus hΓ hfree hp
local notation "H" => nativeWeilPeterssonCore R hp hg hgenus hΓ hfree
local notation "coeff" => nativeWeilPeterssonLocalCoefficient R hp hg hgenus hΓ hfree
local notation "chart" => nativeWeilPeterssonCoordinateChart R hp hg hgenus hΓ hfree
local notation "realify" => nativeRealComplexTangentEquiv R hp hg hgenus hΓ hfree
local notation "coord" => nativeWeilPeterssonCoordinateEquiv R hp hg hgenus hΓ hfree
local notation "realCoord" => nativeWeilPeterssonRealTangentCoordinateEquiv R hp hg hgenus hΓ hfree
local notation "realBilin" => nativeWeilPeterssonRealBilinForm R hp hg hgenus hΓ hfree
local notation "originalForm" => nativeWeilPeterssonFundamentalForm R hp hg hgenus hΓ hfree
local notation "metric" => nativeWeilPeterssonSmoothRealMetric R hp hg hgenus hΓ hfree
local notation "form" => nativeWeilPeterssonSmoothFundamentalForm R hp hg hgenus hΓ hfree
local notation "coordinates" => nativeWeilPeterssonFundamentalRealCoordinateForm R hp hg hgenus hΓ hfree

/-- The book's criterion for this specific original C-infinity Hermitian WP
family: its actual positive smooth real metric has the original value, its
same smooth form is g(J·,·)=-2 Im h, and that form is closed in its actual
global Bers coordinates. J is multiplication by i under actual realification. -/
def NativeWeilPeterssonIsBookKahler
    : Prop :=
  letI := C
  letI : IsManifold RI ω (TeichmullerSpace.{0,0} R) := Topology.IsOpenEmbedding.isManifold_singleton
    (I := RI) (n := ω)
    (canonicalBersCoordinates_isOpenEmbedding R hg hgenus hΓ hfree hp)
  IsManifold TI ω (TeichmullerSpace.{0,0} R) ∧
  (∀ (a : TeichmullerSpace.{0,0} R) (v w : TangentSpace TI a),
    (starRingEnd ℂ) ((H a).inner w v) = (H a).inner v w) ∧
  (∀ (a : TeichmullerSpace.{0,0} R) (v : TangentSpace RI a), v ≠ 0 →
    0 < (metric).inner a v v) ∧
  (∀ (a : TeichmullerSpace.{0,0} R) (j k : Fin (3*g-3)),
    ContDiffOn ℝ ∞ (coeff a j k) (chart a).target) ∧
  (∀ (a : TeichmullerSpace.{0,0} R) (v : TangentSpace RI a),
    realCoord a ((realify a).symm (Complex.I • realify a v)) =
      Complex.I • realCoord a v) ∧
  (∀ (a : TeichmullerSpace.{0,0} R) (v w : TangentSpace RI a),
    (metric).inner a v w =
        2 * ((H a).inner (realify a w) (realify a v)).re ∧
      form a ![v,w] =
        -2 * ((H a).inner (realify a w) (realify a v)).im ∧
      form a ![v,w] = (metric).inner a
        ((realify a).symm (Complex.I • realify a v)) w) ∧
  (∀ q : TeichmullerSpace.{0,0} R,
    (form q).compContinuousLinearMap
        ((trivializationAt E (TangentSpace RI) (basePoint R)).symmL ℝ q) =
      coordinates (basePoint R) (BC q)) ∧
  ∀ t ∈ (chart (basePoint R)).target,
    extDerivWithin (coordinates (basePoint R))
      (chart (basePoint R)).target t = 0

/-- The same original WP Hermitian metric satisfies the book's Kähler
criterion. Reference naturality is supplied by its proved QC construction. -/
theorem nativeWeilPeterssonIsBookKahler_of_harmonicVariation :
    NativeWeilPeterssonIsBookKahler R hp hg hgenus hΓ hfree := by
  let := C
  let : IsManifold RI ω (TeichmullerSpace.{0,0} R) := Topology.IsOpenEmbedding.isManifold_singleton
    (I := RI) (n := ω)
    (canonicalBersCoordinates_isOpenEmbedding R hg hgenus hΓ hfree hp)
  have hm (a : TeichmullerSpace.{0,0} R) (v w : TangentSpace RI a) :
      (metric).inner a v w =
        realBilin a (realify a v) (realify a w) :=
    nativeWeilPeterssonRealTangentForm_apply R hp hg hgenus hΓ hfree a v w
  have hf (a : TeichmullerSpace.{0,0} R) (v : Fin 2 → TangentSpace RI a) :
      form a v = originalForm a (fun i => realify a (v i)) :=
    nativeWeilPeterssonSmoothFundamentalForm_apply R hp hg hgenus hΓ hfree a v
  refine ⟨canonicalComplex_isManifold R hg hgenus hΓ hfree hp,
    ?_, ?_, (TeichmullerSpace.nativeWeilPeterssonLocalCoefficientSmoothness R hp hg hgenus hΓ hfree), ?_, ?_, ?_, ?_⟩
  · exact fun a v w => (H a).conj_inner_symm v w
  · exact fun a v hv => (metric).pos a v hv
  · intro a v
    change coord a
        (realify a ((realify a).symm (Complex.I • realify a v))) =
      Complex.I • coord a (realify a v)
    exact (congrArg (coord a)
      ((realify a).apply_symm_apply _)).trans
        (map_smul (coord a) Complex.I (realify a v))
  · intro a v w
    refine ⟨nativeWeilPeterssonSmoothRealMetric_inner
      R hp hg hgenus hΓ hfree a v w, ?_, ?_⟩
    · exact (hf a ![v,w]).trans
        (nativeWeilPeterssonFundamentalForm_apply R hp hg hgenus hΓ hfree a
          (fun i => realify a (![v,w] i)))
    · have hvec : (fun i => realify a (![v,w] i)) =
          ![realify a v, realify a w] := by
        funext i
        fin_cases i <;> rfl
      calc
        form a ![v,w] =
            originalForm a ![realify a v, realify a w] :=
          (hf a ![v,w]).trans (congrArg (originalForm a) hvec)
        _ = realBilin a (Complex.I • realify a v) (realify a w) :=
          nativeWeilPeterssonFundamentalForm_eq_realBilinForm
            R hp hg hgenus hΓ hfree a (realify a v) (realify a w)
        _ = (metric).inner a
            ((realify a).symm (Complex.I • realify a v)) w := by
          exact (congrArg (fun x : TangentSpace TI a =>
            realBilin a x (realify a w))
              ((realify a).apply_symm_apply _).symm).trans
                (hm a ((realify a).symm (Complex.I • realify a v)) w).symm
  · intro q
    exact nativeWeilPeterssonRealFundamentalForm_coordinates
      R hp hg hgenus hΓ hfree (basePoint R) q
  · exact nativeWeilPeterssonCoordinateForm_closed_of_harmonicVariation
      R hp hg hgenus hΓ hfree

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
