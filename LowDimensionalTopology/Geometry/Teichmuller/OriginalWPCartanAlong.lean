module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalWPCartanFlowCalculus
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalWPCartanNativeCoordinates
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalWeilPeterssonFormLieDerivative
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Geometry.Manifold.VectorField.LieBracket

/-!
# Cartan's identity along the given original WP flow

The proof differentiates the actual pullback in the existing real Bers chart.
The coordinate exterior derivative and native Lie bracket then give the two
identities for the original form, without additional flow or invariance inputs.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
open Surfaces GammaMeasurableBeltrami

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (hΓ : LiZhongQC.IsFuchsian Γ) (hfree : LiZhongQC.ActsFreely Γ)

local notation "T" => TeichmullerSpace R
local notation "E" => Fin (3*g-3) → ℂ
local notation "RI" => 𝓘(ℝ, E)
local notation "C" => canonicalComplexChartedSpace R hg hgenus
  hΓ hfree hp
local notation "c" => nativeWeilPeterssonCoordinateChart
  R hp hg hgenus hΓ hfree (basePoint R)
local notation "D" => nativeWeilPeterssonRealTangentCoordinateEquiv
  R hp hg hgenus hΓ hfree
local notation "Ω" => nativeWeilPeterssonFundamentalRealCoordinateForm
  R hp hg hgenus hΓ hfree (basePoint R)
local notation "Ψ" => nativeWeilPeterssonFormFlowCoordinates
  R hp hg hgenus hΓ hfree
local notation "Along" => nativeWeilPeterssonFormLieDerivativeAlong
  R hp hg hgenus hΓ hfree
local notation "ωWP" => nativeWeilPeterssonRealFundamentalForm
  R hp hg hgenus hΓ hfree
local notation "realManifold" => Topology.IsOpenEmbedding.isManifold_singleton
  (I := RI) (n := ω)
  (canonicalBersCoordinates_isOpenEmbedding R hg hgenus
    hΓ hfree hp)

/-- Both original Cartan identities hold for every given actual smooth flow
of the supplied native field on the smooth native WP manifold. -/
theorem originalWeilPeterssonFormCartanAlong
    (V : TopologicalSpace.Opens T) (ε : ℝ) (hε : 0 < ε) (Φ : ℝ → T → T)
    (W Y Z : letI := C
      letI : IsManifold RI ω T := realManifold
      FormInterior.SmoothVectorField RI (M := T))
    (hzero : ∀ r ∈ V, Φ 0 r = r)
    (hflow : ∀ s ∈ Ioo (-ε) ε, ∀ t ∈ Ioo (-ε) ε,
      ∀ r ∈ V, s+t ∈ Ioo (-ε) ε → Φ t r ∈ V → Φ (s+t) r = Φ s (Φ t r))
    (hΦ : letI := C
      letI : IsManifold RI ω T := realManifold
      ContMDiffOn (𝓘(ℝ).prod RI) RI ∞
        (fun z : ℝ × T => Φ z.1 z.2) (Ioo (-ε) ε ×ˢ (V : Set T)))
    (hgen : letI := C
      letI : IsManifold RI ω T := realManifold
      ∀ t ∈ Ioo (-ε) ε, ∀ r ∈ V,
        mfderiv 𝓘(ℝ) RI (fun s : ℝ => Φ s r) t
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1) = W (Φ t r)) :
    let := C
    let : IsManifold RI ω T := realManifold
    let Lie := fun (q : T) (hq : q ∈ V) =>
      Along q V hq ε hε Φ W hzero hflow hΦ hgen
    let ξ := fun z : E => D ((c).symm z) (W ((c).symm z))
    let η := fun z : E => (Ω z).curryLeft (ξ z)
    (∀ (q : T) (hq : q ∈ V) (a b : TangentSpace RI q),
      Lie q hq ![a,b] =
        extDerivWithin η (c).target (c q) ![D q a,D q b] +
        extDerivWithin Ω (c).target (c q) ![D q (W q),D q a,D q b]) ∧
    (∀ (q : T) (hq : q ∈ V),
      Lie q hq ![Y q,Z q] =
        mvfderiv RI (fun r => ωWP r ![Y r,Z r]) q (W q) -
          ωWP q ![VectorField.mlieBracket RI W Y q,Z q] -
          ωWP q ![Y q,VectorField.mlieBracket RI W Z q]) := by
  let := C
  let : IsManifold RI ω T := realManifold
  let ξ : E → E := fun z => D ((c).symm z) (W ((c).symm z))
  let υ : E → E := fun z => D ((c).symm z) (Y ((c).symm z))
  let ζ : E → E := fun z => D ((c).symm z) (Z ((c).symm z))
  have htime : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε,hε⟩
  have hleft (q : T) : (c).symm (c q) = q := (c).left_inv (mem_chart_source E q)
  have hξvalue (q : T) : ξ (c q) = D q (W q) :=
    congrArg (fun r : T => D r (W r)) (hleft q)
  have hυvalue (q : T) : υ (c q) = D q (Y q) :=
    congrArg (fun r : T => D r (Y r)) (hleft q)
  have hζvalue (q : T) : ζ (c q) = D q (Z q) :=
    congrArg (fun r : T => D r (Z r)) (hleft q)
  have htarget (q : T) : c q ∈ (c).target := (c).map_source (mem_chart_source E q)
  have hchart (r : T) : ContMDiffAt RI RI ∞ c r := by
    change ContMDiffAt RI RI ∞ (extChartAt RI (basePoint R)) r
    exact contMDiffAt_extChartAt' (mem_chart_source E r)
  have hinv (q : T) : ContMDiffAt RI RI ∞ (c).symm (c q) := by
    have h := contMDiffOn_chart_symm (I := RI) (n := ∞) (x := basePoint R)
    change ContMDiffOn RI RI ∞ (c).symm (c).target at h
    exact h.contMDiffAt ((c).open_target.mem_nhds (htarget q))
  have hΦat (q : T) (hq : q ∈ V) :
      ContMDiffAt (𝓘(ℝ).prod RI) RI ∞ (fun z : ℝ × T => Φ z.1 z.2) (0,q) :=
    hΦ.contMDiffAt ((isOpen_Ioo.prod V.isOpen).mem_nhds ⟨htime,hq⟩)
  have hjoint (q : T) (hq : q ∈ V) :
      ContDiffAt ℝ ∞ (Function.uncurry (Ψ Φ)) (0,c q) := by
    have hback : ContMDiffAt (𝓘(ℝ).prod RI) (𝓘(ℝ).prod RI) ∞
        (fun z : ℝ × E => (z.1,(c).symm z.2)) (0,c q) :=
      contMDiffAt_id.prodMap (hinv q)
    have hΦq : ContMDiffAt (𝓘(ℝ).prod RI) RI ∞
        (fun z : ℝ × T => Φ z.1 z.2) (0,(c).symm (c q)) := by
      rw [hleft q]
      exact hΦat q hq
    have h := (hchart (Φ 0 ((c).symm (c q)))).comp (0,c q)
      (hΦq.comp (0,c q) hback)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    simpa only [Function.comp_def, Function.uncurry_def,
      nativeWeilPeterssonFormFlowCoordinates] using h.contDiffAt
  have hnearV (q : T) (hq : q ∈ V) : ∀ᶠ z in 𝓝 (c q), (c).symm z ∈ V := by
    have hV : (V : Set T) ∈ 𝓝 ((c).symm (c q)) := by
      rw [hleft q]
      exact V.isOpen.mem_nhds hq
    exact (hinv q).continuousAt.eventually hV
  have hzeroCoords (q : T) (hq : q ∈ V) :
      (fun z => Ψ Φ 0 z) =ᶠ[𝓝 (c q)] id := by
    filter_upwards [(c).open_target.mem_nhds (htarget q), hnearV q hq] with z hz hVz
    dsimp only [nativeWeilPeterssonFormFlowCoordinates, id_eq]
    rw [hzero ((c).symm z) hVz, (c).right_inv hz]
  have hgenCoords (q : T) (hq : q ∈ V) :
      ∀ᶠ z in 𝓝 (c q), HasDerivAt (fun t => Ψ Φ t z) (ξ z) 0 := by
    filter_upwards [hnearV q hq] with z hz
    let r := (c).symm z
    have hcurve : ContMDiffAt 𝓘(ℝ) RI ∞ (fun t => Φ t r) 0 :=
      (hΦat r hz).comp 0 (contMDiffAt_id.prodMk contMDiffAt_const)
    have hcoord : ContDiffAt ℝ ∞ (fun t => c (Φ t r)) 0 :=
      ((hchart (Φ 0 r)).comp 0 hcurve).contDiffAt
    have hD (s : T) (v : TangentSpace RI s) : mvfderiv RI c s v = D s v :=
      (nativeWeilPeterssonRealTangentCoordinateEquiv_apply
        R hp hg hgenus hΓ hfree s v).symm
    have h := mvfderiv_comp_apply (I := RI) (I' := 𝓘(ℝ))
      (f := fun t => Φ t r) (g := c) (0 : ℝ)
      ((hchart (Φ 0 r)).mdifferentiableAt (by simp))
      (hcurve.mdifferentiableAt (by simp))
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1)
    rw [hD, hgen 0 htime r hz, hzero r hz] at h
    have hder : deriv (fun t => c (Φ t r)) 0 = ξ z := by
      simpa only [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
        fderiv_apply_one_eq_deriv, Function.comp_def, ξ, r] using h
    exact hcoord.differentiableAt (by simp) |>.hasDerivAt.congr_deriv hder
  have hΩ (q : T) : DifferentiableAt ℝ Ω (c q) :=
    ((contDiffOn_nativeWeilPeterssonFundamentalRealCoordinateForm_of_localSmoothness
      R hp hg hgenus hΓ hfree (basePoint R)).contDiffAt
        ((c).open_target.mem_nhds (htarget q))).differentiableAt (by simp)
  have hξ (q : T) : DifferentiableAt ℝ ξ (c q) :=
    ((nativeWP_vectorFieldCoordinates_contDiffOn R hp hg hgenus hΓ hfree W).contDiffAt
      ((c).open_target.mem_nhds (htarget q))).differentiableAt (by simp)
  have hexp (q : T) (hq : q ∈ V) (a b : TangentSpace RI q) :
      Along q V hq ε hε Φ W hzero hflow hΦ hgen ![a,b] =
        (fderiv ℝ Ω (c q) (ξ (c q))) ![D q a,D q b] +
          Ω (c q) ![fderiv ℝ ξ (c q) (D q a),D q b] +
          Ω (c q) ![D q a,fderiv ℝ ξ (c q) (D q b)] := by
    have h := OriginalWPCartanCalculus.deriv_pullback_twoForm_apply
      (hjoint q hq) (hΩ q) (hzeroCoords q hq) (hgenCoords q hq) (D q a) (D q b)
    change
      (deriv (fun t => (Ω (Ψ Φ t (c q))).compContinuousLinearMap
        (fderiv ℝ (Ψ Φ t) (c q))) 0) (fun i => D q (![a,b] i)) = _
    have hvec : (fun i => D q (![a,b] i)) = ![D q a,D q b] := by
      funext i
      fin_cases i <;> rfl
    rw [hvec]
    exact h
  constructor
  · intro q hq a b
    rw [hexp q hq a b]
    have hη : extDerivWithin (fun z => (Ω z).curryLeft (ξ z)) (c).target (c q) =
        extDeriv (fun z => (Ω z).curryLeft (ξ z)) (c q) := by
      simp only [extDerivWithin, extDeriv,
        fderivWithin_of_isOpen (c).open_target (htarget q)]
    have hdΩ : extDerivWithin Ω (c).target (c q) = extDeriv Ω (c q) := by
      simp only [extDerivWithin, extDeriv,
        fderivWithin_of_isOpen (c).open_target (htarget q)]
    rw [hη, hdΩ]
    have h := OriginalWPCartanCalculus.cartan_twoForm_apply (hΩ q) (hξ q) (D q a) (D q b)
    simpa only [hξvalue q] using h.symm
  · intro q hq
    rw [hexp q hq (Y q) (Z q),
      nativeWP_form_evaluation_mvfderiv_coordinates R hp hg hgenus hΓ hfree,
      nativeWP_form_apply_coordinates R hp hg hgenus hΓ hfree,
      nativeWP_form_apply_coordinates R hp hg hgenus hΓ hfree,
      nativeWP_lieBracket_coordinates R hp hg hgenus hΓ hfree,
      nativeWP_lieBracket_coordinates R hp hg hgenus hΓ hfree]
    have hυ : DifferentiableAt ℝ υ (c q) :=
      ((nativeWP_vectorFieldCoordinates_contDiffOn R hp hg hgenus hΓ hfree Y).contDiffAt
        ((c).open_target.mem_nhds (htarget q))).differentiableAt (by simp)
    have hζ : DifferentiableAt ℝ ζ (c q) :=
      ((nativeWP_vectorFieldCoordinates_contDiffOn R hp hg hgenus hΓ hfree Z).contDiffAt
        ((c).open_target.mem_nhds (htarget q))).differentiableAt (by simp)
    have h := OriginalWPCartanCalculus.evaluation_twoForm_apply
      (W := ξ) (hΩ q) hυ hζ
    simpa only [hξvalue q, hυvalue q, hζvalue q] using h

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
