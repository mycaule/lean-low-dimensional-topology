/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNNativeInverseFunction
public import LowDimensionalTopology.Geometry.Teichmuller.FNCoordinateDifferentialRank
public import LowDimensionalTopology.Geometry.Teichmuller.NativeWeilPeterssonNondegenerate
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNCoefficientTwistDuality

/-! The same physical twisting curves and their original WP length duality
give the full rank of the original FN differential. Forward analyticity and
the inverse function theorem then prove the literal native smooth-inverse
obligation, independently of any pre-existing FN inverse regularity. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
open Surfaces Surfaces.HandlePresentation GammaMeasurableBeltrami

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (hΓ : LiZhongQC.IsFuchsian Γ) (hfree : LiZhongQC.ActsFreely Γ)
    (hsmooth : Unproved.Teichmuller.QuasiconformalSmoothing.{0})
    {e : X ≃ₜ PolygonQuotient g}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R hg e)
    (hAlt : ∀ m : MarkedRiemannSurface.{0,0} R,
      Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA m))
    (D₀ : OriginalFNRealization M inc)
    (hU : Unproved.Teichmuller.OriginalFNTwistPhaseAnalytic R hg hgenus hA hAlt D₀)
    (φ : C(nativeFrickeImage hA, Fin (3*g-3) → Circle))
    (Θ : C(nativeFrickeImage hA, Fin (3*g-3) → ℝ))
    (hφ : ∀ (m : MarkedRiemannSurface.{0,0} R)
      (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
      (D : OriginalFNRealization N inc) (_transport : OriginalFNMarkedTransport D₀ m D)
      (j : Fin (3*g-3)),
      φ ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
        ⟨TeichmullerSpace.mk m, rfl⟩⟩ j = D.phase j)
    (hΘ : ∀ j, Circle.exp ∘ (fun t => Θ t j) = fun t => φ t j)
    (hRigid : Unproved.Teichmuller.OriginalFNMarkedCoordinateRigidity
      R hg hgenus hA hAlt D₀ φ Θ)
    (hRealize : Unproved.Teichmuller.OriginalFNMarkedGluingRealization
      R hg hgenus hA hAlt D₀ φ Θ)

local notation "T" => TeichmullerSpace R
local notation "I" => Fin (3*g-3)
local notation "E" => I → ℂ
local notation "F" => (I → ℝ) × (I → ℝ)
local notation "RI" => 𝓘(ℝ, E)
local notation "FI" => 𝓘(ℝ, F)
local notation "C" => canonicalComplexChartedSpace R hg hgenus
  (canonicalHandleGroupPresentation g) hΓ hfree hp hsmooth
local notation "c" => nativeWeilPeterssonCoordinateChart
  R hp hg hgenus hΓ hfree hsmooth (basePoint R)
local notation "BC" => bersCoordinates R hg hgenus
  (canonicalHandleGroupPresentation g) hΓ hfree hp
local notation "D" => nativeWeilPeterssonRealTangentCoordinateEquiv R hp hg hgenus hΓ hfree hsmooth
local notation "FN" => originalFNNativeRescaledCoordinateMap R hg hgenus hA hAlt D₀ Θ
local notation "K" => FN ∘ OpenPartialHomeomorph.symm c
local notation "length" => (fun j : I =>
  markedGeodesicLength R (Nat.succ_le_of_lt hg) hgenus
    (OriginalClosedGeodesic.toLoop (D₀.cuff j)))
local notation "Omega" => nativeWeilPeterssonFundamentalRealCoordinateForm
  R hp hg hgenus hΓ hfree hsmooth (basePoint R)
local notation "sigma" => sameOriginalFNUnitCurve R hg hgenus hA hAlt D₀
  hU φ Θ hφ hΘ hRigid hRealize
local notation "unitTwist" => (fun j : I =>
  ((0 : I → ℝ), Pi.single (M := fun _ => ℝ) j (1 : ℝ)))

private def originalFNTwoFormFirstLinear
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Ω : V [⋀^Fin 2]→L[ℝ] ℝ) : V →ₗ[ℝ] (V → ℝ) where
  toFun v w := Ω ![v, w]
  map_add' u v := by
    funext w
    change (Ω.curryLeft (u + v)) ![w] =
      (Ω.curryLeft u) ![w] + (Ω.curryLeft v) ![w]
    rw [map_add]
    rfl
  map_smul' r v := by
    funext w
    change (Ω.curryLeft (r • v)) ![w] = r • (Ω.curryLeft v) ![w]
    rw [map_smul]
    rfl

include hU φ hφ hΘ in
set_option backward.isDefEq.respectTransparency false in
/-- The original scalar marked-length covector is the first block of the
literal forward FN derivative in the actual Bers coordinates. -/
theorem sameOriginalFN_native_lengthDifferential_coordinates
    (a : T) (j : I) (w : E) :
    let := C
    mfderiv RI 𝓘(ℝ) (length j) a ((D a).symm w) =
      (fderiv ℝ K ((c) a) w).1 j := by
  let := C
  let : IsManifold RI ω T := Topology.IsOpenEmbedding.isManifold_singleton
    («I» := RI) (n := ω) (canonicalBersCoordinates_isOpenEmbedding R hg hgenus
      (canonicalHandleGroupPresentation g) hΓ hfree hp hsmooth)
  change mfderiv RI 𝓘(ℝ) (length j) a ((D a).symm w) =
    (fderiv ℝ K ((c) a) w).1 j
  have hsource : a ∈ (c).source := mem_chart_source E a
  have htarget : (c) a ∈ (c).target := (c).map_source hsource
  have hFN : ContMDiff RI FI ω FN :=
    sameOriginalFN_native_forward_contMDiff R hp hg hgenus hΓ hfree hsmooth
      hA hAlt D₀ hU φ Θ hφ hΘ
  have hK : ContDiffAt ℝ ω K ((c) a) :=
    (sameOriginalFN_native_chart_analyticOnNhd R hp hg hgenus hΓ hfree hsmooth
      hA hAlt D₀ hU φ Θ hφ hΘ _ htarget).contDiffAt
  have hc : MDifferentiableAt RI RI (c) a := by
    change MDifferentiableAt RI RI (extChartAt RI a) a
    exact (contMDiffAt_extChartAt («I» := RI) (n := ω) (x := a)).mdifferentiableAt (by simp)
  have hD : (NormedSpace.fromTangentSpace (𝕜 := ℝ) ((c) a)).toContinuousLinearMap.comp
      (mfderiv RI RI (c) a) = (D a).toContinuousLinearMap := by
    ext1 v
    exact (nativeWeilPeterssonRealTangentCoordinateEquiv_apply
      R hp hg hgenus hΓ hfree hsmooth a v).symm
  have heq : FN = K ∘ (c) := by
    funext q
    exact (congrArg FN ((c).left_inv (mem_chart_source E q))).symm
  have hchain : mvfderiv RI FN a =
      (fderiv ℝ K ((c) a)).comp (D a).toContinuousLinearMap := by
    have h := mvfderiv_comp a (hK.contMDiffAt.mdifferentiableAt (by simp)) hc
    rw [mvfderiv_eq_fderiv] at h
    simpa only [← heq, ContinuousLinearMap.comp_assoc, hD] using h
  let P : F →L[ℝ] ℝ := (ContinuousLinearMap.proj j).comp
    (ContinuousLinearMap.fst ℝ (I → ℝ) (I → ℝ))
  have hlength : length j = (P : F → ℝ) ∘ FN := rfl
  have hscalar : mfderiv RI 𝓘(ℝ) (length j) a ((D a).symm w) =
      (mvfderiv RI FN a ((D a).symm w)).1 j := by
    change mvfderiv RI (length j) a ((D a).symm w) =
      P (mvfderiv RI FN a ((D a).symm w))
    rw [hlength]
    have h := mvfderiv_comp a P.differentiableAt.mdifferentiableAt
      ((hFN a).mdifferentiableAt (by simp))
    rw [mvfderiv_eq_fderiv, P.hasFDerivAt.fderiv] at h
    exact congrArg (fun A : TangentSpace RI a →L[ℝ] ℝ => A ((D a).symm w)) h
  rw [hscalar, hchain]
  simp only [ContinuousLinearMap.comp_apply]
  change (fderiv ℝ K ((c) a) ((D a) ((D a).symm w))).1 j = _
  rw [(D a).apply_symm_apply w]

set_option backward.isDefEq.respectTransparency false in
/-- Actual differentiable signed twisting curves with the original full
Wolpert covector make the same FN derivative onto at every chart point. -/
theorem sameOriginalFN_native_fderiv_surjective_of_twist_velocity
    (left : I → Fin 2)
    (hvelocity : let := C
      ∀ (a : T) (j : I), ∃ v : TangentSpace RI a,
        HasDerivAt (fun t : ℝ => BC (sigma a j (left j) t)) (D a v) 0 ∧
        WolpertLengthDualityAt R hp hg hgenus hΓ hfree hsmooth
          a (D₀.cuff j).toLoop v) :
    ∀ z ∈ (c).target, Function.Surjective (fderiv ℝ K z) := by
  let := C
  intro z hz
  let a := (c).symm z
  have haz : (c) a = z := (c).right_inv hz
  choose v hcurve hdual using hvelocity a
  let u : I → E := fun j => D a (v j)
  let s : I → ℝ := fun j => originalFNUnitSideSign (left j)
  have hs (j : I) : s j ≠ 0 := by
    dsimp only [s, originalFNUnitSideSign]
    split_ifs <;> norm_num
  have hK : HasFDerivAt K (fderiv ℝ K z) z :=
    ((sameOriginalFN_native_chart_analyticOnNhd R hp hg hgenus hΓ hfree hsmooth
      hA hAlt D₀ hU φ Θ hφ hΘ z hz).differentiableAt).hasFDerivAt
  have hKpoint (q : T) : K ((c) q) = FN q :=
    congrArg FN ((c).left_inv (mem_chart_source E q))
  have hu (j : I) : fderiv ℝ K z (u j) = (0, s j • Pi.single j (1 : ℝ)) := by
    have hcoords := sameOriginalFN_unitCurve_native_coordinates R hg hgenus hA hAlt D₀
      hU φ Θ hφ hΘ hRigid hRealize a j (left j)
    have hzero : (c) (sigma a j (left j) 0) = z := by rw [hcoords.1, haz]
    have h := hK.comp_hasDerivAt_of_eq (0 : ℝ) (hcurve j) hzero.symm
    have hline : HasDerivAt (fun t : ℝ => FN a + (s j * t) • unitTwist j)
        (s j • unitTwist j) 0 := by
      simpa only [mul_one, id_eq] using
        (((hasDerivAt_id (0 : ℝ)).const_mul (s j)).smul_const (unitTwist j)).const_add (FN a)
    have heq : (fun t : ℝ => K ((c) (sigma a j (left j) t))) =ᶠ[𝓝 0]
        (fun t => FN a + (s j * t) • unitTwist j) :=
      Eventually.of_forall fun t => (hKpoint _).trans (hcoords.2 t)
    have hh := (h.congr_of_eventuallyEq heq.symm).unique hline
    simpa only [u, Prod.smul_mk, smul_zero] using hh
  have hΩdual (j : I) (w : E) :
      Omega z ![u j, w] = (fderiv ℝ K z w).1 j := by
    rw [nativeWeilPeterssonFundamentalRealCoordinateForm_apply]
    change nativeWeilPeterssonRealFundamentalForm R hp hg hgenus hΓ hfree hsmooth a
      ![(D a).symm (D a (v j)), (D a).symm w] = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
    calc
      _ = mfderiv RI 𝓘(ℝ) (length j) a ((D a).symm w) := hdual j _
      _ = (fderiv ℝ K z w).1 j := by
        rw [sameOriginalFN_native_lengthDifferential_coordinates R hp hg hgenus
          hΓ hfree hsmooth hA hAlt D₀ hU φ Θ hφ hΘ, haz]
  exact fnLinear_surjective_of_twist_length_duality (3*g-3) (fderiv ℝ K z).toLinearMap
    (originalFNTwoFormFirstLinear (Omega z))
    (nativeWeilPeterssonFundamentalRealCoordinateForm_nondegenerate
      R hp hg hgenus hΓ hfree hsmooth (basePoint R) z) u s hs hu hΩdual

/-- The actual native FN map has the prescribed local smooth inverses.
The physical velocity theorem, WP definiteness, and the inverse function
theorem prove this from the existing phase, rigidity and realization inputs. -/
theorem originalFNNativeSmoothInverse_proved :
    Unproved.Teichmuller.OriginalFNNativeSmoothInverse
      R hp hg hgenus hΓ hfree hsmooth hA hAlt D₀ hU φ Θ hφ hΘ hRigid hRealize := by
  obtain ⟨left, hl⟩ := D₀.exists_copyLeftLabels
  have hvelocity := sameOriginalFN_exists_twist_velocity R hp hg hgenus hΓ hfree hsmooth
    hA hAlt D₀ hU φ Θ hφ hΘ hRigid hRealize left hl
  exact sameOriginalFN_native_smoothInverse_of_fderiv_surjective
    R hp hg hgenus hΓ hfree hsmooth hA hAlt D₀ hU φ Θ hφ hΘ hRigid hRealize
    (sameOriginalFN_native_fderiv_surjective_of_twist_velocity
      R hp hg hgenus hΓ hfree hsmooth hA hAlt D₀ hU φ Θ hφ hΘ hRigid hRealize left hvelocity)

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
