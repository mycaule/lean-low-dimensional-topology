/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNNativeForwardAnalytic
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNSameCurveDeformedReferenceProof

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalCuffPrescribedCoverNormalization
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNDeformedReferenceCurve
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalCoefficientCurveTangent
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNPointwiseLengthDuality
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalLengthReferenceDifferential
public import LowDimensionalTopology.Geometry.Teichmuller.DeformedReferenceHarmonicNaturalityProof

/-!
# Length duality for the same physical FN field at every original point

The actual marked cuff supplies its full oriented normalization on the
prescribed deformed cover. The same original unit curve, its actual rebased
coefficient direction, and the harmonic endpoint series identify the physical
velocity. The proved reference pullback and marked-length covector chain
transport the base-point numerical identity back to the fixed original space.
The intrinsic seam-side sign remains explicit throughout.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Bundle Set Filter Topology
open scoped UpperHalfPlane Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace

open Surfaces Surfaces.HandlePresentation GammaMeasurableBeltrami
open NormalizedCoefficientTransport

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : letI := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (hΓ : LiZhongQC.IsFuchsian Γ) (hfree : LiZhongQC.ActsFreely Γ)
    (hsmooth : Unproved.Teichmuller.QuasiconformalSmoothing.{0})
    {e : X ≃ₜ PolygonQuotient g}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R hg e)
    (hAlt : ∀ m : MarkedRiemannSurface.{0, 0} R,
      Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA m))
    (D₀ : OriginalFNRealization M inc)
    (hU : Unproved.Teichmuller.OriginalFNTwistPhaseAnalytic R hg hgenus hA hAlt D₀)
    (φ : C(nativeFrickeImage hA, Fin (3 * g - 3) → Circle))
    (Θ : C(nativeFrickeImage hA, Fin (3 * g - 3) → ℝ))
    (hφ : ∀ (m : MarkedRiemannSurface.{0, 0} R)
      (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
      (D₁ : OriginalFNRealization N inc) (_transport : OriginalFNMarkedTransport D₀ m D₁)
      (j : Fin (3 * g - 3)),
      φ ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
        ⟨TeichmullerSpace.mk m, rfl⟩⟩ j = D₁.phase j)
    (hΘ : ∀ j, Circle.exp ∘ (fun x => Θ x j) = fun x => φ x j)
    (hRigid : Unproved.Teichmuller.OriginalFNMarkedCoordinateRigidity
      R hg hgenus hA hAlt D₀ φ Θ)
    (hRealize : Unproved.Teichmuller.OriginalFNMarkedGluingRealization
      R hg hgenus hA hAlt D₀ φ Θ)
    (left : Fin (3 * g - 3) → Fin 2)

local notation "T" => TeichmullerSpace R
local notation "E" => Fin (3 * g - 3) → ℂ
local notation "V" => (Fin (3 * g - 3) → ℝ) × (Fin (3 * g - 3) → ℝ)
local notation "TI" => 𝓘(ℂ, E)
local notation "RI" => 𝓘(ℝ, E)
local notation "FI" => 𝓘(ℝ, V)
local notation "hP" => canonicalHandleGroupPresentation g
local notation "C" => canonicalComplexChartedSpace R hg hgenus hP hΓ hfree hp hsmooth
local notation "BC" => bersCoordinates R hg hgenus hP hΓ hfree hp
local notation "c" => nativeWeilPeterssonCoordinateChart R hp hg hgenus hΓ hfree hsmooth (basePoint R)
local notation "D" => nativeWeilPeterssonRealTangentCoordinateEquiv R hp hg hgenus hΓ hfree hsmooth
local notation "N" => originalFNNativeRescaledCoordinateMap R hg hgenus hA hAlt D₀ Θ
local notation "sigma" => sameOriginalFNUnitCurve R hg hgenus hA hAlt D₀
  hU φ Θ hφ hΘ hRigid hRealize
local notation "Rebase" => Unproved.Teichmuller.OriginalFNSameCurveDeformedReferenceMarking
  R hp hg hgenus hΓ hfree hA hAlt D₀ hU φ Θ hφ hΘ hRigid hRealize left
local notation "omega" => nativeWeilPeterssonRealFundamentalForm R hp hg hgenus hΓ hfree hsmooth
local notation "Omega" => nativeWeilPeterssonFundamentalRealCoordinateForm
  R hp hg hgenus hΓ hfree hsmooth (basePoint R)

variable (ν : Ball Γ)

local notation "Y" => deformedNativeSurface R hgenus hΓ hp ν
local notation "pY" => deformedTargetCover R hgenus hΓ hp ν
local notation "hpY" => deformedNativeSurface_uniformization R hgenus hΓ hp ν
local notation "hgY" => deformedNativeSurface_hasGenus R hgenus hΓ hp ν
local notation "Δ" => deformedGroup hΓ ν
local notation "hΔ" => And.left (deformedGroup_spec hΓ ν)
local notation "hfY" => deformedNativeSurface_actsFreely R hgenus hΓ hp ν
local notation "eY" => deformedTargetMarking R hgenus hΓ hp ν
local notation "CY" => canonicalComplexChartedSpace Y hg hgY hP hΔ hfY hpY hsmooth
local notation "BCY" => bersCoordinates Y hg hgY hP hΔ hfY hpY
local notation "cY" => nativeWeilPeterssonCoordinateChart Y hpY hg hgY hΔ hfY hsmooth (basePoint Y)
local notation "DY" => nativeWeilPeterssonRealTangentCoordinateEquiv Y hpY hg hgY hΔ hfY hsmooth
local notation "rY" => nativeRealComplexTangentEquiv Y hpY hg hgY hΔ hfY hsmooth
local notation "βY" => coefficientProjection Y hg hgY hP hΔ hfY hpY
local notation "omegaY" => nativeWeilPeterssonRealFundamentalForm Y hpY hg hgY hΔ hfY hsmooth
local notation "OmegaY" => nativeWeilPeterssonFundamentalRealCoordinateForm
  Y hpY hg hgY hΔ hfY hsmooth (basePoint Y)
local notation "a" => coefficientProjectionBall R hg hgenus hP hΓ hfree hp ν
local notation "Aν" => deformedReferenceChangeEquiv R hp hg hgenus hΓ ν
local notation "f" => deformedReferenceWeilPeterssonCoordinateMap R hp hg hgenus hΓ ν

/-- The physical curve has a velocity realizing the full WP contraction
before one knows that the Fenchel–Nielsen inverse is differentiable. -/
theorem sameOriginalFN_exists_twist_velocity_at_coefficient
    (hRebase : Rebase) (j : Fin (3 * g - 3)) :
    letI := C
    ∃ v : TangentSpace RI a,
      HasDerivAt (fun t : ℝ => BC (sigma a j (left j) t)) (D a v) 0 ∧
      Unproved.Teichmuller.WolpertLengthDualityAt R hp hg hgenus hΓ hfree hsmooth
        a (D₀.cuff j).toLoop v := by
  let := R.toRiemannAtlas.toChartedSpace
  let := (Y).toRiemannAtlas.toChartedSpace
  let := C
  let := CY
  let : IsManifold RI ω T :=
    (canonicalBersCoordinates_isOpenEmbedding R hg hgenus hP hΓ hfree hp hsmooth).isManifold_singleton
  let : IsManifold RI ω (TeichmullerSpace Y) :=
    (canonicalBersCoordinates_isOpenEmbedding Y hg hgY hP hΔ hfY hpY hsmooth).isManifold_singleton
  let αY : LiZhongQC.Loop (deformedTargetSource R hgenus hΓ hp ν).carrier :=
    ⟨eY (D₀.cuff j).toLoop.1, (D₀.cuff j).toLoop.2.map (eY).continuous⟩
  obtain ⟨A, Q, s, hs, hA0, hTrace, hAΔ, hcov, hQA, hsep⟩ :=
    originalFN_deformedReference_exists_normalization R hp hg hgenus hΓ hsmooth
      hA hAlt D₀ hU ν j
  let := NormedSpace.restrictScalars ℝ ℂ (BersWeighted.Automorphic Δ)
  let := IsScalarTower.restrictScalars ℝ ℂ (BersWeighted.Automorphic Δ)
  obtain ⟨η, hcurve, hharmonic⟩ := sameOriginalFN_deformedReference_curve_harmonic
    R hp hg hgenus hΓ hfree hA hAlt D₀ hU φ Θ hφ hΘ hRigid hRealize left ν
      hRebase j A Q s hs hAΔ hcov hQA hA0 hTrace hsep
  let vY : TangentSpace RI (basePoint Y) :=
    (rY (basePoint Y)).symm (mfderiv 𝓘(ℂ, Space Δ) TI βY 0 η)
  have hunit := sameOriginalFN_unitCurve_native_coordinates R hg hgenus hA hAlt D₀
    hU φ Θ hφ hΘ hRigid hRealize a j (left j)
  have hbase : Aν a = basePoint Y := by
    simpa only [coefficientProjection_ball] using
      deformedReferenceChangeEquiv_base R hp hg hgenus hΓ hfree ν
  have hzero : Aν (sigma a j (left j) 0) = basePoint Y := by
    rw [hunit.1]
    exact hbase
  have hcoefficient := (sameOriginalCoefficientCurve_native_base_tangent
    Y hpY hg hgY hΔ hfY hsmooth (fun t => Aν (sigma a j (left j) t))
      hzero η hcurve).2
  have hx : BC a ∈ (c).target := (c).map_source (mem_chart_source E a)
  have hana := deformedReferenceWeilPeterssonCoordinateMap_analytic
    R hp hg hgenus hΓ hfree hsmooth ν
  let q := deformedReferenceWeilPeterssonInverseCoordinateMap R hp hg hgenus hΓ ν
  let vR : TangentSpace RI a := (D a).symm
    (fderiv ℝ q (BCY (basePoint Y)) (DY (basePoint Y) vY))
  have hunitBC : HasDerivAt (fun t : ℝ => BC (sigma a j (left j) t)) (D a vR) 0 := by
    have hy : BCY (basePoint Y) ∈ (cY).target :=
      (cY).map_source (mem_chart_source E (basePoint Y))
    have hi := deformedReferenceWeilPeterssonCoordinateMap_domains
      R hp hg hgenus hΓ hfree hsmooth ν
    have h := ((hana.2 (BCY (basePoint Y)) hy).differentiableAt.restrictScalars ℝ).hasFDerivAt
      |>.comp_hasDerivAt_of_eq (0 : ℝ) hcoefficient (by rw [hzero])
    rw [show D a vR = _ from (D a).apply_symm_apply _]
    apply h.congr_of_eventuallyEq
    refine Eventually.of_forall fun t => ?_
    simp only [Function.comp_apply]
    rw [← deformedReferenceWeilPeterssonCoordinateMap_point R hp hg hgenus hΓ hfree ν]
    have ht : BC (sigma a j (left j) t) ∈ (c).target :=
      (c).map_source (mem_chart_source E (sigma a j (left j) t))
    exact (hi.2.2.1 _ ht).symm
  refine ⟨vR, hunitBC, ?_⟩
  have hchain : HasDerivAt (fun t : ℝ => BCY (Aν (sigma a j (left j) t)))
      (fderiv ℝ f (BC a) (D a vR)) 0 := by
    have h := ((hana.1 (BC a) hx).differentiableAt.restrictScalars ℝ).hasFDerivAt
      |>.comp_hasDerivAt_of_eq (0 : ℝ) hunitBC (by rw [hunit.1])
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun t =>
      (deformedReferenceWeilPeterssonCoordinateMap_point
        R hp hg hgenus hΓ hfree ν (sigma a j (left j) t)).symm)
  have hvelocity : fderiv ℝ f (BC a) (D a vR) = DY (basePoint Y) vY :=
    hchain.unique hcoefficient
  have hforward := sameOriginalFN_native_forward_contMDiff
    R hp hg hgenus hΓ hfree hsmooth hA hAlt D₀ hU φ Θ hφ hΘ
  have hproj : DifferentiableAt ℝ (fun y : V => y.1 j) (N a) :=
    differentiableAt_pi.1 (differentiableAt_fst (𝕜 := ℝ) (p := N a)) j
  have hLength : MDifferentiableAt RI 𝓘(ℝ)
      (markedGeodesicLength R (Nat.succ_le_of_lt hg) hgenus (D₀.cuff j).toLoop) a := by
    have h := hproj.mdifferentiableAt.comp a ((hforward a).mdifferentiableAt (by simp))
    exact h
  have hLengthTransport := marked_length_deformedReference_differential
    R hp hg hgenus hΓ hfree hsmooth ν (D₀.cuff j).toLoop hLength
  obtain ⟨P, F, hF⟩ := exists_deformedHalfPlaneFundamentalRegion R hgenus hΓ hp ν
  obtain ⟨Ψ, hΨ, hH⟩ := hharmonic P F hF
  have hDualY := originalCoefficientDirection_length_duality_at_basePoint
    Y hpY hg hgY hΔ hfY hsmooth αY A hAΔ hcov hA0 hTrace hLengthTransport.1
      P F hF η Ψ hΨ hH
  change ∀ z : TangentSpace RI (basePoint Y),
    omegaY (basePoint Y) ![vY, z] =
      mfderiv RI 𝓘(ℝ) (markedGeodesicLength Y (Nat.succ_le_of_lt hg) hgY αY)
        (basePoint Y) z at hDualY
  obtain ⟨S, _hSo, hν, _hSU, hWP⟩ :=
    nativeWeilPeterssonCoordinateForm_deformedReference_local_pullback
      R hp hg hgenus hΓ hfree hsmooth ν
        (deformedReferenceHarmonicNaturality R hp hg hgenus hΓ hfree hsmooth)
  have hνa : BC a ∈ S := by simpa only [coefficientProjection_ball] using hν
  have hcenter : f (BC a) = 0 := by
    simpa only [coefficientProjection_ball] using
      deformedReferenceWeilPeterssonCoordinateMap_center R hp hg hgenus hΓ hfree ν
  have hWPat := hWP (BC a) hνa
  rw [hcenter] at hWPat
  have hleft : (c).symm (BC a) = a := by
    simpa only [nativeWeilPeterssonCoordinateChart_coe] using
      (c).left_inv (mem_chart_source E a)
  have hleftY : (cY).symm (0 : E) = basePoint Y := by
    simpa only [nativeWeilPeterssonCoordinateChart_coe, bersCoordinates_basePoint] using
      (cY).left_inv (mem_chart_source E (basePoint Y))
  intro z
  change (omega a ![vR, z] : ℝ) =
    (mfderiv RI 𝓘(ℝ)
      (markedGeodesicLength R (Nat.succ_le_of_lt hg) hgenus (D₀.cuff j).toLoop) a z : ℝ)
  have hsourceWP : (omega a ![vR, z] : ℝ) = Omega (BC a) ![D a vR, D a z] := by
    rw [nativeWeilPeterssonFundamentalRealCoordinateForm_apply, hleft]
    simp only [ContinuousLinearEquiv.symm_apply_apply]
  have hpullbackWP : (Omega (BC a) ![D a vR, D a z] : ℝ) =
      OmegaY 0 ![fderiv ℝ f (BC a) (D a vR), fderiv ℝ f (BC a) (D a z)] := by
    rw [hWPat]
    rfl
  have htargetWP :
      (OmegaY 0 ![fderiv ℝ f (BC a) (D a vR), fderiv ℝ f (BC a) (D a z)] : ℝ) =
        omegaY (basePoint Y)
          ![vY, (DY (basePoint Y)).symm (fderiv ℝ f (BC a) (D a z))] := by
    rw [nativeWeilPeterssonFundamentalRealCoordinateForm_apply, hleftY, hvelocity]
    simp only [ContinuousLinearEquiv.symm_apply_apply]
  have hphysicalDual :
      (omegaY (basePoint Y)
        ![vY, (DY (basePoint Y)).symm (fderiv ℝ f (BC a) (D a z))] : ℝ) =
        (mfderiv RI 𝓘(ℝ)
          (markedGeodesicLength Y (Nat.succ_le_of_lt hg) hgY αY) (basePoint Y)
            ((DY (basePoint Y)).symm (fderiv ℝ f (BC a) (D a z))) : ℝ) := hDualY _
  have hlengthCovector :
      (mfderiv RI 𝓘(ℝ)
        (markedGeodesicLength Y (Nat.succ_le_of_lt hg) hgY αY) (basePoint Y)
          ((DY (basePoint Y)).symm (fderiv ℝ f (BC a) (D a z))) : ℝ) =
        (mfderiv RI 𝓘(ℝ)
          (markedGeodesicLength R (Nat.succ_le_of_lt hg) hgenus (D₀.cuff j).toLoop) a z : ℝ) :=
    hLengthTransport.2 z
  exact hsourceWP.trans (hpullbackWP.trans
    (htargetWP.trans (hphysicalDual.trans hlengthCovector)))

/-- At every native marked point the same signed unit curve has the
Wolpert length covector as its WP contraction. -/
theorem sameOriginalFN_exists_twist_velocity
    (hl : ∀ j, OriginalFNCopyLeftGerm D₀ j (left j)) :
    letI := C
    ∀ (q : T) (j : Fin (3 * g - 3)), ∃ v : TangentSpace RI q,
      HasDerivAt (fun t : ℝ => BC (sigma q j (left j) t)) (D q v) 0 ∧
      Unproved.Teichmuller.WolpertLengthDualityAt R hp hg hgenus hΓ hfree hsmooth
        q (D₀.cuff j).toLoop v := by
  let := C
  intro q j
  obtain ⟨μ, rfl⟩ := coefficientProjectionBall_surjective R hg hgenus hΓ hfree hp q
  have hRebase := originalFNSameCurveDeformedReferenceMarking_proved R hp hg hgenus
    hΓ hfree hA hAlt D₀ hU φ Θ hφ hΘ hRigid hRealize left hl
  exact sameOriginalFN_exists_twist_velocity_at_coefficient
    R hp hg hgenus hΓ hfree hsmooth hA hAlt D₀ hU φ Θ hφ hΘ hRigid hRealize left μ hRebase j

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
