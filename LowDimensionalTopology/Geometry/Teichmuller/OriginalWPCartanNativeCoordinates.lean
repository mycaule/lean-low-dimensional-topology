module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalWPVectorFieldCoordinates
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap

/-!
# Native brackets and evaluations in the actual WP coordinates

The singleton Bers atlas identifies its actual tangent coordinates with the
existing model carrier. The statements below transport the existing native
Lie bracket and scalar directional derivative through that same chart.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Bundle Set Filter Topology
open scoped UpperHalfPlane Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
open Surfaces GammaMeasurableBeltrami

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (hΓ : LiZhongQC.IsFuchsian Γ) (hfree : LiZhongQC.ActsFreely Γ)
    (hsmooth : Unproved.Teichmuller.QuasiconformalSmoothing.{0})

local notation "T" => TeichmullerSpace R
local notation "E" => Fin (3*g-3) → ℂ
local notation "RI" => 𝓘(ℝ, E)
local notation "C" => canonicalComplexChartedSpace R hg hgenus
  (canonicalHandleGroupPresentation g) hΓ hfree hp hsmooth
local notation "c" => nativeWeilPeterssonCoordinateChart
  R hp hg hgenus hΓ hfree hsmooth (basePoint R)
local notation "D" => nativeWeilPeterssonRealTangentCoordinateEquiv
  R hp hg hgenus hΓ hfree hsmooth
local notation "Ω" => nativeWeilPeterssonFundamentalRealCoordinateForm
  R hp hg hgenus hΓ hfree hsmooth (basePoint R)
local notation "ωWP" => nativeWeilPeterssonRealFundamentalForm
  R hp hg hgenus hΓ hfree hsmooth
local notation "realManifold" => Topology.IsOpenEmbedding.isManifold_singleton
  (I := RI) (n := ω)
  (canonicalBersCoordinates_isOpenEmbedding R hg hgenus
    (canonicalHandleGroupPresentation g) hΓ hfree hp hsmooth)

/-- In the existing singleton atlas, the actual real chart differential is
the identity on the existing tangent model carrier. -/
theorem nativeWP_realTangentCoordinate_apply_eq :
    letI := C
    letI : IsManifold RI ω T := realManifold
    ∀ (q : T) (v : TangentSpace RI q), D q v = (v : E) := by
  let := C
  let : IsManifold RI ω T := realManifold
  intro q v
  rw [nativeWeilPeterssonRealTangentCoordinateEquiv_apply]
  change mfderiv RI RI (extChartAt RI q) q v = v
  rw [mfderiv_extChartAt_self]
  rfl

/-- The native Lie bracket is the ordinary bracket of the actual vector
coefficients in the original Bers chart. -/
theorem nativeWP_lieBracket_coordinates :
    letI := C
    letI : IsManifold RI ω T := realManifold
    ∀ (W Y : FormInterior.SmoothVectorField RI (M := T)) (q : T),
      D q (VectorField.mlieBracket RI W Y q) =
        VectorField.lieBracket ℝ
          (fun z => D ((c).symm z) (W ((c).symm z)))
          (fun z => D ((c).symm z) (Y ((c).symm z))) (c q) := by
  let := C
  let : IsManifold RI ω T := realManifold
  intro W Y q
  have hx : c q ∈ (c).target := (c).map_source (mem_chart_source E q)
  have hcoords (U : FormInterior.SmoothVectorField RI (M := T)) :
      VectorField.mpullbackWithin RI RI (extChartAt RI q).symm U (range RI) =ᶠ[𝓝 (c q)]
        (fun z => D ((c).symm z) (U ((c).symm z))) := by
    filter_upwards [(c).open_target.mem_nhds hx] with z hz
    rw [VectorField.mpullbackWithin_apply,
      nativeWP_realTangentCoordinate_apply_eq R hp hg hgenus hΓ hfree hsmooth]
    have h := mfderivWithin_extChartAt_symm_inverse_apply
      (I := RI) (x := (c).symm z) (U ((c).symm z))
    change (mfderivWithin RI RI (c).symm (range RI) (c ((c).symm z))).inverse
      (U ((c).symm z)) = U ((c).symm z) at h
    rw [(c).right_inv hz] at h
    exact h
  refine (nativeWP_realTangentCoordinate_apply_eq
    R hp hg hgenus hΓ hfree hsmooth q _).trans ?_
  erw [← VectorField.mlieBracketWithin_univ,
    VectorField.mlieBracketWithin_apply, mfderiv_extChartAt_self,
    ContinuousLinearMap.inverse_id]
  change VectorField.lieBracketWithin ℝ
    (VectorField.mpullbackWithin RI RI (extChartAt RI q).symm W (range RI))
    (VectorField.mpullbackWithin RI RI (extChartAt RI q).symm Y (range RI))
    ((extChartAt RI q).symm ⁻¹' (univ : Set T) ∩ range RI) ((extChartAt RI q) q) = _
  have hdomain : (extChartAt RI q).symm ⁻¹' (univ : Set T) ∩ range RI = univ := by
    simp only [preimage_univ, modelWithCornersSelf_coe, range_id, inter_univ]
  rw [hdomain]
  erw [VectorField.lieBracketWithin_univ]
  exact (hcoords W).lieBracket_vectorField_eq (𝕜 := ℝ) (hcoords Y)

/-- Evaluating the native form equals evaluating its actual coordinate form
on the actual tangent coordinates. -/
theorem nativeWP_form_apply_coordinates :
    letI := C
    ∀ (q : T) (a b : TangentSpace RI q),
      ωWP q ![a,b] = Ω (c q) ![D q a,D q b] := by
  let := C
  intro q a b
  rw [nativeWeilPeterssonFundamentalRealCoordinateForm_apply,
    (c).left_inv (mem_chart_source E q)]
  simp only [ContinuousLinearEquiv.symm_apply_apply]

/-- The scalar derivative of a native two-form evaluation is the derivative
of the same evaluation in the actual Bers coordinates. -/
theorem nativeWP_form_evaluation_mvfderiv_coordinates
    (hWP : Unproved.Teichmuller.WeilPeterssonLocalCoefficientSmoothness
      R hp hg hgenus hΓ hfree hsmooth) :
    letI := C
    letI : IsManifold RI ω T := realManifold
    ∀ (W Y Z : FormInterior.SmoothVectorField RI (M := T)) (q : T),
      mvfderiv RI (fun r => ωWP r ![Y r,Z r]) q (W q) =
        fderiv ℝ
          (fun z => Ω z ![D ((c).symm z) (Y ((c).symm z)),
            D ((c).symm z) (Z ((c).symm z))]) (c q) (D q (W q)) := by
  let := C
  let : IsManifold RI ω T := realManifold
  intro W Y Z q
  let υ : E → E := fun z => D ((c).symm z) (Y ((c).symm z))
  let ζ : E → E := fun z => D ((c).symm z) (Z ((c).symm z))
  let H : E → ℝ := fun z => Ω z ![υ z,ζ z]
  have hx : c q ∈ (c).target := (c).map_source (mem_chart_source E q)
  have hΩ : DifferentiableAt ℝ Ω (c q) :=
    ((contDiffOn_nativeWeilPeterssonFundamentalRealCoordinateForm_of_localSmoothness
      R hp hg hgenus hΓ hfree hsmooth hWP (basePoint R)).contDiffAt
        ((c).open_target.mem_nhds hx)).differentiableAt (by simp)
  have hυ : DifferentiableAt ℝ υ (c q) :=
    ((nativeWP_vectorFieldCoordinates_contDiffOn R hp hg hgenus hΓ hfree hsmooth Y).contDiffAt
      ((c).open_target.mem_nhds hx)).differentiableAt (by simp)
  have hζ : DifferentiableAt ℝ ζ (c q) :=
    ((nativeWP_vectorFieldCoordinates_contDiffOn R hp hg hgenus hΓ hfree hsmooth Z).contDiffAt
      ((c).open_target.mem_nhds hx)).differentiableAt (by simp)
  have hH : DifferentiableAt ℝ H (c q) := by
    apply hΩ.continuousAlternatingMap_apply
    intro i
    fin_cases i
    · exact hυ
    · exact hζ
  have hchart : MDifferentiableAt RI RI c q := by
    change MDifferentiableAt RI RI (extChartAt RI (basePoint R)) q
    exact mdifferentiableAt_extChartAt (mem_chart_source E q)
  have hEq : (fun r => ωWP r ![Y r,Z r]) = H ∘ c := by
    funext r
    dsimp only [Function.comp_def, H, υ, ζ]
    rw [(c).left_inv (mem_chart_source E r)]
    exact nativeWP_form_apply_coordinates R hp hg hgenus hΓ hfree hsmooth r (Y r) (Z r)
  rw [hEq, mvfderiv_comp_apply q hH.mdifferentiableAt hchart, mvfderiv_eq_fderiv]
  change fderiv ℝ H (c q)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (c q)) (mfderiv RI RI c q (W q))) = _
  exact congrArg (fderiv ℝ H (c q))
    (nativeWeilPeterssonRealTangentCoordinateEquiv_apply
      R hp hg hgenus hΓ hfree hsmooth q (W q)).symm

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
