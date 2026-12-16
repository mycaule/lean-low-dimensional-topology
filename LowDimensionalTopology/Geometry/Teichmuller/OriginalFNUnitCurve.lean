module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNNativeCoordinates
public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonLocalCoefficients
public import LowDimensionalTopology.Geometry.Teichmuller.NativeRealTangentTrivialization
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNTwistCurve
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import LowDimensionalTopology.Geometry.Teichmuller.SmoothFormInterior
public import Mathlib.Geometry.Manifold.VectorField.Pullback
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! # Unit twist paths in Fenchel–Nielsen coordinates -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Bundle Set Filter Topology
open scoped UpperHalfPlane Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
open Surfaces Surfaces.HandlePresentation GammaMeasurableBeltrami

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (hΓ : LiZhongQC.IsFuchsian Γ) (hfree : LiZhongQC.ActsFreely Γ)
    {e : X ≃ₜ PolygonQuotient g}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (hA : ∀ m, Nonempty (NormalizedCanonicalFuchsianModel (R := R) hg e m))
    (D₀ : OriginalFNRealization M inc)

local notation "T" => TeichmullerSpace R
local notation "E" => Fin (3*g-3) → ℂ
local notation "F" => (Fin (3*g-3) → ℝ) × (Fin (3*g-3) → ℝ)
local notation "RI" => 𝓘(ℝ, E)
local notation "FI" => 𝓘(ℝ, F)
local notation "C" => canonicalComplexChartedSpace R hg hgenus
  hΓ hfree hp
local notation "c" => nativeWeilPeterssonCoordinateChart
  R hp hg hgenus hΓ hfree (basePoint R)
local notation "D" => nativeWeilPeterssonRealTangentCoordinateEquiv
  R hp hg hgenus hΓ hfree
local notation "realManifold" => Topology.IsOpenEmbedding.isManifold_singleton
  (I := RI) (n := ω)
  (canonicalBersCoordinates_isOpenEmbedding R hg hgenus
    hΓ hfree hp)

variable
    (φ : C(nativeFrickeImage hA, Fin (3*g-3) → Circle))
    (Θ : C(nativeFrickeImage hA, Fin (3*g-3) → ℝ))
    (hφ : ∀ (m : MarkedRiemannSurface.{0,0} R)
      (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
      (D₁ : OriginalFNRealization N inc) (_transport : OriginalFNMarkedTransport D₀ m D₁)
      (j : Fin (3*g-3)),
      φ ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
        ⟨TeichmullerSpace.mk m,rfl⟩⟩ j = D₁.phase j)
    (hΘ : ∀ j, Circle.exp ∘ (fun t => Θ t j) = fun t => φ t j)

local notation "FN" => originalFNNativeRescaledCoordinateMap R hg hgenus hA D₀ Θ
local notation "K" => FN ∘ OpenPartialHomeomorph.symm c

local notation "Fpos" => (Fin (3*g-3) → Set.Ioi (0 : ℝ)) × (Fin (3*g-3) → ℝ)

/-- The existing original FN homeomorphism, used only as a pointwise equivalence. -/
def sameOriginalFNPointwiseEquiv : T ≃ Fpos := by
  let := nativeFrickeTopology hA
  let F₀ := originalFNRealCoordinateMap R hg hgenus hA D₀ Θ
  exact ((nativeFrickeHomeomorph hA).trans
    ((originalFNRealCoordinateMap_isHomeomorph R hg hgenus hA D₀
      φ Θ hφ hΘ).homeomorph F₀)).toEquiv

local notation "H" => sameOriginalFNPointwiseEquiv R hg hgenus hA D₀
  φ Θ hφ hΘ

private def fnLengthRescale (v : Fpos) : F :=
  ((fun j => (v.1 j : ℝ)), fun j => (v.1 j : ℝ) / (2 * Real.pi) * v.2 j)

private theorem fnLengthRescale_injective : Function.Injective (fnLengthRescale (g := g)) := by
  intro a b hab
  have hl : a.1 = b.1 := by
    funext j
    exact Subtype.ext (congrFun (congrArg Prod.fst hab) j)
  apply Prod.ext hl
  funext j
  have ht := congrFun (congrArg Prod.snd hab) j
  change (a.1 j : ℝ) / (2 * Real.pi) * a.2 j =
    (b.1 j : ℝ) / (2 * Real.pi) * b.2 j at ht
  rw [← hl] at ht
  exact mul_left_cancel₀
    (div_ne_zero (ne_of_gt (a.1 j).property) (mul_ne_zero (by norm_num) Real.pi_ne_zero)) ht

private theorem nativeFN_eq_rescale_pointwise (q : T) :
    FN q = fnLengthRescale (H q) := by
  rw [originalFNNativeRescaledCoordinateMap_eq_original R hg hgenus hA D₀ Θ q]
  rfl

include φ hφ hΘ in
/-- Equality of all literal native lengths and rescaled twists fixes the same marked point. -/
theorem sameOriginalFN_native_injective : Function.Injective FN := by
  intro q r hqr
  apply (H).injective
  apply fnLengthRescale_injective
  simpa only [← nativeFN_eq_rescale_pointwise R hg hgenus hA D₀
    φ Θ hφ hΘ] using hqr

/-- The seam-side sign for the same inverse-coordinate twisting parameter. -/
def originalFNUnitSideSign (side : Fin 2) : ℝ := if side = 0 then 1 else -1

/-- The actual inverse-coordinate curve, parameterized by signed cuff length. -/
def sameOriginalFNUnitCurve (a : T) (j : Fin (3*g-3)) (side : Fin 2) (t : ℝ) : T :=
  (H).symm ((H a).1, Function.update (H a).2 j
    ((H a).2 j + originalFNUnitSideSign side * (2 * Real.pi / ((H a).1 j : ℝ)) * t))

local notation "sigma" => sameOriginalFNUnitCurve R hg hgenus hA D₀
  φ Θ hφ hΘ
local notation "unitTwist" => (fun j : Fin (3*g-3) =>
  ((0 : Fin (3*g-3) → ℝ), Pi.single (M := fun _ => ℝ) j (1 : ℝ)))

/-- The same unit curve starts at its original marked point and has its exact
affine native length/twist coordinate line for all real parameters. -/
theorem sameOriginalFN_unitCurve_native_coordinates
    (a : T) (j : Fin (3*g-3)) (side : Fin 2) :
    sigma a j side 0 = a ∧
      ∀ t : ℝ, FN (sigma a j side t) =
        FN a + (originalFNUnitSideSign side * t) • unitTwist j := by
  classical
  have horigin : sigma a j side 0 = a := by
    apply (H).injective
    simp only [sameOriginalFNUnitCurve, mul_zero, add_zero, (H).apply_symm_apply,
      Function.update_eq_self]
  refine ⟨horigin, ?_⟩
  intro t
  rw [nativeFN_eq_rescale_pointwise R hg hgenus hA D₀ φ Θ hφ hΘ,
    nativeFN_eq_rescale_pointwise R hg hgenus hA D₀ φ Θ hφ hΘ]
  rw [sameOriginalFNUnitCurve, (H).apply_symm_apply]
  apply Prod.ext
  · funext k
    simp only [fnLengthRescale, Prod.fst_add, Prod.smul_fst,
      smul_zero, add_zero]
  · funext k
    by_cases hkj : k = j
    · subst k
      simp only [fnLengthRescale, Function.update_self, Prod.snd_add, Prod.smul_snd,
        Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      field_simp [ne_of_gt ((H a).1 j).property, Real.pi_ne_zero]
    · simp only [fnLengthRescale, Function.update_of_ne hkj, Prod.snd_add,
        Prod.smul_snd, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hkj,
        smul_eq_mul, mul_zero, add_zero]

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
