/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonSmoothForm

/-! Nondegeneracy of the actual WP two-form follows directly from the
definite original Hermitian pairing. This pointwise assertion does not need
coefficient smoothness, FN coordinates, or a smooth FN inverse. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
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
local notation "C" => canonicalComplexChartedSpace R hg hgenus
  (canonicalHandleGroupPresentation g) hΓ hfree hp hsmooth
local notation "chart" => nativeWeilPeterssonCoordinateChart R hp hg hgenus hΓ hfree hsmooth
local notation "coord" => nativeWeilPeterssonCoordinateEquiv R hp hg hgenus hΓ hfree hsmooth
local notation "Omega" => nativeWeilPeterssonFundamentalRealCoordinateForm
  R hp hg hgenus hΓ hfree hsmooth
local notation "metric" => nativeWeilPeterssonRealBilinForm R hp hg hgenus hΓ hfree hsmooth

/-- The same actual two-form separates vectors in every native real Bers
coordinate fibre, by testing the complex rotation of a nonzero vector. -/
theorem nativeWeilPeterssonFundamentalRealCoordinateForm_nondegenerate
    (a : T) (t : E) (v : E) (hv : ∀ w : E, Omega a t ![v, w] = 0) : v = 0 := by
  let := C
  let q := (chart a).symm t
  let u := (coord q).symm v
  by_contra hne
  have hu : u ≠ 0 := by
    intro h
    apply hne
    have hh := congrArg (coord q) h
    simpa only [u, ContinuousLinearEquiv.apply_symm_apply, map_zero] using hh
  have hpos : 0 < metric q (Complex.I • u) (Complex.I • u) :=
    nativeWeilPeterssonRealBilinForm_pos R hp hg hgenus hΓ hfree hsmooth q _
      (smul_ne_zero Complex.I_ne_zero hu)
  have hcoordinates : Omega a t ![v, Complex.I • v] =
      metric q (Complex.I • u) (Complex.I • u) := by
    rw [nativeWeilPeterssonFundamentalRealCoordinateForm_apply,
      nativeWeilPeterssonRealFundamentalForm_inverse_coordinates,
      nativeWeilPeterssonFundamentalForm_eq_realBilinForm]
    change metric q (Complex.I • u) ((coord q).symm (Complex.I • v)) = _
    have hi : (coord q).symm (Complex.I • v) = Complex.I • u :=
      (coord q).symm.map_smul Complex.I v
    rw [hi]
  exact hpos.ne' (hcoordinates.symm.trans (hv (Complex.I • v)))

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
