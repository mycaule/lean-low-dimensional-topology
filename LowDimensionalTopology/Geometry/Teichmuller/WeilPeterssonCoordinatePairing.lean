module

public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonLocalCoefficients
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Tactic.Ring

/-! # The real pairing in complex coordinates -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane Manifold ContDiff ComplexConjugate

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
open Surfaces GammaMeasurableBeltrami

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (hΓ : LiZhongQC.IsFuchsian Γ) (hfree : LiZhongQC.ActsFreely Γ)

local notation "E" => Fin (3*g-3) → ℂ
local notation "TI" => 𝓘(ℂ, E)
local notation "C" => canonicalComplexChartedSpace R hg hgenus hΓ hfree hp
local notation "H" => nativeWeilPeterssonCore R hp hg hgenus hΓ hfree
local notation "K" => nativeWeilPeterssonCoordinateEquiv R hp hg hgenus hΓ hfree
local notation "chart" => nativeWeilPeterssonCoordinateChart R hp hg hgenus hΓ hfree
local notation "coeff" => nativeWeilPeterssonLocalCoefficient R hp hg hgenus hΓ hfree
local notation "realPair" => nativeWeilPeterssonRealCoordinatePairing R hp hg hgenus hΓ hfree

/-- The true original Hermitian form, on arbitrary fixed coordinate vectors,
is its finite coefficient expansion. This uses only the existing Core laws. -/
theorem nativeWeilPeterssonRealCoordinatePairing_eq_sum
    (a : TeichmullerSpace.{0,0} R) (v w t : E) :
    realPair a v w t =
      2 * (∑ j, ∑ k, v j * conj (w k) * coeff a j k t).re := by
  classical
  let := C
  let q := (chart a).symm t
  let c := H q
  let L := K q
  let : InnerProductSpace.Core ℂ (TangentSpace TI q) := c
  have hleft (s : Finset (Fin (3*g-3))) (f : Fin (3*g-3) → TangentSpace TI q)
      (y : TangentSpace TI q) :
      c.inner (∑ i ∈ s, f i) y = ∑ i ∈ s, c.inner (f i) y := by
    let A : TangentSpace TI q →+ ℂ :=
      { toFun := fun x => c.inner x y
        map_zero' := InnerProductSpace.Core.inner_zero_left y
        map_add' := fun x z => c.add_left x z y }
    exact map_sum A f s
  have hright (s : Finset (Fin (3*g-3))) (f : Fin (3*g-3) → TangentSpace TI q)
      (x : TangentSpace TI q) :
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
  have hexpand : c.inner (L.symm w) (L.symm v) =
      ∑ j, ∑ k, v j * conj (w k) * c.inner
        (L.symm (Pi.single k 1)) (L.symm (Pi.single j 1)) := by
    rw [hdecomp w, hdecomp v, hright]
    apply Finset.sum_congr rfl
    intro j _
    rw [hleft]
    apply Finset.sum_congr rfl
    intro k _
    rw [c.smul_left, InnerProductSpace.Core.inner_smul_right]
    ring
  exact congrArg (fun z : ℂ => 2 * z.re) hexpand

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
