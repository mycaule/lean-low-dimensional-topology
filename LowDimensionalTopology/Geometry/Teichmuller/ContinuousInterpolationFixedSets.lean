/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.Nat.Prime.Basic

/-! A continuous interpolation contracts every nonempty invariant fixed
set. Finite real coordinates restrict to these sets. This separates the
elementary cyclic reduction from the prime-order fixed-point theorem. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LowDimensionalTopology.Geometry.Teichmuller

universe u

/-- A finite-dimensional witness requiring only a continuous injection. -/
def HasFiniteEuclideanInjection (Y : Type u) [TopologicalSpace Y] : Prop :=
  ∃ n : ℕ, ∃ e : Y → (Fin n → ℝ), Continuous e ∧ Function.Injective e

/-- The prime-order input, including its essential finite-dimensional
hypothesis. A homeomorphism whose period divides the prime is allowed. -/
def PrimeOrderFiniteDimensionalFixedPoint : Prop :=
  ∀ (Y : Type u) [TopologicalSpace Y] [ContractibleSpace Y],
    HasFiniteEuclideanInjection Y → ∀ p : ℕ, Nat.Prime p →
      ∀ f : Y ≃ₜ Y, f ^ p = 1 → ∃ y : Y, f y = y

/-- A jointly continuous choice of paths between all pairs of points. -/
structure ContinuousInterpolation (Y : Type u) [TopologicalSpace Y] where
  interpolate : Y → Y → unitInterval → Y
  continuous_interpolate : Continuous
    (fun p : unitInterval × (Y × Y) => interpolate p.2.1 p.2.2 p.1)
  at_zero : ∀ x y, interpolate x y 0 = x
  at_one : ∀ x y, interpolate x y 1 = y

namespace ContinuousInterpolation

variable {Y : Type u} [TopologicalSpace Y]

/-- Equivariance of the chosen paths under a given homeomorphism. -/
def Equivariant (C : ContinuousInterpolation Y) (f : Y ≃ₜ Y) : Prop :=
  ∀ x y t, f (C.interpolate x y t) = C.interpolate (f x) (f y) t

/-- Contraction to any specified point using the actual interpolation. -/
theorem contractibleSpace (C : ContinuousInterpolation Y) (y : Y) :
    ContractibleSpace Y := by
  apply (contractible_iff_id_nullhomotopic Y).mpr
  refine ⟨y, ⟨?_⟩⟩
  refine
    { toFun := fun p => C.interpolate p.2 y p.1
      continuous_toFun := ?_
      map_zero_left := fun x => C.at_zero x y
      map_one_left := fun x => C.at_one x y }
  exact C.continuous_interpolate.comp
    (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))

/-- Restrict an interpolation to a set closed under its chosen paths. -/
def subtype (C : ContinuousInterpolation Y) (S : Set Y)
    (hS : ∀ x ∈ S, ∀ y ∈ S, ∀ t, C.interpolate x y t ∈ S) :
    ContinuousInterpolation S where
  interpolate x y t := ⟨C.interpolate x.val y.val t, hS x.val x.property y.val y.property t⟩
  continuous_interpolate := (C.continuous_interpolate.comp
    (continuous_fst.prodMk
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))))).subtype_mk _
  at_zero x y := Subtype.ext (C.at_zero x.val y.val)
  at_one x y := Subtype.ext (C.at_one x.val y.val)

/-- Fixed points of an equivariant homeomorphism are closed under the
chosen interpolation, without a connectedness assumption. -/
theorem fixedSet_closed (C : ContinuousInterpolation Y) (f : Y ≃ₜ Y)
    (hf : C.Equivariant f) :
    ∀ x ∈ {y | f y = y}, ∀ y ∈ {y | f y = y}, ∀ t,
      C.interpolate x y t ∈ {y | f y = y} := by
  intro x hx y hy t
  change f (C.interpolate x y t) = C.interpolate x y t
  rw [hf x y t, hx, hy]

/-- Equivariance passes to every nonnegative iterate. -/
theorem equivariant_pow (C : ContinuousInterpolation Y) (f : Y ≃ₜ Y)
    (hf : C.Equivariant f) (n : ℕ) : C.Equivariant (f ^ n) := by
  induction n with
  | zero => intro x y t; rfl
  | succ n ih =>
    intro x y t
    simp only [pow_succ', Homeomorph.mul_apply]
    rw [ih x y t, hf]

end ContinuousInterpolation

/-- A subset inherits the original finite real coordinates. -/
theorem HasFiniteEuclideanInjection.subtype {Y : Type u} [TopologicalSpace Y]
    (hY : HasFiniteEuclideanInjection Y) (S : Set Y) :
    HasFiniteEuclideanInjection S := by
  obtain ⟨n, e, he, hi⟩ := hY
  exact ⟨n, fun x => e x.val, he.comp continuous_subtype_val,
    hi.comp Subtype.val_injective⟩

end LowDimensionalTopology.Geometry.Teichmuller
