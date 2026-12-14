/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.SeveralComplexVariables.HolomorphicZeroSetDiskUnconditional
public import LowDimensionalTopology.Geometry.SeveralComplexVariables.InjectiveHolomorphicJacobian

/-!
# The original injective holomorphic Jacobian with zero-set disks supplied

These direct consumers supply the proved scalar disk proposition to the
existing zero-derivative contradiction and finite-dimensional induction.
The original domains, maps, standard-coordinate Jacobians and remaining
hypotheses are retained. The induction's one-variable univalence input is
the credited Apache-2.0 theorem of Wu Xiaobin used by the imported module.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.SeveralComplexVariables

/-- An analytic vector map with zero derivative on a nonempty proper scalar
analytic zero set is not injective on the same original domain. -/
theorem not_injOn_of_fderiv_zero_on_zero_set_unconditional
    {n : ℕ} (hn : 2 ≤ n) {D : Set (Fin n → ℂ)}
    (hD : IsOpen D) (hDc : IsPreconnected D)
    {g : (Fin n → ℂ) → ℂ} (hg : AnalyticOnNhd ℂ g D)
    (hzero : ∃ z ∈ D, g z = 0) (hproper : ∃ z ∈ D, g z ≠ 0)
    {F : (Fin n → ℂ) → (Fin n → ℂ)} (hF : AnalyticOnNhd ℂ F D)
    (hDF : ∀ z ∈ D, g z = 0 → fderiv ℂ F z = 0) :
    ¬Set.InjOn F D :=
  not_injOn_of_fderiv_zero_on_zero_set holomorphicZeroSetContainsDisk
    hn hD hDc hg hzero hproper hF hDF

/-- The derivative of every original injective analytic map in positive
finite complex dimension is injective at every original domain point. -/
theorem fderiv_injective_of_injOn_unconditional :
    ∀ (n : ℕ), 1 ≤ n → ∀ (D : Set (Fin n → ℂ)), IsOpen D → IsPreconnected D →
      ∀ (F : (Fin n → ℂ) → (Fin n → ℂ)), AnalyticOnNhd ℂ F D → Set.InjOn F D →
        ∀ a ∈ D, Function.Injective (fderiv ℂ F a) :=
  fderiv_injective_of_injOn holomorphicZeroSetContainsDisk

/-- The actual standard-coordinate complex Jacobian of the original
injective holomorphic map is nowhere zero. -/
theorem finiteComplexJacobian_ne_zero_of_injOn_unconditional
    {n : ℕ} (hn : 1 ≤ n) {D : Set (Fin n → ℂ)}
    (hD : IsOpen D) (hDc : IsPreconnected D)
    {F : (Fin n → ℂ) → (Fin n → ℂ)} (hF : AnalyticOnNhd ℂ F D)
    (hInj : Set.InjOn F D) {a : Fin n → ℂ} (ha : a ∈ D) :
    finiteComplexJacobian F a ≠ 0 :=
  finiteComplexJacobian_ne_zero_of_injOn holomorphicZeroSetContainsDisk hn hD hDc hF hInj ha

end LowDimensionalTopology.Geometry.SeveralComplexVariables
