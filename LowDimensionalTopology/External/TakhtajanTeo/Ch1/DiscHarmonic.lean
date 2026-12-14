/-
The predicate below is selected from xiaodaonaoyangyang-prog/takhtajan_teo_wp,
commit 8f343944cb72613d5e5b76e23e6717ee06079637,
TakhtajanTeo/Ch1/S8_FiniteDimensional.lean. Released under Apache-2.0.
The mathematical namespace and definition are retained; imports are reduced.
-/
module

public import LowDimensionalTopology.External.LiZhongQC.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section
set_option autoImplicit false

open Complex Set
open scoped ComplexConjugate

namespace TakhtajanTeo

open LiZhongQC

/-- A bounded harmonic Beltrami differential on the disc. -/
def IsHarmonicD (μ : ℂ → ℂ) : Prop :=
  ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ unitDisc ∧
    (∃ C, ∀ z ∈ unitDisc, ‖(1 - ‖z‖ ^ 2) ^ 2 * φ z‖ ≤ C) ∧
      ∀ z ∈ unitDisc, μ z = (1 - ‖z‖ ^ 2) ^ 2 * conj (φ z)

end TakhtajanTeo
