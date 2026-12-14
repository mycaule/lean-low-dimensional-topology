/-
Selected matrix-group definitions from
xiaodaonaoyangyang-prog/takhtajan_teo_wp, commit
8f343944cb72613d5e5b76e23e6717ee06079637,
TakhtajanTeo/Ch1/S1_3_Fuchsian.lean. Apache-2.0.
The mathematical namespace and definitions are retained; imports are reduced.
-/
module

public import LowDimensionalTopology.External.LiZhongQC.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Topology.Algebra.Group.Matrix

@[expose] public section
noncomputable section
set_option autoImplicit false

open Complex
open scoped ComplexConjugate

namespace TakhtajanTeo

abbrev SL2C := Matrix.SpecialLinearGroup (Fin 2) ℂ

/-- The finite Möbius coordinate, with zero at the pole. -/
def mob (g : SL2C) (z : ℂ) : ℂ := (g 0 0 * z + g 0 1) / (g 1 0 * z + g 1 1)

/-- The determinant-one conjugate-entry normal form of SU(1,1). -/
def IsSU11 (g : SL2C) : Prop :=
  g 1 0 = conj (g 0 1) ∧ g 1 1 = conj (g 0 0)

/-- The source discrete matrix model of a Fuchsian group. -/
def IsFuchsian (Γ : Subgroup SL2C) : Prop :=
  (∀ g ∈ Γ, IsSU11 g) ∧ DiscreteTopology Γ

end TakhtajanTeo
