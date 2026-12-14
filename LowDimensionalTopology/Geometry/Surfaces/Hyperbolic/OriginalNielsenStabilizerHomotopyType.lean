module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenStabilizerDeformation
public import LowDimensionalTopology.External.TauCeti.AlgebraicTopology.FundamentalGroup.HomotopyEquiv
public import LowDimensionalTopology.External.TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType

/-!
# The homotopy type of the actual original Nielsen extension

The inclusion and retraction are constructed on the same original S and the
same whole stabilizer quotient using only the complete boundary metric. The
actual strong deformation gives the homotopy equivalence and the fundamental
group equivalence induced by the literal inclusion. For the stronger original
bordered input, its finite CW type and negative Euler characteristic therefore
also belong to this same extension.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace LowDimensionalTopology.Geometry.Surfaces

variable {S : Type} [TopologicalSpace S] {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
  (input : OriginalGeodesicBoundaryInput U A)

/-- The actual original inclusion and fold retraction are homotopy inverses. -/
def OriginalGeodesicBoundaryInput.stabilizerHomotopyEquiv :
    ContinuousMap.HomotopyEquiv S input.stabilizerSurface where
  toFun := input.stabilizerInclusion
  invFun := input.stabilizerRetraction
  left_inv := by
    have h : input.stabilizerRetraction.comp input.stabilizerInclusion = ContinuousMap.id S := by
      ext s
      exact input.stabilizerRetraction_inclusion s
    rw [h]
  right_inv := ⟨input.stabilizerDeformation.toHomotopy.symm⟩

/-- Finite CW type is transported from the original input along its actual
inclusion, without replacing the extension by a chosen finite complex. -/
theorem OriginalBorderedHyperbolicInput.stabilizerFiniteCWType
    (input : OriginalBorderedHyperbolicInput U A) :
    TauCeti.FiniteCWType input.stabilizerSurface := by
  let := input.negative_euler.choose
  exact input.stabilizerHomotopyEquiv.symm.finiteCWType

/-- The actual extension has the same negative Euler characteristic as S. -/
theorem OriginalBorderedHyperbolicInput.stabilizer_negative_euler
    (input : OriginalBorderedHyperbolicInput U A) :
    letI := input.stabilizerFiniteCWType
    TauCeti.eulerChar input.stabilizerSurface < 0 := by
  let := input.stabilizerFiniteCWType
  let := input.negative_euler.choose
  rw [← input.stabilizerHomotopyEquiv.eulerChar_eq]
  exact input.negative_euler.choose_spec

/-- This equivalence computes by applying the original inclusion to loops. -/
def OriginalGeodesicBoundaryInput.stabilizerFundamentalGroupEquiv (s : S) :
    FundamentalGroup S s ≃* FundamentalGroup input.stabilizerSurface (input.stabilizerInclusion s) :=
  MulEquiv.ofBijective (FundamentalGroup.map input.stabilizerInclusion s)
    (input.stabilizerHomotopyEquiv.fundamentalGroup_map_bijective s)

@[simp]
theorem OriginalGeodesicBoundaryInput.stabilizerFundamentalGroupEquiv_apply (s : S)
    (a : FundamentalGroup S s) :
    input.stabilizerFundamentalGroupEquiv s a = FundamentalGroup.map input.stabilizerInclusion s a :=
  rfl

/-- A contractible extension would have Euler characteristic one, contrary
to the negative Euler characteristic retained from the original input. -/
theorem OriginalBorderedHyperbolicInput.stabilizer_not_contractible
    (input : OriginalBorderedHyperbolicInput U A) :
    ¬ ContractibleSpace input.stabilizerSurface := by
  intro h
  let := h
  have hn := input.stabilizer_negative_euler
  rw [TauCeti.eulerChar_of_contractibleSpace] at hn
  norm_num at hn

end LowDimensionalTopology.Geometry.Surfaces
