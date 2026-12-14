/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Topology.PantsPeripheralBasisPermutations
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace LowDimensionalTopology.Geometry.Surfaces

/-- Invert the two actual free generators simultaneously, as a genuine
noncommutative free-group homomorphism. -/
def pantsFreeGroupInvertGeneratorsHom : FreeGroup (Fin 2) →* FreeGroup (Fin 2) :=
  FreeGroup.lift (fun i => (FreeGroup.of i)⁻¹)

theorem pantsFreeGroupInvertGeneratorsHom_square :
    pantsFreeGroupInvertGeneratorsHom.comp pantsFreeGroupInvertGeneratorsHom = MonoidHom.id _ := by
  apply FreeGroup.ext_hom
  intro i
  simp [pantsFreeGroupInvertGeneratorsHom]

/-- A true involutive automorphism inverts the two generators, preserving
all noncommutative word order. -/
def pantsFreeGroupInvertGenerators : FreeGroup (Fin 2) ≃* FreeGroup (Fin 2) where
  toFun := pantsFreeGroupInvertGeneratorsHom
  invFun := pantsFreeGroupInvertGeneratorsHom
  left_inv := fun x => congrArg (fun F : FreeGroup (Fin 2) →* FreeGroup (Fin 2) => F x)
    pantsFreeGroupInvertGeneratorsHom_square
  right_inv := fun x => congrArg (fun F : FreeGroup (Fin 2) →* FreeGroup (Fin 2) => F x)
    pantsFreeGroupInvertGeneratorsHom_square
  map_mul' := pantsFreeGroupInvertGeneratorsHom.map_mul

def pantsPeripheralInverseBasis {G : Type*} [Group G] (b : FreeGroupBasis (Fin 2) G) :
    FreeGroupBasis (Fin 2) G :=
  b.map ((b.repr.trans pantsFreeGroupInvertGenerators).trans b.repr.symm)

theorem pantsPeripheralInverseBasis_apply {G : Type*} [Group G]
    (b : FreeGroupBasis (Fin 2) G) (i : Fin 2) : pantsPeripheralInverseBasis b i = (b i)⁻¹ := by
  change b.repr.symm (pantsFreeGroupInvertGenerators (b.repr (b i))) = _
  simp [pantsFreeGroupInvertGenerators, pantsFreeGroupInvertGeneratorsHom]
  rfl

theorem pantsPeripheralInverseBasis_words {G : Type*} [Group G]
    (b : FreeGroupBasis (Fin 2) G) (i : Fin 3) :
    IsConj (pantsBasisPeripheralWord (pantsPeripheralInverseBasis b) i)
      (pantsBasisPeripheralWord b i)⁻¹ := by
  fin_cases i
  · change IsConj (pantsPeripheralInverseBasis b 0) ((b 0)⁻¹)
    rw [pantsPeripheralInverseBasis_apply]
  · change IsConj (pantsPeripheralInverseBasis b 1) ((b 1)⁻¹)
    rw [pantsPeripheralInverseBasis_apply]
  · apply isConj_iff.mpr
    refine ⟨(b 0)⁻¹, ?_⟩
    change (b 0)⁻¹ * ((pantsPeripheralInverseBasis b 1 * pantsPeripheralInverseBasis b 0)⁻¹) *
      ((b 0)⁻¹)⁻¹ = ((b 1 * b 0)⁻¹)⁻¹
    rw [pantsPeripheralInverseBasis_apply, pantsPeripheralInverseBasis_apply]
    group

end LowDimensionalTopology.Geometry.Surfaces
