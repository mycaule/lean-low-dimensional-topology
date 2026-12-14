/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Group
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.Group.Conj
public import Mathlib.Data.Fintype.Perm

/-!
# Genuine free bases realizing all three cuff label permutations

The cycle `(b₀,b₁) ↦ (b₁,(b₁*b₀)⁻¹)` is an actual order-three free-group
automorphism, so its three coherent peripheral words cycle exactly. Swapping
the two basis elements exchanges the first two words and changes the third
only by a computed inner conjugation. These two genuine basis changes realize
all six permutations of the three peripheral conjugacy classes.

The finite permutation table is verified by kernel `decide`; no evaluation
axiom or peripheral-basis certificate is added. This algebra allows the actual
geometric cuff family to retain any prescribed three labels in subsequent
original-surface consumers.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
namespace LowDimensionalTopology.Geometry.Surfaces

/-- The three coherent actual pants peripheral words of a rank-two basis. -/
def pantsBasisPeripheralWord {G : Type*} [Group G] (b : FreeGroupBasis (Fin 2) G) (i : Fin 3) : G :=
  ![b 0, b 1, (b 1 * b 0)⁻¹] i

def pantsFreeGroupCycleHom : FreeGroup (Fin 2) →* FreeGroup (Fin 2) :=
  FreeGroup.lift ![FreeGroup.of 1, (FreeGroup.of 1 * FreeGroup.of 0)⁻¹]

theorem pantsFreeGroupCycleHom_cube :
    pantsFreeGroupCycleHom.comp (pantsFreeGroupCycleHom.comp pantsFreeGroupCycleHom) =
      MonoidHom.id (FreeGroup (Fin 2)) := by
  ext i
  fin_cases i <;> simp [pantsFreeGroupCycleHom]

/-- The genuine order-three Nielsen change of free generators. -/
def pantsFreeGroupCycle : FreeGroup (Fin 2) ≃* FreeGroup (Fin 2) where
  toFun := pantsFreeGroupCycleHom
  invFun := pantsFreeGroupCycleHom ∘ pantsFreeGroupCycleHom
  left_inv x := DFunLike.congr_fun pantsFreeGroupCycleHom_cube x
  right_inv x := DFunLike.congr_fun pantsFreeGroupCycleHom_cube x
  map_mul' := pantsFreeGroupCycleHom.map_mul

/-- The basis `(b₁,(b₁*b₀)⁻¹)` is produced by an actual free-group automorphism. -/
def pantsPeripheralCycleBasis {G : Type*} [Group G] (b : FreeGroupBasis (Fin 2) G) :
    FreeGroupBasis (Fin 2) G :=
  b.map ((b.repr.trans pantsFreeGroupCycle).trans b.repr.symm)

theorem pantsPeripheralCycleBasis_zero {G : Type*} [Group G] (b : FreeGroupBasis (Fin 2) G) :
    pantsPeripheralCycleBasis b 0 = b 1 := by
  change b.repr.symm (pantsFreeGroupCycle (b.repr (b 0))) = _
  rw [b.repr_apply_coe]
  change b.repr.symm (pantsFreeGroupCycleHom (FreeGroup.of 0)) = _
  simp only [pantsFreeGroupCycleHom, FreeGroup.lift_apply_of]
  rfl

theorem pantsPeripheralCycleBasis_one {G : Type*} [Group G] (b : FreeGroupBasis (Fin 2) G) :
    pantsPeripheralCycleBasis b 1 = (b 1 * b 0)⁻¹ := by
  change b.repr.symm (pantsFreeGroupCycle (b.repr (b 1))) = _
  rw [b.repr_apply_coe]
  change b.repr.symm (pantsFreeGroupCycleHom (FreeGroup.of 1)) = _
  simp only [pantsFreeGroupCycleHom, FreeGroup.lift_apply_of]
  change b.repr.symm ((FreeGroup.of 1 * FreeGroup.of 0)⁻¹) = _
  rw [map_inv, map_mul]
  rfl

/-- Swapping the two actual free generators is another genuine basis. -/
def pantsPeripheralSwapBasis {G : Type*} [Group G] (b : FreeGroupBasis (Fin 2) G) :
    FreeGroupBasis (Fin 2) G := b.reindex (Equiv.swap 0 1)

def pantsPeripheralCyclePerm : Fin 3 ≃ Fin 3 := (Equiv.swap 0 1).trans (Equiv.swap 0 2)
def pantsPeripheralSwapPerm : Fin 3 ≃ Fin 3 := Equiv.swap 0 1

theorem pantsPeripheralCycleBasis_words {G : Type*} [Group G]
    (b : FreeGroupBasis (Fin 2) G) (i : Fin 3) :
    pantsBasisPeripheralWord (pantsPeripheralCycleBasis b) i =
      pantsBasisPeripheralWord b (pantsPeripheralCyclePerm i) := by
  fin_cases i
  · change pantsPeripheralCycleBasis b 0 = b 1
    exact pantsPeripheralCycleBasis_zero b
  · change pantsPeripheralCycleBasis b 1 = (b 1 * b 0)⁻¹
    exact pantsPeripheralCycleBasis_one b
  · change (pantsPeripheralCycleBasis b 1 * pantsPeripheralCycleBasis b 0)⁻¹ = b 0
    rw [pantsPeripheralCycleBasis_zero, pantsPeripheralCycleBasis_one]
    group

/-- The swap permutes the same three peripheral conjugacy classes. Its third
word changes only by an explicitly computed actual inner conjugation. -/
theorem pantsPeripheralSwapBasis_words {G : Type*} [Group G]
    (b : FreeGroupBasis (Fin 2) G) (i : Fin 3) :
    IsConj (pantsBasisPeripheralWord (pantsPeripheralSwapBasis b) i)
      (pantsBasisPeripheralWord b (pantsPeripheralSwapPerm i)) := by
  fin_cases i
  · change IsConj (pantsPeripheralSwapBasis b 0) (b 1)
    have he : pantsPeripheralSwapBasis b 0 = b 1 := by simp [pantsPeripheralSwapBasis, FreeGroupBasis.reindex_apply]
    rw [he]
  · change IsConj (pantsPeripheralSwapBasis b 1) (b 0)
    have he : pantsPeripheralSwapBasis b 1 = b 0 := by simp [pantsPeripheralSwapBasis, FreeGroupBasis.reindex_apply]
    rw [he]
  · apply isConj_iff.mpr
    refine ⟨(b 0)⁻¹, ?_⟩
    change (b 0)⁻¹ * (pantsPeripheralSwapBasis b 1 * pantsPeripheralSwapBasis b 0)⁻¹ * ((b 0)⁻¹)⁻¹ =
      (b 1 * b 0)⁻¹
    have h0 : pantsPeripheralSwapBasis b 0 = b 1 := by simp [pantsPeripheralSwapBasis, FreeGroupBasis.reindex_apply]
    have h1 : pantsPeripheralSwapBasis b 1 = b 0 := by simp [pantsPeripheralSwapBasis, FreeGroupBasis.reindex_apply]
    rw [h0, h1]
    group


private theorem peripheral_basis_rel_comp
    {G : Type*} [Group G] (b₀ b₁ b₂ : FreeGroupBasis (Fin 2) G)
    (s t : Fin 3 ≃ Fin 3)
    (h₁ : ∀ i, IsConj (pantsBasisPeripheralWord b₁ i) (pantsBasisPeripheralWord b₀ (s i)))
    (h₂ : ∀ i, IsConj (pantsBasisPeripheralWord b₂ i) (pantsBasisPeripheralWord b₁ (t i))) :
    ∀ i, IsConj (pantsBasisPeripheralWord b₂ i) (pantsBasisPeripheralWord b₀ ((t.trans s) i)) :=
  fun i => (h₂ i).trans (h₁ (t i))

private theorem peripheral_cycle_rel
    {G : Type*} [Group G] (b : FreeGroupBasis (Fin 2) G) (i : Fin 3) :
    IsConj (pantsBasisPeripheralWord (pantsPeripheralCycleBasis b) i)
      (pantsBasisPeripheralWord b (pantsPeripheralCyclePerm i)) := by
  rw [pantsPeripheralCycleBasis_words]

private def pantsPeripheralPermutationList : Fin 6 → (Fin 3 ≃ Fin 3) :=
  ![Equiv.refl _, pantsPeripheralSwapPerm, pantsPeripheralCyclePerm,
    pantsPeripheralSwapPerm.trans pantsPeripheralCyclePerm,
    pantsPeripheralCyclePerm.trans pantsPeripheralCyclePerm,
    pantsPeripheralSwapPerm.trans (pantsPeripheralCyclePerm.trans pantsPeripheralCyclePerm)]

private theorem pantsPeripheralPermutationList_surjective :
    Function.Surjective pantsPeripheralPermutationList := by decide

/-- Every prescribed permutation of the three actual peripheral conjugacy
classes is realized by a genuine free basis. The cyclic change and swap above
are actual automorphisms; this does not merely rename three arbitrary words. -/
theorem pantsPeripheralBasis_permute_conjugacy
    {G : Type*} [Group G] (b : FreeGroupBasis (Fin 2) G) (s : Fin 3 ≃ Fin 3) :
    ∃ b' : FreeGroupBasis (Fin 2) G,
      ∀ i, IsConj (pantsBasisPeripheralWord b' i) (pantsBasisPeripheralWord b (s i)) := by
  obtain ⟨n, rfl⟩ := pantsPeripheralPermutationList_surjective s
  fin_cases n
  · exact ⟨b, fun i => IsConj.refl _⟩
  · exact ⟨pantsPeripheralSwapBasis b, pantsPeripheralSwapBasis_words b⟩
  · exact ⟨pantsPeripheralCycleBasis b, peripheral_cycle_rel b⟩
  · exact ⟨pantsPeripheralSwapBasis (pantsPeripheralCycleBasis b),
      peripheral_basis_rel_comp b (pantsPeripheralCycleBasis b)
        (pantsPeripheralSwapBasis (pantsPeripheralCycleBasis b))
        pantsPeripheralCyclePerm pantsPeripheralSwapPerm (peripheral_cycle_rel b)
        (pantsPeripheralSwapBasis_words (pantsPeripheralCycleBasis b))⟩
  · exact ⟨pantsPeripheralCycleBasis (pantsPeripheralCycleBasis b),
      peripheral_basis_rel_comp b (pantsPeripheralCycleBasis b)
        (pantsPeripheralCycleBasis (pantsPeripheralCycleBasis b))
        pantsPeripheralCyclePerm pantsPeripheralCyclePerm (peripheral_cycle_rel b)
        (peripheral_cycle_rel (pantsPeripheralCycleBasis b))⟩
  · let b₂ := pantsPeripheralCycleBasis (pantsPeripheralCycleBasis b)
    have h₂ := peripheral_basis_rel_comp b (pantsPeripheralCycleBasis b) b₂
      pantsPeripheralCyclePerm pantsPeripheralCyclePerm (peripheral_cycle_rel b)
      (peripheral_cycle_rel (pantsPeripheralCycleBasis b))
    exact ⟨pantsPeripheralSwapBasis b₂,
      peripheral_basis_rel_comp b b₂ (pantsPeripheralSwapBasis b₂)
        (pantsPeripheralCyclePerm.trans pantsPeripheralCyclePerm) pantsPeripheralSwapPerm
        h₂ (pantsPeripheralSwapBasis_words b₂)⟩

end LowDimensionalTopology.Geometry.Surfaces
