module
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.GroupTheory.OrderOfElement

/-! Actual conjugation of homeomorphisms retains their order and exact fixed sets. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
namespace LowDimensionalTopology.Geometry.Surfaces

/-- Conjugation is a genuine equivalence of the whole homeomorphism groups. -/
def homeomorphConjugation {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : (X ≃ₜ X) ≃* (Y ≃ₜ Y) where
  toFun J := e.symm.trans (J.trans e)
  invFun K := e.trans (K.trans e.symm)
  left_inv J := by ext x; simp
  right_inv K := by ext y; simp
  map_mul' J K := by ext y; simp

@[simp]
theorem homeomorphConjugation_apply
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (J : X ≃ₜ X) (y : Y) :
    homeomorphConjugation e J y = e (J (e.symm y)) := rfl

theorem homeomorphConjugation_orderOf
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (J : X ≃ₜ X) :
    orderOf (homeomorphConjugation e J) = orderOf J :=
  orderOf_injective (homeomorphConjugation e).toMonoidHom (homeomorphConjugation e).injective J

theorem homeomorphConjugation_involutive
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (J : X ≃ₜ X) (hJ : Function.Involutive J) :
    Function.Involutive (homeomorphConjugation e J) := by
  intro y
  simp only [homeomorphConjugation_apply, e.symm_apply_apply]
  rw [hJ (e.symm y), e.apply_symm_apply]

/-- No fixed points are lost or added under the actual whole conjugation. -/
theorem homeomorphConjugation_fixed_set
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (J : X ≃ₜ X) :
    {y | homeomorphConjugation e J y = y} = e '' {x | J x = x} := by
  ext y
  constructor
  · intro hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    apply e.injective
    exact hy.trans (e.apply_symm_apply y).symm
  · rintro ⟨x, hx, rfl⟩
    change e (J (e.symm (e x))) = e x
    rw [e.symm_apply_apply]
    exact congrArg e hx

end LowDimensionalTopology.Geometry.Surfaces
