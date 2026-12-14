module

public import LowDimensionalTopology.Geometry.Surfaces.EssentialSimpleClassHomeomorph

/-! Composition and homotopy preserve the literal homeomorphism action on
the original essential simple free-class quotient. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LowDimensionalTopology.Geometry.Surfaces

universe u v w
variable {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The actual postcomposition convention agrees with successive actions. -/
theorem essentialSimpleFreeClassEquiv_trans_apply
    (e : X ≃ₜ Y) (f : Y ≃ₜ Z) (a : EssentialSimpleFreeClass X) :
    essentialSimpleFreeClassEquiv (e.trans f) a =
      essentialSimpleFreeClassEquiv f (essentialSimpleFreeClassEquiv e a) := by
  refine Quotient.inductionOn a ?_
  intro c
  rfl

/-- An actual free homotopy of ambient maps gives the same action on
every original simple free class. -/
theorem essentialSimpleFreeClassEquiv_apply_eq_of_homotopic
    {e f : X ≃ₜ Y}
    (h : ContinuousMap.Homotopic (ContinuousMap.ofClass e) (ContinuousMap.ofClass f))
    (a : EssentialSimpleFreeClass X) :
    essentialSimpleFreeClassEquiv e a = essentialSimpleFreeClassEquiv f a := by
  refine Quotient.inductionOn a ?_
  intro c
  apply ((c.mapHomeomorph e).freeClass_eq_iff (c.mapHomeomorph f)).mpr
  exact Or.inl (h.comp (ContinuousMap.Homotopic.refl c.val))

/-- The original identity map acts identically on the original class quotient. -/
theorem essentialSimpleFreeClassEquiv_refl_apply (a : EssentialSimpleFreeClass X) :
    essentialSimpleFreeClassEquiv (Homeomorph.refl X) a = a := by
  refine Quotient.inductionOn a ?_
  intro c
  rfl

end LowDimensionalTopology.Geometry.Surfaces
