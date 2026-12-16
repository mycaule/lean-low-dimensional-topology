module

public import LowDimensionalTopology.Geometry.GeodesicRigidityWP.Orbifold.ComplexityOne

/-!
# Complex structures under the common-orbifold parametrizations

This module separates the holomorphic content of the parametrizations from
their measure and coefficient data. The induced comparison map intertwines any
two endomorphism fields intertwined by the original parametrizations. In
particular it preserves the complex structures transported from the common
orbifold. No compatibility condition is added to the covering-integral input.
-/

@[expose] public section
noncomputable section

open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.GeodesicRigidityWP.Orbifold

universe uE uH uO uT₁₁ uT₀₄

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type uH} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {O : Type uO} [TopologicalSpace O] [ChartedSpace H O]
  {T₁₁ : Type uT₁₁} [TopologicalSpace T₁₁] [ChartedSpace H T₁₁]
  {T₀₄ : Type uT₀₄} [TopologicalSpace T₀₄] [ChartedSpace H T₀₄]

/-- The actual derivatives of a parametrization and its inverse cancel. -/
theorem diffeomorph_mfderiv_inverse (A : O ≃ₘ⟮I, I⟯ T₁₁) (p : T₁₁)
    (v : TangentSpace I p) :
    mfderiv I I A (A.symm p) (mfderiv I I A.symm p v) = v := by
  have hcomp : (A : O → T₁₁) ∘ (A.symm : T₁₁ → O) = id :=
    funext A.apply_symm_apply
  rw [← mfderiv_comp_apply p (A.mdifferentiable (by simp) (A.symm p))
    (A.symm.mdifferentiable (by simp) p) v, hcomp, mfderiv_id]
  rfl

/-- Cancellation in the other order, on the common parameter manifold. -/
theorem diffeomorph_mfderiv_inverse_left (A : O ≃ₘ⟮I, I⟯ T₁₁) (p : O)
    (v : TangentSpace I p) :
    mfderiv I I A.symm (A p) (mfderiv I I A p v) = v := by
  have hcomp : (A.symm : T₁₁ → O) ∘ (A : O → T₁₁) = id :=
    funext A.symm_apply_apply
  rw [← mfderiv_comp_apply p (A.symm.mdifferentiable (by simp) (A p))
    (A.mdifferentiable (by simp) p) v, hcomp, mfderiv_id]
  rfl

/-- Push an endomorphism field forward through an actual smooth
parametrization. When the input squares to minus the identity this is its
transported almost-complex structure. -/
def inducedEndomorphism (A : O ≃ₘ⟮I, I⟯ T₁₁)
    (J₀ : (p : O) → TangentSpace I p → TangentSpace I p)
    (p : T₁₁) (v : TangentSpace I p) : TangentSpace I p :=
  mfderiv I I A (A.symm p) (J₀ (A.symm p) (mfderiv I I A.symm p v))

/-- A parametrization intertwines the original and transported fields. -/
theorem mfderiv_inducedEndomorphism (A : O ≃ₘ⟮I, I⟯ T₁₁)
    (J₀ : (p : O) → TangentSpace I p → TangentSpace I p)
    (p : O) (v : TangentSpace I p) :
    mfderiv I I A p (J₀ p v) =
      inducedEndomorphism I A J₀ (A p) (mfderiv I I A p v) := by
  unfold inducedEndomorphism
  rw [diffeomorph_mfderiv_inverse_left]
  exact (congrArg (fun q => mfderiv I I A q (J₀ q v)) (A.symm_apply_apply p)).symm

/-- If both original parametrizations are complex linear on tangent spaces,
their induced comparison map is complex linear on every tangent space. -/
theorem complexityOneDiffeomorph_commutes
    (A₁₁ : O ≃ₘ⟮I, I⟯ T₁₁) (A₀₄ : O ≃ₘ⟮I, I⟯ T₀₄)
    (J₀ : (p : O) → TangentSpace I p → TangentSpace I p)
    (J₁₁ : (p : T₁₁) → TangentSpace I p → TangentSpace I p)
    (J₀₄ : (p : T₀₄) → TangentSpace I p → TangentSpace I p)
    (h₁₁ : ∀ p v, mfderiv I I A₁₁ p (J₀ p v) =
      J₁₁ (A₁₁ p) (mfderiv I I A₁₁ p v))
    (h₀₄ : ∀ p v, mfderiv I I A₀₄ p (J₀ p v) =
      J₀₄ (A₀₄ p) (mfderiv I I A₀₄ p v))
    (p : T₁₁) (v : TangentSpace I p) :
    mfderiv I I (complexityOneDiffeomorph I A₁₁ A₀₄) p (J₁₁ p v) =
      J₀₄ (complexityOneDiffeomorph I A₁₁ A₀₄ p)
        (mfderiv I I (complexityOneDiffeomorph I A₁₁ A₀₄) p v) := by
  have hinv : mfderiv I I A₁₁.symm p (J₁₁ p v) =
      J₀ (A₁₁.symm p) (mfderiv I I A₁₁.symm p v) := by
    have hinj : Function.Injective (mfderiv I I A₁₁ (A₁₁.symm p)) :=
      (show Function.LeftInverse (mfderiv I I A₁₁.symm (A₁₁ (A₁₁.symm p)))
          (mfderiv I I A₁₁ (A₁₁.symm p)) from
        diffeomorph_mfderiv_inverse_left I A₁₁ (A₁₁.symm p)).injective
    apply hinj
    rw [diffeomorph_mfderiv_inverse, h₁₁, diffeomorph_mfderiv_inverse]
    exact (congrArg (fun q => J₁₁ q v) (A₁₁.apply_symm_apply p)).symm
  change mfderiv I I ((A₀₄ : O → T₀₄) ∘ A₁₁.symm) p (J₁₁ p v) =
    J₀₄ (A₀₄ (A₁₁.symm p))
      (mfderiv I I ((A₀₄ : O → T₀₄) ∘ A₁₁.symm) p v)
  rw [mfderiv_comp_apply p (A₀₄.mdifferentiable (by simp) (A₁₁.symm p))
    (A₁₁.symm.mdifferentiable (by simp) p) (J₁₁ p v),
    mfderiv_comp_apply p (A₀₄.mdifferentiable (by simp) (A₁₁.symm p))
      (A₁₁.symm.mdifferentiable (by simp) p) v, hinv, h₀₄]

/-- The comparison map automatically preserves the complex structure induced
on each Teichmüller space by the same common-orbifold parametrization. -/
theorem complexityOneDiffeomorph_inducedEndomorphism
    (A₁₁ : O ≃ₘ⟮I, I⟯ T₁₁) (A₀₄ : O ≃ₘ⟮I, I⟯ T₀₄)
    (J₀ : (p : O) → TangentSpace I p → TangentSpace I p)
    (p : T₁₁) (v : TangentSpace I p) :
    mfderiv I I (complexityOneDiffeomorph I A₁₁ A₀₄) p
      (inducedEndomorphism I A₁₁ J₀ p v) =
      inducedEndomorphism I A₀₄ J₀ (complexityOneDiffeomorph I A₁₁ A₀₄ p)
        (mfderiv I I (complexityOneDiffeomorph I A₁₁ A₀₄) p v) :=
  complexityOneDiffeomorph_commutes I A₁₁ A₀₄ J₀
    (inducedEndomorphism I A₁₁ J₀) (inducedEndomorphism I A₀₄ J₀)
    (mfderiv_inducedEndomorphism I A₁₁ J₀)
    (mfderiv_inducedEndomorphism I A₀₄ J₀) p v

end LowDimensionalTopology.Geometry.GeodesicRigidityWP.Orbifold
