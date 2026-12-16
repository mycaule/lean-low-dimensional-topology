module

public import LowDimensionalTopology.Unproved.GeodesicRigidityWP.Orbifold

/-!
# The exact Weil–Petersson tensor factor in complexity one

The maps from the common orbifold Teichmüller space are differentiated as
actual smooth maps. Their two integral pullback formulas have degrees two and
four. Composing the inverse of the first parametrization with the second gives
the required factor two on every pair of tangent vectors.
-/

@[expose] public section
noncomputable section

open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.GeodesicRigidityWP.Orbifold

universe uE uH uO uT₁₁ uT₀₄ uS₀ uS₁₁ uS₀₄

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type uH} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {O : Type uO} [TopologicalSpace O] [ChartedSpace H O]
  {T₁₁ : Type uT₁₁} [TopologicalSpace T₁₁] [ChartedSpace H T₁₁]
  {T₀₄ : Type uT₀₄} [TopologicalSpace T₀₄] [ChartedSpace H T₀₄]
  {S₀ : Type uS₀} [MeasurableSpace S₀]
  {S₁₁ : Type uS₁₁} [MeasurableSpace S₁₁]
  {S₀₄ : Type uS₀₄} [MeasurableSpace S₀₄]

/-- The map induced by the two pullback parametrizations. -/
def complexityOneDiffeomorph (A₁₁ : O ≃ₘ⟮I, I⟯ T₁₁) (A₀₄ : O ≃ₘ⟮I, I⟯ T₀₄) :
    T₁₁ ≃ₘ⟮I, I⟯ T₀₄ := A₁₁.symm.trans A₀₄

/-- The exact tensor comparison follows from covering integration and the
chain rule, including the derivative of the inverse parametrization. -/
theorem complexityOneDiffeomorph_realTensor
    {B₀ : BeltramiPresentation I O S₀}
    {B₁₁ : BeltramiPresentation I T₁₁ S₁₁}
    {B₀₄ : BeltramiPresentation I T₀₄ S₀₄}
    (A₁₁ : O ≃ₘ⟮I, I⟯ T₁₁) (A₀₄ : O ≃ₘ⟮I, I⟯ T₀₄)
    (C₁₁ : BeltramiCoverPullback I A₁₁ 2 B₀ B₁₁)
    (C₀₄ : BeltramiCoverPullback I A₀₄ 4 B₀ B₀₄)
    (p : T₁₁) (v w : TangentSpace I p) :
    B₀₄.realTensor (complexityOneDiffeomorph I A₁₁ A₀₄ p)
      (mfderiv I I (complexityOneDiffeomorph I A₁₁ A₀₄) p v)
      (mfderiv I I (complexityOneDiffeomorph I A₁₁ A₀₄) p w) =
      2 * B₁₁.realTensor p v w := by
  have hcomp : (A₁₁ : O → T₁₁) ∘ (A₁₁.symm : T₁₁ → O) = id :=
    funext A₁₁.apply_symm_apply
  have hD (u : TangentSpace I p) :
      mfderiv I I A₁₁ (A₁₁.symm p) (mfderiv I I A₁₁.symm p u) = u := by
    rw [← mfderiv_comp_apply p
      (A₁₁.mdifferentiable (by simp) (A₁₁.symm p))
      (A₁₁.symm.mdifferentiable (by simp) p) u, hcomp, mfderiv_id]
    rfl
  have h₁₁ : B₁₁.realTensor p v w =
      2 * B₀.realTensor (A₁₁.symm p)
        (mfderiv I I A₁₁.symm p v) (mfderiv I I A₁₁.symm p w) := by
    have hh := C₁₁.realTensor_pullback (A₁₁.symm p)
      (mfderiv I I A₁₁.symm p v) (mfderiv I I A₁₁.symm p w)
    rw [hD v, hD w] at hh
    have hp : B₁₁.realTensor (A₁₁ (A₁₁.symm p)) v w = B₁₁.realTensor p v w :=
      congrArg (fun q => B₁₁.realTensor q v w) (A₁₁.apply_symm_apply p)
    rw [hp] at hh
    exact hh
  change B₀₄.realTensor (A₀₄ (A₁₁.symm p))
    (mfderiv I I ((A₀₄ : O → T₀₄) ∘ A₁₁.symm) p v)
    (mfderiv I I ((A₀₄ : O → T₀₄) ∘ A₁₁.symm) p w) = _
  rw [mfderiv_comp_apply p (A₀₄.mdifferentiable (by simp) (A₁₁.symm p))
    (A₁₁.symm.mdifferentiable (by simp) p) v,
    mfderiv_comp_apply p (A₀₄.mdifferentiable (by simp) (A₁₁.symm p))
      (A₁₁.symm.mdifferentiable (by simp) p) w,
    C₀₄.realTensor_pullback, h₁₁]
  norm_num
  ring

/-- The classical common-orbifold input entails a degree-two homothety of the
actual integral tensors, without assuming any metric scale in that input. -/
theorem exists_complexityOne_realTensorHomothety
    (B₀ : BeltramiPresentation I O S₀)
    (B₁₁ : BeltramiPresentation I T₁₁ S₁₁)
    (B₀₄ : BeltramiPresentation I T₀₄ S₀₄)
    (h : LowDimensionalTopology.Unproved.GeodesicRigidityWP.BrockMargalitOrbifoldPullback
      I B₀ B₁₁ B₀₄) :
    ∃ F : T₁₁ ≃ₘ⟮I, I⟯ T₀₄, ∀ p v w,
      B₀₄.realTensor (F p) (mfderiv I I F p v) (mfderiv I I F p w) =
        2 * B₁₁.realTensor p v w := by
  obtain ⟨A₁₁, A₀₄, ⟨C₁₁⟩, ⟨C₀₄⟩⟩ := h
  exact ⟨complexityOneDiffeomorph I A₁₁ A₀₄,
    complexityOneDiffeomorph_realTensor I A₁₁ A₀₄ C₁₁ C₀₄⟩

/-- Adapter to tensor fields already identified with their actual Beltrami
integral presentations. No assumption is made on a scalar-curvature supremum. -/
theorem exists_complexityOne_tensorHomothety
    (B₀ : BeltramiPresentation I O S₀)
    (B₁₁ : BeltramiPresentation I T₁₁ S₁₁)
    (B₀₄ : BeltramiPresentation I T₀₄ S₀₄)
    (g₁₁ : (p : T₁₁) → TangentSpace I p → TangentSpace I p → ℝ)
    (g₀₄ : (p : T₀₄) → TangentSpace I p → TangentSpace I p → ℝ)
    (h₁₁ : ∀ p v w, g₁₁ p v w = B₁₁.realTensor p v w)
    (h₀₄ : ∀ p v w, g₀₄ p v w = B₀₄.realTensor p v w)
    (h : LowDimensionalTopology.Unproved.GeodesicRigidityWP.BrockMargalitOrbifoldPullback
      I B₀ B₁₁ B₀₄) :
    ∃ F : T₁₁ ≃ₘ⟮I, I⟯ T₀₄, ∀ p v w,
      g₀₄ (F p) (mfderiv I I F p v) (mfderiv I I F p w) = 2 * g₁₁ p v w := by
  obtain ⟨F, hF⟩ := exists_complexityOne_realTensorHomothety I B₀ B₁₁ B₀₄ h
  exact ⟨F, fun p v w => by rw [h₀₄, h₁₁]; exact hF p v w⟩

end LowDimensionalTopology.Geometry.GeodesicRigidityWP.Orbifold
