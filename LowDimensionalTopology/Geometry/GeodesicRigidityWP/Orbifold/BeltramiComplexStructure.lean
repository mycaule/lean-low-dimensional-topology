module

public import LowDimensionalTopology.Geometry.GeodesicRigidityWP.Orbifold.ComplexStructure

/-!
# Recovering holomorphicity from Beltrami coefficients

The usual complex structure acts by multiplication by `i` on Beltrami
coefficients. The coefficient pullback law then forces the differential of
each orbifold parametrization to commute with these complex structures.
Faithfulness is proved from the real WP tensor, rather than postulated as a
separate injectivity condition. Consequently the same map which has tensor
factor two also preserves the usual Beltrami complex structures.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ComplexConjugate Manifold ContDiff ENNReal

namespace LowDimensionalTopology.Geometry.GeodesicRigidityWP.Orbifold

universe uE uH uO uT uT₁₁ uT₀₄ uS₀ uS₁ uS₁₁ uS₀₄

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type uH} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)

namespace BeltramiPresentation

variable {P : Type uT} [TopologicalSpace P] [ChartedSpace H P]
  {S : Type uS₁} [MeasurableSpace S]

/-- Vanishing only at zero of the integral square norm makes the actual
coefficient representation faithful up to area-null sets. -/
theorem eq_of_coefficient_ae (B : BeltramiPresentation I P S)
    (hnondegenerate : ∀ p v, B.realTensor p v v = 0 → v = 0)
    (p : P) (v w : TangentSpace I p)
    (h : (B.coefficient p v) =ᵐ[B.area p] B.coefficient p w) : v = w := by
  apply sub_eq_zero.mp
  apply hnondegenerate p (v - w)
  have hz : B.pairing p (v - w) (v - w) = 0 := by
    unfold pairing
    calc
      _ = ∫ _ : S, (0 : ℂ) ∂B.area p := by
        apply integral_congr_ae
        filter_upwards [h] with z hz
        simp only [map_sub, Pi.sub_apply, hz, sub_self, zero_mul]
      _ = 0 := integral_zero _ _
  rw [realTensor, hz, Complex.zero_re]

end BeltramiPresentation

section SingleCover

variable {O : Type uO} [TopologicalSpace O] [ChartedSpace H O]
  {T : Type uT} [TopologicalSpace T] [ChartedSpace H T]
  {S₀ : Type uS₀} [MeasurableSpace S₀] {S₁ : Type uS₁} [MeasurableSpace S₁]

/-- Complex linearity of the parameter differential follows from the actual
Beltrami pullback formula, the usual coefficient action of `J`, and
nondegeneracy of the target WP integral tensor. -/
theorem BeltramiCoverPullback.commutes_of_coefficient_complexLinear
    {A : O ≃ₘ⟮I, I⟯ T} {d : ℕ}
    {B₀ : BeltramiPresentation I O S₀} {B₁ : BeltramiPresentation I T S₁}
    (C : BeltramiCoverPullback I A d B₀ B₁)
    (J₀ : (p : O) → TangentSpace I p → TangentSpace I p)
    (J₁ : (p : T) → TangentSpace I p → TangentSpace I p)
    (hJ₀ : ∀ p v, (B₀.coefficient p (J₀ p v)) =ᵐ[B₀.area p]
      fun z => Complex.I * B₀.coefficient p v z)
    (hJ₁ : ∀ p v, (B₁.coefficient p (J₁ p v)) =ᵐ[B₁.area p]
      fun z => Complex.I * B₁.coefficient p v z)
    (hnondegenerate : ∀ p v, B₁.realTensor p v v = 0 → v = 0)
    (p : O) (v : TangentSpace I p) :
    mfderiv I I A p (J₀ p v) = J₁ (A p) (mfderiv I I A p v) := by
  apply B₁.eq_of_coefficient_ae I hnondegenerate (A p)
  have hbase : ∀ᵐ z ∂B₁.area (A p),
      B₀.coefficient p (J₀ p v) (C.projection p z) =
        Complex.I * B₀.coefficient p v (C.projection p z) := by
    have hmap : ∀ᵐ z ∂Measure.map (C.projection p) (B₁.area (A p)),
        B₀.coefficient p (J₀ p v) z = Complex.I * B₀.coefficient p v z := by
      rw [(C.cover p).map_eq_degree_smul]
      exact Measure.ae_smul_measure (hJ₀ p v) (d : ℝ≥0∞)
    exact ae_of_ae_map (C.cover p).measurable_projection.aemeasurable hmap
  filter_upwards [C.coefficient_pullback p (J₀ p v), C.coefficient_pullback p v,
    hbase, hJ₁ (A p) (mfderiv I I A p v)] with z hsourceJ hsource hbaseJ htargetJ
  rw [hsourceJ, hbaseJ, htargetJ, hsource]
  ring

end SingleCover

section ComplexityOne

variable {O : Type uO} [TopologicalSpace O] [ChartedSpace H O]
  {T₁₁ : Type uT₁₁} [TopologicalSpace T₁₁] [ChartedSpace H T₁₁]
  {T₀₄ : Type uT₀₄} [TopologicalSpace T₀₄] [ChartedSpace H T₀₄]
  {S₀ : Type uS₀} [MeasurableSpace S₀]
  {S₁₁ : Type uS₁₁} [MeasurableSpace S₁₁]
  {S₀₄ : Type uS₀₄} [MeasurableSpace S₀₄]

/-- The two concrete covering formulas force the induced comparison map to
preserve the usual Beltrami complex structures. Holomorphicity of either
parametrization is therefore unnecessary as an additional hypothesis. -/
theorem complexityOneDiffeomorph_commutes_of_beltrami
    {B₀ : BeltramiPresentation I O S₀}
    {B₁₁ : BeltramiPresentation I T₁₁ S₁₁}
    {B₀₄ : BeltramiPresentation I T₀₄ S₀₄}
    (A₁₁ : O ≃ₘ⟮I, I⟯ T₁₁) (A₀₄ : O ≃ₘ⟮I, I⟯ T₀₄)
    (C₁₁ : BeltramiCoverPullback I A₁₁ 2 B₀ B₁₁)
    (C₀₄ : BeltramiCoverPullback I A₀₄ 4 B₀ B₀₄)
    (J₀ : (p : O) → TangentSpace I p → TangentSpace I p)
    (J₁₁ : (p : T₁₁) → TangentSpace I p → TangentSpace I p)
    (J₀₄ : (p : T₀₄) → TangentSpace I p → TangentSpace I p)
    (hJ₀ : ∀ p v, (B₀.coefficient p (J₀ p v)) =ᵐ[B₀.area p]
      fun z => Complex.I * B₀.coefficient p v z)
    (hJ₁₁ : ∀ p v, (B₁₁.coefficient p (J₁₁ p v)) =ᵐ[B₁₁.area p]
      fun z => Complex.I * B₁₁.coefficient p v z)
    (hJ₀₄ : ∀ p v, (B₀₄.coefficient p (J₀₄ p v)) =ᵐ[B₀₄.area p]
      fun z => Complex.I * B₀₄.coefficient p v z)
    (hnondegenerate₁₁ : ∀ p v, B₁₁.realTensor p v v = 0 → v = 0)
    (hnondegenerate₀₄ : ∀ p v, B₀₄.realTensor p v v = 0 → v = 0)
    (p : T₁₁) (v : TangentSpace I p) :
    mfderiv I I (complexityOneDiffeomorph I A₁₁ A₀₄) p (J₁₁ p v) =
      J₀₄ (complexityOneDiffeomorph I A₁₁ A₀₄ p)
        (mfderiv I I (complexityOneDiffeomorph I A₁₁ A₀₄) p v) :=
  complexityOneDiffeomorph_commutes I A₁₁ A₀₄ J₀ J₁₁ J₀₄
    (C₁₁.commutes_of_coefficient_complexLinear I J₀ J₁₁ hJ₀ hJ₁₁ hnondegenerate₁₁)
    (C₀₄.commutes_of_coefficient_complexLinear I J₀ J₀₄ hJ₀ hJ₀₄ hnondegenerate₀₄) p v

/-- The same induced map has exact tensor factor two and preserves the usual
Beltrami complex structures. This is the combined interface for Kähler
curvature pullback and constant metric rescaling. -/
theorem exists_complexityOne_realTensorHomothety_complexLinear
    (B₀ : BeltramiPresentation I O S₀)
    (B₁₁ : BeltramiPresentation I T₁₁ S₁₁)
    (B₀₄ : BeltramiPresentation I T₀₄ S₀₄)
    (J₀ : (p : O) → TangentSpace I p → TangentSpace I p)
    (J₁₁ : (p : T₁₁) → TangentSpace I p → TangentSpace I p)
    (J₀₄ : (p : T₀₄) → TangentSpace I p → TangentSpace I p)
    (hJ₀ : ∀ p v, (B₀.coefficient p (J₀ p v)) =ᵐ[B₀.area p]
      fun z => Complex.I * B₀.coefficient p v z)
    (hJ₁₁ : ∀ p v, (B₁₁.coefficient p (J₁₁ p v)) =ᵐ[B₁₁.area p]
      fun z => Complex.I * B₁₁.coefficient p v z)
    (hJ₀₄ : ∀ p v, (B₀₄.coefficient p (J₀₄ p v)) =ᵐ[B₀₄.area p]
      fun z => Complex.I * B₀₄.coefficient p v z)
    (hnondegenerate₁₁ : ∀ p v, B₁₁.realTensor p v v = 0 → v = 0)
    (hnondegenerate₀₄ : ∀ p v, B₀₄.realTensor p v v = 0 → v = 0)
    (h : LowDimensionalTopology.Unproved.GeodesicRigidityWP.BrockMargalitOrbifoldPullback
      I B₀ B₁₁ B₀₄) :
    ∃ F : T₁₁ ≃ₘ⟮I, I⟯ T₀₄,
      (∀ p v w, B₀₄.realTensor (F p) (mfderiv I I F p v) (mfderiv I I F p w) =
        2 * B₁₁.realTensor p v w) ∧
      (∀ p v, mfderiv I I F p (J₁₁ p v) = J₀₄ (F p) (mfderiv I I F p v)) := by
  obtain ⟨A₁₁, A₀₄, ⟨C₁₁⟩, ⟨C₀₄⟩⟩ := h
  exact ⟨complexityOneDiffeomorph I A₁₁ A₀₄,
    complexityOneDiffeomorph_realTensor I A₁₁ A₀₄ C₁₁ C₀₄,
    complexityOneDiffeomorph_commutes_of_beltrami I A₁₁ A₀₄ C₁₁ C₀₄ J₀ J₁₁ J₀₄
      hJ₀ hJ₁₁ hJ₀₄ hnondegenerate₁₁ hnondegenerate₀₄⟩

end ComplexityOne

end LowDimensionalTopology.Geometry.GeodesicRigidityWP.Orbifold
