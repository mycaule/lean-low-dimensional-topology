module

public import LowDimensionalTopology.Geometry.GeodesicRigidityWP.Orbifold.BeltramiPresentation
public import LowDimensionalTopology.Geometry.GeodesicRigidityWP.Orbifold.FiniteCoverIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Weil–Petersson pullback along a finite orbifold cover

Beltrami coefficients pull back with a unit complex phase. The two phases
cancel in the mixed density. Finite covering integration then proves the full
tensor scaling, with the covering degree rather than its square or square root.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ComplexConjugate Manifold ContDiff

namespace LowDimensionalTopology.Geometry.GeodesicRigidityWP.Orbifold

universe uE uH uO uT uS₀ uS₁

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type uH} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {O : Type uO} [TopologicalSpace O] [ChartedSpace H O]
  {T : Type uT} [TopologicalSpace T] [ChartedSpace H T]
  {S₀ : Type uS₀} [MeasurableSpace S₀] {S₁ : Type uS₁} [MeasurableSpace S₁]

/-- The concrete covering and the infinitesimal coefficient pullback associated
to an identification of Teichmüller spaces. The tensor scaling is not a field.
The area partition may omit null branch or cone loci. -/
structure BeltramiCoverPullback (A : O ≃ₘ⟮I, I⟯ T) (d : ℕ)
    (B₀ : BeltramiPresentation I O S₀) (B₁ : BeltramiPresentation I T S₁) where
  projection : O → S₁ → S₀
  cover : ∀ p, FiniteSheetedMeasureCover d (B₁.area (A p)) (B₀.area p) (projection p)
  phase : O → S₁ → ℂ
  phase_norm : ∀ p, ∀ᵐ z ∂B₁.area (A p), ‖phase p z‖ = 1
  coefficient_pullback : ∀ p v,
    (fun z => B₁.coefficient (A p) (mfderiv I I A p v) z) =ᵐ[B₁.area (A p)]
      fun z => phase p z * B₀.coefficient p v (projection p z)

namespace BeltramiCoverPullback

variable {I} {A : O ≃ₘ⟮I, I⟯ T} {d : ℕ}
  {B₀ : BeltramiPresentation I O S₀} {B₁ : BeltramiPresentation I T S₁}

/-- Cancellation of the coordinate phase proves covariance of the actual
mixed Beltrami density, including off-diagonal tensor coefficients. -/
theorem density_pullback (C : BeltramiCoverPullback I A d B₀ B₁) (p : O)
    (v w : TangentSpace I p) :
    (fun z => B₁.coefficient (A p) (mfderiv I I A p v) z *
      conj (B₁.coefficient (A p) (mfderiv I I A p w) z)) =ᵐ[B₁.area (A p)]
      fun z => B₀.coefficient p v (C.projection p z) *
        conj (B₀.coefficient p w (C.projection p z)) := by
  filter_upwards [C.coefficient_pullback p v, C.coefficient_pullback p w,
    C.phase_norm p] with z hv hw hphase
  rw [hv, hw, map_mul]
  have hunit : C.phase p z * conj (C.phase p z) = 1 := by
    simp only [Complex.mul_conj', hphase, Complex.ofReal_one, one_pow]
  calc
    (C.phase p z * B₀.coefficient p v (C.projection p z)) *
        (conj (C.phase p z) * conj (B₀.coefficient p w (C.projection p z))) =
      (C.phase p z * conj (C.phase p z)) *
        (B₀.coefficient p v (C.projection p z) *
          conj (B₀.coefficient p w (C.projection p z))) := by ring
    _ = _ := by rw [hunit, one_mul]

/-- The integral Petersson pairing scales by the exact covering degree. -/
theorem pairing_pullback (C : BeltramiCoverPullback I A d B₀ B₁) (p : O)
    (v w : TangentSpace I p) :
    B₁.pairing (A p) (mfderiv I I A p v) (mfderiv I I A p w) =
      (d : ℝ) • B₀.pairing p v w := by
  unfold BeltramiPresentation.pairing
  calc
    _ = ∫ z, B₀.coefficient p v (C.projection p z) *
        conj (B₀.coefficient p w (C.projection p z)) ∂B₁.area (A p) :=
      integral_congr_ae (C.density_pullback p v w)
    _ = _ := (C.cover p).integral_comp
      (fun z => B₀.coefficient p v z * conj (B₀.coefficient p w z)) (B₀.integrable p v w)

/-- Taking real parts gives the full Riemannian tensor pullback formula. -/
theorem realTensor_pullback (C : BeltramiCoverPullback I A d B₀ B₁) (p : O)
    (v w : TangentSpace I p) :
    B₁.realTensor (A p) (mfderiv I I A p v) (mfderiv I I A p w) =
      (d : ℝ) * B₀.realTensor p v w := by
  have h := congrArg Complex.re (C.pairing_pullback p v w)
  simpa only [BeltramiPresentation.realTensor, Complex.smul_re, smul_eq_mul] using h

end BeltramiCoverPullback

end LowDimensionalTopology.Geometry.GeodesicRigidityWP.Orbifold
