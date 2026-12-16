module

public import LowDimensionalTopology.Geometry.GeodesicRigidityWP.Orbifold.BeltramiComplexStructure
public import LowDimensionalTopology.Unproved.GeodesicRigidityWP.FiniteType
public import Mathlib.Tactic.Linarith

/-!
# The two complexity-one model metrics

The degree calculation fixes the ratio of the two tensors, hence also the
ratio of all distances. Only one Farey length theorem is needed. In particular
we never identify a tensor factor with a length factor.
-/

@[expose] public section

noncomputable section

open scoped Manifold ContDiff UpperHalfPlane

namespace LowDimensionalTopology.Geometry.GeodesicRigidityWP

open Unproved.GeodesicRigidityWP

variable {T S O : Type*}
  [MetricSpace T] [ChartedSpace ℂ T] [IsManifold 𝓘(ℝ, ℂ) ∞ T]
  [MetricSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]
  [TopologicalSpace O] [ChartedSpace ℂ O]
  (A : WP ℂ T 1 1) (B : WP ℂ S 0 4)
  (D : Orbifold.BeltramiPresentation 𝓘(ℝ, ℂ) O ℍ)

/-- The covering computation specialised to the two actual marked quotients. -/
theorem complexity_one_pullback
    (h : BrockMargalitOrbifoldPullback 𝓘(ℝ, ℂ) D A.beltrami B.beltrami) :
    ∃ F : T ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S, ∀ p v w,
      B.metric.inner (F p) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F p v) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F p w) =
        2 * A.metric.inner p v w :=
  Orbifold.exists_complexityOne_tensorHomothety 𝓘(ℝ, ℂ) D A.beltrami B.beltrami
    (fun p v w => A.metric.inner p v w) (fun p v w => B.metric.inner p v w)
    A.tensor_eq B.tensor_eq h

/-- Positive definiteness of the WP tensor rules out null coefficient directions. -/
theorem WP.nonzero_direction {g n : ℕ} (W : WP ℂ T g n) (p : T)
    (v : TangentSpace 𝓘(ℝ, ℂ) p) (h : W.beltrami.realTensor p v v = 0) : v = 0 := by
  by_contra hv
  exact (W.metric.pos p v hv).ne' ((W.tensor_eq p v v).trans h)

local notation "I" => 𝓘(ℝ, ℂ)

/-- Complex structures represented on the harmonic coefficients by multiplication by i. -/
def BeltramiComplex {P : Type*} [TopologicalSpace P] [ChartedSpace ℂ P]
    (H : Orbifold.BeltramiPresentation I P ℍ)
    (J : (p : P) → TangentSpace I p → TangentSpace I p) : Prop :=
  ∀ p v, H.coefficient p (J p v) =ᵐ[H.area p] fun z => Complex.I * H.coefficient p v z

/-- The very same diffeomorphism has complex-linear derivative for the
Beltrami complex structures. The conclusion uses the original WP tensors. -/
theorem complexity_one_complex_linear
    (J₀ : (p : O) → TangentSpace I p → TangentSpace I p)
    (J₁ : (p : T) → TangentSpace I p → TangentSpace I p)
    (J₂ : (p : S) → TangentSpace I p → TangentSpace I p)
    (h₀ : BeltramiComplex D J₀) (h₁ : BeltramiComplex A.beltrami J₁)
    (h₂ : BeltramiComplex B.beltrami J₂)
    (h : BrockMargalitOrbifoldPullback I D A.beltrami B.beltrami) :
    ∃ F : T ≃ₘ⟮I, I⟯ S,
      (∀ p v w, B.metric.inner (F p) (mfderiv I I F p v) (mfderiv I I F p w) =
        2 * A.metric.inner p v w) ∧
      (∀ p v, mfderiv I I F p (J₁ p v) = J₂ (F p) (mfderiv I I F p v)) := by
  obtain ⟨F, ht, hJ⟩ := Orbifold.exists_complexityOne_realTensorHomothety_complexLinear
    I D A.beltrami B.beltrami J₀ J₁ J₂ h₀ h₁ h₂ A.nonzero_direction B.nonzero_direction h
  exact ⟨F, fun p v w => by rw [A.tensor_eq, B.tensor_eq, ht], hJ⟩

/-- The signs and the exact factor for the metric invariant used in the
proof of rigidity. This is a boundary-distance invariant, distinct from scalar curvature. -/
theorem complexity_one_scores
    (h : BrockMargalitOrbifoldPullback 𝓘(ℝ, ℂ) D A.beltrami B.beltrami)
    (hL : BrockMargalitFarey A) :
    ∃ s, BoundaryScore T s ∧ BoundaryScore S (s / 2) ∧ s < s / 2 ∧ s / 2 < 0 := by
  obtain ⟨F, hF⟩ := complexity_one_pullback A B D h
  let f := tensorSimilarity A.metric B.metric A.length B.length F (by norm_num : (0 : ℝ) < 2) hF
  obtain ⟨L⟩ := hL
  obtain ⟨s, hs⟩ := L.exists_score
  have hS := hs.map f
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hS
  exact ⟨s, hs, hS, by linarith [hs.negative], hS.negative⟩

end LowDimensionalTopology.Geometry.GeodesicRigidityWP
