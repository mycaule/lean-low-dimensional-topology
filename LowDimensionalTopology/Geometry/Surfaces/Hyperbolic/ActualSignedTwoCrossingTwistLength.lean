module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.SignedTwoCrossingTwistLength

/-! The two-crossing lower bound for the actual deformed full-period deck. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups

namespace LowDimensionalTopology.Geometry.Surfaces.NativeOnCutCrossingPeriodData
open Hyperbolic Teichmuller.AngularTwist
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ
variable {X : Type} [TopologicalSpace X] {p : ℍ → X} {Γ : Subgroup Deck}
    {Z : Set X} {b : LiZhongQC.Loop X} {T : ℝ}

set_option backward.isDefEq.respectTransparency false in
/-- Two actual crossings force a metric-independent signed linear lower
bound for the original and genuinely deformed complete period lengths. -/
theorem actual_two_crossing_abs_length_lower [ChartedSpace ℂ X]
    (d : NativeOnCutCrossingPeriodData p Γ Z b T 2)
    (hp : LiZhongQC.IsUniformization Γ p) (s : ℝ) (hs : 0 < s)
    (hf : ∀ z ∈ hCanonicalRegion (Fuchsian.hLogDilationSL s),
      ∀ w ∈ hCanonicalRegion (Fuchsian.hLogDilationSL s),
        p z = p w ↔ ∃ k : ℤ, w = Fuchsian.hLogDilationSL (k * s) • z)
    (ho : IsOpen (p ⁻¹' (p '' closedCanonicalSlopeBand s)ᶜ))
    (hZ : Z = p '' (HalfPlaneLine.vertical 0).carrier)
    (t : ℝ) (ht : t ≠ 0) (F : ℍ ≃ₜ ℍ) (hF : IsAngularPlaneLift p s hs t F)
    (D' : Deck) (hequiv : ∀ z : ℍ, F (d.deck • z) = D' • F z)
    (hD : realSLMobius d.deck ≠ 1) (htD : 4 < (Matrix.trace d.deck.val) ^ 2)
    (htD' : 4 < (Matrix.trace D'.val) ^ 2) :
    2 * |t| ≤ LiZhongQC.translationLength d.deck + LiZhongQC.translationLength D' := by
  let v := fun i => crossingSpeed d.clock (d.normalizerExtension i) (d.cutExtension i)
  let W := axisTwistMatrix (d.normalizerExtension 1) (v 1) t *
    axisTwistMatrix (d.normalizerExtension 2) (v 2) t * d.deck
  have hword : crossingTwistProduct d.normalizerExtension v t 2 * d.deck = W := by
    simp only [crossingTwistProduct_succ, crossingTwistProduct_zero, one_mul, zero_add, W]
  obtain ⟨C, hC⟩ := d.actual_holonomy (by norm_num) hp s hs hf ho hZ t F hF D' hequiv
  change realSLMobius D' = realSLMobius C *
    realSLMobius (crossingTwistProduct d.normalizerExtension v t 2 * d.deck) *
      (realSLMobius C)⁻¹ at hC
  rw [hword] at hC
  have hsq := congrArg Mobius.mobiusSquaredTrace hC
  rw [Mobius.mobiusSquaredTrace_conjugation, realSLMobius_squaredTrace,
    realSLMobius_squaredTrace] at hsq
  have heq : (Matrix.trace D'.val) ^ 2 = (Matrix.trace W.val) ^ 2 :=
    Complex.ofReal_injective (by simpa only [Complex.ofReal_pow] using hsq)
  have htW : 4 < (Matrix.trace W.val) ^ 2 := heq ▸ htD'
  rw [translationLength_eq_of_projective_conjugate D' W (realSLMobius C) hC]
  apply two_crossing_axisTwist_abs_length_lower d.geodesic d.deck hD htD T d.period_pos
    d.equivariance (d.normalizerExtension 1) (d.normalizerExtension 2)
    (d.cutExtension 1) (d.cutExtension 2) _ _ _ _ _ t ht htW
  · rw [d.cutExtension_le 1 (by norm_num), d.normalizerExtension_le 1 (by norm_num)]
    exact d.crossing 1
  · rw [d.cutExtension_le 2 (by norm_num), d.normalizerExtension_le 2 (by norm_num)]
    exact d.crossing 2
  · rw [d.normalizerExtension_le 1 (by norm_num)]
    exact d.clock_trace_ne (by norm_num) 1
  · rw [d.normalizerExtension_le 2 (by norm_num)]
    exact d.clock_trace_ne (by norm_num) 2
  · rw [d.normalizerExtension_le 1 (by norm_num), d.normalizerExtension_le 2 (by norm_num)]
    exact d.pairwise_disjoint (by decide : (1 : Fin 3) ≠ 2)

end LowDimensionalTopology.Geometry.Surfaces.NativeOnCutCrossingPeriodData
