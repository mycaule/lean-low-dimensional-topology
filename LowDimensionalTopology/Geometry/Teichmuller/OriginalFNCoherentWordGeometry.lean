/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNFixedPeripheralData
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedAxisAnchor

/-! Exact geometry of the supplied joining word in the actual coherent
peripheral data. The same word supplies the whole projection square and
the prescribed global full-period axis frame. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Mobius Fuchsian
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

/-- A supplied positive logarithmic normalizer maps its entire actual
hyperbolic axis onto the imaginary axis, with both set inclusions. -/
theorem positive_log_normalizer_axis_image
    (A Q : Deck) (s : ℝ) (hs : 0 < s)
    (hA : realSLMobius A ≠ 1) (ht : 4 < (Matrix.trace A.val) ^ 2)
    (hQ : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s)) :
    (Q • · : ℍ → ℍ) '' (hHyperbolicAxis A hA ht).carrier =
      (HalfPlaneLine.vertical 0).carrier := by
  let C := Q * A * Q⁻¹
  have hC : realSLMobius C ≠ 1 := hSL_nontrivial_conjugation A Q hA
  have htC : 4 < (Matrix.trace C.val) ^ 2 := by dsimp only [C]; rwa [hSL_trace_conjugation]
  have hDh := hQ ▸ (realSLMobius_hyperbolic_iff C hC).mpr htC
  have hD : realSLMobius (hLogDilationSL s) ≠ 1 := hDh.1.1
  have htD := (realSLMobius_hyperbolic_iff (hLogDilationSL s) hD).mp hDh
  have haxis : hHyperbolicAxis C hC htC = HalfPlaneLine.vertical 0 :=
    (hHyperbolicAxis_eq_of_realSLMobius_eq C (hLogDilationSL s) hC hD htC htD hQ).trans
      (hLogDilationSL_hyperbolic_axis s hs hD htD)
  rw [← haxis, hHyperbolicAxis_conjugation A Q hA ht, HalfPlaneLine.realGLMap_carrier]
  rfl

section Data
variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ} {inc : OriginalFNCuffIncidence g}
    {D : OriginalFNRealization M inc} {j : Fin (3 * g - 3)} {c : Fin 2}
    {perm : Equiv.Perm (Fin 3)} {B : Fin 2 → Deck} {A K : Deck} {reverse : Bool}

/-- The given canonical intrinsic model projects by the same actual
ambient joining deck word, on every point of its whole covering space. -/
theorem OriginalFNCoherentCopyWordData.projection_square_of_join_deck
    (data : OriginalFNCoherentCopyWordData D j c perm B A K reverse)
    (hK : ∀ u, M.halfPlaneCover (K • u) = M.halfPlaneCover u) (u : ℍ) :
    (D.pants (inc.copy (j, c)).1).projection
      ((D.pants (inc.copy (j, c)).1).model.halfPlaneCover u) = M.halfPlaneCover (K • u) := by
  rw [data.model_eq, hK]
  exact (D.pants (inc.copy (j, c)).1).projection_eq (originalSLDiscCoordinate u)

set_option maxHeartbeats 1200000 in
/-- The original chosen intrinsic cuff is precisely the projection of
the axis in the GIVEN global positive frame composed with its fixed join.
The source choice of inverse direction has no effect on this exact axis. -/
theorem OriginalFNCoherentCopyWordData.cuff_trace_in_joined_positive_frame
    (data : OriginalFNCoherentCopyWordData D j c perm B A K reverse)
    (hperm : perm 0 = (inc.copy (j, c)).2)
    (Q : Deck) (s : ℝ) (hs : 0 < s)
    (hA : realSLMobius A ≠ 1) (htA : 4 < (Matrix.trace A.val) ^ 2)
    (hQ : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s)) :
    range ((D.pants (inc.copy (j, c)).1).cuff (inc.copy (j, c)).2).curve =
      LiZhongQC.adjustProjection (D.pants (inc.copy (j, c)).1).model.halfPlaneCover (Q * K) ''
        (HalfPlaneLine.vertical 0).carrier := by
  let P := D.pants (inc.copy (j, c)).1
  let H := B 0
  have htH : 4 < (Matrix.trace H.val) ^ 2 := data.trace_sq 0
  have hH : realSLMobius H ≠ 1 := original_peripheral_period_nontrivial H htH
  obtain ⟨Γ, hΓ, hp⟩ := P.model.exists_halfPlaneCover_uniformization
  have hHΓ : H ∈ Γ := (hΓ H).mpr (data.deck 0)
  have htrace : range (data.curves 0).curve = P.model.halfPlaneCover '' (hHyperbolicAxis H hH htH).carrier :=
    (data.curves 0).trace_eq_axis_image_of_covers hp H hHΓ hH htH (data.covers 0)
  have hrel : realSLMobius (K * H * K⁻¹) = realSLMobius A ∨
      realSLMobius (K * H * K⁻¹) = realSLMobius A⁻¹ := by
    cases hr : reverse
    · exact Or.inl (by simpa only [hr, Bool.false_eq_true, ite_false] using data.main_relation)
    · exact Or.inr (by simpa only [hr, ite_true] using data.main_relation)
  have hKaxis := actual_axis_image_of_projective_conjugacy H A K hH hA htH htA hrel
  have hQaxis := positive_log_normalizer_axis_image A Q s hs hA htA hQ
  have hQKaxis : ((Q * K) • · : ℍ → ℍ) '' (hHyperbolicAxis H hH htH).carrier =
      (HalfPlaneLine.vertical 0).carrier := by
    calc
      _ = (Q • · : ℍ → ℍ) '' ((K • · : ℍ → ℍ) '' (hHyperbolicAxis H hH htH).carrier) := by
        rw [image_image]
        congr 1
        funext z
        exact mul_smul Q K z
      _ = _ := by rw [hKaxis, hQaxis]
  calc
    range (P.cuff (inc.copy (j, c)).2).curve = range (data.curves 0).curve := by
      rw [data.curve_trace 0, hperm]
    _ = P.model.halfPlaneCover '' (hHyperbolicAxis H hH htH).carrier := htrace
    _ = LiZhongQC.adjustProjection P.model.halfPlaneCover (Q * K) ''
        (HalfPlaneLine.vertical 0).carrier := by
      rw [← hQKaxis, image_image]
      congr 1
      funext z
      change P.model.halfPlaneCover z = P.model.halfPlaneCover ((Q * K)⁻¹ • ((Q * K) • z))
      rw [inv_smul_smul]

end Data

/-- A supplied conjugacy, with either actual period orientation, maps the
positive source and target normalizers' imaginary axes onto each other. -/
theorem normalized_axis_of_projective_conjugacy_or_inverse
    (A B Q P V : Deck) (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (hA : realSLMobius A ≠ 1) (hB : realSLMobius B ≠ 1)
    (htA : 4 < (Matrix.trace A.val) ^ 2) (htB : 4 < (Matrix.trace B.val) ^ 2)
    (hQ : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))
    (hP : realSLMobius (P * B * P⁻¹) = realSLMobius (hLogDilationSL t))
    (hV : realSLMobius (V * A * V⁻¹) = realSLMobius B ∨
      realSLMobius (V * A * V⁻¹) = realSLMobius B⁻¹) :
    ∀ z : ℍ, z.re = 0 → (((P * V * Q⁻¹) • z : ℍ)).re = 0 := by
  have hQaxis := positive_log_normalizer_axis_image A Q s hs hA htA hQ
  have hPaxis := positive_log_normalizer_axis_image B P t ht hB htB hP
  have hVaxis := actual_axis_image_of_projective_conjugacy A B V hA hB htA htB hV
  intro z hz
  obtain ⟨u, hu, he⟩ := hQaxis.symm.le hz
  have he' : u = Q⁻¹ • z := by rw [← he, inv_smul_smul]
  have hpre : Q⁻¹ • z ∈ (hHyperbolicAxis A hA htA).carrier := he' ▸ hu
  have himage := hVaxis.le ⟨Q⁻¹ • z, hpre, rfl⟩
  have hnorm := hPaxis.le ⟨V • (Q⁻¹ • z), himage, rfl⟩
  simpa only [mul_smul] using (show (P • (V • (Q⁻¹ • z))).re = 0 from hnorm)

end LowDimensionalTopology.Geometry.Teichmuller
