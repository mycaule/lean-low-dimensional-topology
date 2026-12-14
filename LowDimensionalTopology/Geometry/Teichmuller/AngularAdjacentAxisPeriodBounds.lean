/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.AngularConjugateAxisIntersection

/-! The genuine deformed axis crosses the two adjacent lifted cuffs within
one period on either side of a central crossing. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Mobius
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

/-- Left multiplication sends the same full clock onto the multiplied frame. -/
theorem smul_mem_stripClock (D A : Deck) {z : ℍ} (hz : z ∈ range (stripClock A)) :
    D • z ∈ range (stripClock (D * A)) := by
  obtain ⟨r, rfl⟩ := hz
  exact ⟨r, mul_smul D A (imaginaryAxisParam r)⟩

/-- Four actual points on the original adjacent lines and on their deformed
images, with both distances bounded by two full native periods. -/
theorem exists_adjacent_axis_points_with_period_bounds
    (D E : Deck) (hD : realSLMobius D ≠ 1) (htD : 4 < (Matrix.trace D.val) ^ 2)
    (hE : realSLMobius E ≠ 1) (htE : 4 < (Matrix.trace E.val) ^ 2)
    (F : ℍ ≃ₜ ℍ) (hDE : ∀ z : ℍ, F (D • z) = E • F z)
    (γ : ℝ → ℍ) (hγ : IsHGeodesicParam γ)
    (haxis : range γ = (hHyperbolicAxis D hD htD).carrier)
    (T : ℝ) (_hT : 0 < T) (hperiod : ∀ t, γ (t + T) = D • γ t)
    (A B C : Deck) {x y : ℝ} (hx : x ∈ Ioo (-T) 0) (hy : y ∈ Ioo 0 T)
    (hA : γ 0 ∈ range (stripClock A)) (hB : γ x ∈ range (stripClock B))
    (hC : γ y ∈ range (stripClock C))
    (hneA : range γ ≠ range (stripClock A))
    (hneB : range γ ≠ range (stripClock B)) (hneC : range γ ≠ range (stripClock C))
    (hleft : Disjoint (range (stripClock (D⁻¹ * A))) (range (stripClock B)))
    (hBA : Disjoint (range (stripClock A)) (range (stripClock B)))
    (hCA : Disjoint (range (stripClock A)) (range (stripClock C)))
    (hright : Disjoint (range (stripClock (D * A))) (range (stripClock C))) :
    ∃ b₀ c₀ b₁ c₁ : ℍ,
      b₀ ∈ range (stripClock B) ∧ c₀ ∈ range (stripClock C) ∧
      b₁ ∈ F '' range (stripClock B) ∧ c₁ ∈ F '' range (stripClock C) ∧
      dist b₀ c₀ ≤ 2 * T ∧ dist b₁ c₁ ≤ 2 * hTranslationLength (hSLIsometry E) := by
  obtain ⟨z, hzAxis, w, hwA, hFw⟩ := conjugate_axis_intersects_image_stripClock
    D E hD htD hE htE F hDE γ haxis A hA hneA
  obtain ⟨κ, hκ, hκrange, hLen, hκperiod⟩ := exists_unitSpeed_axis_with_actual_period E hE htE
  obtain ⟨a, ha⟩ := hκrange.symm.subset hzAxis
  let ell := hTranslationLength (hSLIsometry E)
  let δ : ℝ → ℍ := fun t => κ (t + a)
  have hδ : Isometry δ := hκ.1.comp (isometry_add_right a)
  have hδzero : δ 0 = z := by simpa only [δ, zero_add] using ha
  have hδperiod (t : ℝ) : δ (t + ell) = E • δ t := by
    dsimp only [δ]
    rw [show t + ell + a = (t + a) + ell by ring]
    exact hκperiod _
  have hδplus : δ ell = E • δ 0 := by simpa only [zero_add] using hδperiod 0
  have hδminus : δ (-ell) = E⁻¹ • δ 0 := by
    have hh := hδperiod (-ell)
    rw [neg_add_cancel] at hh
    rw [hh, inv_smul_smul]
  have hFInv (u : ℍ) : F (D⁻¹ • u) = E⁻¹ • F u := by
    apply MulAction.injective E
    change E • F (D⁻¹ • u) = E • (E⁻¹ • F u)
    rw [smul_inv_smul, ← hDE, smul_inv_smul]
  have hleftpoint : F.symm (δ (-ell)) ∈ range (stripClock (D⁻¹ * A)) := by
    have he : F.symm (δ (-ell)) = D⁻¹ • w := by
      apply F.injective
      rw [F.apply_symm_apply, hFInv, hFw, hδminus, hδzero]
    rw [he]
    exact smul_mem_stripClock D⁻¹ A hwA
  have hcenterpoint : F.symm (δ 0) ∈ range (stripClock A) := by
    rw [hδzero, ← hFw, F.symm_apply_apply]
    exact hwA
  have hrightpoint : F.symm (δ ell) ∈ range (stripClock (D * A)) := by
    have he : F.symm (δ ell) = D • w := by
      apply F.injective
      rw [F.apply_symm_apply, hDE, hFw, hδplus, hδzero]
    rw [he]
    exact smul_mem_stripClock D A hwA
  have hγplus : γ T ∈ range (stripClock (D * A)) := by
    have he := hperiod 0
    rw [zero_add] at he
    rw [he]
    exact smul_mem_stripClock D A hA
  have hγminus : γ (-T) ∈ range (stripClock (D⁻¹ * A)) := by
    have he : γ (-T) = D⁻¹ • γ 0 := by
      have hh := hperiod (-T)
      rw [neg_add_cancel] at hh
      rw [hh, inv_smul_smul]
    rw [he]
    exact smul_mem_stripClock D⁻¹ A hA
  let δ₀ : ℝ → ℍ := F.symm ∘ δ
  have hcont : Continuous δ₀ := F.symm.continuous.comp hδ.continuous
  obtain ⟨u, hu, hBu⟩ := continuous_path_crosses_intermediate_stripClock hγ
    (D⁻¹ * A) B A hx.1 hx.2 hγminus hB hA hneB hleft hBA
    δ₀ (show -ell ≤ 0 by linarith) hcont.continuousOn hleftpoint hcenterpoint
  obtain ⟨v, hv, hCv⟩ := continuous_path_crosses_intermediate_stripClock hγ
    A C (D * A) hy.1 hy.2 hA hC hγplus hneC hCA hright
    δ₀ (show 0 ≤ ell by linarith) hcont.continuousOn hcenterpoint hrightpoint
  refine ⟨γ x, γ y, δ u, δ v, hB, hC,
    ⟨δ₀ u, hBu, F.apply_symm_apply _⟩, ⟨δ₀ v, hCv, F.apply_symm_apply _⟩, ?_, ?_⟩
  · rw [hγ.1.dist_eq, Real.dist_eq, abs_le]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  · rw [hδ.dist_eq, Real.dist_eq, abs_le]
    constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
