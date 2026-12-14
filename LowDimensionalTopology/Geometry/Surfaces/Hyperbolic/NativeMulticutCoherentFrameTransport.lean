module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalMulticutTransportedFrames

/-! Transporting the original reference cuff frames produces coherent
labelled target frames and retains the exact final deck translate. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces.NativeMulticutCrossingPeriodData
open Hyperbolic
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

theorem exists_coherent_transported_frames
    {ι : Type*} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {S : RiemannSurface Y}
    (M : HyperbolicSurfaceModel R) (N : HyperbolicSurfaceModel S)
    {Γ Δ : Subgroup Deck} {Z : ι → Set X} {reference : ι → Deck}
    {b : LiZhongQC.Loop X} {T : ℝ} {n : ℕ}
    (d : NativeMulticutCrossingPeriodData M.halfPlaneCover Γ Z reference b T n) (hn : 0 < n)
    (f : X ≃ₜ Y) (F : ℍ ≃ₜ ℍ)
    (hF : ∀ z, N.halfPlaneCover (F z) = f (M.halfPlaneCover z))
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (hq : let := S.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Δ N.halfPlaneCover)
    (E : Deck) (hE : E ∈ Δ) (hDE : ∀ z : ℍ, F (d.deck • z) = E • F z)
    (targetReference : ι → Deck)
    (hreference : ∀ j, F '' range (fun r : ℝ => reference j • imaginaryAxisParam r) =
      range (fun r : ℝ => targetReference j • imaginaryAxisParam r)) :
    ∃ A : Fin (n + 1) → Deck,
      (∀ i, F '' range (fun r : ℝ => d.normalizer i • imaginaryAxisParam r) =
        range (fun r : ℝ => A i • imaginaryAxisParam r)) ∧
      (∀ i, A i * (targetReference (d.label i))⁻¹ ∈ Δ) ∧
      A (Fin.last n) = E * A 0 := by
  classical
  choose G hG hGconj using fun i : Fin (n + 1) =>
    M.exists_realSL_conjugate_of_actual_cover_lift N f F hF hp hq
      (d.normalizer i * (reference (d.label i))⁻¹) (d.normalizer_mem i)
  let B (i : Fin (n + 1)) := G i * targetReference (d.label i)
  have hBmem (i : Fin (n + 1)) : B i * (targetReference (d.label i))⁻¹ ∈ Δ := by
    simpa only [B, mul_assoc, mul_inv_cancel, mul_one] using hG i
  have hBimage (i : Fin (n + 1)) :
      F '' range (fun r : ℝ => d.normalizer i • imaginaryAxisParam r) =
        range (fun r : ℝ => B i • imaginaryAxisParam r) := by
    have h := image_multiplied_axis_frame F
      (d.normalizer i * (reference (d.label i))⁻¹) (G i)
      (reference (d.label i)) (targetReference (d.label i)) (hGconj i) (hreference (d.label i))
    have he : (d.normalizer i * (reference (d.label i))⁻¹) * reference (d.label i) =
        d.normalizer i := by group
    rw [he] at h
    exact h
  let A : Fin (n + 1) → Deck := Fin.lastCases (E * B 0) (fun i => B i.castSucc)
  have hAcast (i : Fin n) : A i.castSucc = B i.castSucc := by simp only [A, Fin.lastCases_castSucc]
  have hAzero : A 0 = B 0 := hAcast ⟨0, hn⟩
  have hAlast : A (Fin.last n) = E * B 0 := by simp only [A, Fin.lastCases_last]
  refine ⟨A, ?_, ?_, ?_⟩
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [hAlast, d.normalizer_last]
      exact image_multiplied_axis_frame F d.deck E (d.normalizer 0) (B 0) hDE (hBimage 0)
    · rw [hAcast]
      exact hBimage _
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [hAlast, d.label_last, mul_assoc]
      exact Δ.mul_mem hE (hBmem 0)
    · rw [hAcast]
      exact hBmem _
  · rw [hAlast, hAzero]

end LowDimensionalTopology.Geometry.Surfaces.NativeMulticutCrossingPeriodData
