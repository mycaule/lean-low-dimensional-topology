/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.HorizontalLoopRegularVelocity
public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.RegularPathClock

/-! An actual horizontal leaf circle admits a finite smooth, horizontal clock on the same trace. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC Filter
open scoped ENNReal NNReal

open QuadraticArc Auxiliary.RegularArc

theorem horizontal_leaf_loop_reparam {a : ℍ} (C : Path a a) {ψ : ℂ → ℂ}
    (hC : IsActualHorizontalLeafLoop ψ C)
    (e : unitInterval ≃ₜ unitInterval) (he : StrictMono e) (h0 : e 0 = 0) (h1 : e 1 = 1) :
    IsActualHorizontalLeafLoop ψ (C.reparam e e.continuous h0 h1) := by
  have hm : MapsTo e (Ico 0 1) (Ico 0 1) := fun x hx =>
    ⟨h0 ▸ he.monotone hx.1, (he hx.2).trans_eq h1⟩
  refine ⟨hC.1.comp he.injective.injOn hm, ?_⟩
  intro t hn
  obtain ⟨g, hg, hg', ha, hs, he'⟩ := hC.2 (e t) hn
  exact ⟨g, hg, hg', ha, hs, (e.continuous.tendsto t).eventually he'⟩

/-- A single increasing change of clock preserves the trace, with cuts at
precisely the interior zeros. Regularity of the image at the ends of each
piece is obtained from the singular natural-coordinate rays. -/
theorem nativeFiniteHorizontalCycleCarrier_proved
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : ℍ → X} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ _hp : IsUniformization Γ p,
      let ψ : ℂ → ℂ := utm_liftQD (q : X → ℂ → ℂ) p
      ∀ {a : UpperHalfPlane} (C : Path a a), IsActualHorizontalLeafLoop ψ C →
        ∃ δ : Path a a,
          Set.range δ = Set.range C ∧
          InjOn δ (Ico (0 : unitInterval) 1) ∧
          HasPiecewiseSmoothChartSubdivision upperHalfNativeSurface δ ∧
          ∃ n : ℕ, 0 < n ∧ ∃ cuts : Fin (n + 1) → unitInterval,
            StrictMono cuts ∧ cuts 0 = 0 ∧ cuts (Fin.last n) = 1 ∧
            (∀ i : Fin (n + 1), 0 < i.val → i.val < n → ψ (δ (cuts i) : ℂ) = 0) ∧
            ∀ i : Fin n,
              IsHorizontalArc ψ (fun u : ℝ => (δ.extend u : ℂ))
                (cuts i.castSucc : ℝ) (cuts i.succ : ℝ) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp ψ a C hC
  have hBV : BoundedVariationOn (fun u : ℝ => (C.extend u : ℂ)) (Icc 0 1) := by
    obtain ⟨n, τ, h0, h1, hm, _, _, hf⟩ := quadratic_zero_times_subdivision C ψ
      (native_horizontal_leaf_loop_zero_times_finite R q hq hp C hC)
    have h := boundedVariation_pieces (fun i => (τ i : ℝ)) (fun _ _ h => hm h)
      (f := fun u : ℝ => (C.extend u : ℂ)) (fun i =>
        loop_arc_boundedVariation C R q hq hp hC _ _ (hm Fin.castSucc_lt_succ) (hf i))
    simp only [h0, h1] at h
    exact h
  obtain ⟨e, he, h0, h1, l, hl, hLip, hlen⟩ := normalized_clock_of_injOn C hC.1 hBV
  let D := C.reparam e e.continuous h0 h1
  have hD : IsActualHorizontalLeafLoop ψ D := horizontal_leaf_loop_reparam C hC e he h0 h1
  have hBD : BoundedVariationOn (fun x : ℝ => (D.extend x : ℂ)) (Icc 0 1) :=
    hLip.comp_boundedVariationOn (mapsTo_id _) (BoundedVariationOn.id_Icc _ _)
  obtain ⟨n, τ, h₀, h₁, hm, hz, _, hf⟩ := quadratic_zero_times_subdivision D ψ
    (native_horizontal_leaf_loop_zero_times_finite R q hq hp D hD)
  refine ⟨D, ?_, hD.1, ?_, n, ?_, τ, hm, h₀, h₁, hz, ?_⟩
  · exact e.surjective.range_comp C
  · let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
    refine ⟨n, fun i => (τ i : ℝ), fun _ => a, ?_, ?_, fun _ _ h => hm h, ?_, ?_⟩
    · simp only [h₀]
      rfl
    · simp only [h₁]
      rfl
    · intro i
      have hx := chart_mem_atlas ℂ a
      change chartAt ℂ a ∈ ({UpperHalfPlane.ofComplex.symm} :
        Set (OpenPartialHomeomorph ℍ ℂ)) at hx
      rw [Set.mem_singleton_iff.mp hx]
      exact subset_univ _
    · intro i
      simp only [QuadraticArc.chart]
      exact loop_arc_smooth D R q hl hBD hlen hq hp hD _ _
        (hm Fin.castSucc_lt_succ) (hf i)
  · by_contra! h
    have hlast : Fin.last n = 0 := Fin.ext (by simp [Nat.eq_zero_of_le_zero h])
    rw [hlast, h₀] at h₁
    exact zero_ne_one h₁
  · exact fun i => loop_arc_horizontal D R q hl hBD hlen hq hp hD _ _
      (hm Fin.castSucc_lt_succ) (hf i)

end LowDimensionalTopology.Geometry.Teichmuller
