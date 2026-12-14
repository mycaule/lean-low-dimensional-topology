/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalFinitePantsAmbientStars
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.NativeTaggedFiberGerms

/-! Native real SL transport for every actual finite pants seam, using
its unchanged original covering square and quotient projection. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane MatrixGroups
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Mobius TauCeti.UpperHalfPlane
open OAI.Yamabe.Manifolds OAI.Yamabe.Surgery
variable {g : ℕ} (inc : OriginalFNCuffIncidence g)
    {Y : Fin (2 * g - 2) → Type} [∀ a, TopologicalSpace (Y a)]
    (R : ∀ a, RiemannSurface (Y a)) (M : ∀ a, HyperbolicSurfaceModel (R a))
    (U : ∀ a, Set (Y a)) (q : ∀ a, Fin 3 → OriginalClosedGeodesic (M a))
    (htrace : ∀ a i, range (q a i).curve ⊆ closure (U a))
    (hsimple : ∀ a i, Function.Injective ((q a i).periodic.lift : AddCircle (1 : ℝ) → Y a))
    (G : ∀ j : Fin (3 * g - 3),
      (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).tubularNeighborhood
          (collarHalfWidth (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).length.toReal) ≃ₜ
        (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2).tubularNeighborhood
          (collarHalfWidth (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2).length.toReal))
    (hGtrace : ∀ j, G j '' {x | x.val ∈ range (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).curve} =
      {y | y.val ∈ range (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2).curve})


variable
    (e : ∀ j : Fin (3 * g - 3),
      OpenPartialHomeomorph (Y (inc.copy (j, 0)).1) (Y (inc.copy (j, 1)).1))
    (hes : ∀ j, (e j).source =
      (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).tubularNeighborhood
        (collarHalfWidth (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).length.toReal))
    (heG : ∀ j x, e j x.val = (G j x).val)


local notation "Gstar" => originalPantsAmbientStarGlue inc R M U q htrace hsimple G hGtrace e hes heG
local notation "f" => originalPantsAmbientPairParameter inc R M U q htrace hsimple G hGtrace
local notation "E" => originalPantsAmbientSeamChange inc R e

/-- The same off-axis native squares of the actual collars give all-lift
matrix transport for every face and every point in a full neighborhood,
including the opposite face and self-glued pairs. -/
theorem originalPantsAmbientStarGlue_nativeFiberGerms
    (p : (Σ a, Y a) → (Gstar).M) (hp : (Gstar).QuotientConditions p)
    (hSL : ∀ j, ∃ B K : PSL(2, ℝ),
      (range (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).curve = range (fun u : ℝ =>
        (M (inc.copy (j, 0)).1).halfPlaneCover (B⁻¹ • geodesicLine 1 u))) ∧
      ∀ x : ℍ, (B • x).re = 0 → ∀ᶠ z in 𝓝 x,
        e j ((M (inc.copy (j, 0)).1).halfPlaneCover z) =
          (M (inc.copy (j, 1)).1).halfPlaneCover (K • z)) :
    ∀ s, ∀ x ∈ (Gstar).d s, ∀ᶠ z in 𝓝 x,
      NativeHalfPlaneFiberGerm M p z ((Gstar).f s z) := by
  let (a : Fin (2 * g - 2)) : Nonempty (Y a) := (R a).connectedSpace.toNonempty
  have hzero (j : Fin (3 * g - 3)) (t : AddCircle (1 : ℝ)) :
      ∀ᶠ z in 𝓝 (f (j, 0) t).val, NativeHalfPlaneFiberGerm M p z (E j z) := by
    obtain ⟨B, K, htrace₀, hsq⟩ := hSL j
    have hm := original_cuff_period_mem_trace (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2) t
    rw [htrace₀] at hm
    obtain ⟨u, hu⟩ := hm
    let z₀ := B⁻¹ • geodesicLine 1 u
    have hz₀ : (B • z₀).re = 0 := by simp [z₀, geodesicLine_one_apply]
    obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective K
    have hsqA : (fun z : ℍ => e j ((M (inc.copy (j, 0)).1).halfPlaneCover z)) =ᶠ[𝓝 z₀]
        (fun z : ℍ => (M (inc.copy (j, 1)).1).halfPlaneCover (A • z)) := by
      change ∀ᶠ z in 𝓝 z₀, e j ((M (inc.copy (j, 0)).1).halfPlaneCover z) =
        (M (inc.copy (j, 1)).1).halfPlaneCover (A • z)
      simpa only [← hA, UpperHalfPlane.pslMk_smul] using hsq z₀ hz₀
    have hstep := hp.step (show (f (j, 0) t).val ∈ (Gstar).d (j, 0) from mem_range_self t)
    change (fun z => p (originalPantsAmbientSeamMap inc R e (j, 0) z)) =ᶠ[𝓝 (f (j, 0) t).val] p at hstep
    simp only [originalPantsAmbientSeamMap, ite_true] at hstep
    have hpoint : (f (j, 0) t).val =
        (⟨(inc.copy (j, 0)).1, (M (inc.copy (j, 0)).1).halfPlaneCover z₀⟩ : Σ a, Y a) := by
      rw [originalPantsAmbientPairParameter_zero]
      exact congrArg (Sigma.mk (inc.copy (j, 0)).1) hu.symm
    rw [hpoint] at hstep ⊢
    exact nativeHalfPlaneFiberGerm_eventually_sigma_seam M p _ _ (e j) z₀ A hsqA hstep
  rintro ⟨j, c⟩ x hx
  change x ∈ range (fun t => (f (j, c) t).val) at hx
  obtain ⟨t, rfl⟩ := hx
  have hc : c = 0 ∨ c = 1 := by omega
  rcases hc with rfl | rfl
  · simpa only [originalPantsAmbientStarGlue, finiteBoundarySeamGlue,
      originalPantsAmbientSeamMap, ite_true] using hzero j t
  · have hs := originalPantsAmbientPairParameter_zero_source inc R M U q htrace hsimple G hGtrace e hes j t
    have he := originalPantsAmbientPairParameter_step_zero inc R M U q htrace hsimple G hGtrace e heG j t
    have hi := nativeHalfPlaneFiberGerm_eventually_inverse M p (E j) (f (j, 0) t).val hs (hzero j t)
    rw [he] at hi
    simpa only [originalPantsAmbientStarGlue, finiteBoundarySeamGlue,
      originalPantsAmbientSeamMap, show (1 : Fin 2) ≠ 0 by decide, ite_false] using hi

end LowDimensionalTopology.Geometry.Teichmuller
