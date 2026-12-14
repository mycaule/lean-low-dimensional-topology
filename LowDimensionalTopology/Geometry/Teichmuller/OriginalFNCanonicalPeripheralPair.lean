/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalPantsProjectedCuffPeriods
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSimpleGeodesicSLCoordinate

/-!
# A coherent peripheral pair for the original intrinsic FN pants

The three supplied original cuffs are moved to the literal exact-stabilizer
covering model through the actual same-atlas SL comparison.  Their complete
traces and BV lengths are preserved.  The coherent signed peripheral pair
then retains the original ordered cuff labels.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces Hyperbolic Mobius DiscreteGroups

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {C : Set X}
    {global : Fin 3 → OriginalClosedGeodesic M}

/-- Every original intrinsic cuff has a simple full-period representative
in the literal canonical own-extension model, with the SAME trace and
complete BV length. -/
theorem OriginalFNIntrinsicPants.exists_canonical_cuff_periods
    (D : OriginalFNIntrinsicPants M C global) :
    let B := pantsNielsenExtensionModel M C D.seed
    ∃ q : Fin 3 → OriginalClosedGeodesic B,
      ∀ i, Function.Injective
          ((q i).periodic.lift : AddCircle (1 : ℝ) → D.Extension) ∧
        range (q i).curve = range (D.cuff i).curve ∧
        (q i).length = (D.cuff i).length := by
  let B := pantsNielsenExtensionModel M C D.seed
  obtain ⟨S, hS, _hproj⟩ := D.exists_canonical_projection_realSL
  have hcover (u : ℍ) : B.halfPlaneCover u = D.model.halfPlaneCover (S⁻¹ • u) := by
    have h := hS (S⁻¹ • u)
    simpa only [smul_inv_smul] using h
  have hq (i : Fin 3) : ∃ q : OriginalClosedGeodesic B,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → D.Extension) ∧
        range q.curve = range (D.cuff i).curve ∧ q.length = (D.cuff i).length := by
    obtain ⟨Γ, hΓ, hp⟩ := D.model.exists_halfPlaneCover_uniformization
    obtain ⟨A, hAΓ, hcov, hA, htA⟩ := (D.cuff i).exists_actual_hyperbolic_cover hp
    obtain ⟨q, hq, _hcov, htrace, hlength⟩ :=
      (D.cuff i).exists_SL_coordinate_period (D.simple i) B S hcover A
        ((hΓ A).mp hAΓ) hA htA hcov
    exact ⟨q, hq, htrace, hlength⟩
  choose q hq using hq
  exact ⟨q, hq⟩

/-- A coherent signed free peripheral basis of the EXACT source pants
stabilizer realizes the original three ordered cuff traces and full BV
lengths.  The basis and the three words are chosen together. -/
theorem OriginalFNIntrinsicPants.exists_canonical_coherent_peripheral_pair
    (D : OriginalFNIntrinsicPants M C global) :
    let B := pantsNielsenExtensionModel M C D.seed
    ∃ b : FreeGroupBasis (Fin 2) (pantsNielsenStabilizer M C D.seed),
    ∃ A₀ A₁ : Matrix.SpecialLinearGroup (Fin 2) ℝ,
      discCayleyMobius A₀ = (b 0).val ∧ discCayleyMobius A₁ = (b 1).val ∧
      0 < Matrix.trace A₀.val ∧ 0 < Matrix.trace A₁.val ∧
      Matrix.trace (A₁ * A₀).val < 0 ∧
      ∃ r : Fin 3 → OriginalClosedGeodesic B,
        ∀ i : Fin 3,
          let A := ![A₀, A₁, (A₁ * A₀)⁻¹] i
          range (r i).curve = range (D.cuff i).curve ∧
          (r i).length = (D.cuff i).length ∧
          Function.Injective ((r i).periodic.lift : AddCircle (1 : ℝ) → D.Extension) ∧
          (∀ u : ℍ, B.halfPlaneCover (A • u) = B.halfPlaneCover u) ∧
          4 < (Matrix.trace A.val) ^ 2 ∧
          LiZhongQC.Covers B.halfPlaneCover A (r i).toLoop := by
  obtain ⟨q, hq⟩ := D.exists_canonical_cuff_periods
  have hdistinct : Function.Injective (fun i => range (q i).curve) := by
    intro i j hij
    apply D.distinct
    change range (D.cuff i).curve = range (D.cuff j).curve
    rw [← (hq i).2.1, ← (hq j).2.1]
    exact hij
  have hcensus : range (fun i => range (q i).curve) =
      {T | ∃ x ∈ frontier D.kernel, connectedComponentIn (frontier D.kernel) x = T} := by
    rw [show (fun i => range (q i).curve) = (fun i => range (D.cuff i).curve) from
      funext (fun i => (hq i).2.1)]
    exact D.frontier_census
  obtain ⟨b, A₀, A₁, hA₀, hA₁, _hgen, htr₀, htr₁, hprod, r, hr⟩ :=
    pantsOriginalKernel_given_cuffs_signed_peripheral_matrices M C D.seed D.pants q
      (fun i => (hq i).1) hdistinct hcensus
  refine ⟨b, A₀, A₁, hA₀, hA₁, htr₀, htr₁, hprod, r, ?_⟩
  intro i
  exact ⟨(hr i).1.trans (hq i).2.1, (hr i).2.1.trans (hq i).2.2, (hr i).2.2⟩

end LowDimensionalTopology.Geometry.Teichmuller
