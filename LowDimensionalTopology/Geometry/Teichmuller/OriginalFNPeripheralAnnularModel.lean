/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalGivenPeripheralComparison
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAnnularCoherentPair
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNCanonicalPeripheralPair

/-! A whole annular model retaining the specified original peripheral pair.
The actual first and second axes are matched by the SAME SL lift as the
whole-cover square; the target pair is the literal raw annular pair. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces Hyperbolic Mobius Fuchsian DiscreteGroups

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {C : Set X}
    {global : Fin 3 → OriginalClosedGeodesic M}

/-- The complete given coherent pair of an actual canonical intrinsic
model has a whole analytic annular comparison preserving both its specified
axes and every original cuff label.  The target geometry is constructed. -/
theorem OriginalFNIntrinsicPants.exists_annular_model_preserving_peripheral_pair
    (D : OriginalFNIntrinsicPants M C global)
    (hmodel : D.model = pantsNielsenExtensionModel M C D.seed)
    (b : FreeGroupBasis (Fin 2) D.model.group)
    (A₀ A₁ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hA₀ : discCayleyMobius A₀ = (b 0).val) (hA₁ : discCayleyMobius A₁ = (b 1).val)
    (q : Fin 3 → OriginalClosedGeodesic D.model)
    (hq : ∀ i, Function.Injective ((q i).periodic.lift : AddCircle (1 : ℝ) → D.Extension))
    (htrace : ∀ i, range (q i).curve = range (D.cuff i).curve)
    (ht : ∀ i, 4 < (Matrix.trace (![A₀, A₁, (A₁ * A₀)⁻¹] i).val) ^ 2)
    (hcov : ∀ i, LiZhongQC.Covers D.model.halfPlaneCover
      (![A₀, A₁, (A₁ * A₀)⁻¹] i) (q i).toLoop) :
    ∃ E r x : ℝ, ∃ hE : 1 < E, ∃ hr : 0 < r,
      ∃ hin : 1 + r < x, ∃ hout : x + r < E,
      let G := HalfPlaneFuchsianGroup.cayleyData
        (annularPairReflectionHalfPlaneData E r x hE hr hin hout)
      let hNE := annularPairReflectionDiscGroup_nonElementary E r x hE hr hin
      let N := threeBoundaryQuotientModel G
        (annularPairReflectionDiscGroup_noElliptic E r x hE hr hin hout)
      let B := annularPeripheralMatrix E r x (zero_lt_one.trans hE) hr
      ∃ (V : Matrix.SpecialLinearGroup (Fin 2) ℝ)
        (f : D.Extension ≃ₜ MobiusDomainQuotient G.domain)
        (p : Fin 3 → OriginalClosedGeodesic N),
        RiemannAnalyticMap D.riemannSurface.toRiemannAtlas
          (threeBoundaryQuotientRiemannSurface G).toRiemannAtlas f ∧
        f '' D.kernel = threeBoundaryOpenCore G hNE ∧
        f '' closure D.kernel = closure (threeBoundaryOpenCore G hNE) ∧
        (∀ u : ℍ, N.halfPlaneCover (V • u) = f (D.model.halfPlaneCover u)) ∧
        (∀ i, f '' range (D.cuff i).curve = range (p i).curve) ∧
        (∀ i, LiZhongQC.Covers N.halfPlaneCover (B i) (p i).toLoop) ∧
        ∀ i : Fin 2,
          (fun u : ℍ => V • u) ''
            (hHyperbolicAxis (![A₀, A₁, (A₁ * A₀)⁻¹] (Fin.castLE (by decide : 2 ≤ 3) i))
              (original_peripheral_period_nontrivial _ (ht (Fin.castLE (by decide) i)))
              (ht (Fin.castLE (by decide) i))).carrier =
            (hHyperbolicAxis (B (Fin.castLE (by decide : 2 ≤ 3) i))
              (annularPeripheralMatrix_hyperbolic E r x hE hr hin hout _).1.1
              ((realSLMobius_hyperbolic_iff _
                (annularPeripheralMatrix_hyperbolic E r x hE hr hin hout _).1.1).mp
                  (annularPeripheralMatrix_hyperbolic E r x hE hr hin hout _))).carrier := by
  let a : Fin 3 → ℝ := fun i => (q i).length.toReal
  obtain ⟨⟨E, r, x⟩, hp, _hunique⟩ := existsUnique_prescribed_original_annular_parameters a
    (fun i => (q i).length_toReal_pos)
  obtain ⟨hE, hr, hin, hout, p, hp, hpdistinct, hpcensus⟩ := hp
  let G := (annularPairReflectionHalfPlaneData E r x hE hr hin hout).cayleyData
  let hNE := annularPairReflectionDiscGroup_nonElementary E r x hE hr hin
  let N := threeBoundaryQuotientModel G
    (annularPairReflectionDiscGroup_noElliptic E r x hE hr hin hout)
  let B := annularPeripheralMatrix E r x (zero_lt_one.trans hE) hr
  obtain ⟨bN, hb₀, hb₁, hper⟩ := annular_original_coherent_peripheral_pair E r x hE hr hin hout
    p (fun i => (hp i).1)
  have hqdistinct : Function.Injective (fun i => range (q i).curve) := by
    intro i j hij
    apply D.distinct
    exact (htrace i).symm.trans (hij.trans (htrace j))
  have hqcensus : range (fun i => range (q i).curve) =
      {T | ∃ x ∈ frontier D.kernel, connectedComponentIn (frontier D.kernel) x = T} := by
    rw [show (fun i => range (q i).curve) = (fun i => range (D.cuff i).curve) from funext htrace]
    exact D.frontier_census
  have hK : IsHyperbolicPairOfPants D.model D.kernel := by
    rw [hmodel]
    exact pantsOriginalKernel_isHyperbolicPairOfPants M C D.seed D.pants
  have hNEK : IsNonElementary D.model.group := by
    rw [hmodel]
    exact pantsNielsenStabilizer_nonElementary M C D.seed D.pants
  have hcoreK : D.kernel = D.model.discCover ''
      (Subtype.val ⁻¹' (originalHyperbolicDiscGroup D.model).asFuchsianDisc.nielsenRegion hNEK) := by
    have hc (B : HyperbolicSurfaceModel D.riemannSurface)
        (hB : B = pantsNielsenExtensionModel M C D.seed) (hNB : IsNonElementary B.group) :
        D.kernel = B.discCover ''
          (Subtype.val ⁻¹' (originalHyperbolicDiscGroup B).asFuchsianDisc.nielsenRegion hNB) := by
      subst B
      exact pantsOriginalKernel_eq_projected_nielsenCore M C D.seed D.pants
    exact hc D.model hmodel hNEK
  have hcoreL : threeBoundaryOpenCore G hNE = N.discCover ''
      (Subtype.val ⁻¹' (originalHyperbolicDiscGroup N).asFuchsianDisc.nielsenRegion hNE) := rfl
  have hlen (i : Fin 3) : (q i).length = (p i).length := by
    rw [(hp i).2.2]
    exact (ENNReal.ofReal_toReal
      (ne_of_lt (ENNReal.toReal_pos_iff.mp (q i).length_toReal_pos).2)).symm
  obtain ⟨V, f, hf, hKf, hcl, hcover, hcuffs, haxes⟩ :=
    original_given_peripheral_pairs_comparison D.model N D.kernel (threeBoundaryOpenCore G hNE)
      hK (annularPair_originalCore_isPants_and_compact E r x hE hr hin hout).1
      hNEK hNE hcoreK hcoreL b bN A₀ A₁ (B 0) (B 1) hA₀ hA₁ hb₀ hb₁ q p hq
      (fun i => (hp i).2.1) hqdistinct hpdistinct hqcensus hpcensus hlen ht
      (fun i => (hper i).2.2.1) hcov (fun i => (hper i).2.2.2)
  refine ⟨E, r, x, hE, hr, hin, hout, V, f, p, hf, hKf, hcl, hcover, ?_,
    fun i => (hp i).1, ?_⟩
  · intro i
    rw [← htrace i]
    exact hcuffs i
  · intro i
    fin_cases i
    · exact haxes 0
    · exact haxes 1

end LowDimensionalTopology.Geometry.Teichmuller
