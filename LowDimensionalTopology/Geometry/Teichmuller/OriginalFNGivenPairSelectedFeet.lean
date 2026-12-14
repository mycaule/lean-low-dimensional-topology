/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNPeripheralAnnularModel
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularOriginalShortestSeamLabeledFeet
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularCoreHexagonArea
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.AnalyticHomeomorphMetricTransport
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalShortestSeamTransport

/-!
# Original shortest feet on a specified coherent peripheral pair

The actual ALL-rectifiable shortest seam between the first two supplied
cuffs has a common perpendicular lift to the first two SPECIFIED matrices.
The neighboring matrix is retained, rather than chosen from a lifted seam.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces Hyperbolic Mobius Fuchsian DiscreteGroups

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {C : Set X}
    {global : Fin 3 → OriginalClosedGeodesic M}

/-- An actual original shortest seam has a genuine common-perpendicular
lift between the SAME first two coherent deck matrices.  Its literal given
endpoint values are retained. No neighboring-word or foot certificate is
assumed, and no new deck matrix is chosen. -/
theorem OriginalFNIntrinsicPants.shortest_seam_feet_on_given_peripheral_pair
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
      (![A₀, A₁, (A₁ * A₀)⁻¹] i) (q i).toLoop)
    (p : RiemannSurfaceRectifiableCurvePiece D.riemannSurface)
    (hp₀ : p.curve 0 ∈ range (D.cuff 0).curve)
    (hp₁ : p.curve 1 ∈ range (D.cuff 1).curve)
    (hmin : ∀ d : RiemannSurfaceRectifiableCurvePiece D.riemannSurface,
      range d.curve ⊆ closure D.kernel →
      d.curve 0 ∈ range (D.cuff 0).curve → d.curve 1 ∈ range (D.cuff 1).curve →
        D.model.rectifiableCurveLength p ≤ D.model.rectifiableCurveLength d) :
    ∃ (u v : ℍ) (N : HalfPlaneLine),
      D.model.halfPlaneCover u = p.curve 0 ∧ D.model.halfPlaneCover v = p.curve 1 ∧
      u ≠ v ∧
      (hHyperbolicAxis A₀ (original_peripheral_period_nontrivial A₀ (ht 0)) (ht 0)).OrthogonalAt N u ∧
      (hHyperbolicAxis A₁ (original_peripheral_period_nontrivial A₁ (ht 1)) (ht 1)).OrthogonalAt N v ∧
      hHyperbolicAxis A₀ (original_peripheral_period_nontrivial A₀ (ht 0)) (ht 0) ≠
        hHyperbolicAxis A₁ (original_peripheral_period_nontrivial A₁ (ht 1)) (ht 1) := by
  obtain ⟨E, r, x, hE, hr, hin, hout, V, f, c, hf, hK, _hcl, hcover, hcuff, hccov, haxes⟩ :=
    D.exists_annular_model_preserving_peripheral_pair hmodel b A₀ A₁ hA₀ hA₁ q hq htrace ht hcov
  let G := (annularPairReflectionHalfPlaneData E r x hE hr hin hout).cayleyData
  let hNE := annularPairReflectionDiscGroup_nonElementary E r x hE hr hin
  let B := threeBoundaryQuotientModel G
    (annularPairReflectionDiscGroup_noElliptic E r x hE hr hin hout)
  let S := annularPairReflectionMirrors E r x (zero_lt_one.trans hE) hr
  let A := annularPeripheralMatrix E r x (zero_lt_one.trans hE) hr
  obtain ⟨K12, K23, K31, p12, p21, p23, p32, p31, p13, h12, h21, h23, h32, h31, h13⟩ :=
    annularPairReflectionMirrors_exists_sixFeet E r x hE hr hin hout
  obtain ⟨Q, hvertex, hside, _harea⟩ := annularSixFeet_exists_rightHexagon_area E r x hE hr hin hout
    K12 K23 K31 p12 p21 p23 p32 p31 p13 h12 h21 h23 h32 h31 h13
  let L : Fin 3 → HalfPlaneLine := ![K12, K31, K23]
  have hN (i : Fin 3) : (A i • · : ℍ → ℍ) '' (L i).carrier = (L i).carrier := by
    fin_cases i
    · exact reflectionProductSL_preserves_perpendicular (S 0) (S 1) K12 p12 p21 h12 h21
    · exact reflectionProductSL_preserves_perpendicular (S 2) (S 0) K31 p31 p13 h31 h13
    · exact reflectionProductSL_preserves_perpendicular (S 1) (S 2) K23 p23 p32 h23 h32
  have hctrace (i : Fin 3) : range (c i).curve = (B).halfPlaneCover '' (L i).carrier :=
    annularPeripheralInvariantLine_original_trace E r x hE hr hin hout
      (annularDiscPeripheralWords_boundaryHyperbolic E r x hE hr hin hout)
      i (c i) (hccov i) (L i) (hN i)
  have hlabel (i : Fin 3) : f '' range (D.cuff i).curve = (B).halfPlaneCover '' (L i).carrier :=
    (hcuff i).trans (hctrace i)
  obtain ⟨p', hp', _hlen, hmin'⟩ := D.model.exists_analyticHomeomorph_shortest_image B f hf
    D.kernel (range (D.cuff 0).curve) (range (D.cuff 1).curve) p hmin
  have hp₀' : p'.curve 0 ∈ (B).halfPlaneCover '' (L 0).carrier := by
    rw [hp', ← hlabel]
    exact mem_image_of_mem f hp₀
  have hp₁' : p'.curve 1 ∈ (B).halfPlaneCover '' (L 1).carrier := by
    rw [hp', ← hlabel]
    exact mem_image_of_mem f hp₁
  rw [hK, hlabel 0, hlabel 1] at hmin'
  have hends := annularSixFeet_original_shortest_seam_labeled_endpoints E r x hE hr hin hout
    K12 K23 K31 p12 p21 p23 p32 p31 p13 h12 h21 h23 h32 h31 h13
    Q hvertex hside 0 1 (by decide) p' hp₀' hp₁' hmin'
  have hp12 : f (p.curve 0) = (B).halfPlaneCover p12 := (hp' 0).symm.trans hends.1
  have hp13 : f (p.curve 1) = (B).halfPlaneCover p13 := (hp' 1).symm.trans hends.2
  let LA := hHyperbolicAxis A₀ (original_peripheral_period_nontrivial A₀ (ht 0)) (ht 0)
  let LB := hHyperbolicAxis A₁ (original_peripheral_period_nontrivial A₁ (ht 1)) (ht 1)
  have hrawaxis (i : Fin 3) : L i = hHyperbolicAxis (A i)
      (annularPeripheralMatrix_hyperbolic E r x hE hr hin hout i).1.1
      ((realSLMobius_hyperbolic_iff _
        (annularPeripheralMatrix_hyperbolic E r x hE hr hin hout i).1.1).mp
          (annularPeripheralMatrix_hyperbolic E r x hE hr hin hout i)) :=
    hHyperbolicAxis_unique_invariant _ _ _ (L i) (hN i)
  have hmapA : (V • · : ℍ → ℍ) '' LA.carrier = K12.carrier := by
    exact (haxes 0).trans (congrArg HalfPlaneLine.carrier (hrawaxis 0).symm)
  have hmapB : (V • · : ℍ → ℍ) '' LB.carrier = K31.carrier := by
    exact (haxes 1).trans (congrArg HalfPlaneLine.carrier (hrawaxis 1).symm)
  let N := (S 0).realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ V⁻¹)
  have hmapN : (V⁻¹ • · : ℍ → ℍ) '' (S 0).carrier = N.carrier :=
    ((S 0).realGLMap_carrier (Matrix.SpecialLinearGroup.mapGL ℝ V⁻¹)).symm
  have hmapAi : (V⁻¹ • · : ℍ → ℍ) '' K12.carrier = LA.carrier := by
    rw [← hmapA, image_image]
    simp only [inv_smul_smul, image_id']
  have hmapBi : (V⁻¹ • · : ℍ → ℍ) '' K31.carrier = LB.carrier := by
    rw [← hmapB, image_image]
    simp only [inv_smul_smul, image_id']
  have horthA : LA.OrthogonalAt N (V⁻¹ • p12) :=
    K12.orthogonalAt_isometry_image (S 0) LA N (V⁻¹ • ·) (hSLIsometry V⁻¹).isometry
      hmapAi hmapN ⟨h12.2.1, h12.1, (real_inner_comm _ _).trans h12.2.2⟩
  have horthB : LB.OrthogonalAt N (V⁻¹ • p13) :=
    K31.orthogonalAt_isometry_image (S 0) LB N (V⁻¹ • ·) (hSLIsometry V⁻¹).isometry
      hmapBi hmapN ⟨h13.2.1, h13.1, (real_inner_comm _ _).trans h13.2.2⟩
  have hneq : p12 ≠ p13 := (annular_common_perpendicular_feet_ne E r x
    (zero_lt_one.trans hE) hr hE (by linarith) K12 K23 K31
      p12 p21 p23 p32 p31 p13 h12 h21 h23 h32 h31 h13).1
  have haxisne : LA ≠ LB := by
    intro he
    let := D.riemannSurface.toRiemannAtlas.toChartedSpace
    obtain ⟨Γ, hΓ, hp⟩ := D.model.exists_halfPlaneCover_uniformization
    have hdA : ∀ u, D.model.halfPlaneCover (A₀ • u) = D.model.halfPlaneCover u := by
      apply (D.model.cayley_conjugate_mem_group_iff_deck A₀).mp
      change discCayleyMobius A₀ ∈ D.model.group
      rw [hA₀]
      exact (b 0).property
    have hdB : ∀ u, D.model.halfPlaneCover (A₁ • u) = D.model.halfPlaneCover u := by
      apply (D.model.cayley_conjugate_mem_group_iff_deck A₁).mp
      change discCayleyMobius A₁ ∈ D.model.group
      rw [hA₁]
      exact (b 1).property
    have hqA := (q 0).trace_eq_axis_image_of_covers hp A₀ ((hΓ _).mpr hdA)
      (original_peripheral_period_nontrivial _ (ht 0)) (ht 0) (hcov 0)
    have hqB := (q 1).trace_eq_axis_image_of_covers hp A₁ ((hΓ _).mpr hdB)
      (original_peripheral_period_nontrivial _ (ht 1)) (ht 1) (hcov 1)
    apply D.distinct.ne (by decide : (0 : Fin 3) ≠ 1)
    exact (htrace 0).symm.trans (hqA.trans ((congrArg (fun T : HalfPlaneLine =>
      D.model.halfPlaneCover '' T.carrier) he).trans (hqB.symm.trans (htrace 1))))
  refine ⟨V⁻¹ • p12, V⁻¹ • p13, N, ?_, ?_, (hSLIsometry V⁻¹).injective.ne hneq,
    horthA, horthB, haxisne⟩
  · apply f.injective
    rw [← hcover, smul_inv_smul]
    exact hp12.symm
  · apply f.injective
    rw [← hcover, smul_inv_smul]
    exact hp13.symm

end LowDimensionalTopology.Geometry.Teichmuller
