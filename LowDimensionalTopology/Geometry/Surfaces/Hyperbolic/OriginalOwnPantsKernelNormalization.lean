/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.PantsNielsenExtension
public import LowDimensionalTopology.Geometry.Fuchsian.Nielsen.NielsenOriginalRegion
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.Data.Fintype.Fin
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsSignedPeripheralMatrices
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsCoherentInversePeriods
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.PantsPeripheralNormalizedFrame
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSimpleGeodesicSLCoordinate
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenSLCoordinate
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsCoherentPeripheralMatrices
import all LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsCoherentPeripheralMatrices
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval MatrixGroups
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius Fuchsian DiscreteGroups DiscreteGroups.Action

/-- The complete original one-pants normalization, with arbitrary ordered
unoriented actual cuff labels and their full original BV lengths. The original
own extension, exact stabilizer, atlas, kernel, and whole covering projection
are retained throughout the constructed conformal coordinate change. -/
theorem ownPantsKernelNormalizationUnoriented_proved
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (P : Set X)
    (hP : IsHyperbolicPairOfPants M P) (z : M.discCover ⁻¹' P) :
    let E := PantsNielsenExtension M P z
    let R_E := pantsNielsenExtensionRiemannSurface M P z
    let C := pantsNielsenKernel M P z
    ∃ B : HyperbolicSurfaceModel R_E,
      B.group = pantsNielsenStabilizer M P z ∧
      (∀ w : ℍ, B.halfPlaneCover w =
        mobiusDomainProjection (pantsNielsenExtensionDomain M P z)
          (discFiniteHomeomorph.symm (halfPlaneToDisc w))) ∧
      (∃ L : Fin 3 → Set E, Function.Injective L ∧
        range L = {T | ∃ x ∈ frontier C, connectedComponentIn (frontier C) x = T} ∧
        ∀ i, ∃ b : OriginalClosedGeodesic B,
          Function.Injective (b.periodic.lift : AddCircle (1 : ℝ) → E) ∧
            range b.curve = L i) ∧
      ∀ (L : Fin 3 → Set E) (a : Fin 3 → ENNReal),
        Function.Injective L →
        range L = {T | ∃ x ∈ frontier C, connectedComponentIn (frontier C) x = T} →
        (∀ i, ∃ b : OriginalClosedGeodesic B,
          Function.Injective (b.periodic.lift : AddCircle (1 : ℝ) → E) ∧
            range b.curve = L i ∧ b.length = a i) →
        ∃ (N : HyperbolicSurfaceModel R_E)
          (S D A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (κ : ℝ)
          (e : FreeGroup (Fin 2) ≃* N.group)
          (F : FuchsianDisc N.group) (hNE : IsNonElementary N.group)
          (q : Fin 3 → OriginalClosedGeodesic N),
          (∀ w : ℍ, N.halfPlaneCover w = B.halfPlaneCover (S • w)) ∧
          N.group = Actions.subgroupConjugate
            (cayleyMobius * realSLMobius S * cayleyMobius⁻¹)⁻¹ B.group ∧
          1 < κ ∧ D.val = !![κ⁻¹, 0; 0, κ] ∧
          A 0 0 + A 0 1 = A 1 0 + A 1 1 ∧ 1 < A 1 0 + A 1 1 ∧
          0 < A 1 0 ∧ 0 < -(A 0 1) / A 1 0 ∧ -(A 0 1) / A 1 0 < 1 ∧
          0 < Matrix.trace A.val ∧ Matrix.trace (A * D).val < 0 ∧
          (e (FreeGroup.of (0 : Fin 2))).val =
            cayleyMobius * realSLMobius D * cayleyMobius⁻¹ ∧
          (e (FreeGroup.of (1 : Fin 2))).val =
            cayleyMobius * realSLMobius A * cayleyMobius⁻¹ ∧
          N.group = Subgroup.closure
            {cayleyMobius * realSLMobius D * cayleyMobius⁻¹,
             cayleyMobius * realSLMobius A * cayleyMobius⁻¹} ∧
          (∀ i, range (q i).curve = L i ∧ (q i).length = a i ∧
            Function.Injective ((q i).periodic.lift : AddCircle (1 : ℝ) → E) ∧
            (∀ w : ℍ, N.halfPlaneCover ((![D, A, (A * D)⁻¹] i) • w) = N.halfPlaneCover w) ∧
            4 < (Matrix.trace (![D, A, (A * D)⁻¹] i).val) ^ 2 ∧
            LiZhongQC.Covers N.halfPlaneCover (![D, A, (A * D)⁻¹] i) (q i).toLoop) ∧
          IsHyperbolicPairOfPants N C ∧ F.carrier = extendedUnitDisc ∧
          N.homeomorph '' C =
            mobiusDomainProjection (unitDiscMobiusInvariantDomain N.group N.invariant) ''
              (Subtype.val ⁻¹' F.nielsenRegion hNE) := by
  classical
  let B := pantsNielsenExtensionModel M P z
  let K := pantsNielsenKernel M P z
  let hK := pantsOriginalKernel_isHyperbolicPairOfPants M P z hP
  let eK : K ≃ₜ pantsPlanarRegion := hK.2.2.1.some
  obtain ⟨q₀, _W, hq₀, hq₀distinct, hq₀census, _hcluster, _hW⟩ :=
    pantsOriginalKernel_cuffs_with_planar_end_neighborhoods M P z hP eK
  refine ⟨B, rfl, fun _ => rfl, ?_, ?_⟩
  · exact ⟨fun i => range (q₀ i).curve, hq₀distinct, hq₀census, fun i => ⟨q₀ i, hq₀ i, rfl⟩⟩
  · intro L a hL hLall hperiods
    choose q hq using hperiods
    have hqdistinct : Function.Injective (fun i => range (q i).curve) := by
      intro i j hij
      apply hL
      rw [← (hq i).2.1, ← (hq j).2.1]
      exact hij
    have hqcensus : range (fun i => range (q i).curve) =
        {T | ∃ x ∈ frontier K, connectedComponentIn (frontier K) x = T} := by
      have he : (fun i => range (q i).curve) = L := funext (fun i => (hq i).2.1)
      rw [he]
      exact hLall
    obtain ⟨b₀, D₀, A₀, hD₀, hA₀, _hgen₀, htrD₀, htrA₀, hprod₀, r₀, hr₀⟩ :=
      pantsOriginalKernel_given_cuffs_signed_peripheral_matrices M P z hP q
        (fun i => (hq i).1) hqdistinct hqcensus
    have hrfull (i : Fin 3) :
        range (r₀ i).curve = L i ∧ (r₀ i).length = a i ∧
        Function.Injective ((r₀ i).periodic.lift : AddCircle (1 : ℝ) → PantsNielsenExtension M P z) ∧
        (∀ w : ℍ, B.halfPlaneCover ((![D₀, A₀, (A₀ * D₀)⁻¹] i) • w) = B.halfPlaneCover w) ∧
        4 < (Matrix.trace (![D₀, A₀, (A₀ * D₀)⁻¹] i).val) ^ 2 ∧
        LiZhongQC.Covers B.halfPlaneCover (![D₀, A₀, (A₀ * D₀)⁻¹] i) (r₀ i).toLoop :=
      ⟨(hr₀ i).1.trans (hq i).2.1, (hr₀ i).2.1.trans (hq i).2.2,
        (hr₀ i).2.2.1, (hr₀ i).2.2.2⟩
    obtain ⟨U, κ, hκ, A', hframe, hrow, hattr, hc, hrootpos, hrootlt, htrA', hprod'⟩ :=
      pantsPeripheral_exists_normalized_frame D₀ A₀ htrD₀ (hrfull 0).2.2.2.2.1
        htrA₀ (hrfull 1).2.2.2.2.1 hprod₀
    let D' := pantsPositiveDiagonal κ (by linarith)
    have hwork : ∃ (b : FreeGroupBasis (Fin 2) B.group)
        (D A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (r : Fin 3 → OriginalClosedGeodesic B),
        discCayleyMobius D = (b 0).val ∧ discCayleyMobius A = (b 1).val ∧
        U * D * U⁻¹ = D' ∧ A' = U * A * U⁻¹ ∧
        ∀ i : Fin 3,
          range (r i).curve = L i ∧ (r i).length = a i ∧
          Function.Injective ((r i).periodic.lift : AddCircle (1 : ℝ) → PantsNielsenExtension M P z) ∧
          (∀ w : ℍ, B.halfPlaneCover ((![D, A, (A * D)⁻¹] i) • w) = B.halfPlaneCover w) ∧
          4 < (Matrix.trace (![D, A, (A * D)⁻¹] i).val) ^ 2 ∧
          LiZhongQC.Covers B.halfPlaneCover (![D, A, (A * D)⁻¹] i) (r i).toLoop := by
      rcases hframe with ⟨hUD, hUA⟩ | ⟨hUD, hUA⟩
      · exact ⟨b₀, D₀, A₀, r₀, hD₀, hA₀, hUD, hUA, hrfull⟩
      · obtain ⟨hDi, hAi, r₁, hr₁⟩ := originalPants_coherent_inverse_periods B b₀ D₀ A₀ hD₀ hA₀ r₀
          (fun i => (hrfull i).2.2.1) (fun i => (hrfull i).2.2.2.2.1)
          (fun i => (hrfull i).2.2.2.2.2)
        refine ⟨pantsPeripheralInverseBasis b₀, D₀⁻¹, A₀⁻¹, r₁, hDi, hAi, hUD, hUA, ?_⟩
        intro i
        exact ⟨(hr₁ i).1.trans (hrfull i).1, (hr₁ i).2.1.trans (hrfull i).2.1,
          (hr₁ i).2.2.1, (hr₁ i).2.2.2⟩
    obtain ⟨b, D, A, r, hD, hA, hUD, hUA, hr⟩ := hwork
    obtain ⟨N, hcover, hgroup⟩ := B.exists_adjusted_halfPlane_model U
    let J : B.group ≃* N.group :=
      (Actions.subgroupConjugateEquivalence (discCayleyMobius U) B.group).trans
        (MulEquiv.subgroupCongr hgroup.symm)
    let bN := b.map J
    let e := bN.repr.symm
    have hJ (g : B.group) : (J g).val =
        discCayleyMobius U * g.val * (discCayleyMobius U)⁻¹ := rfl
    have hconj (F : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
        discCayleyMobius U * discCayleyMobius F * (discCayleyMobius U)⁻¹ =
          discCayleyMobius (U * F * U⁻¹) := by
      change _ = originalDiscPeriodHom (U * F * U⁻¹)
      rw [map_mul, map_mul, map_inv]
      rfl
    have heD : (e (FreeGroup.of (0 : Fin 2))).val = discCayleyMobius D' := by
      change (J (b 0)).val = _
      rw [hJ, ← hD, hconj, hUD]
    have heA : (e (FreeGroup.of (1 : Fin 2))).val = discCayleyMobius A' := by
      change (J (b 1)).val = _
      rw [hJ, ← hA, hconj, ← hUA]
    have hgen : N.group = Subgroup.closure
        ({discCayleyMobius D', discCayleyMobius A'} : Set complexMobiusGroup) := by
      rw [← heD, ← heA]
      exact (free_basis_pair_closure N.group bN).symm
    have hword (i : Fin 3) : ![D', A', (A' * D')⁻¹] i =
        U * (![D, A, (A * D)⁻¹] i) * U⁻¹ := by
      fin_cases i
      · exact hUD.symm
      · exact hUA
      · change (A' * D')⁻¹ = U * (A * D)⁻¹ * U⁻¹
        rw [hUA, ← hUD]
        group
    have hnew (i : Fin 3) : ∃ q' : OriginalClosedGeodesic N,
        range q'.curve = L i ∧ q'.length = a i ∧
        Function.Injective (q'.periodic.lift : AddCircle (1 : ℝ) → PantsNielsenExtension M P z) ∧
        (∀ w : ℍ, N.halfPlaneCover ((![D', A', (A' * D')⁻¹] i) • w) = N.halfPlaneCover w) ∧
        4 < (Matrix.trace (![D', A', (A' * D')⁻¹] i).val) ^ 2 ∧
        LiZhongQC.Covers N.halfPlaneCover (![D', A', (A' * D')⁻¹] i) q'.toLoop := by
      let C := ![D, A, (A * D)⁻¹] i
      have hC : realSLMobius C ≠ 1 := by
        intro he
        have hs := hSL_trace_sq_of_projection_one C he
        have hh := (hr i).2.2.2.2.1
        linarith
      obtain ⟨q', hq', hcov', htrace', hlen'⟩ := (r i).exists_SL_coordinate_period
        (hr i).2.2.1 N U hcover C (hr i).2.2.2.1 hC (hr i).2.2.2.2.1 (hr i).2.2.2.2.2
      have hdeck' (w : ℍ) : N.halfPlaneCover ((![D', A', (A' * D')⁻¹] i) • w) = N.halfPlaneCover w := by
        rw [hword i, hcover, hcover]
        simp only [mul_smul, inv_smul_smul]
        exact (hr i).2.2.2.1 (U⁻¹ • w)
      have ht' : 4 < (Matrix.trace (![D', A', (A' * D')⁻¹] i).val) ^ 2 := by
        rw [hword i, hSL_trace_conjugation]
        exact (hr i).2.2.2.2.1
      refine ⟨q', htrace'.trans (hr i).1, hlen'.trans (hr i).2.1, hq', hdeck', ht', ?_⟩
      rw [hword i]
      exact hcov'
    choose q' hq' using hnew
    have hKN : IsHyperbolicPairOfPants N K := by
      refine ⟨hK.1, hK.2.1, hK.2.2.1, ?_⟩
      intro x hx
      have hm : connectedComponentIn (frontier K) x ∈ range L := by
        rw [hLall]
        exact ⟨x, hx, rfl⟩
      obtain ⟨i, hi⟩ := hm
      exact ⟨q' i, (hq' i).2.2.1, (hq' i).1.trans hi⟩
    have hNEB : IsNonElementary B.group := pantsNielsenStabilizer_nonElementary M P z hP
    let F₀ : FuchsianDisc B.group := (originalHyperbolicDiscGroup B).asFuchsianDisc
    have hF₀ : F₀.carrier = extendedUnitDisc := rfl
    obtain ⟨F, hNE, hF, hcore⟩ := B.projected_nielsenRegion_SL_coordinate N U hcover F₀ hF₀ hNEB
    have hKold : K = B.discCover '' (Subtype.val ⁻¹' F₀.nielsenRegion hNEB) :=
      pantsOriginalKernel_eq_projected_nielsenCore M P z hP
    have hKnew : K = N.discCover '' (Subtype.val ⁻¹' F.nielsenRegion hNE) := hKold.trans hcore.symm
    have hcore' : N.homeomorph '' K =
        mobiusDomainProjection (unitDiscMobiusInvariantDomain N.group N.invariant) ''
          (Subtype.val ⁻¹' F.nielsenRegion hNE) := by
      rw [hKnew, ← Set.image_comp]
      congr 1
      funext w
      exact N.homeomorph.apply_symm_apply _
    refine ⟨N, U⁻¹, D', A', κ, e, F, hNE, q', hcover, ?_, hκ, rfl,
      hrow, hattr, hc, hrootpos, hrootlt, htrA', hprod', heD, heA, hgen, hq', hKN, hF, hcore'⟩
    change N.group = Actions.subgroupConjugate ((discCayleyMobius U⁻¹)⁻¹) B.group
    have he : (discCayleyMobius U⁻¹)⁻¹ = discCayleyMobius U := by
      change (originalDiscPeriodHom U⁻¹)⁻¹ = originalDiscPeriodHom U
      rw [map_inv, inv_inv]
    rwa [he]

end LowDimensionalTopology.Geometry.Surfaces
