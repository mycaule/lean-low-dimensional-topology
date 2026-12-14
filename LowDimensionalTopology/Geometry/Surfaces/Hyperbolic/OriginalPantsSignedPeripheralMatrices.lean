/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsCoherentOrientedPeriods
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCuffAxisSeparation
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.PantsPeripheralTraceSign
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsCoherentPeripheralMatrices
import all LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsCoherentPeripheralMatrices
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSimpleGeodesicOrientedPeriod
import all LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSimpleGeodesicOrientedPeriod
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius Fuchsian DiscreteGroups

/-- The original complete simple period has a simple axis in the same
whole projective uniformization group, without compactness of the surface. -/
theorem OriginalClosedGeodesic.isSimple_of_covers_of_circle_injective
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hp : let := R.toRiemannAtlas.toChartedSpace
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hAΓ : A ∈ Γ)
    (hA : realSLMobius A ≠ 1) (ht : 4 < (Matrix.trace A.val) ^ 2)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop) :
    IsSimple (Γ.map realSLMobius) (realSLMobius A) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.t2Space
  obtain ⟨c, hc, hcovc⟩ := original_simple_period_exists_covered_circle q hq A (Or.inl hcov)
  exact Fuchsian.isSimple_of_covers_embeddedCircle hp c hc A hAΓ hA ht hcovc

/-- The actual complete original uniformization is elliptic-free in its
whole projective group, by the original free deck action. -/
theorem HyperbolicSurfaceModel.ellipticFree_projective_uniformization
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hp : let := R.toRiemannAtlas.toChartedSpace
      LiZhongQC.IsUniformization Γ M.halfPlaneCover) : IsEllipticFree (Γ.map realSLMobius) := by
  let := R.toRiemannAtlas.toChartedSpace
  intro f hf
  obtain ⟨A, hAΓ, hAf⟩ := Subgroup.mem_map.mp f.property
  have he : MobiusElliptic (realSLMobius A) := hAf.symm ▸ hf
  have ht := (realSLMobius_elliptic_iff A he.1).mp he
  have hsmall : |A 0 0 + A 1 1| < 2 := by
    apply abs_lt_of_sq_lt_sq ?_ (by norm_num)
    simpa only [Matrix.trace_fin_two, show (2 : ℝ) ^ 2 = 4 by norm_num] using ht
  obtain ⟨w, hw⟩ := LiZhongQC.s27g_elliptic_fixed hsmall
  rcases LiZhongQC.s27g_actsFreely hp A hAΓ w hw with h | h
  · rw [h] at ht
    norm_num [Matrix.trace_fin_two] at ht
  · rw [h] at ht
    norm_num [Matrix.SpecialLinearGroup.coe_neg, Matrix.trace_fin_two] at ht

private theorem exists_positive_trace_representative
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (ht : 4 < (Matrix.trace A.val) ^ 2) :
    ∃ B : Matrix.SpecialLinearGroup (Fin 2) ℝ,
      0 < Matrix.trace B.val ∧ discCayleyMobius B = discCayleyMobius A := by
  by_cases h : 0 < Matrix.trace A.val
  · exact ⟨A, h, rfl⟩
  · refine ⟨-A, ?_, ?_⟩
    · rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.trace_neg]
      nlinarith [le_of_not_gt h]
    · change cayleyMobius * realSLMobius (-A) * cayleyMobius⁻¹ = _
      rw [realSLMobius_neg]
      rfl

/-- Any ordered original intrinsic cuffs have actual coherent matrix
periods with positive first/second traces and a strictly negative product
trace. All geometry and the sign are derived from the same original cover;
no simplicity-of-axis, collar, or signed-normalization certificate is input. -/
theorem pantsOriginalKernel_given_cuffs_signed_peripheral_matrices
    {X : Type*} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (P : Set X) (z : M.discCover ⁻¹' P)
    (hP : IsHyperbolicPairOfPants M P)
    (q : Fin 3 → OriginalClosedGeodesic (pantsNielsenExtensionModel M P z))
    (hq : ∀ i, Function.Injective
      ((q i).periodic.lift : AddCircle (1 : ℝ) → PantsNielsenExtension M P z))
    (hdistinct : Function.Injective (fun i => range (q i).curve))
    (hcensus : range (fun i => range (q i).curve) =
      {T | ∃ x ∈ frontier (pantsNielsenKernel M P z),
        connectedComponentIn (frontier (pantsNielsenKernel M P z)) x = T}) :
    let N := pantsNielsenExtensionModel M P z
    ∃ b : FreeGroupBasis (Fin 2) N.group,
    ∃ D A : Matrix.SpecialLinearGroup (Fin 2) ℝ,
      discCayleyMobius D = (b 0).val ∧ discCayleyMobius A = (b 1).val ∧
      Subgroup.closure ({discCayleyMobius D, discCayleyMobius A} : Set complexMobiusGroup) = N.group ∧
      0 < Matrix.trace D.val ∧ 0 < Matrix.trace A.val ∧ Matrix.trace (A * D).val < 0 ∧
      ∃ r : Fin 3 → OriginalClosedGeodesic N,
        ∀ i : Fin 3,
          let C := ![D, A, (A * D)⁻¹] i
          range (r i).curve = range (q i).curve ∧ (r i).length = (q i).length ∧
          Function.Injective ((r i).periodic.lift : AddCircle (1 : ℝ) → PantsNielsenExtension M P z) ∧
          (∀ w : ℍ, N.halfPlaneCover (C • w) = N.halfPlaneCover w) ∧
          4 < (Matrix.trace C.val) ^ 2 ∧ LiZhongQC.Covers N.halfPlaneCover C (r i).toLoop := by
  classical
  let N := pantsNielsenExtensionModel M P z
  let K := pantsNielsenKernel M P z
  let := (pantsNielsenExtensionRiemannSurface M P z).toRiemannAtlas.toChartedSpace
  obtain ⟨b, D₀, A₀, hD₀, hA₀, hgen₀, r, hr⟩ :=
    pantsOriginalKernel_given_cuffs_coherent_oriented_periods M P z hP q hq hdistinct hcensus
  obtain ⟨D, htrD, hDD₀⟩ := exists_positive_trace_representative D₀ (hr 0).2.2.2.2.1
  obtain ⟨A, htrA, hAA₀⟩ := exists_positive_trace_representative A₀ (hr 1).2.2.2.2.1
  have hD : discCayleyMobius D = (b 0).val := hDD₀.trans hD₀
  have hA : discCayleyMobius A = (b 1).val := hAA₀.trans hA₀
  have hword (i : Fin 3) : discCayleyMobius (![D, A, (A * D)⁻¹] i) =
      discCayleyMobius (![D₀, A₀, (A₀ * D₀)⁻¹] i) := by
    fin_cases i
    · exact hDD₀
    · exact hAA₀
    · change originalDiscPeriodHom (A * D)⁻¹ = originalDiscPeriodHom (A₀ * D₀)⁻¹
      rw [map_inv, map_mul, map_inv, map_mul]
      change (discCayleyMobius A * discCayleyMobius D)⁻¹ = _
      rw [hAA₀, hDD₀]
      rfl
  have hg : ∀ i, ∃ (hC : realSLMobius (![D, A, (A * D)⁻¹] i) ≠ 1)
      (htC : 4 < (Matrix.trace (![D, A, (A * D)⁻¹] i).val) ^ 2),
      (∀ w : ℍ, N.halfPlaneCover ((![D, A, (A * D)⁻¹] i) • w) = N.halfPlaneCover w) ∧
      LiZhongQC.Covers N.halfPlaneCover (![D, A, (A * D)⁻¹] i) (r i).toLoop := by
    intro i
    let C₀ := ![D₀, A₀, (A₀ * D₀)⁻¹] i
    let C := ![D, A, (A * D)⁻¹] i
    have ht₀ : 4 < (Matrix.trace C₀.val) ^ 2 := (hr i).2.2.2.2.1
    have hC₀ : realSLMobius C₀ ≠ 1 := by
      intro h
      have he := hSL_trace_sq_of_projection_one C₀ h
      linarith
    have hreal : realSLMobius C = realSLMobius C₀ := (discCayleyMobius_eq_iff C C₀).mp (hword i)
    have hhyper : MobiusHyperbolic (realSLMobius C) :=
      hreal.symm ▸ ((realSLMobius_hyperbolic_iff C₀ hC₀).mpr ht₀)
    have hC : realSLMobius C ≠ 1 := hhyper.1.1
    have htC : 4 < (Matrix.trace C.val) ^ 2 := (realSLMobius_hyperbolic_iff C hC).mp hhyper
    have hdeck : ∀ w : ℍ, N.halfPlaneCover (C • w) = N.halfPlaneCover w := by
      apply (N.cayley_conjugate_mem_group_iff_deck C).mp
      change discCayleyMobius C ∈ N.group
      rw [hword i]
      exact N.cayley_conjugate_mem_group_of_deck C₀ (hr i).2.2.2.1
    exact ⟨hC, htC, hdeck,
      covers_of_disc_period_eq C₀ C (hword i).symm (r i).toLoop (hr i).2.2.2.2.2⟩
  choose hC htC hdeck hcov using hg
  have hcomponents (i : Fin 3) : ∃ x, range (r i).curve = connectedComponentIn (frontier K) x := by
    have hm : range (q i).curve ∈ range (fun j => range (q j).curve) := mem_range_self i
    rw [hcensus] at hm
    obtain ⟨x, _hx, he⟩ := hm
    exact ⟨x, (hr i).1.trans he.symm⟩
  choose x hx using hcomponents
  have hrdistinct : Function.Injective (fun i => range (r i).curve) := by
    intro i j hij
    apply hdistinct
    exact (hr i).1.symm.trans (hij.trans (hr j).1)
  have hdis (i j : Fin 3) (hij : i ≠ j) :
      (hHyperbolicAxis (![D, A, (A * D)⁻¹] i) (hC i) (htC i)).HDisjoint
        (hHyperbolicAxis (![D, A, (A * D)⁻¹] j) (hC j) (htC j)) :=
    (r i).axes_hDisjoint_of_distinct_frontier_components (r j) K (x i) (x j) (hx i) (hx j)
      (fun h => hij (hrdistinct h)) _ _ (hdeck i) (hdeck j) (hC i) (hC j) (htC i) (htC j)
      (hcov i) (hcov j)
  obtain ⟨Γ, hΓ, hp⟩ := N.exists_halfPlaneCover_uniformization
  have hs (i : Fin 3) : IsSimple (Γ.map realSLMobius) (realSLMobius (![D, A, (A * D)⁻¹] i)) :=
    (r i).isSimple_of_covers_of_circle_injective hp (hr i).2.2.1 _
      ((hΓ _).mpr (hdeck i)) (hC i) (htC i) (hcov i)
  have hneg := pantsPeripheral_product_trace_negative (Γ.map realSLMobius)
    (N.ellipticFree_projective_uniformization hp) D A (hC 0) (hC 1) (hC 2)
    (htC 0) (htC 1) (htC 2) (hs 0) (hs 1) (hs 2)
    (hdis 0 1 (by decide)) (hdis 1 2 (by decide)) htrD htrA
  have hgen : Subgroup.closure ({discCayleyMobius D, discCayleyMobius A} : Set complexMobiusGroup) = N.group := by
    rw [hDD₀, hAA₀]
    exact hgen₀
  refine ⟨b, D, A, hD, hA, hgen, htrD, htrA, hneg, r, ?_⟩
  intro i
  exact ⟨(hr i).1, (hr i).2.1, (hr i).2.2.1, hdeck i, htC i, hcov i⟩

end LowDimensionalTopology.Geometry.Surfaces
