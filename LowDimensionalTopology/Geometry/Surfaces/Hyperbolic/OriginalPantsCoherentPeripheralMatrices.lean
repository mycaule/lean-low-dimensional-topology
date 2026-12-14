/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsPrimitivePeripheralPeriods
public import LowDimensionalTopology.Geometry.Teichmuller.MarkedGeodesicLengthReversal
public import LowDimensionalTopology.Geometry.Hyperbolic.Isometry.Products.CommutatorGeometry

/-!
# Genuine coherent matrix periods of the same three original intrinsic cuffs

A single actual free basis of the original own-extension group has genuine
real full-cover matrix representatives `D` and `A`. The third matrix is
literally `(A * D)⁻¹`. These two projective generators generate the exact
original group, and all three coherent words cover the same actual simple
cuffs or their explicitly reversed whole traversals.

The original native full-axis images and original full BV lengths are retained.
The length comparison uses the actual noncompact original covering: its
hyperbolic full-period producer and BV-length theorem remove the compactness
restriction of the older free-class-length wrapper. Actual conjugation uses
an original deck matrix and the original lifted traversal, including either
orientation. No normalized-position, peripheral-word, or adjacency input is
added to the final producer. This does not yet claim the signed simultaneous
normalization required by the original uniqueness obligation.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology ContinuousMap
open scoped UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius Fuchsian DiscreteGroups.Action

private def originalDiscPeriodHom : Matrix.SpecialLinearGroup (Fin 2) ℝ →* complexMobiusGroup :=
  (MulAut.conj cayleyMobius).toMonoidHom.comp realSLMobius

/-- Every actual element of the original disc group has a genuine matrix
representative preserving that same original half-plane cover. -/
theorem HyperbolicSurfaceModel.exists_deck_matrix_of_disc_group
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (g : M.group) :
    ∃ Q : Matrix.SpecialLinearGroup (Fin 2) ℝ,
      discCayleyMobius Q = g.val ∧
      ∀ w : ℍ, M.halfPlaneCover (Q • w) = M.halfPlaneCover w := by
  obtain ⟨Γ, hΓ, _hp⟩ := M.exists_halfPlaneCover_uniformization
  have hg : g.val ∈ Actions.subgroupConjugate cayleyMobius (Γ.map realSLMobius) := by
    rw [M.cayley_conjugate_uniformization_group Γ hΓ]
    exact g.property
  obtain ⟨f, hf, hfg⟩ := (Actions.mem_subgroupConjugate_iff cayleyMobius (Γ.map realSLMobius) g.val).mp hg
  obtain ⟨Q, hQ, rfl⟩ := Subgroup.mem_map.mp hf
  exact ⟨Q, hfg, (hΓ Q).mp hQ⟩

private theorem covers_of_disc_period_eq
    {X : Type} [TopologicalSpace X] {p : ℍ → X}
    (A B : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (he : discCayleyMobius A = discCayleyMobius B)
    (α : LiZhongQC.Loop X) (hcov : LiZhongQC.Covers p A α) :
    LiZhongQC.Covers p B α := by
  have hreal := (discCayleyMobius_eq_iff A B).mp he
  have hact (w : ℍ) : A • w = B • w := by
    apply halfPlaneBoundaryPoint_injective
    calc
      halfPlaneBoundaryPoint (A • w) = (realSLMobius A).val (halfPlaneBoundaryPoint w) :=
        (realSLMobius_action A w).symm
      _ = (realSLMobius B).val (halfPlaneBoundaryPoint w) :=
        congrArg (fun f : complexMobiusGroup => f.val (halfPlaneBoundaryPoint w)) hreal
      _ = halfPlaneBoundaryPoint (B • w) := realSLMobius_action B w
  obtain ⟨γ, hγ, hproj, hend⟩ := hcov
  exact ⟨γ, hγ, hproj, hend.trans (hact (γ 0))⟩

/-- Inner conjugation of an actual primitive period realizes the given exact
matrix representative on the same original full traversal, or its actual
reversed loop if the peripheral orientation has the opposite sign. -/
theorem original_period_covers_conjugate_word_or_reverse
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (q : OriginalClosedGeodesic M)
    (A B : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hA : realSLMobius A ≠ 1) (ht : 4 < (Matrix.trace A.val) ^ 2)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop)
    (f w g : M.group)
    (hf : f.val = discCayleyMobius A) (hw : discCayleyMobius B = w.val)
    (hg : g * f * g⁻¹ = w ∨ g * f * g⁻¹ = w⁻¹) :
    MobiusHyperbolic (realSLMobius B) ∧
      (LiZhongQC.Covers M.halfPlaneCover B q.toLoop ∨
        LiZhongQC.Covers M.halfPlaneCover B ⟨q.toLoop.1, q.toLoop.2.symm⟩) := by
  obtain ⟨Q, hQ, hQdeck⟩ := M.exists_deck_matrix_of_disc_group g
  let C := Q * A * Q⁻¹
  have hC : realSLMobius C ≠ 1 := hSL_nontrivial_conjugation A Q hA
  have htC : 4 < (Matrix.trace C.val) ^ 2 := by
    dsimp only [C]
    rw [hSL_trace_conjugation]
    exact ht
  have hcovC : LiZhongQC.Covers M.halfPlaneCover C q.toLoop := by
    obtain ⟨γ, hγ, hproj, hend⟩ := hcov
    refine ⟨fun t => Q • γ t, (continuous_const_smul Q).comp_continuousOn hγ, ?_, ?_⟩
    · intro t htI
      rw [hQdeck, hproj t htI]
    · change Q • γ 1 = C • (Q • γ 0)
      rw [hend]
      simp only [C, mul_smul, inv_smul_smul]
  have hCdisc : discCayleyMobius C = g.val * f.val * g.val⁻¹ := by
    change originalDiscPeriodHom (Q * A * Q⁻¹) = _
    rw [map_mul, map_mul, map_inv]
    change discCayleyMobius Q * discCayleyMobius A * (discCayleyMobius Q)⁻¹ = _
    rw [hQ, ← hf]
  rcases hg with hpos | hneg
  · have he : discCayleyMobius C = discCayleyMobius B := by
      rw [hCdisc, hw]
      exact congrArg Subtype.val hpos
    have hreal := (discCayleyMobius_eq_iff C B).mp he
    refine ⟨hreal ▸ ((realSLMobius_hyperbolic_iff C hC).mpr htC), Or.inl ?_⟩
    exact covers_of_disc_period_eq C B he q.toLoop hcovC
  · have hCw : discCayleyMobius C = w.val⁻¹ := by
      rw [hCdisc]
      exact congrArg Subtype.val hneg
    have he : discCayleyMobius C⁻¹ = discCayleyMobius B := by
      change originalDiscPeriodHom C⁻¹ = _
      rw [map_inv]
      change (discCayleyMobius C)⁻¹ = discCayleyMobius B
      rw [hCw, inv_inv, hw]
    have hCi : realSLMobius C⁻¹ ≠ 1 := by rw [map_inv]; exact inv_ne_one.mpr hC
    have htCi : 4 < (Matrix.trace (C⁻¹).val) ^ 2 := by rw [hSL_trace_inverse]; exact htC
    have hreal := (discCayleyMobius_eq_iff C⁻¹ B).mp he
    refine ⟨hreal ▸ ((realSLMobius_hyperbolic_iff C⁻¹ hCi).mpr htCi), Or.inr ?_⟩
    exact covers_of_disc_period_eq C⁻¹ B he _ (Teichmuller.covers_reverse hcovC)


/-- The original full BV length equals the actual free-class infimum even on
a noncompact original hyperbolic surface. The actual period producer supplies
the same matrix and the already-proved full-length comparison. -/
theorem OriginalClosedGeodesic.length_eq_freeHomotopyLength_general
    {X : Type*} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M) :
    q.length = LiZhongQC.freeHomotopyLength M.halfPlaneCover q.toLoop := by
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  obtain ⟨A, hAΓ, hcov, _hA, ht⟩ := q.exists_actual_hyperbolic_cover hp
  have hlen := q.length_eq_translationLength_of_covers hp A hAΓ ht hcov
  have hh : LiZhongQC.IsHyperbolic A := by
    unfold LiZhongQC.IsHyperbolic LiZhongQC.slTrace
    change 2 < |A.val 0 0 + A.val 1 1|
    rw [← Matrix.trace_fin_two]
    nlinarith [sq_abs (Matrix.trace A.val), abs_nonneg (Matrix.trace A.val)]
  have hfree := LiZhongQC.s30a_len_hyp hp hAΓ hh hcov
  exact hlen.trans ((congrArg ENNReal.ofReal
    (liZhong_translationLength_eq_native A hh)).symm.trans hfree.symm)

private theorem original_length_of_oriented_or_reversed_cover
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (q : OriginalClosedGeodesic M)
    (B : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hdeck : ∀ w : ℍ, M.halfPlaneCover (B • w) = M.halfPlaneCover w)
    (hhyper : MobiusHyperbolic (realSLMobius B))
    (hcov : LiZhongQC.Covers M.halfPlaneCover B q.toLoop ∨
      LiZhongQC.Covers M.halfPlaneCover B ⟨q.toLoop.1, q.toLoop.2.symm⟩) :
    q.length = ENNReal.ofReal (hTranslationLength (hSLIsometry B)) := by
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  have ht := (realSLMobius_hyperbolic_iff B hhyper.1.1).mp hhyper
  have hh : LiZhongQC.IsHyperbolic B := by
    unfold LiZhongQC.IsHyperbolic LiZhongQC.slTrace
    change 2 < |B.val 0 0 + B.val 1 1|
    rw [← Matrix.trace_fin_two]
    nlinarith [sq_abs (Matrix.trace B.val), abs_nonneg (Matrix.trace B.val)]
  have hclass (α : LiZhongQC.Loop X) (hc : LiZhongQC.Covers M.halfPlaneCover B α) :
      LiZhongQC.freeHomotopyLength M.halfPlaneCover α =
        ENNReal.ofReal (hTranslationLength (hSLIsometry B)) := by
    rw [LiZhongQC.s30a_len_hyp hp ((hΓ B).mpr hdeck) hh hc,
      liZhong_translationLength_eq_native B hh]
  rcases hcov with hc | hc
  · exact q.length_eq_freeHomotopyLength_general.trans (hclass _ hc)
  · exact q.length_eq_freeHomotopyLength_general.trans
      ((Teichmuller.freeHomotopyLength_reverse hp q.toLoop).symm.trans (hclass _ hc))


private theorem original_axis_image_of_oriented_or_reversed_cover
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (q : OriginalClosedGeodesic M)
    (B : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hdeck : ∀ w : ℍ, M.halfPlaneCover (B • w) = M.halfPlaneCover w)
    (hB : realSLMobius B ≠ 1) (ht : 4 < (Matrix.trace B.val) ^ 2)
    (hcov : LiZhongQC.Covers M.halfPlaneCover B q.toLoop ∨
      LiZhongQC.Covers M.halfPlaneCover B ⟨q.toLoop.1, q.toLoop.2.symm⟩) :
    range q.curve = M.halfPlaneCover '' (hHyperbolicAxis B hB ht).carrier := by
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  have hBΓ : B ∈ Γ := (hΓ B).mpr hdeck
  rcases hcov with hc | hc
  · exact q.trace_eq_axis_image_of_covers hp B hBΓ hB ht hc
  · have hcI : LiZhongQC.Covers M.halfPlaneCover B⁻¹ q.toLoop := by
      simpa only [Path.symm_symm] using Teichmuller.covers_reverse hc
    have hi : realSLMobius B⁻¹ ≠ 1 := by rw [map_inv]; exact inv_ne_one.mpr hB
    have htI : 4 < (Matrix.trace (B⁻¹).val) ^ 2 := by rw [hSL_trace_inverse]; exact ht
    have he := q.trace_eq_axis_image_of_covers hp B⁻¹ (Γ.inv_mem hBΓ) hi htI hcI
    simpa only [hHyperbolicAxis_inverse B hB ht] using he

private theorem free_basis_pair_closure
    (H : Subgroup complexMobiusGroup) (b : FreeGroupBasis (Fin 2) H) :
    Subgroup.closure ({(b 0).val, (b 1).val} : Set complexMobiusGroup) = H := by
  let F : FreeGroup (Fin 2) →* complexMobiusGroup := H.subtype.comp b.repr.symm.toMonoidHom
  have hF : FreeGroup.lift (fun i : Fin 2 => (b i).val) = F := by
    ext i
    rfl
  have hrange : range (fun i : Fin 2 => (b i).val) = {(b 0).val, (b 1).val} := by
    ext f
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  rw [← hrange, ← FreeGroup.range_lift_eq_closure, hF]
  change (H.subtype.comp b.repr.symm.toMonoidHom).range = H
  rw [MonoidHom.range_comp]
  have hr : b.repr.symm.toMonoidHom.range = ⊤ := MonoidHom.range_eq_top.mpr b.repr.symm.surjective
  rw [hr, Subgroup.map_top, H.range_subtype]

/-- Every original pants has genuine coherent full peripheral matrix words
`D`, `A`, `(A*D)⁻¹` on its unchanged intrinsic extension. They freely generate
its original projective group, cover the same three actual simple cuffs or
their explicitly reversed traversals, and have those original full BV lengths.
No signed-normalization, primitive-word or adjacency certificate is supplied. -/
theorem pantsOriginalKernel_exists_coherent_peripheral_matrices
    {X : Type*} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (P : Set X) (z : M.discCover ⁻¹' P)
    (hP : IsHyperbolicPairOfPants M P) :
    let N := pantsNielsenExtensionModel M P z
    let K := pantsNielsenKernel M P z
    ∃ b : FreeGroupBasis (Fin 2) N.group,
    ∃ D A : Matrix.SpecialLinearGroup (Fin 2) ℝ,
      discCayleyMobius D = (b 0).val ∧ discCayleyMobius A = (b 1).val ∧
      Subgroup.closure ({discCayleyMobius D, discCayleyMobius A} : Set complexMobiusGroup) = N.group ∧
      ∃ q : Fin 3 → OriginalClosedGeodesic N,
        (∀ i, Function.Injective ((q i).periodic.lift : AddCircle (1 : ℝ) → PantsNielsenExtension M P z)) ∧
        Function.Injective (fun i => range (q i).curve) ∧
        range (fun i => range (q i).curve) =
          {T | ∃ x ∈ frontier K, connectedComponentIn (frontier K) x = T} ∧
        ∀ i : Fin 3,
          let C := ![D, A, (A * D)⁻¹] i
          ∃ (hC : realSLMobius C ≠ 1) (htC : 4 < (Matrix.trace C.val) ^ 2),
            (LiZhongQC.Covers N.halfPlaneCover C (q i).toLoop ∨
              LiZhongQC.Covers N.halfPlaneCover C ⟨(q i).toLoop.1, (q i).toLoop.2.symm⟩) ∧
            range (q i).curve = N.halfPlaneCover '' (hHyperbolicAxis C hC htC).carrier ∧
            (q i).length = ENNReal.ofReal (hTranslationLength (hSLIsometry C)) := by
  let N := pantsNielsenExtensionModel M P z
  let K := pantsNielsenKernel M P z
  let hK := pantsOriginalKernel_isHyperbolicPairOfPants M P z hP
  let e : K ≃ₜ pantsPlanarRegion := hK.2.2.1.some
  obtain ⟨b, q, hq, hdistinct, hcensus, hperiods⟩ :=
    pantsOriginalKernel_exists_primitive_peripheral_period_words_of_homeomorph M P z hP e
  obtain ⟨D, hD, _hDdeck⟩ := N.exists_deck_matrix_of_disc_group (b 0)
  obtain ⟨A, hA, _hAdeck⟩ := N.exists_deck_matrix_of_disc_group (b 1)
  have hgen : Subgroup.closure ({discCayleyMobius D, discCayleyMobius A} : Set complexMobiusGroup) = N.group := by
    rw [hD, hA]
    exact free_basis_pair_closure N.group b
  let perm : Fin 3 ≃ Fin 3 := (Equiv.swap 0 1).trans (Equiv.swap 0 2)
  let q' : Fin 3 → OriginalClosedGeodesic N := fun i => q (perm i)
  have hword (i : Fin 3) : discCayleyMobius (![D, A, (A * D)⁻¹] i) =
      (![ (b 1 * b 0)⁻¹, b 0, b 1] (perm i)).val := by
    fin_cases i
    · change discCayleyMobius D = (b 0).val
      exact hD
    · change discCayleyMobius A = (b 1).val
      exact hA
    · change discCayleyMobius (A * D)⁻¹ = ((b 1 * b 0)⁻¹).val
      change originalDiscPeriodHom (A * D)⁻¹ = _
      rw [map_inv, map_mul]
      change (discCayleyMobius A * discCayleyMobius D)⁻¹ = _
      rw [hA, hD]
      rfl
  refine ⟨b, D, A, hD, hA, hgen, q', fun i => hq (perm i), hdistinct.comp perm.injective, ?_, ?_⟩
  · exact (perm.surjective.range_comp (fun j => range (q j).curve)).trans hcensus
  · intro i
    obtain ⟨B, hB, htB, hcovB, _haxisB, f, hf, _hprim, g, hg⟩ := hperiods (perm i)
    let C := ![D, A, (A * D)⁻¹] i
    let w : N.group := ![(b 1 * b 0)⁻¹, b 0, b 1] (perm i)
    have hCword : discCayleyMobius C = w.val := hword i
    have hf' : f.val = discCayleyMobius B := hf
    obtain ⟨hhyper, hcov⟩ := original_period_covers_conjugate_word_or_reverse N (q (perm i))
      B C hB htB hcovB f w g hf' hCword hg
    have hC : realSLMobius C ≠ 1 := hhyper.1.1
    have htC : 4 < (Matrix.trace C.val) ^ 2 := (realSLMobius_hyperbolic_iff C hC).mp hhyper
    have hCm : cayleyMobius * realSLMobius C * cayleyMobius⁻¹ ∈ N.group := by
      change discCayleyMobius C ∈ N.group
      rw [hCword]
      exact w.property
    have hdeck : ∀ v : ℍ, N.halfPlaneCover (C • v) = N.halfPlaneCover v :=
      (N.cayley_conjugate_mem_group_iff_deck C).mp hCm
    exact ⟨hC, htC, hcov,
      original_axis_image_of_oriented_or_reversed_cover N (q (perm i)) C hdeck hC htC hcov,
      original_length_of_oriented_or_reversed_cover N (q (perm i)) C hdeck hhyper hcov⟩

end LowDimensionalTopology.Geometry.Surfaces
