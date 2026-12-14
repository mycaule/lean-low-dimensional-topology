/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsEndMonodromy
public import LowDimensionalTopology.Geometry.Fuchsian.CyclicClass.PrimitiveHyperbolicPowers
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsIntrinsicPeripheralLoops
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalDiscPeriodPrimitivity

/-!
# The three actual intrinsic full cuff periods in one original free basis

The original kernel's actual three simple cuffs have genuine small interior
full-period representatives in the corresponding physical annuli. Their
literal original-cover monodromies are conjugate into the three actual end
inclusion subgroups. Primitivity of the unchanged original full traversal
forces the exponents to be exactly one or minus one.

A single fixed original covering basepoint supplies one free basis throughout.
The kernel's selected-lift stabilizer equals the original extension group
literally, so subgroup congruence transports that same basis and the actual
period elements without changing their sphere action. The result retains
same-curve full Covers, complete native axis images, actual distinct cuffs and
whole frontier census. Orientation ambiguity is explicit; simultaneous signed
normalization is a subsequent step.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology ContinuousMap
open scoped UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius Fuchsian

/-- The actual primitive native period of a loop lying in an actual end patch
is conjugate to that same end word or its inverse. Only the orientation sign
remains undetermined. -/
theorem originalPants_end_primitive_period_conjugate_word_or_inverse
    {X : Type*} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (P : Set X) (z : M.discCover ⁻¹' P)
    (hP : IsHyperbolicPairOfPants M P) (e : P ≃ₜ pantsPlanarRegion)
    (u : pantsNielsenLiftCarrier M P z)
    (hbase : e (pantsOriginalLiftProjection M P z hP u) = pantsPlanarBasepoint)
    (i : Fin 3) (a : pantsNielsenLiftCarrier M P z)
    (β : Path (pantsOriginalLiftProjection M P z hP a) (pantsOriginalLiftProjection M P z hP a))
    (hβ : ∀ t, e (β t) ∈ ![pantsOuterPatch, pantsLeftPatch, pantsRightPatch] i)
    (k : pantsNielsenStabilizer M P z)
    (hmon : pantsOriginalLiftFundamentalGroupEquiv M P z hP a
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk β)) = MulOpposite.op k)
    (hprim : IsPrimitive M.group k.val) (hhyper : MobiusHyperbolic k.val) :
    let b := pantsOriginalAnnularMonodromyBasis M P z hP e u hbase
    ∃ g : pantsNielsenStabilizer M P z,
      g * k * g⁻¹ = ![(b 1 * b 0)⁻¹, b 0, b 1] i ∨
        g * k * g⁻¹ = (![(b 1 * b 0)⁻¹, b 0, b 1] i)⁻¹ := by
  let b := pantsOriginalAnnularMonodromyBasis M P z hP e u hbase
  let w : pantsNielsenStabilizer M P z := ![(b 1 * b 0)⁻¹, b 0, b 1] i
  obtain ⟨g, hg⟩ := originalPants_end_loop_monodromy_conjugate_zpowers M P z hP e u hbase i a β hβ k hmon
  obtain ⟨n, hn⟩ := hg
  change w ^ n = g * k * g⁻¹ at hn
  let wH : M.group := ⟨w.val, w.property.1⟩
  let gH : M.group := ⟨g.val, g.property.1⟩
  have hpower : (wH.val) ^ n = gH.val * k.val * gH.val⁻¹ := congrArg Subtype.val hn
  have hunit := hprim.conjugate_zpow_hyperbolic_exponent hhyper wH gH n hpower
  refine ⟨g, ?_⟩
  rcases hunit with rfl | rfl
  · exact Or.inl (by simpa only [zpow_one] using hn.symm)
  · exact Or.inr (by simpa only [zpow_neg_one] using hn.symm)

/-- The three actual intrinsic cuffs of every original pants have primitive
full periods equal up to actual inner conjugation and orientation to the
three literal words of one and the same free basis of the original group. -/
theorem pantsOriginalKernel_exists_primitive_peripheral_period_words_of_homeomorph
    {X : Type*} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (P : Set X) (z : M.discCover ⁻¹' P)
    (hP : IsHyperbolicPairOfPants M P)
    (e : pantsNielsenKernel M P z ≃ₜ pantsPlanarRegion) :
    let N := pantsNielsenExtensionModel M P z
    let K := pantsNielsenKernel M P z
    ∃ b : FreeGroupBasis (Fin 2) N.group,
    ∃ q : Fin 3 → OriginalClosedGeodesic N,
      (∀ i, Function.Injective ((q i).periodic.lift : AddCircle (1 : ℝ) → PantsNielsenExtension M P z)) ∧
      Function.Injective (fun i => range (q i).curve) ∧
      range (fun i => range (q i).curve) =
        {T | ∃ x ∈ frontier K, connectedComponentIn (frontier K) x = T} ∧
      ∀ i, ∃ (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
        (hA : realSLMobius A ≠ 1) (ht : 4 < (Matrix.trace A.val) ^ 2),
        LiZhongQC.Covers N.halfPlaneCover A (q i).toLoop ∧
        range (q i).curve = N.halfPlaneCover '' (hHyperbolicAxis A hA ht).carrier ∧
        ∃ f : N.group, f.val = cayleyMobius * realSLMobius A * cayleyMobius⁻¹ ∧
          IsPrimitive N.group f.val ∧
          ∃ g : N.group,
            g * f * g⁻¹ = ![(b 1 * b 0)⁻¹, b 0, b 1] i ∨
              g * f * g⁻¹ = (![(b 1 * b 0)⁻¹, b 0, b 1] i)⁻¹ := by
  let N := pantsNielsenExtensionModel M P z
  let K := pantsNielsenKernel M P z
  let hK := pantsOriginalKernel_isHyperbolicPairOfPants M P z hP
  let w : N.discCover ⁻¹' K := ⟨z.val, by
    change (pantsNielsenExtensionModel M P z).discCover z.val ∈ pantsNielsenKernel M P z
    rw [← pantsNielsenExtensionModel_component_image M P z]
    exact ⟨z.val, mem_connectedComponentIn z.property, rfl⟩⟩
  let : MulAction (pantsNielsenStabilizer N K w) (pantsNielsenLiftCarrier N K w) :=
    mobiusDomainAction (pantsOriginalLiftDomain N K w hK)
  obtain ⟨u, hu⟩ := (pantsOriginalLiftProjection_isQuotientCoveringMap N K w hK).surjective
    (e.symm pantsPlanarBasepoint)
  have hbase : e (pantsOriginalLiftProjection N K w hK u) = pantsPlanarBasepoint := by
    rw [hu, e.apply_symm_apply]
  let b₀ := pantsOriginalAnnularMonodromyBasis N K w hK e u hbase
  let J : pantsNielsenStabilizer N K w ≃* N.group :=
    MulEquiv.subgroupCongr (pantsOriginalKernel_stabilizer_eq_group M P z w)
  let b := b₀.map J
  obtain ⟨q, hq, hdistinct, hcensus, hperiods⟩ := pantsOriginalKernel_exists_peripheral_period_loops M P z hP e
  refine ⟨b, q, hq, hdistinct, hcensus, ?_⟩
  intro i
  obtain ⟨A, hA, ht, hcov, haxis, hloops⟩ := hperiods i
  obtain ⟨a, k, hk, β, hβ, hmon⟩ := hloops w
  have hmem : cayleyMobius * realSLMobius A * cayleyMobius⁻¹ ∈ N.group := by
    rw [← hk]
    exact k.property.1
  have hdeck := (N.cayley_conjugate_mem_group_iff_deck A).mp hmem
  have hprim := (q i).discPeriod_isPrimitive_of_covers N (hq i) A hdeck hA ht hcov
  have hprimk : IsPrimitive N.group k.val := hk.symm ▸ hprim
  have hhyperk : MobiusHyperbolic k.val := by
    rw [hk]
    exact (mobiusHyperbolic_isConj (isConj_iff.mpr ⟨cayleyMobius, rfl⟩)).mp
      ((realSLMobius_hyperbolic_iff A hA).mpr ht)
  obtain ⟨g, hg⟩ := originalPants_end_primitive_period_conjugate_word_or_inverse
    N K w hK e u hbase i a β hβ k hmon hprimk hhyperk
  refine ⟨A, hA, ht, hcov, haxis, J k, ?_, ?_, J g, ?_⟩
  · exact hk
  · exact hprimk
  · have hword (j : Fin 3) : J (![(b₀ 1 * b₀ 0)⁻¹, b₀ 0, b₀ 1] j) =
        ![(b 1 * b 0)⁻¹, b 0, b 1] j := by
      fin_cases j
      · change J ((b₀ 1 * b₀ 0)⁻¹) = (J (b₀ 1) * J (b₀ 0))⁻¹
        rw [map_inv, map_mul]
      · rfl
      · rfl
    rcases hg with hpos | hneg
    · change g * k * g⁻¹ = ![(b₀ 1 * b₀ 0)⁻¹, b₀ 0, b₀ 1] i at hpos
      have hh := congrArg J hpos
      simp only [map_mul, map_inv] at hh
      rw [hword] at hh
      exact Or.inl hh
    · change g * k * g⁻¹ = (![(b₀ 1 * b₀ 0)⁻¹, b₀ 0, b₀ 1] i)⁻¹ at hneg
      have hh := congrArg J hneg
      simp only [map_mul, map_inv] at hh
      rw [hword] at hh
      exact Or.inr hh

end LowDimensionalTopology.Geometry.Surfaces
