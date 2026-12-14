/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsPrimitivePeripheralPeriods
public import LowDimensionalTopology.Geometry.Surfaces.Topology.PantsPeripheralBasisPermutations
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology ContinuousMap
open scoped UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius Fuchsian

/-- Any given ordered family of the original intrinsic simple cuffs has its
same full periods in the three peripheral conjugacy classes of one actual
free basis of the unchanged original group. The supplied curves and their
parametrizations are retained; only the orientation sign remains free. -/
theorem pantsOriginalKernel_given_cuffs_primitive_peripheral_period_words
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
      ∀ i, ∃ (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
        (hA : realSLMobius A ≠ 1) (ht : 4 < (Matrix.trace A.val) ^ 2),
        LiZhongQC.Covers N.halfPlaneCover A (q i).toLoop ∧
        range (q i).curve = N.halfPlaneCover '' (hHyperbolicAxis A hA ht).carrier ∧
        ∃ f : N.group, f.val = discCayleyMobius A ∧ IsPrimitive N.group f.val ∧
          ∃ g : N.group,
            g * f * g⁻¹ = pantsBasisPeripheralWord b i ∨
              g * f * g⁻¹ = (pantsBasisPeripheralWord b i)⁻¹ := by
  classical
  let N := pantsNielsenExtensionModel M P z
  let K := pantsNielsenKernel M P z
  let hK := pantsOriginalKernel_isHyperbolicPairOfPants M P z hP
  let e : K ≃ₜ pantsPlanarRegion := hK.2.2.1.some
  obtain ⟨r, W, hr, hrdistinct, hrcensus, _hcluster, hW⟩ :=
    pantsOriginalKernel_cuffs_with_planar_end_neighborhoods M P z hP e
  have hmatch (i : Fin 3) : ∃ j, range (r j).curve = range (q i).curve := by
    have hh : range (q i).curve ∈ range (fun j => range (r j).curve) := by
      rw [hrcensus, ← hcensus]
      exact mem_range_self i
    exact hh
  choose p hp using hmatch
  have hpInj : Function.Injective p := by
    intro i j hij
    apply hdistinct
    exact (hp i).symm.trans ((congrArg (fun j => range (r j).curve) hij).trans (hp j))
  let perm : Fin 3 ≃ Fin 3 := Equiv.ofBijective p ⟨hpInj, Finite.surjective_of_injective hpInj⟩
  have hperm (i : Fin 3) : range (r (perm i)).curve = range (q i).curve := hp i
  let w : N.discCover ⁻¹' K := ⟨z.val, by
    change N.discCover z.val ∈ pantsNielsenKernel M P z
    rw [← pantsNielsenExtensionModel_component_image M P z]
    exact ⟨z.val, mem_connectedComponentIn z.property, rfl⟩⟩
  let : MulAction (pantsNielsenStabilizer N K w) (pantsNielsenLiftCarrier N K w) :=
    mobiusDomainAction (pantsOriginalLiftDomain N K w hK)
  obtain ⟨u, hu⟩ := (pantsOriginalLiftProjection_isQuotientCoveringMap N K w hK).surjective
    (e.symm pantsPlanarBasepoint)
  have hbase : e (pantsOriginalLiftProjection N K w hK u) = pantsPlanarBasepoint := by
    rw [hu, e.apply_symm_apply]
  let b₀ := pantsOriginalAnnularMonodromyBasis N K w hK e u hbase
  let rot := pantsPeripheralCyclePerm.symm
  obtain ⟨b₁, hrel⟩ := pantsPeripheralBasis_permute_conjugacy b₀ (perm.trans rot)
  let J : pantsNielsenStabilizer N K w ≃* N.group :=
    MulEquiv.subgroupCongr (pantsOriginalKernel_stabilizer_eq_group M P z w)
  let b := b₁.map J
  refine ⟨b, ?_⟩
  intro i
  have hmem : range (q i).curve ∈
      {T | ∃ x ∈ frontier K, connectedComponentIn (frontier K) x = T} := by
    rw [← hcensus]
    exact mem_range_self i
  obtain ⟨x, hx, htrace⟩ := hmem
  obtain ⟨A, hA, ht, hcov, haxis, hloops⟩ :=
    hK.exists_arbitrarily_small_boundary_period_loops N K (q i) (hq i) hx htrace.symm
  have hadj := pantsOriginalKernel_boundary_axis_adjacent M P z w (hHyperbolicAxis A hA ht)
    (by rw [← haxis, ← htrace]; exact connectedComponentIn_subset _ _)
  have hqW : range (q i).curve ⊆ W (perm i) := by rw [← hperm i]; exact (hW (perm i)).2.1
  obtain ⟨a, k, hk, β, hβW, hmon⟩ := hloops w hadj (W (perm i)) (hW (perm i)).1 hqW
  have hβ (t) : e (β t) ∈ ![pantsOuterPatch, pantsLeftPatch, pantsRightPatch] (perm i) :=
    pantsModelEndNeighborhood_mem_patch (perm i) (e (β t)) ((hW (perm i)).2.2 (β t) (hβW t))
  have hmemA : cayleyMobius * realSLMobius A * cayleyMobius⁻¹ ∈ N.group := by
    rw [← hk]
    exact k.property.1
  have hdeck := (N.cayley_conjugate_mem_group_iff_deck A).mp hmemA
  have hprim := (q i).discPeriod_isPrimitive_of_covers N (hq i) A hdeck hA ht hcov
  have hprimk : IsPrimitive N.group k.val := hk.symm ▸ hprim
  have hhyperk : MobiusHyperbolic k.val := by
    rw [hk]
    exact (mobiusHyperbolic_isConj (isConj_iff.mpr ⟨cayleyMobius, rfl⟩)).mp
      ((realSLMobius_hyperbolic_iff A hA).mpr ht)
  obtain ⟨g, hg⟩ := originalPants_end_primitive_period_conjugate_word_or_inverse
    N K w hK e u hbase (perm i) a β hβ k hmon hprimk hhyperk
  have hphysical (j : Fin 3) : pantsBasisPeripheralWord b₀ (rot j) =
      ![(b₀ 1 * b₀ 0)⁻¹, b₀ 0, b₀ 1] j := by fin_cases j <;> rfl
  have hrel' : IsConj (pantsBasisPeripheralWord b₁ i)
      (![(b₀ 1 * b₀ 0)⁻¹, b₀ 0, b₀ 1] (perm i)) := by
    simpa only [Equiv.trans_apply, hphysical] using hrel i
  obtain ⟨c, hc⟩ := isConj_iff.mp hrel'
  let g' := c⁻¹ * g
  have hnew : g' * k * g'⁻¹ = pantsBasisPeripheralWord b₁ i ∨
      g' * k * g'⁻¹ = (pantsBasisPeripheralWord b₁ i)⁻¹ := by
    rcases hg with hpos | hneg
    · left
      calc
        g' * k * g'⁻¹ = c⁻¹ * (g * k * g⁻¹) * c := by dsimp only [g']; group
        _ = c⁻¹ * (![(b₀ 1 * b₀ 0)⁻¹, b₀ 0, b₀ 1] (perm i)) * c := by exact congrArg (fun v => c⁻¹ * v * c) hpos
        _ = pantsBasisPeripheralWord b₁ i := by rw [← hc]; group
    · right
      calc
        g' * k * g'⁻¹ = c⁻¹ * (g * k * g⁻¹) * c := by dsimp only [g']; group
        _ = c⁻¹ * (![(b₀ 1 * b₀ 0)⁻¹, b₀ 0, b₀ 1] (perm i))⁻¹ * c := by exact congrArg (fun v => c⁻¹ * v * c) hneg
        _ = (pantsBasisPeripheralWord b₁ i)⁻¹ := by rw [← hc]; group
  refine ⟨A, hA, ht, hcov, haxis, J k, hk, hprimk, J g', ?_⟩
  have hword (j : Fin 3) : J (pantsBasisPeripheralWord b₁ j) = pantsBasisPeripheralWord b j := by
    fin_cases j
    · rfl
    · rfl
    · change J ((b₁ 1 * b₁ 0)⁻¹) = (J (b₁ 1) * J (b₁ 0))⁻¹
      rw [map_inv, map_mul]
  rcases hnew with hpos | hneg
  · have hh := congrArg J hpos
    simpa only [map_mul, map_inv, hword] using Or.inl hh
  · have hh := congrArg J hneg
    simpa only [map_mul, map_inv, hword] using Or.inr hh

end LowDimensionalTopology.Geometry.Surfaces
