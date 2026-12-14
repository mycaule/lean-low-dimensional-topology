/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedPantsBoundaryProjection

/-!
# The actual projection of each intrinsic cut cuff is a homeomorphism

The full-period primitivity theorem also controls the actual point map. A
return of a point on the ambient simple axis is a power of its full period;
that same period belongs to the exact chosen-lift stabilizer. Hence two points
of one intrinsic cuff cannot acquire the same original image. Distinct
intrinsic cuffs remain allowed to project to the same original cuff.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces

open Hyperbolic Mobius Fuchsian DiscreteGroups
open LowDimensionalTopology.Unproved.Teichmuller

/-- A covering period of an intrinsic loop that is an actual ambient deck
element is already a deck element of the exact chosen-lift extension. The
free ambient action rules out a spurious point stabilizer. -/
theorem OriginalClosedGeodesic.cut_period_deck_of_ambient_deck
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (P : Set X) (s : M.discCover ⁻¹' P)
    (q : OriginalClosedGeodesic (pantsNielsenExtensionModel M P s))
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hcov : LiZhongQC.Covers (pantsNielsenExtensionModel M P s).halfPlaneCover A q.toLoop)
    (hAM : discCayleyMobius A ∈ M.group) :
    ∀ w : ℍ, (pantsNielsenExtensionModel M P s).halfPlaneCover (A • w) =
      (pantsNielsenExtensionModel M P s).halfPlaneCover w := by
  let N := pantsNielsenExtensionModel M P s
  let := (pantsNielsenExtensionRiemannSurface M P s).toRiemannAtlas.toChartedSpace
  obtain ⟨ΓN, hΓN, hpN⟩ := N.exists_halfPlaneCover_uniformization
  obtain ⟨γ, _hγ, hproj, hend⟩ := hcov
  have hends : N.halfPlaneCover (γ 0) = N.halfPlaneCover (γ 1) := by
    rw [hproj 0 (by constructor <;> norm_num), hproj 1 (by constructor <;> norm_num),
      Path.extend_apply _ (by constructor <;> norm_num),
      Path.extend_apply _ (by constructor <;> norm_num)]
    exact q.toLoop.2.source.trans q.toLoop.2.target.symm
  obtain ⟨B, hBΓN, hBpoint⟩ := (hpN.2.2.2 (γ 0) (γ 1)).mp hends
  have hBdeck := (hΓN B).mp hBΓN
  have hBM : discCayleyMobius B ∈ M.group :=
    (N.cayley_conjugate_mem_group_of_deck B hBdeck).1
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨ΓM, hΓM, hpM⟩ := M.exists_halfPlaneCover_uniformization
  have hAΓM : A ∈ ΓM := (hΓM A).mpr ((M.cayley_conjugate_mem_group_iff_deck A).mp hAM)
  have hBΓM : B ∈ ΓM := (hΓM B).mpr ((M.cayley_conjugate_mem_group_iff_deck B).mp hBM)
  let C := B⁻¹ * A
  have hCΓM : C ∈ ΓM := ΓM.mul_mem (ΓM.inv_mem hBΓM) hAΓM
  have hCfix : C • γ 0 = γ 0 := by
    dsimp only [C]
    rw [mul_smul, ← hend, ← hBpoint, inv_smul_smul]
  have hC : realSLMobius C = 1 := by
    rcases LiZhongQC.s27g_actsFreely hpM C hCΓM (γ 0) hCfix with h | h
    · rw [h, map_one]
    · rw [h, realSLMobius_neg, map_one]
  have hAB : realSLMobius A = realSLMobius B := by
    have hh : (realSLMobius B)⁻¹ * realSLMobius A = 1 := by
      simpa only [C, map_mul, map_inv] using hC
    exact (inv_mul_eq_one.mp hh).symm
  intro w
  have haw : A • w = B • w := by
    apply halfPlaneBoundaryPoint_injective
    exact (realSLMobius_action A w).symm.trans
      ((congrArg (fun f : complexMobiusGroup => f.val (halfPlaneBoundaryPoint w)) hAB).trans
        (realSLMobius_action B w))
  rw [haw, hBdeck]

/-- Every actual deck matrix covering a full original geodesic period is
hyperbolic. The given matrix is compared with the produced hyperbolic period
through an actual lifted free homotopy and the free original deck action. -/
theorem OriginalClosedGeodesic.trace_sq_gt_four_of_actual_covers
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hp : let := R.toRiemannAtlas.toChartedSpace
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hAΓ : A ∈ Γ)
    (hA : realSLMobius A ≠ 1) (hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop) :
    4 < (Matrix.trace A.val) ^ 2 := by
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨B, hBΓ, hcovB, hB, htB⟩ := q.exists_actual_hyperbolic_cover hp
  obtain ⟨γ, hγ, hproj, hend⟩ := hcov
  let d : C(unitInterval, ℍ) :=
    ⟨fun t => γ t, hγ.comp_continuous continuous_subtype_val (fun t => t.property)⟩
  have hd (t : unitInterval) : M.halfPlaneCover (d t) = q.toLoop.2 t := by
    rw [show M.halfPlaneCover (d t) = M.halfPlaneCover (γ t.val) from rfl,
      hproj t.val t.property, Path.extend_apply _ t.property]
  obtain ⟨C, hCΓ, hCend⟩ := LiZhongQC.s30a_fh_fwd hp hBΓ hcovB
    (LiZhongQC.s30b_fh_of_eq (fun _ => rfl)) d hd
  let E := C * B * C⁻¹
  have hEΓ : E ∈ Γ := Γ.mul_mem (Γ.mul_mem hCΓ hBΓ) (Γ.inv_mem hCΓ)
  have hfix : (E⁻¹ * A) • γ 0 = γ 0 := by
    rw [mul_smul, ← hend]
    have he : γ 1 = E • γ 0 := hCend
    rw [he, inv_smul_smul]
  have hEq : realSLMobius (E⁻¹ * A) = 1 := by
    rcases LiZhongQC.s27g_actsFreely hp (E⁻¹ * A)
      (Γ.mul_mem (Γ.inv_mem hEΓ) hAΓ) (γ 0) hfix with h | h
    · rw [h, map_one]
    · rw [h, realSLMobius_neg, map_one]
  have hAE : realSLMobius A = realSLMobius E := by
    have hh : (realSLMobius E)⁻¹ * realSLMobius A = 1 := by
      simpa only [map_mul, map_inv] using hEq
    exact (inv_mul_eq_one.mp hh).symm
  have hE : realSLMobius E ≠ 1 := hSL_nontrivial_conjugation B C hB
  have htE : 4 < (Matrix.trace E.val) ^ 2 := by
    dsimp only [E]
    rwa [hSL_trace_conjugation]
  exact (realSLMobius_hyperbolic_iff A hA).mp
    (hAE.symm ▸ (realSLMobius_hyperbolic_iff E hE).mpr htE)

/-- The actual chosen-lift projection is injective on any intrinsic cuff
whose same full period projects to an ambient simple geodesic. -/
theorem OriginalClosedGeodesic.cut_projection_injOn_of_simple_ambient_period
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (P : Set X) (s : M.discCover ⁻¹' P)
    (q : OriginalClosedGeodesic (pantsNielsenExtensionModel M P s))
    (r : OriginalClosedGeodesic M)
    (hr : Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → X))
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hcovN : LiZhongQC.Covers (pantsNielsenExtensionModel M P s).halfPlaneCover A q.toLoop)
    (hcovM : LiZhongQC.Covers M.halfPlaneCover A r.toLoop)
    (hprim : IsPrimitive M.group (discCayleyMobius A)) :
    InjOn (pantsNielsenExtensionProjection M P s) (range q.curve) := by
  let N := pantsNielsenExtensionModel M P s
  have hdeckN := q.cut_period_deck_of_ambient_deck M P s A hcovN hprim.mem
  have hdeckM := (M.cayley_conjugate_mem_group_iff_deck A).mp hprim.mem
  let := (pantsNielsenExtensionRiemannSurface M P s).toRiemannAtlas.toChartedSpace
  obtain ⟨ΓN, hΓN, hpN⟩ := N.exists_halfPlaneCover_uniformization
  have hAΓN : A ∈ ΓN := (hΓN A).mpr hdeckN
  let := R.toRiemannAtlas.toChartedSpace
  let := R.t2Space
  obtain ⟨ΓM, hΓM, hpM⟩ := M.exists_halfPlaneCover_uniformization
  have hAΓM : A ∈ ΓM := (hΓM A).mpr hdeckM
  have hA : realSLMobius A ≠ 1 := fun h => hprim.ne_one (by
    change cayleyMobius * realSLMobius A * cayleyMobius⁻¹ = 1
    rw [h]
    simp)
  have ht : 4 < (Matrix.trace A.val) ^ 2 :=
    r.trace_sq_gt_four_of_actual_covers hpM A hAΓM hA hcovM
  have hs := r.isSimple_of_covers_of_circle_injective hpM hr A hAΓM hA ht hcovM
  have hpA := r.isPrimitive_of_covers_of_circle_injective hpM hr A hAΓM hA ht hcovM
  let D := sourceHalfPlaneFuchsianGroup (LiZhongQC.utm_x2_isFuchsian hpM)
  have hfree := M.ellipticFree_projective_uniformization hpM
  have hstable := nativeHyperbolicAxisSphere_simple_stable D hfree A hs
  have hgen := nativeHyperbolicAxisSphere_stabilizer_of_primitive D hfree A hs hpA
  have hqAxis := q.trace_eq_axis_image_of_covers hpN A hAΓN hA ht hcovN
  intro x hx y hy hxy
  obtain ⟨u, hu, rfl⟩ := hqAxis ▸ hx
  obtain ⟨v, hv, rfl⟩ := hqAxis ▸ hy
  rw [pantsNielsenExtensionProjection_halfPlaneCover,
    pantsNielsenExtensionProjection_halfPlaneCover] at hxy
  obtain ⟨B, hBΓM, hBu⟩ := (hpM.2.2.2 u v).mp hxy
  have hBH : realSLMobius B ∈ ΓM.map realSLMobius := Subgroup.mem_map.mpr ⟨B, hBΓM, rfl⟩
  have hum : halfPlaneBoundaryPoint u ∈ nativeHyperbolicAxisSphere A hs.2.1 := ⟨u, hu, rfl⟩
  have hvm : halfPlaneBoundaryPoint v ∈ nativeHyperbolicAxisSphere A hs.2.1 := ⟨v, hv, rfl⟩
  have hmove : (realSLMobius B).val (halfPlaneBoundaryPoint u) = halfPlaneBoundaryPoint v :=
    (realSLMobius_action B u).trans (congrArg halfPlaneBoundaryPoint hBu)
  have hBstab := mobiusStableSet_mem_stabilizer_of_intersection hstable _ hBH
    ⟨halfPlaneBoundaryPoint v, ⟨halfPlaneBoundaryPoint u, hum, hmove⟩, hvm⟩
  rw [hgen] at hBstab
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hBstab
  have hact : A ^ n • u = v := by
    apply halfPlaneBoundaryPoint_injective
    calc
      halfPlaneBoundaryPoint (A ^ n • u) =
          (realSLMobius (A ^ n)).val (halfPlaneBoundaryPoint u) := (realSLMobius_action (A ^ n) u).symm
      _ = (realSLMobius B).val (halfPlaneBoundaryPoint u) := by rw [map_zpow, hn]
      _ = halfPlaneBoundaryPoint v := hmove
  exact (LiZhongQC.s30a_p_smul hpN (ΓN.zpow_mem hAΓN n) u).symm.trans
    (congrArg N.halfPlaneCover hact)

/-- Every intrinsic cuff of an actual finite cut projects homeomorphically
onto a prescribed original cuff, by the actual unchanged projection map.
The full original BV lengths agree. This does not identify distinct copies. -/
theorem OriginalClosedGeodesic.exists_original_cut_cuff_projection_homeomorph
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (L : Set (Set X)) (hL : L.Finite)
    (hdis : L.Pairwise Disjoint)
    (hgeo : ∀ C ∈ L, ∃ r : OriginalClosedGeodesic M,
      Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range r.curve = C)
    (P : Set X) (hP : P ∈ geodesicComplementComponents L) (s : M.discCover ⁻¹' P)
    (q : OriginalClosedGeodesic (pantsNielsenExtensionModel M P s))
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → PantsNielsenExtension M P s))
    (hqfront : range q.curve ⊆ frontier (pantsNielsenKernel M P s)) :
    ∃ (r : OriginalClosedGeodesic M) (e : range q.curve ≃ₜ range r.curve),
      Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → X) ∧
      range r.curve ∈ L ∧ r.length = q.length ∧
      ∀ x : range q.curve, (e x).val = pantsNielsenExtensionProjection M P s x.val := by
  let := R.t2Space
  obtain ⟨r, hr, htrace, hlen, hrL, A, hcovN, hcovM, hprim⟩ :=
    q.exists_simple_original_cut_boundary_projection M L hL hdis hgeo P hP s hq hqfront
  have hi := q.cut_projection_injOn_of_simple_ambient_period M P s r hr A hcovN hcovM hprim
  let f : range q.curve → range r.curve := fun x =>
    ⟨pantsNielsenExtensionProjection M P s x.val,
      htrace.symm ▸ mem_image_of_mem (pantsNielsenExtensionProjection M P s) x.property⟩
  have hf : Continuous f :=
    ((pantsNielsenExtensionProjection M P s).continuous.comp continuous_subtype_val).subtype_mk _
  have hfi : Function.Injective f := fun x y hxy =>
    Subtype.ext (hi x.property y.property (congrArg Subtype.val hxy))
  have hfs : Function.Surjective f := by
    intro y
    have hy : y.val ∈ pantsNielsenExtensionProjection M P s '' range q.curve := by
      rw [← htrace]
      exact y.property
    obtain ⟨x, hx, hxy⟩ := hy
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  let : CompactSpace (range q.curve) := isCompact_iff_compactSpace.mp q.isCompact_trace
  let e := (hf.isClosedEmbedding hfi).isEmbedding.toHomeomorphOfSurjective hfs
  exact ⟨r, e, hr, hrL, hlen, fun _ => rfl⟩

end LowDimensionalTopology.Geometry.Surfaces
