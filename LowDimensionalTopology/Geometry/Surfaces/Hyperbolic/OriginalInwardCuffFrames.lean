/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsAnalyticBoundaryCharts
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCyclicBoundaryCollars
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsKernelStabilizer

/-!
# Full-period frames chosen from the actual intrinsic pants inward side

An axis normalizer may carry a pants kernel to either side. Here an actual
kernel point selects the sign. The resulting frame retains precisely the
same full cyclic period fibers, including after reversing the axis.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane MatrixGroups

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius TauCeti TauCeti.UpperHalfPlane Matrix.SpecialLinearGroup

private theorem reversed_normalized_cyclic_fibers
    {X : Type} (p : ℍ → X) (B : PSL(2, ℝ)) (L : ℝ)
    (hf : ∀ z w : ℍ, p z = p w ↔ ∃ n : ℤ,
      B • w = ((dilation (n * L) : SL(2, ℝ)) : PSL(2, ℝ)) • B • z) :
    ∀ z w : ℍ, p z = p w ↔ ∃ n : ℤ,
      (cyclicBoundaryLift 0 * B) • w =
        ((dilation (n * L) : SL(2, ℝ)) : PSL(2, ℝ)) • (cyclicBoundaryLift 0 * B) • z := by
  intro z w
  rw [hf]
  simp only [mul_smul]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨-n, ?_⟩
    rw [hn, ← mul_smul (cyclicBoundaryLift 0), cyclicBoundaryLift_dilation, mul_smul]
    simp only [Int.cast_neg, neg_mul]
  · rintro ⟨n, hn⟩
    refine ⟨-n, ?_⟩
    have hh := congrArg (fun v : ℍ => cyclicBoundaryLift 0 • v) hn
    have hi (v : ℍ) : cyclicBoundaryLift 0 • (cyclicBoundaryLift 0 • v) = v :=
      cyclicBoundaryLift_involutive 0 v
    rw [hi, ← mul_smul (cyclicBoundaryLift 0), cyclicBoundaryLift_dilation, mul_smul, hi] at hh
    simpa only [Int.cast_neg, neg_mul] using hh

private theorem reversal_re_zero_iff (z : ℍ) :
    (cyclicBoundaryLift 0 • z : ℍ).re = 0 ↔ z.re = 0 := by
  have hn : Complex.normSq (z : ℂ) ≠ 0 := (Complex.normSq_pos.mpr z.ne_zero).ne'
  simp only [cyclicBoundaryLift, dilation_zero, QuotientGroup.mk_one, one_mul,
    re_pslS_smul, div_eq_zero_iff, neg_eq_zero, hn, or_false]

private theorem image_axis_of_normalized_axis
    (L : HalfPlaneLine) (B : PSL(2, ℝ))
    (hB : L.carrier = {z : ℍ | (B • z).re = 0}) :
    (fun z : ℍ => B • z) '' L.carrier = (HalfPlaneLine.vertical 0).carrier := by
  apply subset_antisymm
  · rintro _ ⟨z, hz, rfl⟩
    exact (Set.ext_iff.mp hB z).mp hz
  · intro z hz
    refine ⟨B⁻¹ • z, ?_, smul_inv_smul B z⟩
    rw [hB]
    change (B • B⁻¹ • z : ℍ).re = 0
    change z.re = 0 at hz
    simpa only [smul_inv_smul] using hz

/-- A full original period on the frontier of a connected lifted region
has a normalized cyclic frame carrying its actual entire interior to the
right. The frame is constructed, not supplied as an inward certificate. -/
theorem OriginalClosedGeodesic.inward_cyclic_frame_of_covers
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M)
    (K : Set X) (hK : IsOpen K)
    (hconn : IsPreconnected (M.halfPlaneCover ⁻¹' K))
    (htrace : range q.curve ⊆ frontier K)
    {Γ : Subgroup SL(2, ℝ)}
    (hp : let := R.toRiemannAtlas.toChartedSpace
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A : SL(2, ℝ)) (hAΓ : A ∈ Γ) (hA : realSLMobius A ≠ 1)
    (ht : 4 < (Matrix.trace A.val) ^ 2)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop)
    (f : M.group) (hf : f.val = cayleyMobius * realSLMobius A * cayleyMobius⁻¹) :
    ∃ B : PSL(2, ℝ),
      (hHyperbolicAxis A hA ht).carrier = {z : ℍ | (B • z).re = 0} ∧
      (∀ z ∈ M.halfPlaneCover ⁻¹' K, 0 < (B • z : ℍ).re) ∧
      (∀ z w : ℍ, (M.cyclicQuotientModel f).halfPlaneCover z =
          (M.cyclicQuotientModel f).halfPlaneCover w ↔
        ∃ n : ℤ, B • w = ((dilation (n * q.length.toReal) : SL(2, ℝ)) : PSL(2, ℝ)) • B • z) := by
  let L := hHyperbolicAxis A hA ht
  let I := M.halfPlaneCover ⁻¹' K
  have hI : IsOpen I := hK.preimage M.halfPlaneCover_covering.continuous
  have hLF : L.carrier ⊆ frontier I := by
    intro z hz
    rw [← M.halfPlaneCover_covering.isOpenMap.preimage_frontier_eq_frontier_preimage
      M.halfPlaneCover_covering.continuous]
    apply htrace
    rw [q.trace_eq_axis_image_of_covers hp A hAΓ hA ht hcov]
    exact ⟨z, hz, rfl⟩
  obtain ⟨v, _w, hv, _hw, _hne⟩ := L.exists_two_points
  have hnonempty : I.Nonempty := by
    have hh := frontier_subset_closure (hLF hv)
    obtain ⟨z, _hz, hzI⟩ := mem_closure_iff.mp hh univ isOpen_univ (mem_univ _)
    exact ⟨z, hzI⟩
  obtain ⟨u, hu⟩ := hnonempty
  have hIL : I ⊆ L.carrierᶜ := by
    intro z hz hzL
    exact (hI.frontier_eq ▸ hLF hzL).2 hz
  have hside : I ⊆ openHHalfPlane L u :=
    hconn.subset_connectedComponentIn hu hIL
  obtain ⟨B, hBaxis, hBfiber⟩ :=
    q.cyclic_normalized_axis_fibers_of_covers hp A hAΓ hA ht hcov f hf
  have hBu : (B • u : ℍ).re ≠ 0 := by
    intro hzero
    exact hIL hu ((Set.ext_iff.mp hBaxis u).mpr hzero)
  by_cases hpos : 0 < (B • u : ℍ).re
  · have hBn := L.PSL_normalized_sides u (hIL hu) B
      (image_axis_of_normalized_axis L B hBaxis) hpos
    exact ⟨B, hBaxis,
      (fun z hz => (hBn.1 z).mp (hside hz)), hBfiber⟩
  · have hneg : (B • u : ℍ).re < 0 := lt_of_le_of_ne (not_lt.mp hpos) hBu
    let C := cyclicBoundaryLift 0 * B
    have hCaxis : L.carrier = {z : ℍ | (C • z).re = 0} := by
      ext z
      rw [hBaxis]
      simpa only [mem_ofPred_eq, C, mul_smul] using (reversal_re_zero_iff (B • z)).symm
    have hCu : 0 < (C • u : ℍ).re := by
      simpa only [C, mul_smul] using (cyclicBoundaryLift_positive_iff 0 (B • u)).mpr hneg
    have hCn := L.PSL_normalized_sides u (hIL hu) C
      (image_axis_of_normalized_axis L C hCaxis) hCu
    exact ⟨C, hCaxis,
      (fun z hz => (hCn.1 z).mp (hside hz)),
      reversed_normalized_cyclic_fibers _ B q.length.toReal hBfiber⟩

/-- The inward full-period frame is constructed from the original cuff and
its actual connected lifted region, without choosing a period beforehand. -/
theorem OriginalClosedGeodesic.exists_inward_cyclic_frame
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M)
    (K : Set X) (hK : IsOpen K)
    (hconn : IsPreconnected (M.halfPlaneCover ⁻¹' K))
    (htrace : range q.curve ⊆ frontier K) :
    ∃ (f : M.group) (B : PSL(2, ℝ)),
      q.HasDiscPeriod f.val ∧
      (∀ z ∈ M.halfPlaneCover ⁻¹' K, 0 < (B • z : ℍ).re) ∧
      (∀ z w : ℍ, (M.cyclicQuotientModel f).halfPlaneCover z =
          (M.cyclicQuotientModel f).halfPlaneCover w ↔
        ∃ n : ℤ, B • w = ((dilation (n * q.length.toReal) : SL(2, ℝ)) : PSL(2, ℝ)) • B • z) := by
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, _hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  obtain ⟨A, hAΓ, hcov, hA, ht⟩ := q.exists_actual_hyperbolic_cover hp
  let f : M.group := ⟨cayleyMobius * realSLMobius A * cayleyMobius⁻¹,
    M.cayley_conjugate_mem_group_of_deck A
      (fun z => LiZhongQC.s30a_p_smul hp hAΓ z)⟩
  obtain ⟨B, _hBaxis, hBin, hBfiber⟩ :=
    q.inward_cyclic_frame_of_covers K hK hconn htrace hp A hAΓ hA ht hcov f rfl
  exact ⟨f, B, q.hasDiscPeriod_of_covers A hcov, hBin, hBfiber⟩

/-- For an actual original pants, connectedness of its own unchanged
lifted kernel is already proved. Thus every one of its actual intrinsic
boundary cuffs supplies its full-period inward cyclic frame without a
connectedness, normalizer or side premise. -/
theorem IsHyperbolicPairOfPants.intrinsic_cuff_inward_cyclic_frame
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (P : Set X) (hP : IsHyperbolicPairOfPants M P)
    (s : M.discCover ⁻¹' P)
    (q : OriginalClosedGeodesic (pantsNielsenExtensionModel M P s))
    (htrace : range q.curve ⊆ frontier (pantsNielsenKernel M P s)) :
    ∃ (f : (pantsNielsenExtensionModel M P s).group) (B : PSL(2, ℝ)),
      q.HasDiscPeriod f.val ∧
      (∀ z ∈ (pantsNielsenExtensionModel M P s).halfPlaneCover ⁻¹' pantsNielsenKernel M P s,
        0 < (B • z : ℍ).re) ∧
      ∀ z w : ℍ,
        ((pantsNielsenExtensionModel M P s).cyclicQuotientModel f).halfPlaneCover z =
            ((pantsNielsenExtensionModel M P s).cyclicQuotientModel f).halfPlaneCover w ↔
          ∃ n : ℤ, B • w = ((dilation (n * q.length.toReal) : SL(2, ℝ)) : PSL(2, ℝ)) • B • z :=
  q.exists_inward_cyclic_frame (pantsNielsenKernel M P s) (isOpen_openLiftKernel M P s hP.1)
    (pantsOriginalKernel_halfPlane_preimage_preconnected M P s) htrace

end LowDimensionalTopology.Geometry.Surfaces
