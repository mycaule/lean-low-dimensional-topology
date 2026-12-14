/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedPantsBoundaryCircles
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenBoundaryComponents
public import LowDimensionalTopology.Geometry.Hyperbolic.Geodesic.FreeInvariantLine
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.SimpleCircleAxisPrimitivity
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSimplePrimitiveGeodesic
public import LowDimensionalTopology.Geometry.Teichmuller.CircleNullHomotopyDescent
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedGeodesicExistence
import all LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedGeodesicExistence

/-!
# Single-traversal geodesics of every intrinsic original-cut cuff

The finite actual boundary-circle census supplies full covering periods in the
same exact-stabilizer extension. Each period preserves one real complete
frontier line. Freeness forces hyperbolicity; the actual embedded traversal
proves simplicity and primitivity. Thus every intrinsic cuff of the actual
compact cut is a single-traversal geodesic before pants classification.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane unitInterval MatrixGroups

namespace LowDimensionalTopology.Geometry.Surfaces

open Hyperbolic Mobius Teichmuller
open LowDimensionalTopology.Unproved.Teichmuller

variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R) (L : Set (Set X)) (hL : L.Finite)
  (hdis : L.Pairwise Disjoint)
  (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
    Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
  (P : Set X) (hP : P ∈ geodesicComplementComponents L) (s : M.discCover ⁻¹' P)

include hL hdis hgeo hP

/-- Every actual intrinsic circle in the whole finite census is the image
of one entire complete native frontier line of the exact original kernel. -/
theorem HyperbolicSurfaceModel.geodesicComplement_boundaryCircle_native_component
    {n : ℕ} (c : Fin n → EssentialSimpleCircle (PantsNielsenExtension M P s))
    (hpair : Pairwise (fun i j => Disjoint (range (c i).val) (range (c j).val)))
    (hfront : (⋃ i, range (c i).val) = frontier (pantsNielsenKernel M P s))
    (i : Fin n) (z : ℍ) (hz : (pantsNielsenExtensionModel M P s).halfPlaneCover z = (c i).val 1) :
    ∃ l : HalfPlaneLine, z ∈ l.carrier ∧
      connectedComponentIn (frontier ((pantsNielsenExtensionModel M P s).halfPlaneCover ⁻¹'
        pantsNielsenKernel M P s)) z = l.carrier ∧
      (pantsNielsenExtensionModel M P s).halfPlaneCover '' l.carrier = range (c i).val := by
  let := (pantsNielsenExtensionRiemannSurface M P s).t2Space
  let N := pantsNielsenExtensionModel M P s
  let K := pantsNielsenKernel M P s
  have hcomp : connectedComponentIn (frontier K) ((c i).val 1) = range (c i).val := by
    rw [← hfront]
    exact Auxiliary.Topology.connectedComponentIn_iUnion_finite_disjoint_closed
      (fun j => range (c j).val)
      (fun j => (isCompact_range (c j).val.continuous).isClosed)
      (fun j => isPreconnected_range (c j).val.continuous) hpair i _ (mem_range_self 1)
  have hpre : N.halfPlaneCover ⁻¹' frontier K = frontier (N.halfPlaneCover ⁻¹' K) :=
    N.halfPlaneCover_covering.isOpenMap.preimage_frontier_eq_frontier_preimage
      N.halfPlaneCover_covering.continuous K
  have hmem (j : Fin n) (t : Circle) : (c j).val t ∈ frontier K :=
    hfront ▸ mem_iUnion.mpr ⟨j, mem_range_self t⟩
  have hzF : z ∈ frontier (N.halfPlaneCover ⁻¹' K) := by
    rw [← hpre]
    change N.halfPlaneCover z ∈ frontier K
    exact hz.symm ▸ hmem i 1
  obtain ⟨l, hzL, hl⟩ := M.geodesicComplement_kernel_frontier_line_component
    L hL hdis hgeo P hP s z hzF
  have hLF : l.carrier ⊆ frontier (N.halfPlaneCover ⁻¹' K) :=
    hl ▸ connectedComponentIn_subset _ _
  have hlconn : IsPreconnected l.carrier := by
    obtain ⟨γ, hγ, hγr⟩ := l.exists_isometric_param
    exact hγr ▸ isPreconnected_range hγ.continuous
  have himageF : N.halfPlaneCover '' l.carrier ⊆ frontier K := by
    rintro _ ⟨w, hw, rfl⟩
    change w ∈ N.halfPlaneCover ⁻¹' frontier K
    exact hpre.symm ▸ hLF hw
  have hsub : N.halfPlaneCover '' l.carrier ⊆ range (c i).val := by
    rw [← hcomp]
    exact (hlconn.image _ N.halfPlaneCover_covering.continuous.continuousOn).subset_connectedComponentIn
      ⟨z, hzL, hz⟩ himageF
  refine ⟨l, hzL, hl, subset_antisymm hsub ?_⟩
  rintro y ⟨t, rfl⟩
  let θ := ((PathConnectedSpace.somePath (1 : Circle) t).map (c i).val.continuous).toContinuousMap
  have hθ₀ : θ 0 = N.halfPlaneCover z :=
    (congrArg (c i).val (PathConnectedSpace.somePath (1 : Circle) t).source).trans hz.symm
  obtain ⟨f, hf, h₀⟩ := N.halfPlaneCover_covering.exists_path_lifts θ z hθ₀
  have hfmem (r : I) : f r ∈ frontier (N.halfPlaneCover ⁻¹' K) := by
    rw [← hpre]
    change N.halfPlaneCover (f r) ∈ frontier K
    have heq : N.halfPlaneCover (f r) = (c i).val ((PathConnectedSpace.somePath (1 : Circle) t) r) :=
      congrFun hf r
    exact heq.symm ▸ hmem i ((PathConnectedSpace.somePath (1 : Circle) t) r)
  have hfsub : range f ⊆ connectedComponentIn (frontier (N.halfPlaneCover ⁻¹' K)) z :=
    (isPreconnected_range f.continuous).subset_connectedComponentIn ⟨0, h₀⟩
      (fun _ hw => by obtain ⟨r, rfl⟩ := hw; exact hfmem r)
  refine ⟨f 1, hl ▸ hfsub (mem_range_self 1), ?_⟩
  exact (congrFun hf 1).trans (congrArg (c i).val (PathConnectedSpace.somePath (1 : Circle) t).target)

/-- Each actual intrinsic circle has a real single-traversal geodesic with
exactly the same image and the same oriented full free homotopy class. -/
theorem HyperbolicSurfaceModel.geodesicComplement_boundaryCircle_exists_simple_geodesic
    {n : ℕ} (c : Fin n → EssentialSimpleCircle (PantsNielsenExtension M P s))
    (hpair : Pairwise (fun i j => Disjoint (range (c i).val) (range (c j).val)))
    (hfront : (⋃ i, range (c i).val) = frontier (pantsNielsenKernel M P s))
    (i : Fin n) :
    ∃ q : OriginalClosedGeodesic (pantsNielsenExtensionModel M P s),
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → PantsNielsenExtension M P s) ∧
      range q.curve = range (c i).val ∧
      LiZhongQC.FreelyHomotopic (circleRepresentativeLoop (c i).val) q.toLoop := by
  let := (pantsNielsenExtensionRiemannSurface M P s).toRiemannAtlas.toChartedSpace
  let := (pantsNielsenExtensionRiemannSurface M P s).toRiemannAtlas.isManifold
  let := (pantsNielsenExtensionRiemannSurface M P s).t2Space
  let := (pantsNielsenExtensionRiemannSurface M P s).connectedSpace
  let N := pantsNielsenExtensionModel M P s
  let K := pantsNielsenKernel M P s
  let V := N.halfPlaneCover ⁻¹' K
  obtain ⟨Γ, _hΓ, hp⟩ := N.exists_halfPlaneCover_uniformization
  obtain ⟨B, hBΓ, hcov⟩ := LiZhongQC.s30a_exists_covers hp (circleRepresentativeLoop (c i).val)
  have hB : realSLMobius B ≠ 1 := by
    intro he
    apply essentialSimpleCircle_loop_not_null (c i)
    apply nullHomotopic_of_trivial_cover hp hBΓ hcov
    intro z
    simpa [he] using (realSLMobius_action B z).symm
  obtain ⟨γ, hγ, hγproj, hperiod⟩ := hcov
  let f : C(I, ℍ) := ⟨fun t => γ t, hγ.comp_continuous continuous_subtype_val (fun t => t.property)⟩
  have hfproj (t : I) : N.halfPlaneCover (f t) = (c i).val (Circle.expLoop t) := by
    rw [show N.halfPlaneCover (f t) = N.halfPlaneCover (γ t.val) from rfl,
      hγproj t.val t.property, Path.extend_apply _ t.property]
    rfl
  have hf₀ : N.halfPlaneCover (f 0) = (c i).val 1 :=
    (hfproj 0).trans (congrArg (c i).val Circle.expLoop.source)
  obtain ⟨l, _hf₀l, hl, hlimage⟩ := M.geodesicComplement_boundaryCircle_native_component
    L hL hdis hgeo P hP s c hpair hfront i (f 0) hf₀
  have hpre : N.halfPlaneCover ⁻¹' frontier K = frontier V :=
    N.halfPlaneCover_covering.isOpenMap.preimage_frontier_eq_frontier_preimage
      N.halfPlaneCover_covering.continuous K
  have hmem (t : I) : f t ∈ frontier V := by
    rw [← hpre]
    change N.halfPlaneCover (f t) ∈ frontier K
    exact (hfproj t).symm ▸ (hfront ▸ mem_iUnion.mpr ⟨i, mem_range_self _⟩)
  have hfsub : range f ⊆ connectedComponentIn (frontier V) (f 0) :=
    (isPreconnected_range f.continuous).subset_connectedComponentIn (mem_range_self 0)
      (fun _ hw => by obtain ⟨t, rfl⟩ := hw; exact hmem t)
  have hBf₀ : B • f 0 ∈ l.carrier := hperiod ▸ (hl ▸ hfsub (mem_range_self 1))
  have hBl : (fun z : ℍ => B • z) '' l.carrier = l.carrier := by
    let e : ℍ ≃ₜ ℍ := Homeomorph.smul B
    have hBV : e '' V = V := by
      apply subset_antisymm
      · rintro _ ⟨w, hw, rfl⟩
        change N.halfPlaneCover (B • w) ∈ K
        rwa [LiZhongQC.s30a_p_smul hp hBΓ]
      · intro w hw
        refine ⟨B⁻¹ • w, ?_, smul_inv_smul B w⟩
        change N.halfPlaneCover (B⁻¹ • w) ∈ K
        rw [← LiZhongQC.s30a_p_smul hp hBΓ (B⁻¹ • w), smul_inv_smul]
        exact hw
    have hfrontB : e '' frontier V = frontier V :=
      (e.image_frontier V).trans (congrArg frontier hBV)
    have he := e.image_connectedComponentIn (hmem 0)
    rw [hfrontB, hl] at he
    have hcompmem : B • f 0 ∈ connectedComponentIn (frontier V) (f 0) := hl.symm ▸ hBf₀
    exact he.trans ((connectedComponentIn_eq hcompmem).symm.trans hl)
  have ht : 4 < (Matrix.trace B.val) ^ 2 :=
    realSL_trace_sq_gt_four_of_free_invariant_line (LiZhongQC.s27g_actsFreely hp) B hBΓ hB l hBl
  have haxis : l = hHyperbolicAxis B hB ht := hHyperbolicAxis_unique_invariant B hB ht l hBl
  have hcovB : LiZhongQC.Covers N.halfPlaneCover B (circleRepresentativeLoop (c i).val) :=
    ⟨γ, hγ, hγproj, hperiod⟩
  have hs := Fuchsian.isSimple_of_covers_embeddedCircle hp (c i).val (c i).property.1
    B hBΓ hB ht hcovB
  have hprim := Fuchsian.isPrimitive_of_covers_embeddedCircle hp (c i).val (c i).property.1
    B hBΓ hB ht hcovB
  obtain ⟨q, hqcov, hqi⟩ := N.exists_original_simple_closed_geodesic_of_simple_primitive_deck
    hp B hBΓ hB ht hs hprim
  refine ⟨q, hqi, ?_, ?_⟩
  · exact (q.trace_eq_axis_image_of_covers hp B hBΓ hB ht hqcov).trans
      ((congrArg (fun a : HalfPlaneLine => N.halfPlaneCover '' a.carrier) haxis.symm).trans hlimage)
  · exact LiZhongQC.s30a_fh_of_conj hp hBΓ Γ.one_mem (κ := 1)
      (fun _ => by simp) hcovB hqcov

/-- The entire intrinsic kernel frontier of any actual finite simple cut
has a finite disjoint, distinct census of genuine simple full-period geodesics. -/
theorem HyperbolicSurfaceModel.finiteCut_kernel_simple_geodesic_census
    (W : HubbardCutCompletion M P s) :
    ∃ (n : ℕ) (q : Fin n → OriginalClosedGeodesic (pantsNielsenExtensionModel M P s)),
      (∀ i, Function.Injective
        ((q i).periodic.lift : AddCircle (1 : ℝ) → PantsNielsenExtension M P s)) ∧
      Function.Injective (fun i => range (q i).curve) ∧
      Pairwise (fun i j => Disjoint (range (q i).curve) (range (q j).curve)) ∧
      (⋃ i, range (q i).curve) = frontier (pantsNielsenKernel M P s) := by
  classical
  obtain ⟨n, c, hpair, hfront⟩ := M.finiteCut_kernel_essential_circle_census
    L hL hdis hgeo P hP s W
  choose q hqi hqtrace _hfree using fun i =>
    M.geodesicComplement_boundaryCircle_exists_simple_geodesic L hL hdis hgeo P hP s c hpair hfront i
  refine ⟨n, q, hqi, ?_, ?_, ?_⟩
  · intro i j hij
    change range (q i).curve = range (q j).curve at hij
    by_contra hne
    have hnot := disjoint_left.mp (hpair hne) (mem_range_self (1 : Circle))
    apply hnot
    rw [← hqtrace j, ← hij, hqtrace i]
    exact mem_range_self 1
  · intro i j hij
    rw [hqtrace, hqtrace]
    exact hpair hij
  · simpa only [hqtrace] using hfront

/-- Specialization to a piece with compact closure. -/
theorem HyperbolicSurfaceModel.geodesicComplement_kernel_simple_geodesic_census
    (_hcompact : IsCompact (closure P)) (W : HubbardCutCompletion M P s) :
    ∃ (n : ℕ) (q : Fin n → OriginalClosedGeodesic (pantsNielsenExtensionModel M P s)),
      (∀ i, Function.Injective
        ((q i).periodic.lift : AddCircle (1 : ℝ) → PantsNielsenExtension M P s)) ∧
      Function.Injective (fun i => range (q i).curve) ∧
      Pairwise (fun i j => Disjoint (range (q i).curve) (range (q j).curve)) ∧
      (⋃ i, range (q i).curve) = frontier (pantsNielsenKernel M P s) :=
  M.finiteCut_kernel_simple_geodesic_census L hL hdis hgeo P hP s W

end LowDimensionalTopology.Geometry.Surfaces
