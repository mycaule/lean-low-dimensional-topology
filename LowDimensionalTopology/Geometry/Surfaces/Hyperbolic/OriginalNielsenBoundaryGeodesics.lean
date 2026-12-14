module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenBoundaryComponents
public import LowDimensionalTopology.Geometry.Hyperbolic.Geodesic.FreeInvariantLine
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalHyperbolicDeckGeodesic
public import LowDimensionalTopology.Geometry.Teichmuller.CircleNullHomotopyDescent
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedGeodesicExistence
import all LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedGeodesicExistence

/-!
# Actual original closed geodesics on the retained boundary

The same embedded essential circle supplies its true once-around cover matrix.
Its real covering lift lies in one proved complete native frontier component;
the actual deck action and the lifted endpoint force that same line to be
invariant. Freeness then proves hyperbolicity, and the existing original
closed-geodesic construction has precisely this line image and full free class.
No primitive generator, supplied geodesic, or compact whole surface is assumed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane unitInterval MatrixGroups

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius
open LowDimensionalTopology.Geometry.Teichmuller

variable {S : Type} [TopologicalSpace S] {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
  (input : OriginalGeodesicBoundaryInput U A)

/-- Every actual deck matrix preserves the whole actual closed lift. -/
theorem OriginalGeodesicBoundaryInput.stabilizerDeck_image_originalLift
    (g : input.stabilizerModel.halfPlaneDeckGroup) :
    (fun z : ℍ => g • z) '' input.doubleOriginalLift = input.doubleOriginalLift := by
  apply subset_antisymm
  · rintro z ⟨w, hw, rfl⟩
    exact input.stabilizerDeck_preserves_originalLift g hw
  · intro z hz
    exact ⟨g⁻¹ • z, input.stabilizerDeck_preserves_originalLift g⁻¹ hz, smul_inv_smul g z⟩

/-- The same deck action preserves the true lifted retained frontier. -/
theorem OriginalGeodesicBoundaryInput.stabilizerDeck_image_frontier
    (g : input.stabilizerModel.halfPlaneDeckGroup) :
    (fun z : ℍ => g • z) '' frontier input.doubleOriginalLift = frontier input.doubleOriginalLift := by
  let e : ℍ ≃ₜ ℍ := Homeomorph.smul g.val
  have he : e '' input.doubleOriginalLift = input.doubleOriginalLift :=
    input.stabilizerDeck_image_originalLift g
  exact (e.image_frontier input.doubleOriginalLift).trans (congrArg frontier he)

/-- Every member of the actual retained essential census is the entire trace
of a real original closed geodesic in its original full free class. -/
theorem OriginalGeodesicBoundaryInput.stabilizerBoundaryCircle_exists_closed_geodesic
    {n : ℕ} (c : Fin n → EssentialSimpleCircle input.stabilizerSurface)
    (hdis : Pairwise (fun i j => Disjoint (range (c i).val) (range (c j).val)))
    (hfront : input.stabilizerModel.discCover '' frontier input.stabilizerRegion = ⋃ i, range (c i).val)
    (i : Fin n) :
    ∃ q : OriginalClosedGeodesic input.stabilizerModel,
      range q.curve = range (c i).val ∧
      LiZhongQC.FreelyHomotopic (circleRepresentativeLoop (c i).val) q.toLoop := by
  let := input.stabilizerRiemannSurface.toRiemannAtlas.toChartedSpace
  let := input.stabilizerRiemannSurface.toRiemannAtlas.isManifold
  let := input.stabilizerRiemannSurface.t2Space
  let := input.stabilizerRiemannSurface.connectedSpace
  let N := input.stabilizerModel
  obtain ⟨Γ, hΓ, hp⟩ := N.exists_halfPlaneCover_uniformization
  obtain ⟨B, hBΓ, hcov⟩ := LiZhongQC.s30a_exists_covers hp (circleRepresentativeLoop (c i).val)
  have hB : realSLMobius B ≠ 1 := by
    intro he
    apply essentialSimpleCircle_loop_not_null (c i)
    apply nullHomotopic_of_trivial_cover hp hBΓ hcov
    intro z
    simpa [he] using (realSLMobius_action B z).symm
  have hBdeck : B ∈ N.halfPlaneDeckGroup := (N.mem_halfPlaneDeckGroup B).mpr ((hΓ B).mp hBΓ)
  let g : N.halfPlaneDeckGroup := ⟨B, hBdeck⟩
  obtain ⟨γ, hγ, hγproj, hperiod⟩ := hcov
  let f : C(I, ℍ) := ⟨fun t => γ t,
    hγ.comp_continuous continuous_subtype_val (fun t => t.property)⟩
  have hfproj (t : I) : N.halfPlaneCover (f t) = (c i).val (Circle.expLoop t) := by
    change N.halfPlaneCover (γ t.val) = _
    rw [hγproj t.val t.property, Path.extend_apply _ t.property]
    rfl
  have hf₀ : N.halfPlaneCover (f 0) = (c i).val 1 :=
    (hfproj 0).trans (congrArg (c i).val Circle.expLoop.source)
  obtain ⟨L, hf₀L, hL, hLimage⟩ := input.stabilizerBoundaryCircle_native_component c hdis hfront i (f 0) hf₀
  have hmem (t : I) : f t ∈ frontier input.doubleOriginalLift := by
    rw [input.stabilizerHalfPlane_frontier_preimage]
    change N.halfPlaneCover (f t) ∈ input.stabilizerInclusion '' (U : Set S)ᶜ
    have hci : (c i).val (Circle.expLoop t) ∈ input.stabilizerInclusion '' (U : Set S)ᶜ := by
      have hF : (c i).val (Circle.expLoop t) ∈ N.discCover '' frontier input.stabilizerRegion :=
        hfront.symm ▸ mem_iUnion.mpr ⟨i, mem_range_self _⟩
      rwa [input.stabilizerRegion_frontier_image] at hF
    exact (hfproj t).symm ▸ hci
  have hfsub : range f ⊆ connectedComponentIn (frontier input.doubleOriginalLift) (f 0) :=
    (isPreconnected_range f.continuous).subset_connectedComponentIn (mem_range_self 0)
      (fun _ hw => by obtain ⟨t, rfl⟩ := hw; exact hmem t)
  have hf₁L : f 1 ∈ L.carrier := hL ▸ hfsub (mem_range_self 1)
  have hBf₀ : B • f 0 ∈ L.carrier := hperiod ▸ hf₁L
  have hBL : (fun z : ℍ => B • z) '' L.carrier = L.carrier := by
    let e : ℍ ≃ₜ ℍ := Homeomorph.smul B
    have hfrontB : e '' frontier input.doubleOriginalLift = frontier input.doubleOriginalLift :=
      input.stabilizerDeck_image_frontier g
    have he := e.image_connectedComponentIn (hmem 0)
    rw [hfrontB, hL] at he
    have hcompmem : B • f 0 ∈ connectedComponentIn (frontier input.doubleOriginalLift) (f 0) := by
      rw [hL]
      exact hBf₀
    have hsame : connectedComponentIn (frontier input.doubleOriginalLift) (B • f 0) =
        connectedComponentIn (frontier input.doubleOriginalLift) (f 0) :=
      (connectedComponentIn_eq hcompmem).symm
    exact he.trans (hsame.trans hL)
  have ht : 4 < (Matrix.trace B.val) ^ 2 :=
    realSL_trace_sq_gt_four_of_free_invariant_line (LiZhongQC.s27g_actsFreely hp) B hBΓ hB L hBL
  have haxis : L = hHyperbolicAxis B hB ht := hHyperbolicAxis_unique_invariant B hB ht L hBL
  obtain ⟨q, hqcov, hqtrace, _hqUnique⟩ := N.exists_original_closed_geodesic_of_hyperbolic_deck B
    ((hΓ B).mp hBΓ) hB ht
  refine ⟨q, ?_, ?_⟩
  · rw [← haxis] at hqtrace
    exact hqtrace.trans hLimage
  · exact LiZhongQC.s30a_fh_of_conj hp hBΓ Γ.one_mem (κ := 1)
      (fun _ => by simp) ⟨γ, hγ, hγproj, hperiod⟩ hqcov

end LowDimensionalTopology.Geometry.Surfaces
