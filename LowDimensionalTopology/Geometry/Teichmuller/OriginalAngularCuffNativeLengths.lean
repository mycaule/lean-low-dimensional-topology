/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularBookPantsIsometry
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularAllCuffTraceMaps
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularAllCuffTraceImages
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularNativeCuffIdentification
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularNativeOtherCuffs
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCuffTraceIsometricImage
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNCuffPermutationIsometry

/-! The actual angular raw marking preserves every complete original
cuff BV length. Whole source corrections, their covering isometries,
actual trace embeddings and target traces are constructed internally.
No agreement of intrinsic and global cuff orientations is presumed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane MatrixGroups
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian
local notation "Deck" => SL(2, ℝ)

/-- A genuine closed-kernel covering square computes the full BV length
of each specified simple target cuff with the same actual corrected trace. -/
theorem corrected_pants_cuff_length_of_realSL_closed_cover_square
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : ClosedRiemannSurface X} {S : RiemannSurface Y}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {C : Set X}
    {global : Fin 3 → OriginalClosedGeodesic M}
    (P : OriginalFNIntrinsicPants M C global)
    (H : closure P.kernel ≃ₜ closure P.kernel) (m : X ≃ₜ Y)
    (N : HyperbolicSurfaceModel S) (B : Deck)
    (hB : ∀ z, P.model.halfPlaneCover z ∈ closure P.kernel →
      N.halfPlaneCover (B • z) = correctedPantsCoverMap P H m z)
    (i : Fin 3) (r : OriginalClosedGeodesic N)
    (hr : Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → Y))
    (hinj : Function.Injective (correctedCuffTraceMap P H m i))
    (htrace : range (correctedCuffTraceMap P H m i) = range r.curve) :
    r.length = (P.cuff i).length := by
  let := P.riemannSurface.toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, _hΓ, hp⟩ := P.model.exists_halfPlaneCover_uniformization
  obtain ⟨A, hAΓ, hcov, hA, ht⟩ := (P.cuff i).exists_actual_hyperbolic_cover hp
  let L := hHyperbolicAxis A hA ht
  have haxis : range (P.cuff i).curve = P.model.halfPlaneCover '' L.carrier :=
    (P.cuff i).trace_eq_axis_image_of_covers hp A hAΓ hA ht hcov
  apply originalCuff_length_of_trace_covering_realSL (P.cuff i) r (P.simple i) hr
    L haxis B (correctedCuffTraceMap P H m i) hinj ?_ htrace
  intro z hz
  have hx : P.model.halfPlaneCover z ∈ range (P.cuff i).curve := haxis.symm ▸ ⟨z, hz, rfl⟩
  have hcl := intrinsic_cuff_subset_closed_kernel P i hx
  rw [hB z hcl, correctedPantsCoverMap_apply P H m z hcl]
  rfl

/-- Every original global cuff, selected or disjoint from the selected
one, has its full actual native target trace under the same raw marking. -/
theorem OriginalFNRealization.all_cuff_marked_traces_of_raw_angular
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ}
    {inc : OriginalFNCuffIncidence g} (D : OriginalFNRealization M inc)
    (j : Fin (3 * g - 3)) {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hA : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A (D.cuff j).toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))
    (S : LiZhongQC.ClosedRS.{0}) (m : X ≃ₜ S.carrier) (F : ℍ ≃ₜ ℍ) (t : ℝ)
    (hF : ∀ z : ℍ, (F z : ℂ) = LiZhongQC.s27u_fSym (rightCosetCoefficientSum
      (canonicalBandWidth s hs) (Γ.map (MulAut.conj Q).toMonoidHom) s t) z)
    (hU : LiZhongQC.IsUniformization (LiZhongQC.s27u_conjGroup
      (Γ.map (MulAut.conj Q).toMonoidHom) F)
      (LiZhongQC.s27u_proj (LiZhongQC.adjustProjection M.halfPlaneCover Q) m F))
    (N : HyperbolicSurfaceModel S.toNative.toRiemannSurface)
    (r : Fin (3 * g - 3) → OriginalClosedGeodesic N)
    (hfree : ∀ k, LiZhongQC.FreelyHomotopic
      ⟨m (D.cuff k).toLoop.1, (D.cuff k).toLoop.2.map m.continuous⟩ (r k).toLoop) :
    ∀ k, m '' range (D.cuff k).curve = range (r k).curve := by
  intro k
  by_cases hk : k = j
  · subst k
    exact originalCuff_marked_trace_eq_of_raw_analytic (D.cuff j) (D.simple j)
      hp A Q s hs hA hcov hQA S m F t hF hU N (r j) (hfree j)
  · have hd : Disjoint (range (D.cuff j).curve) (range (D.cuff k).curve) :=
      D.decomposing.pairwise_disjoint (mem_range_self j) (mem_range_self k)
        (fun h => hk (D.distinct h).symm)
    exact originalOtherCuff_marked_trace_eq_of_raw_analytic (D.cuff j) (D.cuff k)
      (D.simple j) (D.simple k) hd hp A Q s hs hA hcov hQA S m F t hF hU N (r k) (hfree k)

/-- The unchanged full BV lengths of ALL prescribed global cuffs in the
actual angular deformation. Target geodesics need only their original
simple full periods and marked free classes; length and trace identities
are derived from the same raw solution and genuine source corrections. -/
theorem OriginalFNRealization.all_cuff_lengths_eq_of_raw_angular
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ}
    {inc : OriginalFNCuffIncidence g} (D : OriginalFNRealization M inc)
    (j : Fin (3 * g - 3)) {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hA : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A (D.cuff j).toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))
    (S : LiZhongQC.ClosedRS.{0}) (m : X ≃ₜ S.carrier) (F : ℍ ≃ₜ ℍ) (t : ℝ)
    (hF : ∀ z : ℍ, (F z : ℂ) = LiZhongQC.s27u_fSym (rightCosetCoefficientSum
      (canonicalBandWidth s hs) (Γ.map (MulAut.conj Q).toMonoidHom) s t) z)
    (hU : LiZhongQC.IsUniformization (LiZhongQC.s27u_conjGroup
      (Γ.map (MulAut.conj Q).toMonoidHom) F)
      (LiZhongQC.s27u_proj (LiZhongQC.adjustProjection M.halfPlaneCover Q) m F))
    (N : HyperbolicSurfaceModel S.toNative.toRiemannSurface)
    (r : Fin (3 * g - 3) → OriginalClosedGeodesic N)
    (hr : ∀ k, Function.Injective ((r k).periodic.lift : AddCircle (1 : ℝ) → S.carrier))
    (hfree : ∀ k, LiZhongQC.FreelyHomotopic
      ⟨m (D.cuff k).toLoop.1, (D.cuff k).toLoop.2.map m.continuous⟩ (r k).toLoop) :
    ∀ k, (r k).length = (D.cuff k).length := by
  have htr := OriginalFNRealization.all_cuff_marked_traces_of_raw_angular
    D j hp A Q s hs hA hcov hQA S m F t hF hU N r hfree
  obtain ⟨left, _hleft, hpieces⟩ := OriginalFNRealization.exists_book_piece_native_isometries
    D j hp A Q s hs hA hcov hQA S m F t hF hU N
  intro k
  let v := inc.copy (k, 0)
  have hv : (inc.copy.symm (v.1, v.2)).1 = k := by
    simp only [v, Prod.eta, Equiv.symm_apply_apply]
  obtain ⟨T, _hproject, haxis, _hUi, H, _hopen, hbook, hoff, B, hB⟩ := hpieces v.1
  have hi := (OriginalFNRealization.corrected_piece_cuff_trace_embeddings
    D j hp A Q s hs hA hcov hQA v.1 T haxis t left H hbook hoff m v.2).1
  have hti := OriginalFNRealization.corrected_piece_cuff_trace_images
    D j hp A Q s hs hA hcov hQA v.1 T haxis t left H hbook hoff m v.2
  have htarget : range (correctedCuffTraceMap (D.pants v.1) H m v.2) = range (r k).curve := by
    rw [hti, hv]
    exact htr k
  have hlen := corrected_pants_cuff_length_of_realSL_closed_cover_square
    (D.pants v.1) H m N B hB v.2 (r k) (hr k) hi htarget
  calc
    (r k).length = ((D.pants v.1).cuff v.2).length := hlen
    _ = (D.cuff (inc.copy.symm (v.1, v.2)).1).length :=
      (D.pants v.1).cuff_length_eq_global (fun i => D.simple (inc.copy.symm (v.1, i)).1) v.2
    _ = (D.cuff k).length := by rw [hv]

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
