/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalWholePantsSectorGluing
public import LowDimensionalTopology.External.OpenAIMath.AtlasLocalHomeomorphism

/-! Descending the actual native two-sector tiling through the original
covering maps. The resulting ambient partial homeomorphism is the given
actual collar map on every point of its domain. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane MatrixGroups
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius TauCeti.UpperHalfPlane Matrix.SpecialLinearGroup
open OAI.Yamabe.Manifolds

section OpenSubsets
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (s : Set X) (t : Set Y) (hs : IsOpen s) (ht : IsOpen t)
    [Nonempty s] [Nonempty t] (G : s ≃ₜ t)

/-- The actual ambient partial homeomorphism of two open subsets. -/
def openSubsetAmbientChange : OpenPartialHomeomorph X Y :=
  (hs.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val).symm.trans
    (G.toOpenPartialHomeomorph.trans
      (ht.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val))

@[simp] theorem openSubsetAmbientChange_source :
    (openSubsetAmbientChange s t hs ht G).source = s := by
  ext x
  simp [openSubsetAmbientChange]

@[simp] theorem openSubsetAmbientChange_target :
    (openSubsetAmbientChange s t hs ht G).target = t := by
  ext x
  simp [openSubsetAmbientChange]

@[simp] theorem openSubsetAmbientChange_apply (x : s) :
    openSubsetAmbientChange s t hs ht G x.val = (G x).val := by
  change Subtype.val (G ((hs.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
    Subtype.val).symm x.val)) = _
  rw [hs.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_left_inv Subtype.val]
end OpenSubsets

private theorem original_normalized_axis_mem_trace
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M)
    (B : PSL(2, ℝ))
    (htrace : range q.curve = range (fun u : ℝ =>
      M.halfPlaneCover (B⁻¹ • geodesicLine 1 u)))
    (z : ℍ) (hz : (B • z).re = 0) : M.halfPlaneCover z ∈ range q.curve := by
  rw [htrace]
  refine ⟨Real.log (B • z : ℍ).im, ?_⟩
  have he : geodesicLine 1 (Real.log (B • z : ℍ).im) = B • z := by
    apply UpperHalfPlane.ext
    rw [coe_geodesicLine_one_log (B • z : ℍ).im_pos]
    exact Complex.ext hz.symm rfl
  change M.halfPlaneCover (B⁻¹ • geodesicLine 1 (Real.log (B • z : ℍ).im)) = _
  rw [he, inv_smul_smul]

/-- The given native tiling and the genuine off-axis covering square
produce a two-sector neighborhood for the SAME ambient collar map. -/
theorem OriginalClosedGeodesic.exists_ambient_cuff_seam_change
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {S : RiemannSurface Y}
    {M : HyperbolicSurfaceModel R} {N : HyperbolicSurfaceModel S}
    (q : OriginalClosedGeodesic M) (r : OriginalClosedGeodesic N)
    (K : Set X) (U : Set Y) (B C : PSL(2, ℝ)) (t : ℝ)
    (G : q.tubularNeighborhood (collarHalfWidth q.length.toReal) ≃ₜ
      r.tubularNeighborhood (collarHalfWidth r.length.toReal))
    (hGa : RiemannAnalyticMap q.collarAtlas r.collarAtlas G)
    (htrace : range q.curve = range (fun u : ℝ =>
      M.halfPlaneCover (B⁻¹ • geodesicLine 1 u)))
    (htile : ∀ x : ℍ, (B • x).re = 0 → ∀ᶠ z in 𝓝 x,
      let w := (C⁻¹ * cyclicBoundaryLift t * B) • z
      (M.halfPlaneCover z ∈ closure K ∨ N.halfPlaneCover w ∈ closure U) ∧
      ((M.halfPlaneCover z ∈ closure K ∧ N.halfPlaneCover w ∈ closure U) ↔
        (B • z).re = 0))
    (hsquare : ∀ x : ℍ, (B • x).re = 0 →
      ∀ᶠ z in 𝓝 x, ∃ hz : M.halfPlaneCover z ∈
        q.tubularNeighborhood (collarHalfWidth q.length.toReal),
        (G ⟨M.halfPlaneCover z, hz⟩).val =
          N.halfPlaneCover ((C⁻¹ * cyclicBoundaryLift t * B) • z)) :
    ∃ e : OpenPartialHomeomorph X Y,
      e.source = q.tubularNeighborhood (collarHalfWidth q.length.toReal) ∧
      e.target = r.tubularNeighborhood (collarHalfWidth r.length.toReal) ∧
      (∀ x, e x.val = (G x).val) ∧
      RiemannAnalyticMap q.collarAtlas S.toRiemannAtlas (fun x => e x.val) ∧
      ∀ x ∈ range q.curve, ∀ᶠ z in 𝓝 x,
        (z ∈ closure K ∨ e z ∈ closure U) ∧
        (z ∈ closure K → e z ∈ closure U → z ∈ range q.curve) := by
  have hqs := q.isOpen_tubularNeighborhood _ (collarHalfWidth_pos q.length_toReal_pos)
  have hrs := r.isOpen_tubularNeighborhood _ (collarHalfWidth_pos r.length_toReal_pos)
  let : Nonempty (q.tubularNeighborhood (collarHalfWidth q.length.toReal)) :=
    ⟨⟨q.curve 0, q.trace_subset_tubularNeighborhood _
      (collarHalfWidth_pos q.length_toReal_pos) (mem_range_self 0)⟩⟩
  let : Nonempty (r.tubularNeighborhood (collarHalfWidth r.length.toReal)) :=
    ⟨⟨r.curve 0, r.trace_subset_tubularNeighborhood _
      (collarHalfWidth_pos r.length_toReal_pos) (mem_range_self 0)⟩⟩
  let e := openSubsetAmbientChange _ _ hqs hrs G
  refine ⟨e, openSubsetAmbientChange_source _ _ _ _ _,
    openSubsetAmbientChange_target _ _ _ _ _, ?_, ?_, ?_⟩
  · exact openSubsetAmbientChange_apply _ _ _ _ _
  · have hproj := S.toRiemannAtlas.liftLocalHomeomorph_projection_analytic
      (Subtype.val : r.tubularNeighborhood (collarHalfWidth r.length.toReal) → Y)
      hrs.isOpenEmbedding_subtypeVal.isLocalHomeomorph
    simpa only [Function.comp_def, e, openSubsetAmbientChange_apply] using hproj.comp hGa
  · intro x hx
    rw [htrace] at hx
    obtain ⟨u, rfl⟩ := hx
    let z₀ := B⁻¹ • geodesicLine 1 u
    have hzero : (B • z₀).re = 0 := by
      simp [z₀, geodesicLine_one_apply]
    apply (LocalHomeomorphismAt.eventually_iff
      (M.halfPlaneCover_covering.isLocalHomeomorph z₀)).mpr
    filter_upwards [htile z₀ hzero, hsquare z₀ hzero] with z ht hz
    obtain ⟨hz, hsz⟩ := hz
    have he : e (M.halfPlaneCover z) =
        N.halfPlaneCover ((C⁻¹ * cyclicBoundaryLift t * B) • z) :=
      (openSubsetAmbientChange_apply _ _ _ _ G ⟨M.halfPlaneCover z, hz⟩).trans hsz
    rw [he]
    exact ⟨ht.1, fun hK hU => original_normalized_axis_mem_trace q B htrace z
      (ht.2.mp ⟨hK, hU⟩)⟩

/-- A genuine ambient seam change carries its two-sector germ to the
opposite side using its actual inverse. -/
theorem ambient_seam_tiling_symm
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph X Y) (K A : Set X) (U D : Set Y)
    (hsource : A ⊆ e.source) (himage : e '' A = D)
    (htile : ∀ x ∈ A, ∀ᶠ z in 𝓝 x,
      (z ∈ K ∨ e z ∈ U) ∧ (z ∈ K → e z ∈ U → z ∈ A)) :
    ∀ y ∈ D, ∀ᶠ w in 𝓝 y,
      (w ∈ U ∨ e.symm w ∈ K) ∧
        (w ∈ U → e.symm w ∈ K → w ∈ D) := by
  intro y hy
  rw [← himage] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  have hlh : LocalHomeomorphismAt e x := ⟨e, hsource hx, rfl⟩
  apply hlh.eventually_iff.mpr
  filter_upwards [htile x hx, e.open_source.mem_nhds (hsource hx)] with z ht hz
  rw [e.left_inv hz]
  refine ⟨ht.1.symm, fun hu hk => ?_⟩
  rw [← himage]
  exact ⟨z, ht.2 hk hu, rfl⟩

/-- The SAME actual ambient inverse is analytic on the original target
collar, with its inherited original atlas. -/
theorem OriginalClosedGeodesic.ambient_cuff_change_inverse_analytic
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {S : RiemannSurface Y}
    {M : HyperbolicSurfaceModel R} {N : HyperbolicSurfaceModel S}
    (q : OriginalClosedGeodesic M) (r : OriginalClosedGeodesic N)
    (G : q.tubularNeighborhood (collarHalfWidth q.length.toReal) ≃ₜ
      r.tubularNeighborhood (collarHalfWidth r.length.toReal))
    (hGa : RiemannAnalyticMap q.collarAtlas r.collarAtlas G)
    (e : OpenPartialHomeomorph X Y)
    (hes : e.source = q.tubularNeighborhood (collarHalfWidth q.length.toReal))
    (heG : ∀ x, e x.val = (G x).val) :
    RiemannAnalyticMap r.collarAtlas R.toRiemannAtlas (fun y => e.symm y.val) := by
  have hinv : ∀ y : r.tubularNeighborhood (collarHalfWidth r.length.toReal),
      e.symm y.val = (G.symm y).val := by
    intro y
    have hx : (G.symm y).val ∈ e.source := by rw [hes]; exact (G.symm y).property
    have hh := e.left_inv hx
    rw [heG, G.apply_symm_apply] at hh
    exact hh
  have hproj := R.toRiemannAtlas.liftLocalHomeomorph_projection_analytic
    (Subtype.val : q.tubularNeighborhood (collarHalfWidth q.length.toReal) → X)
    (q.isOpen_tubularNeighborhood _
      (collarHalfWidth_pos q.length_toReal_pos)).isOpenEmbedding_subtypeVal.isLocalHomeomorph
  have ha := hproj.comp (riemannAnalyticMap_homeomorph_symm G hGa)
  have he : (fun y : r.tubularNeighborhood (collarHalfWidth r.length.toReal) => e.symm y.val) =
      (Subtype.val : q.tubularNeighborhood (collarHalfWidth q.length.toReal) → X) ∘ G.symm :=
    funext hinv
  rw [he]
  exact ha

/-- Actual whole pants construct the ambient analytic seam change and
both genuine two-sector neighborhood germs. No quotient chart is input. -/
theorem OriginalClosedGeodesic.exists_whole_pants_ambient_seam
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {S : RiemannSurface Y}
    {M : HyperbolicSurfaceModel R} {N : HyperbolicSurfaceModel S}
    (q : OriginalClosedGeodesic M) (r : OriginalClosedGeodesic N)
    (K : Set X) (U : Set Y)
    (hKpants : IsHyperbolicPairOfPants M K) (hUpants : IsHyperbolicPairOfPants N U)
    (hKdisc : IsPreconnected (M.discCover ⁻¹' K))
    (hUdisc : IsPreconnected (N.discCover ⁻¹' U))
    (hqfront : range q.curve ⊆ frontier K) (hrfront : range r.curve ⊆ frontier U)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (hr : Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → Y))
    (hlen : q.length = r.length) (t : ℝ) :
    ∃ (G : q.tubularNeighborhood (collarHalfWidth q.length.toReal) ≃ₜ
        r.tubularNeighborhood (collarHalfWidth r.length.toReal))
      (e : OpenPartialHomeomorph X Y),
      RiemannAnalyticMap q.collarAtlas r.collarAtlas G ∧
      G '' {x | x.val ∈ range q.curve} = {y | y.val ∈ range r.curve} ∧
      e.source = q.tubularNeighborhood (collarHalfWidth q.length.toReal) ∧
      e.target = r.tubularNeighborhood (collarHalfWidth r.length.toReal) ∧
      (∀ x, e x.val = (G x).val) ∧
      RiemannAnalyticMap q.collarAtlas S.toRiemannAtlas (fun x => e x.val) ∧
      (∀ x ∈ range q.curve, ∀ᶠ z in 𝓝 x,
        (z ∈ closure K ∨ e z ∈ closure U) ∧
        (z ∈ closure K → e z ∈ closure U → z ∈ range q.curve)) ∧
      (∀ y ∈ range r.curve, ∀ᶠ w in 𝓝 y,
        (w ∈ closure U ∨ e.symm w ∈ closure K) ∧
        (w ∈ closure U → e.symm w ∈ closure K → w ∈ range r.curve)) ∧
      ∃ B C : PSL(2, ℝ),
        (range q.curve = range (fun u : ℝ =>
          M.halfPlaneCover (B⁻¹ • geodesicLine 1 u))) ∧
        (range r.curve = range (fun u : ℝ =>
          N.halfPlaneCover (C⁻¹ • geodesicLine 1 u))) ∧
        ∀ x : ℍ, (B • x).re = 0 → ∀ᶠ z in 𝓝 x,
          e (M.halfPlaneCover z) =
            N.halfPlaneCover ((C⁻¹ * cyclicBoundaryLift t * B) • z) := by
  obtain ⟨B, C, _hB, _hBin, _hCin, hqtrace, hrtrace, hG⟩ :=
    q.exists_whole_pants_sector_gluing r K U hKpants hUpants hKdisc hUdisc
      hqfront hrfront hq hr hlen
  obtain ⟨G, hGa, hGtrace, _hside, _hsideInv, htile, hsquare, _hclock⟩ := hG t
  obtain ⟨e, hes, het, heG, hea, hetile⟩ :=
    q.exists_ambient_cuff_seam_change r K U B C t G hGa hqtrace
      (fun x hx => (htile x hx).mono (fun _ hz => ⟨hz.2.2.1, hz.2.2.2⟩)) hsquare
  have hqsource : range q.curve ⊆ e.source := by
    rw [hes]
    exact q.trace_subset_tubularNeighborhood _ (collarHalfWidth_pos q.length_toReal_pos)
  have heimage : e '' range q.curve = range r.curve := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      let x' : q.tubularNeighborhood (collarHalfWidth q.length.toReal) :=
        ⟨x, hes ▸ hqsource hx⟩
      rw [heG x']
      have hm : G x' ∈ {y | y.val ∈ range r.curve} := by
        rw [← hGtrace]
        exact ⟨x', hx, rfl⟩
      exact hm
    · intro hy
      have hytube := r.trace_subset_tubularNeighborhood _
        (collarHalfWidth_pos r.length_toReal_pos) hy
      have hm : (⟨y, hytube⟩ : r.tubularNeighborhood
          (collarHalfWidth r.length.toReal)) ∈ G '' {x | x.val ∈ range q.curve} := by
        rw [hGtrace]
        exact hy
      obtain ⟨x, hx, he⟩ := hm
      exact ⟨x.val, hx, (heG x).trans (congrArg Subtype.val he)⟩
  refine ⟨G, e, hGa, hGtrace, hes, het, heG, hea, hetile,
    ambient_seam_tiling_symm e (closure K) (range q.curve) (closure U) (range r.curve)
      hqsource heimage hetile, B, C, hqtrace, hrtrace, ?_⟩
  intro x hx
  filter_upwards [hsquare x hx] with z hz
  obtain ⟨hz, he⟩ := hz
  exact (heG ⟨M.halfPlaneCover z, hz⟩).trans he

end LowDimensionalTopology.Geometry.Surfaces
