module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicCanonicalTube
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicCyclicCore
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.CyclicQuotientCovering
public import LowDimensionalTopology.Geometry.Hyperbolic.Isometry.CanonicalRegions.CanonicalGeometry

/-!
# The actual collar tube inside its complete cyclic cylinder

The known integer-orbit fibers on the canonical strip make the original
cyclic covering injective on the entire same-width core tube. Its restriction
is an open continuous bijection. The inverse identifies the actual core and
preserves every original rectifiable path and its full native length.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane MatrixGroups ENNReal unitInterval

namespace LowDimensionalTopology.Geometry.Surfaces

open Hyperbolic Mobius

/-- The cyclic covering restricts to the actual same-width tube isomorphism,
including the entire original core and full rectifiable path lengths. -/
theorem OriginalClosedGeodesic.cyclic_tube_homeomorph_of_covers
    {X : Type*} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hp : let := R.toRiemannAtlas.toChartedSpace
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hAΓ : A ∈ Γ)
    (hA : realSLMobius A ≠ 1) (ht : 4 < (Matrix.trace A.val) ^ 2)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop)
    (hfiber : ∀ z ∈ hCanonicalRegion A, ∀ w ∈ hCanonicalRegion A,
      M.halfPlaneCover z = M.halfPlaneCover w ↔ ∃ n : ℤ, w = A ^ n • z)
    (f : M.group) (hf : f.val = cayleyMobius * realSLMobius A * cayleyMobius⁻¹)
    (core : OriginalClosedGeodesic (M.cyclicQuotientModel f))
    (hcore : LiZhongQC.Covers (M.cyclicQuotientModel f).halfPlaneCover A core.toLoop)
    (hlen : core.length = q.length) :
    let S := M.cyclicQuotientSurface f
    let N := M.cyclicQuotientModel f
    let C := MobiusDomainQuotient (M.cyclicQuotientDomain f)
    let F := M.cyclicQuotientProjection f
    let U := q.tubularNeighborhood (collarHalfWidth q.length.toReal)
    let V := core.tubularNeighborhood (collarHalfWidth q.length.toReal)
    ∃ E : U ≃ₜ V,
      (∀ x : U, F (E x : C) = (x : X)) ∧
      E '' {x : U | (x : X) ∈ Set.range q.curve} =
        {y : V | (y : C) ∈ Set.range core.curve} ∧
      ∀ α : C(I, U),
        let αX := (ContinuousMap.subtypeVal U).comp α
        let αC := (ContinuousMap.subtypeVal V).comp ((ContinuousMap.ofClass E).comp α)
        (R.toRiemannAtlas.IsRectifiableCurve αX ↔ S.toRiemannAtlas.IsRectifiableCurve αC) ∧
        ∀ (hX : R.toRiemannAtlas.IsRectifiableCurve αX)
          (hC : S.toRiemannAtlas.IsRectifiableCurve αC),
          M.rectifiableCurveLength ⟨αX, hX⟩ = N.rectifiableCurveLength ⟨αC, hC⟩ := by
  let S := M.cyclicQuotientSurface f
  let N := M.cyclicQuotientModel f
  let C := MobiusDomainQuotient (M.cyclicQuotientDomain f)
  let F := M.cyclicQuotientProjection f
  let U := q.tubularNeighborhood (collarHalfWidth q.length.toReal)
  let V := core.tubularNeighborhood (collarHalfWidth q.length.toReal)
  let K := hCanonicalRegion A
  let := R.toRiemannAtlas.toChartedSpace
  let := S.toRiemannAtlas.toChartedSpace
  obtain ⟨ΓN, hΓN, hpN⟩ := N.exists_halfPlaneCover_uniformization
  have hAN : A ∈ ΓN := (hΓN A).mpr (M.cyclicQuotientModel_halfPlaneCover_deck A f hf)
  have hU : U = M.halfPlaneCover '' K :=
    q.tubularNeighborhood_collarHalfWidth_eq_canonical_image hp A hAΓ ht hcov
  have hV : V = N.halfPlaneCover '' K := by
    change core.tubularNeighborhood (collarHalfWidth q.length.toReal) = _
    rw [← hlen]
    exact core.tubularNeighborhood_collarHalfWidth_eq_canonical_image hpN A hAN ht hcore
  have hK : IsOpen K := hCanonicalRegion_isOpen A (by
    intro hzero
    rw [hzero] at ht
    norm_num at ht)
  have hVo : IsOpen V := by
    rw [hV]
    exact N.halfPlaneCover_covering.isOpenMap K hK
  have hmap : ∀ y ∈ V, F y ∈ U := by
    intro y hy
    rw [hV] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    rw [hU]
    exact ⟨z, hz, rfl⟩
  let g : V → U := Subtype.map F hmap
  have hginj : Function.Injective g := by
    intro y y' he
    have hy : y.val ∈ N.halfPlaneCover '' K := hV ▸ y.property
    have hy' : y'.val ∈ N.halfPlaneCover '' K := hV ▸ y'.property
    obtain ⟨z, hz, hzy⟩ := hy
    obtain ⟨w, hw, hwy⟩ := hy'
    have heF : F y.val = F y'.val := congrArg Subtype.val he
    have hzw : M.halfPlaneCover z = M.halfPlaneCover w :=
      (congrArg F hzy).trans (heF.trans (congrArg F hwy).symm)
    obtain ⟨n, hn⟩ := (hfiber z hz w hw).mp hzw
    apply Subtype.ext
    calc
      y.val = N.halfPlaneCover z := hzy.symm
      _ = N.halfPlaneCover w := by
        rw [hn, LiZhongQC.s30a_p_smul hpN (ΓN.zpow_mem hAN n)]
      _ = y'.val := hwy
  have hgsurj : Function.Surjective g := by
    intro x
    have hx : x.val ∈ M.halfPlaneCover '' K := hU ▸ x.property
    obtain ⟨z, hz, hzx⟩ := hx
    refine ⟨⟨N.halfPlaneCover z, hV.symm ▸ ⟨z, hz, rfl⟩⟩, Subtype.ext ?_⟩
    exact hzx
  have hgc : Continuous g := F.continuous.subtype_map hmap
  have hgo : IsOpenMap g :=
    (M.cyclicQuotientProjection_isLocalHomeomorph f).isOpenMap.subtype_map hVo hmap
  let D : V ≃ₜ U := (Equiv.ofBijective g ⟨hginj, hgsurj⟩).toHomeomorphOfContinuousOpen hgc hgo
  let E := D.symm
  have hEg (x : U) : F (E x).val = x.val :=
    congrArg Subtype.val (D.apply_symm_apply x)
  have haxisK : (hHyperbolicAxis A hA ht).carrier ⊆ K := by
    intro z hz
    change z ∈ hCanonicalRegion A
    rw [canonical_region_hyperbolic_tube A ((realSLMobius_hyperbolic_iff A hA).mpr ht)]
    change (hHyperbolicAxis A hA ht).pointDist z <
      collarHalfWidth (hTranslationLength (hSLIsometry A))
    rw [show (hHyperbolicAxis A hA ht).pointDist z = 0 from Metric.infDist_zero_of_mem hz]
    exact collarHalfWidth_pos (hHyperbolic_translationLength_pos A hA ht)
  have hqtrace : Set.range q.curve =
      M.halfPlaneCover '' (hHyperbolicAxis A hA ht).carrier :=
    q.trace_eq_axis_image_of_covers hp A hAΓ hA ht hcov
  have hctrace : Set.range core.curve =
      N.halfPlaneCover '' (hHyperbolicAxis A hA ht).carrier :=
    core.trace_eq_axis_image_of_covers hpN A hAN hA ht hcore
  have htrace : g '' {y : V | y.val ∈ Set.range core.curve} =
      {x : U | x.val ∈ Set.range q.curve} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [hctrace] at hy
      obtain ⟨z, hz, hzy⟩ := hy
      change F y.val ∈ Set.range q.curve
      rw [← hzy, hqtrace]
      exact ⟨z, hz, rfl⟩
    · intro hx
      change x.val ∈ Set.range q.curve at hx
      rw [hqtrace] at hx
      obtain ⟨z, hz, hzx⟩ := hx
      let y : V := ⟨N.halfPlaneCover z, hV.symm ▸ ⟨z, haxisK hz, rfl⟩⟩
      refine ⟨y, ?_, Subtype.ext hzx⟩
      change N.halfPlaneCover z ∈ Set.range core.curve
      rw [hctrace]
      exact ⟨z, hz, rfl⟩
  refine ⟨E, hEg, ?_, ?_⟩
  · rw [← htrace, Set.image_image]
    have hinv : (fun y : V => E (g y)) = id := funext fun y => D.symm_apply_apply y
    rw [hinv, Set.image_id]
  · intro α
    let αX := (ContinuousMap.subtypeVal U).comp α
    let αC := (ContinuousMap.subtypeVal V).comp ((ContinuousMap.ofClass E).comp α)
    change (R.toRiemannAtlas.IsRectifiableCurve αX ↔ S.toRiemannAtlas.IsRectifiableCurve αC) ∧
      ∀ hX hC, M.rectifiableCurveLength ⟨αX, hX⟩ = N.rectifiableCurveLength ⟨αC, hC⟩
    have hcomm : (M.cyclicQuotientProjection f).comp αC = αX :=
      ContinuousMap.ext fun t => hEg (α t)
    constructor
    · have hh := M.cyclicQuotientProjection_rectifiable_iff f αC
      rw [hcomm] at hh
      exact hh.symm
    · intro hX hC
      have hh := M.cyclicQuotientProjection_rectifiableCurveLength f αC hC
        (by rw [hcomm]; exact hX)
      simpa only [hcomm] using hh.symm

end LowDimensionalTopology.Geometry.Surfaces
