/-
Copyright (c) 2026 gpt-lean-low-dimensional-topology contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology contributors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicDiscPeriod
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.SimpleCircleAxisPrimitivity
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSimplePrimitiveGeodesic
public import LowDimensionalTopology.Geometry.Surfaces.Topology.RadialDomainFundamentalGroups
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalFiniteGeodesicComponents
public import LowDimensionalTopology.Geometry.Surfaces.GeneralMulticurve
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.HyperbolicCentralizer
import all LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicDiscPeriod
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedGeodesicExistence
import all LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedGeodesicExistence
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalClosedGeodesicTraceUniqueness
import all LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalClosedGeodesicTraceUniqueness

/-!
# Single traversals of original geodesic circle traces

The supplied geodesic may be a proper power. A loop contained in its embedded
circle trace factors through that actual circle. On the same covering, its
monodromy commutes with the circle's full traversal. The geodesic's hyperbolic
period therefore forces the full circle period to be hyperbolic. Existing
simple and primitive axis results then give a single traversal with precisely
the original trace. No compactness or period certificate is assumed.

The final consumer gives finitely many actual Hubbard pieces from the original
finite geodesic-multicurve predicate, without an added single-traversal witness.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped unitInterval UpperHalfPlane MatrixGroups
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius Teichmuller
open LowDimensionalTopology.Geometry.Teichmuller

/-- A genuine loop contained in an embedded circle commutes, in the original
based fundamental group, with one full traversal of that same circle. -/
theorem embeddedCircle_loop_commute
    {X : Type} [TopologicalSpace X] [T2Space X]
    (c : C(Circle, X)) (hc : Function.Injective c)
    (α : Path (c 1) (c 1)) (hα : range α ⊆ range c) :
    Commute (FundamentalGroup.fromPath (.mk α))
      (FundamentalGroup.fromPath (.mk (Circle.expLoop.map c.continuous))) := by
  let E : Circle ≃ₜ range c := (c.continuous.isClosedEmbedding hc).isEmbedding.toHomeomorph
  let d : C(I, range c) :=
    ⟨fun t => ⟨α t, hα ⟨t, rfl⟩⟩, α.continuous.subtype_mk _⟩
  have hd0 : E.symm (d 0) = 1 := by
    apply E.injective
    rw [E.apply_symm_apply]
    apply Subtype.ext
    exact α.source
  have hd1 : E.symm (d 1) = 1 := by
    apply E.injective
    rw [E.apply_symm_apply]
    apply Subtype.ext
    exact α.target
  let β : Path (1 : Circle) 1 :=
    ⟨⟨fun t => E.symm (d t), E.symm.continuous.comp d.continuous⟩, hd0, hd1⟩
  have hm : β.map c.continuous = α := by
    ext t
    exact congrArg Subtype.val (E.apply_symm_apply (d t))
  have h := (circleFundamentalGroup_commute 1
    (FundamentalGroup.fromPath (.mk β))
    (FundamentalGroup.fromPath (.mk Circle.expLoop))).map (FundamentalGroup.map c 1)
  rw [TauCeti.FundamentalGroup.map_fromPath,
    TauCeti.FundamentalGroup.map_fromPath, hm] at h
  exact h

/-- Actual endpoint data on the same disc covering turn the circle factorization
into commutativity of the original deck transformations. -/
theorem disc_periods_commute_of_embeddedCircle
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (c : C(Circle, X))
    (hc : Function.Injective c) (α : Path (c 1) (c 1))
    (hα : range α ⊆ range c) (f g : M.group)
    (a b : C(I, extendedUnitDisc))
    (ha : ∀ t, M.discCover (a t) = α t)
    (hb : ∀ t, M.discCover (b t) = (Circle.expLoop.map c.continuous) t)
    (h0 : a 0 = b 0) (ha1 : (a 1).val = f.val • (a 0).val)
    (hb1 : (b 1).val = g.val • (b 0).val) : Commute f.val g.val := by
  let := R.t2Space
  let D := unitDiscMobiusInvariantDomain M.group M.invariant
  let : MulAction M.group extendedUnitDisc := mobiusDomainAction D
  let : ContinuousConstSMul M.group extendedUnitDisc := mobiusDomainContinuousConstSMul D
  let hp := mobiusDomain_noElliptic_covering D M.discontinuous M.no_elliptic
  have hproj (z : extendedUnitDisc) :
      mobiusDomainProjection D z = M.homeomorph (M.discCover z) := by
    exact (M.homeomorph.apply_symm_apply _).symm
  let x := M.homeomorph (c 1)
  have he : mobiusDomainProjection D (b 0) = x := by
    rw [hproj, hb]
    exact congrArg M.homeomorph (Circle.expLoop.map c.continuous).source
  let e : (mobiusDomainProjection D) ⁻¹' {x} := ⟨b 0, he⟩
  let μ := hp.fundamentalGroupToMulOpposite e
  have hpa : mobiusDomainProjection D ∘ a = (α.map M.homeomorph.continuous) := by
    funext t
    exact (hproj _).trans (congrArg M.homeomorph (ha t))
  have hpb : mobiusDomainProjection D ∘ b =
      ((Circle.expLoop.map c.continuous).map M.homeomorph.continuous) := by
    funext t
    exact (hproj _).trans (congrArg M.homeomorph (hb t))
  have hfa : μ (FundamentalGroup.fromPath (.mk (α.map M.homeomorph.continuous))) =
      MulOpposite.op f := by
    apply hp.fundamentalGroupToMulOpposite_apply_mk_eq hpa h0
    apply Subtype.ext
    change (a 1).val = f.val • (b 0).val
    rw [← h0]
    exact ha1
  have hgb : μ (FundamentalGroup.fromPath
      (.mk ((Circle.expLoop.map c.continuous).map M.homeomorph.continuous))) =
      MulOpposite.op g := by
    apply hp.fundamentalGroupToMulOpposite_apply_mk_eq hpb rfl
    exact Subtype.ext hb1
  have hcomm := ((embeddedCircle_loop_commute c hc α hα).map
    (FundamentalGroup.map ⟨M.homeomorph, M.homeomorph.continuous⟩ (c 1))).map μ
  rw [TauCeti.FundamentalGroup.map_fromPath, TauCeti.FundamentalGroup.map_fromPath,
    hfa, hgb] at hcomm
  have hfg : g * f = f * g := congrArg MulOpposite.unop hcomm.eq
  exact congrArg Subtype.val hfg.symm

/-- A full traversal of an embedded circle carrying an actual geodesic trace
has a hyperbolic covering element, even on a noncompact original surface.
The geodesic may initially traverse its trace more than once. -/
theorem embeddedCircle_hyperbolic_cover_of_geodesic_trace
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hp : let := R.toRiemannAtlas.toChartedSpace
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (c : C(Circle, X)) (hc : Function.Injective c)
    (hnon : ¬ IsNullHomotopicLoop (circleRepresentativeLoop c))
    (q : OriginalClosedGeodesic M) (htrace : range q.curve ⊆ range c)
    (hbase : c 1 = q.curve 0) :
    ∃ (B : Matrix.SpecialLinearGroup (Fin 2) ℝ), B ∈ Γ ∧
      LiZhongQC.Covers M.halfPlaneCover B (circleRepresentativeLoop c) ∧
      realSLMobius B ≠ 1 ∧ 4 < (Matrix.trace B.val) ^ 2 ∧
      ∃ (A : Matrix.SpecialLinearGroup (Fin 2) ℝ), A ∈ Γ ∧
        LiZhongQC.Covers M.halfPlaneCover A q.toLoop ∧
        realSLMobius A ≠ 1 ∧ 4 < (Matrix.trace A.val) ^ 2 ∧
        Commute (realSLMobius A) (realSLMobius B) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.t2Space
  obtain ⟨B, hBΓ, hcovB⟩ := LiZhongQC.s30a_exists_covers hp (circleRepresentativeLoop c)
  have hB : realSLMobius B ≠ 1 := by
    intro he
    apply hnon (nullHomotopic_of_trivial_cover hp hBΓ hcovB ?_)
    intro z
    apply halfPlaneBoundaryPoint_injective
    calc
      halfPlaneBoundaryPoint (B • z) = (realSLMobius B).val (halfPlaneBoundaryPoint z) :=
        (realSLMobius_action B z).symm
      _ = halfPlaneBoundaryPoint z := by rw [he]; rfl
  obtain ⟨A, hAΓ, hcovA, hA, htA⟩ := q.exists_actual_hyperbolic_cover hp
  obtain ⟨a, ha, hpa, ha1⟩ := hcovA
  obtain ⟨b, hb, hpb, hb1⟩ := hcovB
  have hzero : M.halfPlaneCover (a 0) = M.halfPlaneCover (b 0) := by
    have hqa := hpa 0 (by simp)
    have hcb := hpb 0 (by simp)
    rw [Path.extend_zero] at hqa hcb
    change M.halfPlaneCover (a 0) = q.curve 0 at hqa
    change M.halfPlaneCover (b 0) = c 1 at hcb
    exact hqa.trans (hbase.symm.trans hcb.symm)
  obtain ⟨C, hCΓ, hC⟩ := (hp.2.2.2 (a 0) (b 0)).mp hzero
  let A' := C * A * C⁻¹
  have hA'Γ : A' ∈ Γ := Γ.mul_mem (Γ.mul_mem hCΓ hAΓ) (Γ.inv_mem hCΓ)
  have hA'H : MobiusHyperbolic (realSLMobius A') := by
    simpa only [A', map_mul, map_inv] using
      mobiusHyperbolic_conjugation_forward (realSLMobius A) (realSLMobius C)
        ((realSLMobius_hyperbolic_iff A hA).mpr htA)
  have hA' : realSLMobius A' ≠ 1 := hA'H.1.1
  have htA' : 4 < (Matrix.trace A'.val) ^ 2 :=
    (realSLMobius_hyperbolic_iff A' hA').mp hA'H
  let a' : ℝ → ℍ := fun t => C • a t
  have ha' : ContinuousOn a' (Icc 0 1) := (continuous_const_smul C).comp_continuousOn ha
  have hpa' (t : ℝ) (ht : t ∈ Icc 0 1) :
      M.halfPlaneCover (a' t) = q.toLoop.2.extend t := by
    rw [LiZhongQC.s30a_p_smul hp hCΓ]
    exact hpa t ht
  have ha'1 : a' 1 = A' • a' 0 := by
    change C • a 1 = (C * A * C⁻¹) • (C • a 0)
    rw [ha1]
    simp only [mul_smul, inv_smul_smul]
  let d : C(I, extendedUnitDisc) :=
    ⟨fun t => periodDiscCoordinate (a' t),
      periodDiscCoordinate.continuous.comp ha'.domRestrict⟩
  let e : C(I, extendedUnitDisc) :=
    ⟨fun t => periodDiscCoordinate (b t),
      periodDiscCoordinate.continuous.comp hb.domRestrict⟩
  let f := cayleyMobius * realSLMobius A' * cayleyMobius⁻¹
  let g := cayleyMobius * realSLMobius B * cayleyMobius⁻¹
  have hfΓ : f ∈ M.group := M.cayley_conjugate_mem_group_of_deck A'
    (fun z => LiZhongQC.s30a_p_smul hp hA'Γ z)
  have hgΓ : g ∈ M.group := M.cayley_conjugate_mem_group_of_deck B
    (fun z => LiZhongQC.s30a_p_smul hp hBΓ z)
  let α : Path (c 1) (c 1) := q.toLoop.2.cast hbase hbase
  have hα : range α ⊆ range c := by
    rintro _ ⟨t, rfl⟩
    exact htrace ⟨(t : ℝ), rfl⟩
  have hd (t : I) : M.discCover (d t) = α t := by
    change M.halfPlaneCover (a' t) = q.toLoop.2 t
    simpa only [Path.extend_extends'] using hpa' t t.property
  have he (t : I) : M.discCover (e t) = (Circle.expLoop.map c.continuous) t := by
    change M.halfPlaneCover (b t) = (Circle.expLoop.map c.continuous) t
    simpa only [Path.extend_extends', circleRepresentativeLoop] using hpb t t.property
  have hde0 : d 0 = e 0 := congrArg periodDiscCoordinate hC
  have hd1 : (d 1).val = f • (d 0).val := by
    change (periodDiscCoordinate (a' 1)).val = _
    rw [ha'1]
    exact periodDiscCoordinate_smul A' (a' 0)
  have he1 : (e 1).val = g • (e 0).val := by
    change (periodDiscCoordinate (b 1)).val = _
    rw [hb1]
    exact periodDiscCoordinate_smul B (b 0)
  have hcomm : Commute f g := disc_periods_commute_of_embeddedCircle M c hc α hα
    ⟨f, hfΓ⟩ ⟨g, hgΓ⟩ d e hd he hde0 hd1 he1
  have hfH : MobiusHyperbolic f :=
    mobiusHyperbolic_conjugation_forward (realSLMobius A') cayleyMobius hA'H
  have hg : g ≠ 1 := by
    intro hg
    apply hB
    have h := congrArg (fun k : complexMobiusGroup => cayleyMobius⁻¹ * k * cayleyMobius) hg
    simpa only [g, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
      inv_mul_cancel, mul_one, one_mul] using h
  have hgH := M.hyperbolic_of_commute_hyperbolic hfH hgΓ hg hcomm
  have hBH : MobiusHyperbolic (realSLMobius B) := by
    have h := mobiusHyperbolic_conjugation_forward g cayleyMobius⁻¹ hgH
    simpa only [g, inv_inv, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left, inv_mul_cancel, mul_one] using h
  have hAB : Commute (realSLMobius A') (realSLMobius B) := by
    change realSLMobius A' * realSLMobius B = realSLMobius B * realSLMobius A'
    have h := congrArg (fun k : complexMobiusGroup => cayleyMobius⁻¹ * k * cayleyMobius) hcomm.eq
    simpa only [f, g, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left, inv_mul_cancel, mul_one] using h
  exact ⟨B, hBΓ, ⟨b, hb, hpb, hb1⟩, hB,
    (realSLMobius_hyperbolic_iff B hB).mp hBH,
    A', hA'Γ, ⟨a', ha', hpa', ha'1⟩, hA', htA', hAB⟩

/-- Commuting genuine hyperbolic matrices have the same unoriented native axis. -/
theorem hyperbolicAxis_eq_of_projective_commute
    (A B : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hA : realSLMobius A ≠ 1) (hB : realSLMobius B ≠ 1)
    (htA : 4 < (Matrix.trace A.val) ^ 2) (htB : 4 < (Matrix.trace B.val) ^ 2)
    (hcomm : Commute (realSLMobius A) (realSLMobius B)) :
    hHyperbolicAxis A hA htA = hHyperbolicAxis B hB htB := by
  rcases (mobius_commute_iff_preserves_fixed_points_and_configuration
    (realSLMobius A) (realSLMobius B) hA hB).2.mp hcomm with hs | ⟨_, hpow, _⟩
  · apply HalfPlaneLine.idealEndpoints_injective
    rw [hHyperbolicAxis_idealEndpoints, hHyperbolicAxis_idealEndpoints]
    ext z
    exact hs z
  · have ho : orderOf (realSLMobius A) = 2 := orderOf_eq_prime_iff.mpr ⟨hpow, hA⟩
    have hz := (mobius_orderOf_eq_two_iff_squaredTrace_eq_zero _ hA).mp ho
    rw [realSLMobius_squaredTrace] at hz
    have hr : (Matrix.trace A.val) ^ 2 = 0 := Complex.ofReal_injective hz
    linarith

/-- An essential embedded circle whose actual trace is geodesic has a genuine
single-traversal geodesic representative with precisely that same trace.
Neither compactness nor a primitive-period certificate is required. -/
theorem EssentialSimpleCircle.exists_single_traversal_geodesic_of_trace
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (c : EssentialSimpleCircle X)
    (q : OriginalClosedGeodesic M) (htrace : range q.curve = range c.val) :
    ∃ r : OriginalClosedGeodesic M,
      Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → X) ∧
      range r.curve = range c.val := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.t2Space
  let E : Circle ≃ₜ range c.val :=
    (c.val.continuous.isClosedEmbedding c.property.1).isEmbedding.toHomeomorph
  let a : Circle := E.symm ⟨q.curve 0, htrace ▸ ⟨0, rfl⟩⟩
  let ρ := Homeomorph.mulLeft a
  let c₀ : C(Circle, X) := c.val.comp ⟨ρ, ρ.continuous⟩
  have hc₀ : Function.Injective c₀ := c.property.1.comp ρ.injective
  have hrange : range c₀ = range c.val := by
    change range (c.val ∘ ρ) = range c.val
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨ρ z, rfl⟩
    · rintro ⟨z, rfl⟩
      exact ⟨ρ.symm z, congrArg c.val (ρ.apply_symm_apply z)⟩
  have hbase : c₀ 1 = q.curve 0 := by
    change c.val (a * 1) = q.curve 0
    rw [mul_one]
    exact congrArg Subtype.val (E.apply_symm_apply _)
  have hnonmap : ¬ c₀.Nullhomotopic := by
    intro hn
    apply c.property.2
    have h := hn.comp_left (⟨ρ.symm, ρ.symm.continuous⟩ : C(Circle, Circle))
    convert h using 1
    ext z
    exact (congrArg c.val (ρ.apply_symm_apply z)).symm
  have hnon : ¬ IsNullHomotopicLoop (circleRepresentativeLoop c₀) :=
    essentialSimpleCircle_loop_not_null ⟨c₀, hc₀, hnonmap⟩
  obtain ⟨Γ, _hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  obtain ⟨B, hBΓ, hcovB, hB, htB, A, hAΓ, hcovA, hA, htA, hcomm⟩ :=
    embeddedCircle_hyperbolic_cover_of_geodesic_trace M hp c₀ hc₀ hnon q
      (by rw [hrange]; exact htrace.subset) hbase
  have hs := Fuchsian.isSimple_of_covers_embeddedCircle hp c₀ hc₀ B hBΓ hB htB hcovB
  have hprim := Fuchsian.isPrimitive_of_covers_embeddedCircle hp c₀ hc₀ B hBΓ hB htB hcovB
  obtain ⟨r, hcovr, hr⟩ :=
    M.exists_original_simple_closed_geodesic_of_simple_primitive_deck hp B hBΓ hB htB hs hprim
  refine ⟨r, hr, ?_⟩
  have hqr := projected_arc_trace_eq_source_axis M hp A hAΓ hA htA q.toLoop hcovA q
    (LiZhongQC.s30b_fh_of_eq (fun _ => rfl))
  have hrr := projected_arc_trace_eq_source_axis M hp B hBΓ hB htB r.toLoop hcovr r
    (LiZhongQC.s30b_fh_of_eq (fun _ => rfl))
  have haxis := hyperbolicAxis_eq_of_projective_commute A B hA hB htA htB hcomm
  rw [haxis] at hqr
  exact hrr.trans (hqr.symm.trans htrace)

/-- The original geodesic-multicurve predicate already supplies genuine
single traversals; this is a theorem, not an additional field of the predicate. -/
theorem IsGeodesicMulticurve.single_traversal_witnesses
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} {C : Set (EssentialSimpleCircle X)}
    (hC : IsGeodesicMulticurve M C) :
    ∀ c ∈ C, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = range c.val := by
  intro c hc
  obtain ⟨q, hq⟩ := hC.2 c hc
  exact c.exists_single_traversal_geodesic_of_trace q hq

/-- A finite original geodesic multicurve has finitely many actual Hubbard
pieces, including the empty cut, with no added period or local-finiteness certificate. -/
theorem IsGeodesicMulticurve.finite_hubbardPieces
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} {C : Set (EssentialSimpleCircle X)}
    (hC : IsGeodesicMulticurve M C) (hfin : C.Finite) :
    (hubbardPieces C).Finite :=
  finite_hubbardPieces_of_single_traversal C hfin hC.1.1 hC.single_traversal_witnesses

end LowDimensionalTopology.Geometry.Surfaces
