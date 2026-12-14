/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCuffLocalIsometryTransport
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCuffTracePositiveClock
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCuffNativeFootPhase
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.PeriodicLocalGeodesicTrace

/-! A trace embedding with a local covering isometry transports the complete
original BV length and all ordered foot phases in its oriented full free
class. No ambient surface map is required. The target's original clock
is retained and need not equal the mapped source clock pointwise. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane unitInterval ENNReal MatrixGroups

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

/-- Actual local isometry germs on a connected covering region containing
one whole cuff determine length and phase without a pointwise target-clock
assumption. The positive full-period reparametrization is derived. -/
theorem originalCuffTwistPhase_of_trace_local_realSL_germs_freeClass
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {S : RiemannSurface Y}
    {M : HyperbolicSurfaceModel R} {N : HyperbolicSurfaceModel S}
    (q : OriginalClosedGeodesic M) (r : OriginalClosedGeodesic N)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (hr : Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → Y))
    (L : HalfPlaneLine) (haxis : range q.curve = M.halfPlaneCover '' L.carrier)
    {U : Set ℍ} (hU : IsPreconnected U) (hLU : L.carrier ⊆ U)
    (G : ℍ → ℍ)
    (hgerm : ∀ z ∈ U, ∃ A : SL(2, ℝ), (fun w : ℍ => A • w) =ᶠ[𝓝 z] G)
    (F : C(range q.curve, Y)) (hF : Function.Injective F)
    (hcover : ∀ z (hz : z ∈ L.carrier), N.halfPlaneCover (G z) =
      F ⟨M.halfPlaneCover z, haxis.symm ▸ ⟨z, hz, rfl⟩⟩)
    (hfree : LiZhongQC.FreelyHomotopic
      (originalCuffTraceLoop q F) r.toLoop) :
    r.length = q.length ∧ ∃ T : range q.curve ≃ₜ range r.curve,
      (∀ c, (T c).val = F c) ∧
      ∀ c₀ c₁, originalCuffTwistPhase r hr (T c₀) (T c₁) =
        originalCuffTwistPhase q hq c₀ c₁ := by
  obtain ⟨γ, κ, hγ, hγrange, hκc, hκm, hproj, hκper⟩ :=
    q.exists_arclength_coordinate_on_covering_line hq L haxis
  have hγU (s : ℝ) : γ s ∈ U := hLU (hγrange ▸ mem_range_self s)
  obtain ⟨A, hA⟩ := exists_realSL_eqOn_of_germs hU ⟨γ 0, hγU 0⟩ G hgerm
  let δ : ℝ → ℍ := fun s => A • γ s
  have hδ : IsHGeodesicParam δ := by
    obtain ⟨J, hJ⟩ := exists_halfPlaneLine_of_isHLine hγ.2
    obtain ⟨B, hB⟩ := LowDimensionalTopology.Geometry.Hyperbolic.Isometry.halfPlane_image_hLine
      (hSLIsometry A).isometry J
    refine ⟨(hSLIsometry A).isometry.comp hγ.1, ?_⟩
    have he : range δ = B.carrier := by
      change range ((hSLIsometry A : ℍ → ℍ) ∘ γ) = _
      rw [range_comp, ← hJ, hB]
    exact he.symm ▸ B.isHLine
  have hsrc (s : ℝ) : M.halfPlaneCover (γ s) ∈ range q.curve :=
    haxis.symm ▸ ⟨γ s, hγrange ▸ mem_range_self s, rfl⟩
  have hδproj (s : ℝ) : N.halfPlaneCover (δ s) = F ⟨M.halfPlaneCover (γ s), hsrc s⟩ := by
    change N.halfPlaneCover (A • γ s) = _
    have he : A • γ s = G (γ s) := hA (hγU s)
    rw [he]
    exact hcover (γ s) (hγrange ▸ mem_range_self s)
  let f : C(ℝ, ℍ) := ⟨fun a => δ (κ a), hδ.1.continuous.comp hκc⟩
  have hfproj (a : ℝ) : N.halfPlaneCover (f a) = originalCuffTraceCurve q F a := by
    change N.halfPlaneCover (δ (κ a)) = _
    rw [hδproj]
    exact congrArg F (Subtype.ext (hproj a))
  have hαinj : IsLocallyInjective (originalCuffTraceCurve q F) := by
    intro x
    obtain ⟨_U, a, b, _hU, _hxU, hax, hxb, _hsub, hinj, _hmin⟩ := q.locallyMinimizing.choose_spec x
    refine ⟨Ioo a b, isOpen_Ioo, ⟨hax, hxb⟩, ?_⟩
    intro c hc d hd he
    exact hinj hc hd (congrArg Subtype.val (hF he))
  have hαtrace := periodic_locally_geodesic_trace_eq_original (originalCuffTraceCurve q F)
    (originalCuffTraceCurve_periodic q F) hαinj f hfproj
    (fun _ => ⟨range δ, hδ.2, Eventually.of_forall (fun a => mem_range_self (κ a))⟩) r hfree
  have hsurj : Function.Surjective (originalCuffTraceParameter q) := by
    intro c
    obtain ⟨a, ha⟩ := c.property
    exact ⟨a, Subtype.ext ha⟩
  have hαrange : range (originalCuffTraceCurve q F) = range F := by
    change range (F ∘ originalCuffTraceParameter q) = _
    rw [range_comp, hsurj.range_eq, image_univ]
  have htrace : range F = range r.curve := hαrange.symm.trans hαtrace
  obtain ⟨τ, hτc, hτm, hτp, hτproj⟩ :=
    original_trace_simple_cuff_positive_clock q r hq hr F hF htrace hfree
  have hτs : Function.Surjective τ :=
    positive_periodic_clock_surjective τ hτc hτm 1 zero_lt_one hτp
  let K : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective τ hτm hτs
  have hKper (s : ℝ) : K.symm (s + 1) = K.symm s + 1 := by
    apply K.injective
    change τ (K.symm (s + 1)) = τ (K.symm s + 1)
    rw [hτp]
    exact (K.apply_symm_apply (s + 1)).trans
      (congrArg (fun x : ℝ => x + 1) (K.apply_symm_apply s)).symm
  let ν : ℝ → ℝ := fun s => κ (K.symm s)
  have hνc : Continuous ν := hκc.comp K.symm.continuous
  have hνm : StrictMono ν := hκm.comp K.symm.strictMono
  have hνper (s : ℝ) : ν (s + 1) = ν s + q.length.toReal := by
    change κ (K.symm (s + 1)) = _
    rw [hKper, hκper]
  have hrproj (s : ℝ) : N.halfPlaneCover (δ (ν s)) = r.curve s := by
    calc
      _ = F ⟨M.halfPlaneCover (γ (ν s)), hsrc (ν s)⟩ := hδproj (ν s)
      _ = originalCuffTraceCurve q F (K.symm s) := congrArg F (Subtype.ext (hproj (K.symm s)))
      _ = r.curve (τ (K.symm s)) := hτproj (K.symm s)
      _ = r.curve s := congrArg r.curve (K.apply_symm_apply s)
  have hlen : r.length = q.length := by
    rw [← originalCuffPrefixPiece_one_length r,
      originalCuffPrefixPiece_length_of_arclength_coordinate r hδ hνc hνm hrproj 1]
    have he : ν 1 - ν 0 = q.length.toReal := by
      have hh := hνper 0
      simp only [zero_add] at hh
      linarith
    change ENNReal.ofReal (ν 1 - ν 0) = q.length
    have hfinite : q.length ≠ ⊤ := by
      rw [← originalCuffPrefixPiece_one_length q]
      exact originalCuffPrefixPiece_length_ne_top q 1
    rw [he, ENNReal.ofReal_toReal hfinite]
  have hrper (s : ℝ) : ν (s + 1) = ν s + r.length.toReal := by rw [hlen]; exact hνper s
  obtain ⟨c, _hc, hct, _hcp⟩ := Teichmuller.original_simple_cuff_exists_circle_parameter q hq
  have hcompact : IsCompact (range q.curve) := hct ▸ isCompact_range c.continuous
  let : CompactSpace (range q.curve) := isCompact_iff_compactSpace.mp hcompact
  let := S.t2Space
  let T : range q.curve ≃ₜ range r.curve :=
    (F.continuous.isClosedEmbedding hF).isEmbedding.toHomeomorph |>.trans (Homeomorph.setCongr htrace)
  refine ⟨hlen, T, fun _ => rfl, ?_⟩
  intro c₀ c₁
  let a₀ := originalCuffPointTime q hq c₀
  let a₁ := originalCuffPointTime q hq c₁
  have hp₀ : M.halfPlaneCover (γ (κ a₀)) = c₀.val :=
    (hproj a₀).trans (originalCuffPointTime_spec q hq c₀)
  have hp₁ : M.halfPlaneCover (γ (κ a₁)) = c₁.val :=
    (hproj a₁).trans (originalCuffPointTime_spec q hq c₁)
  have ht₀ : N.halfPlaneCover (δ (κ a₀)) = (T c₀).val := by
    exact (hδproj (κ a₀)).trans (congrArg F (Subtype.ext hp₀))
  have ht₁ : N.halfPlaneCover (δ (κ a₁)) = (T c₁).val := by
    exact (hδproj (κ a₁)).trans (congrArg F (Subtype.ext hp₁))
  rw [originalCuffTwistPhase_of_native_arclength_feet r hr hδ hνc hνm hrproj hrper
      (T c₀) (T c₁) (κ a₀) (κ a₁) ht₀ ht₁,
    originalCuffTwistPhase_of_native_arclength_feet q hq hγ hκc hκm hproj hκper
      c₀ c₁ (κ a₀) (κ a₁) hp₀ hp₁, hlen]

/-- One actual real SL comparison on the full covering cuff suffices.
Only that line needs a projection square; no ambient map is assumed. -/
theorem originalCuffTwistPhase_of_trace_covering_realSL_freeClass
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {S : RiemannSurface Y}
    {M : HyperbolicSurfaceModel R} {N : HyperbolicSurfaceModel S}
    (q : OriginalClosedGeodesic M) (r : OriginalClosedGeodesic N)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (hr : Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → Y))
    (L : HalfPlaneLine) (haxis : range q.curve = M.halfPlaneCover '' L.carrier)
    (A : SL(2, ℝ)) (F : C(range q.curve, Y)) (hF : Function.Injective F)
    (hcover : ∀ z (hz : z ∈ L.carrier), N.halfPlaneCover (A • z) =
      F ⟨M.halfPlaneCover z, haxis.symm ▸ ⟨z, hz, rfl⟩⟩)
    (hfree : LiZhongQC.FreelyHomotopic (originalCuffTraceLoop q F) r.toLoop) :
    r.length = q.length ∧ ∃ T : range q.curve ≃ₜ range r.curve,
      (∀ c, (T c).val = F c) ∧
      ∀ c₀ c₁, originalCuffTwistPhase r hr (T c₀) (T c₁) =
        originalCuffTwistPhase q hq c₀ c₁ := by
  exact originalCuffTwistPhase_of_trace_local_realSL_germs_freeClass q r hq hr L haxis
    (U := univ) isPreconnected_univ (subset_univ _) (fun z => A • z)
    (fun _ _ => ⟨A, Filter.EventuallyEq.rfl⟩) F hF hcover hfree

end LowDimensionalTopology.Geometry.Surfaces
