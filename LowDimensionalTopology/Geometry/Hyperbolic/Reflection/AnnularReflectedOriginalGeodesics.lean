/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularOriginalPantsReflection
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ProjectedGeodesicIntrinsicMinimum
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCuffIsometricTransport

/-! The true image of every original closed geodesic under the same original
annular reflection. The whole given clock may be singular. Original-atlas
BV interval lengths and local minimum are proved for continuous increasing
covering clocks, so the reflected curve itself is constructed as an original
closed geodesic. Full prefixes, periods, simplicity and original cuff ranges
are then preserved without an image-geodesic certificate. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped UpperHalfPlane unitInterval Topology ENNReal
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R)

theorem HyperbolicSurfaceModel.original_monotone_geodesic_interval_length
    {γ : ℝ → ℍ} (hγ : IsHGeodesicParam γ) {κ : ℝ → ℝ}
    (hc : Continuous κ) (hm : StrictMono κ) (s t : ℝ) (hst : s < t) :
    ∃ hrect : R.toRiemannAtlas.IsChartwiseBVOn
      (fun u => M.halfPlaneCover (γ (κ u))) (Icc s t),
      M.rectifiableCurveLength
        (RiemannSurfaceRectifiableCurvePiece.ofInterval
          (fun u => M.halfPlaneCover (γ (κ u)))
          (M.halfPlaneCover_covering.continuous.comp (hγ.1.continuous.comp hc))
          s t hst.le hrect) = ENNReal.ofReal (κ t - κ s) := by
  have hκBV : BoundedVariationOn κ (Icc s t) := by
    simpa only [univ_inter] using
      (hm.monotone.monotoneOn univ).locallyBoundedVariationOn s t (mem_univ _) (mem_univ _)
  have hf : Continuous (fun u => γ (κ u)) := hγ.1.continuous.comp hc
  have hBV : BoundedVariationOn (fun u => γ (κ u)) (Icc s t) :=
    hγ.1.lipschitzWith.comp_boundedVariationOn hκBV
  have hrect := (M.boundedVariation_iff_chartwiseBV hf.continuousOn).mp hBV
  refine ⟨hrect, ?_⟩
  let c : RectifiableCurve :=
    { a := s
      b := t
      ordered := hst.le
      curve := fun u => (γ (κ u) : ℂ)
      continuous := (UpperHalfPlane.continuous_coe.comp hf).continuousOn
      boundedVariation := (halfPlane_boundedVariation_iff_coe_of_continuousOn hf.continuousOn).mp hBV }
  obtain ⟨d, hda, hdb, hdpoint, hdlength⟩ := hγ.exists_c1_affine_piece (κ s) (κ t) (hm hst).le
  let Δ := κ t - κ s
  have hΔ : 0 < Δ := sub_pos.mpr (hm hst)
  let reparam : ℝ → ℝ := fun u => (κ u - κ s) / Δ
  have hreparam : Continuous reparam := (hc.sub continuous_const).div_const Δ
  have hmono : Monotone reparam := fun a b hab =>
    div_le_div_of_nonneg_right (sub_le_sub_right (hm.monotone hab) _) hΔ.le
  have hrs : reparam s = 0 := by simp [reparam]
  have hrt : reparam t = 1 := div_self hΔ.ne'
  have hrange : reparam '' Icc s t = Icc (0 : ℝ) 1 := by
    simpa only [hrs, hrt] using hreparam.continuousOn.image_Icc_of_monotoneOn
      hst.le (hmono.monotoneOn (Icc s t))
  let ρ : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (1 / z.im)
  have htransport : c.weightedLength ρ = d.toRectifiableCurve.weightedLength ρ := by
    apply RectifiableCurve.weightedLength_eq_of_monotone_onto_reparam c d.toRectifiableCurve reparam
    · exact hmono.monotoneOn _
    · simpa only [C1CurvePiece.toRectifiableCurve_a, C1CurvePiece.toRectifiableCurve_b, hda, hdb] using hrange
    · simpa only [C1CurvePiece.toRectifiableCurve_a, hda] using hrs
    · simpa only [C1CurvePiece.toRectifiableCurve_b, hdb] using hrt
    · intro u _hu
      change (γ (κ u) : ℂ) = (d.curve (reparam u) : ℂ)
      rw [hdpoint]
      apply congrArg (fun z : ℍ => (z : ℂ))
      apply congrArg γ
      change κ u = κ s + Δ * ((κ u - κ s) / Δ)
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ hΔ.ne']
      ring
  calc
    _ = c.weightedLength ρ := M.rectifiableInterval_length_eq_of_branch _
      (M.halfPlaneCover_covering.continuous.comp hf) s t hst.le hrect c rfl rfl
      (fun u _ => (γ (κ u)).im_pos) (fun _ _ => rfl)
    _ = d.toRectifiableCurve.weightedLength ρ := htransport
    _ = ENNReal.ofReal d.length := d.toRectifiableCurve_weightedLength hda hdb
    _ = ENNReal.ofReal (κ t - κ s) := congrArg ENNReal.ofReal hdlength


/-- Continuous increasing clocks preserve the original all-rectifiable local
minimum, without imposing absolute continuity on the clock. -/
theorem HyperbolicSurfaceModel.original_locallyMinimizingArc_projected_monotone_geodesic
    {γ : ℝ → ℍ} (hγ : IsHGeodesicParam γ) {κ : ℝ → ℝ}
    (hc : Continuous κ) (hm : StrictMono κ) :
    IsOriginalLocallyMinimizingArc M (fun t => M.halfPlaneCover (γ (κ t))) := by
  let α : ℝ → X := fun t => M.halfPlaneCover (γ (κ t))
  have hα : Continuous α := M.halfPlaneCover_covering.continuous.comp (hγ.1.continuous.comp hc)
  refine ⟨hα, ?_⟩
  intro x
  obtain ⟨E, hxE, hpE⟩ := M.halfPlaneCover_covering.isLocalHomeomorph (γ (κ x))
  have hsource : ∀ᶠ t in 𝓝 x, γ (κ t) ∈ E.source :=
    (hγ.1.continuous.comp hc).continuousAt.eventually (E.open_source.mem_nhds hxE)
  obtain ⟨a, b, ⟨hax, hxb⟩, hsub⟩ := hsource.exists_Ioo_subset
  have hU (t : ℝ) (ht : t ∈ Ioo a b) : α t ∈ E.target := by
    change M.halfPlaneCover (γ (κ t)) ∈ E.target
    rw [hpE]
    exact E.map_source (hsub ht)
  have hinj : InjOn α (Ioo a b) := by
    intro s hs t ht he
    have hγeq := E.injOn (hsub hs) (hsub ht) (by simpa only [α, hpE] using he)
    exact hm.injective (hγ.1.injective hγeq)
  refine ⟨E.target, a, b, E.open_target, hU x ⟨hax, hxb⟩, hax, hxb, hU, hinj, ?_⟩
  intro s hs t ht hst
  obtain ⟨hrect, hlength⟩ :=
    M.original_monotone_geodesic_interval_length hγ hc hm s t hst
  refine ⟨hrect, ?_⟩
  intro v hvU hv0 hv1
  let e : C(I, ℍ) := ⟨fun u => E.symm (v.curve u),
    E.symm.continuousOn.comp_continuous v.curve.continuous hvU⟩
  have he (u : I) : M.halfPlaneCover (e u) = v.curve u := by
    rw [hpE]
    exact E.right_inv (hvU u)
  have he0 : e 0 = γ (κ s) := by
    change E.symm (v.curve 0) = γ (κ s)
    rw [hv0]
    change E.symm (M.halfPlaneCover (γ (κ s))) = _
    rw [hpE, E.left_inv (hsub hs)]
  have he1 : e 1 = γ (κ t) := by
    change E.symm (v.curve 1) = γ (κ t)
    rw [hv1]
    change E.symm (M.halfPlaneCover (γ (κ t))) = _
    rw [hpE, E.left_inv (hsub ht)]
  have hbound := M.dist_le_rectifiable_length_of_continuous_lift v e he
  rw [he0, he1, hγ.1.dist_eq, Real.dist_eq,
    abs_of_nonpos (sub_nonpos.mpr (hm hst).le), neg_sub] at hbound
  rw [hlength]
  exact hbound


/-- An actual covering isometry constructs the image of every original
closed geodesic with its literal original clock and full BV prefixes. -/
theorem HyperbolicSurfaceModel.exists_image_original_closed_geodesic
    {Y : Type} [TopologicalSpace Y] {RY : RiemannSurface Y}
    (N : HyperbolicSurfaceModel RY) (F : X → Y) (ι : ℍ ≃ᵢ ℍ)
    (hcover : ∀ z : ℍ, N.halfPlaneCover (ι z) = F (M.halfPlaneCover z))
    (q : OriginalClosedGeodesic M) :
    ∃ r : OriginalClosedGeodesic N,
      (∀ t : ℝ, r.curve t = F (q.curve t)) ∧
      (∀ u : I, N.rectifiableCurveLength (originalCuffPrefixPiece r u) =
        M.rectifiableCurveLength (originalCuffPrefixPiece q u)) ∧ r.length = q.length := by
  obtain ⟨γ, κ, hγ, hκc, hκm, hproj, _hperiod⟩ := q.exists_actual_arclength_coordinate
  let δ : ℝ → ℍ := fun t => ι (γ t)
  have hδ : IsHGeodesicParam δ := by
    obtain ⟨L, hL⟩ := exists_halfPlaneLine_of_isHLine hγ.2
    obtain ⟨K, hK⟩ := Hyperbolic.Isometry.halfPlane_image_hLine ι.isometry L
    refine ⟨ι.isometry.comp hγ.1, ?_⟩
    have he : range δ = K.carrier := by
      change range ((ι : ℍ → ℍ) ∘ γ) = K.carrier
      rw [range_comp, ← hL, hK]
    exact he.symm ▸ K.isHLine
  have hpoint (t : ℝ) : N.halfPlaneCover (δ (κ t)) = F (q.curve t) := by
    rw [hcover, hproj]
  let r : OriginalClosedGeodesic N :=
    { curve := fun t => N.halfPlaneCover (δ (κ t))
      locallyMinimizing := N.original_locallyMinimizingArc_projected_monotone_geodesic hδ hκc hκm
      periodic := by intro t; dsimp only; rw [hpoint, hpoint, q.periodic] }
  have hr : ∀ t : ℝ, r.curve t = F (q.curve t) := hpoint
  have hprefix (u : I) : N.rectifiableCurveLength (originalCuffPrefixPiece r u) =
      M.rectifiableCurveLength (originalCuffPrefixPiece q u) :=
    originalCuffPrefixPiece_length_of_covering_isometry q r F ι hcover hr u
  refine ⟨r, hr, hprefix, ?_⟩
  rw [← originalCuffPrefixPiece_one_length r, ← originalCuffPrefixPiece_one_length q]
  exact hprefix 1

theorem OriginalClosedGeodesic.eq_of_curve_eq
    {q r : OriginalClosedGeodesic M} (h : q.curve = r.curve) : q = r := by
  cases q
  cases r
  cases h
  rfl

end LowDimensionalTopology.Geometry.Surfaces

namespace LowDimensionalTopology.Geometry.Hyperbolic
open Surfaces Fuchsian
variable (E r x : ℝ) (hE : 1 < E) (hr : 0 < r)
  (hin : 1 + r < x) (hout : x + r < E)
local notation "P" => annularPairReflectionHalfPlaneData E r x hE hr hin hout
local notation "D" => HalfPlaneFuchsianGroup.cayleyData P
local notation "hNE" => annularPairReflectionDiscGroup_nonElementary E r x hE hr hin
local notation "M" => threeBoundaryQuotientModel D
  (annularPairReflectionDiscGroup_noElliptic E r x hE hr hin hout)
local notation "J" => annularPairDiscQuotientReflection E r x hE hr hin hout
local notation "R0" => halfPlaneLineReflectionIsometry
  (annularPairReflectionMirrors E r x (zero_lt_one.trans hE) hr 0)

/-- The actual reflected original geodesic, keeping its entire given clock. -/
def annularOriginalReflectedGeodesic (q : OriginalClosedGeodesic M) : OriginalClosedGeodesic M :=
  ((M).exists_image_original_closed_geodesic M J R0
    (fun w => (annularPairDiscQuotientReflection_halfPlaneCover E r x hE hr hin hout w).symm) q).choose

@[simp] theorem annularOriginalReflectedGeodesic_curve
    (q : OriginalClosedGeodesic M) (t : ℝ) :
    (annularOriginalReflectedGeodesic E r x hE hr hin hout q).curve t = J (q.curve t) :=
  (((M).exists_image_original_closed_geodesic M J R0
    (fun w => (annularPairDiscQuotientReflection_halfPlaneCover E r x hE hr hin hout w).symm) q).choose_spec).1 t

theorem annularOriginalReflectedGeodesic_prefix_length
    (q : OriginalClosedGeodesic M) (u : I) :
    (M).rectifiableCurveLength (originalCuffPrefixPiece
      (annularOriginalReflectedGeodesic E r x hE hr hin hout q) u) =
        (M).rectifiableCurveLength (originalCuffPrefixPiece q u) :=
  (((M).exists_image_original_closed_geodesic M J R0
    (fun w => (annularPairDiscQuotientReflection_halfPlaneCover E r x hE hr hin hout w).symm) q).choose_spec).2.1 u

@[simp] theorem annularOriginalReflectedGeodesic_length (q : OriginalClosedGeodesic M) :
    (annularOriginalReflectedGeodesic E r x hE hr hin hout q).length = q.length :=
  (((M).exists_image_original_closed_geodesic M J R0
    (fun w => (annularPairDiscQuotientReflection_halfPlaneCover E r x hE hr hin hout w).symm) q).choose_spec).2.2

theorem annularOriginalReflectedGeodesic_involutive :
    Function.Involutive (annularOriginalReflectedGeodesic E r x hE hr hin hout) := by
  intro q
  apply OriginalClosedGeodesic.eq_of_curve_eq M
  funext t
  rw [annularOriginalReflectedGeodesic_curve, annularOriginalReflectedGeodesic_curve,
    annularPairDiscQuotientReflection_involutive E r x hE hr hin hout]

theorem annularOriginalReflectedGeodesic_simple (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → MobiusDomainQuotient (D).domain)) :
    Function.Injective ((annularOriginalReflectedGeodesic E r x hE hr hin hout q).periodic.lift :
      AddCircle (1 : ℝ) → MobiusDomainQuotient (D).domain) := by
  intro a b
  refine Quotient.inductionOn₂ a b ?_
  intro s t hst
  apply hq
  change q.curve s = q.curve t
  apply (J).injective
  rw [← annularOriginalReflectedGeodesic_curve E r x hE hr hin hout q s,
    ← annularOriginalReflectedGeodesic_curve E r x hE hr hin hout q t]
  exact hst

theorem annularOriginalReflectedGeodesic_range (q : OriginalClosedGeodesic M) :
    range (annularOriginalReflectedGeodesic E r x hE hr hin hout q).curve = J '' range q.curve := by
  rw [← range_comp]
  congr 1
  funext t
  exact annularOriginalReflectedGeodesic_curve E r x hE hr hin hout q t

theorem annularOriginalReflectedGeodesic_cuff_range (q : OriginalClosedGeodesic M)
    (hq : ∃ z ∈ frontier (threeBoundaryOpenCore D hNE),
      connectedComponentIn (frontier (threeBoundaryOpenCore D hNE)) z = range q.curve) :
    range (annularOriginalReflectedGeodesic E r x hE hr hin hout q).curve = range q.curve := by
  rw [annularOriginalReflectedGeodesic_range]
  exact annularPairDiscQuotientReflection_preserves_each_boundary_component E r x hE hr hin hout
    (range q.curve) hq

end LowDimensionalTopology.Geometry.Hyperbolic
