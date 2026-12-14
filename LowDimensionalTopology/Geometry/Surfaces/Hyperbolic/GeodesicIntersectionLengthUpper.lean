module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.GeodesicTraceCrossingSeparation
public import LowDimensionalTopology.Geometry.Surfaces.Topology.SeparatedRealCount
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSimpleGeodesicCircle
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalClosedGeodesicFiniteIntersection
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSystole

/-! Fixed-trace intersection counts are bounded by actual original geodesic length. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

/-- A positive collar scale bounds the true crossing count by native
length, with one endpoint allowance. All original clocks are retained. -/
theorem OriginalClosedGeodesic.exists_intersection_count_length_add_bound
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {M : HyperbolicSurfaceModel R.toRiemannSurface} (r : OriginalClosedGeodesic M)
    (hr : Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → X)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) →
      range q.curve ≠ range r.curve →
      ε * (range q.curve ∩ range r.curve).ncard ≤ q.length.toReal + ε := by
  classical
  let := R.compactSpace
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let : Infinite Circle := Infinite.of_injective
    (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero)
    (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).injective
  obtain ⟨ε, hε, hsep⟩ := r.exists_crossing_parameter_separation hr
  refine ⟨ε, hε, ?_⟩
  intro q hq hne
  obtain ⟨γ, κ, hγ, _hκ, hκmono, hproj, hperiod⟩ := q.exists_actual_arclength_coordinate
  have hnot : ¬ range (M.halfPlaneCover ∘ γ) ⊆ range r.curve := by
    intro hsub
    have hqr : range q.curve ⊆ range r.curve := by
      rintro x ⟨t, rfl⟩
      exact hsub ⟨κ t, hproj t⟩
    have hfinite : (range q.curve).Finite :=
      (q.finite_inter_of_trace_ne r hne).subset (fun x hx => ⟨hx, hqr hx⟩)
    obtain ⟨c, hc, _hfree⟩ := q.exists_essentialSimpleCircle hq
    have hinf : (range c.val).Infinite := infinite_range_of_injective c.property.1
    rw [hc] at hinf
    exact hinf hfinite
  let I := range q.curve ∩ range r.curve
  have hI : I.Finite := q.finite_inter_of_trace_ne r hne
  let := hI.fintype
  have hselect (x : I) : ∃ t : ℝ, t ∈ Icc (0 : ℝ) 1 ∧ q.curve t = x.val := by
    have hphase : q.curve '' Icc (0 : ℝ) 1 = range q.curve := by
      simpa only [zero_add] using q.periodic.image_Icc zero_lt_one (0 : ℝ)
    have hmem : x.val ∈ q.curve '' Icc (0 : ℝ) 1 := hphase.symm ▸ x.property.1
    exact hmem
  choose clock hclock hclock_eq using hselect
  let a : I → ℝ := fun x => κ (clock x)
  have ha : Function.Injective a := by
    intro x y hxy
    apply Subtype.ext
    calc
      x.val = q.curve (clock x) := (hclock_eq x).symm
      _ = M.halfPlaneCover (γ (a x)) := (hproj (clock x)).symm
      _ = M.halfPlaneCover (γ (a y)) := congrArg (fun u => M.halfPlaneCover (γ u)) hxy
      _ = q.curve (clock y) := hproj (clock y)
      _ = y.val := hclock_eq y
  let E := Finset.univ.image a
  have hcard : E.card = I.ncard := by
    rw [Finset.card_image_of_injective _ ha, Finset.card_univ, Set.fintypeCard_eq_ncard]
  have hE : ∀ u ∈ E, u ∈ Icc (κ 0) (κ 1) := by
    intro u hu
    obtain ⟨x, _hx, rfl⟩ := Finset.mem_image.mp hu
    exact ⟨hκmono.monotone (hclock x).1, hκmono.monotone (hclock x).2⟩
  have hcross : ∀ u ∈ E, M.halfPlaneCover (γ u) ∈ range r.curve := by
    intro u hu
    obtain ⟨x, _hx, rfl⟩ := Finset.mem_image.mp hu
    change M.halfPlaneCover (γ (κ (clock x))) ∈ range r.curve
    rw [hproj, hclock_eq]
    exact x.property.2
  have hcount := separated_real_finset_card_mul_le E (κ 0) (κ 1) ε
    (hκmono.monotone zero_le_one) hε.le hE
    (fun u hu v hv huv => hsep γ hγ hnot u v huv (hcross u hu) (hcross v hv))
  rw [hcard] at hcount
  have hlen := hperiod 0
  simp only [zero_add] at hlen
  change ε * I.ncard ≤ q.length.toReal + ε
  linarith

/-- On the same closed original surface, the positive actual systole
absorbs the endpoint allowance. A fixed simple geodesic's true crossing
count is therefore bounded by a constant times every other simple length. -/
theorem OriginalClosedGeodesic.exists_intersection_count_length_bound
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {M : HyperbolicSurfaceModel R.toRiemannSurface} (r : OriginalClosedGeodesic M)
    (hr : Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → X)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) →
      range q.curve ≠ range r.curve →
      ((range q.curve ∩ range r.curve).ncard : ℝ) ≤ C * q.length.toReal := by
  obtain ⟨ε, hε, hcount⟩ := r.exists_intersection_count_length_add_bound R hr
  obtain ⟨hδ, _s, _hs, _hslen, hmin⟩ := R.originalHyperbolicSystole_pos_attained M ⟨r⟩
  let δ := originalHyperbolicSystole R M
  let C : ℝ := (1 + ε / δ) / ε
  refine ⟨C, div_nonneg (by positivity) hε.le, ?_⟩
  intro q hq hne
  have hεbound : ε ≤ ε / δ * q.length.toReal := by
    calc
      ε = ε * δ / δ := by rw [mul_div_cancel_right₀ _ hδ.ne']
      _ ≤ ε * q.length.toReal / δ :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hmin q) hε.le) hδ.le
      _ = ε / δ * q.length.toReal := by ring
  change ((range q.curve ∩ range r.curve).ncard : ℝ) ≤
    ((1 + ε / δ) / ε) * q.length.toReal
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hε).mpr
  have hc := hcount q hq hne
  nlinarith

end LowDimensionalTopology.Geometry.Surfaces
