module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.NativeCrossingPeriodData
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNormalizedSimpleAxisPeriod
public import LowDimensionalTopology.Geometry.Surfaces.Topology.OrderedPeriodicCrossings
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicGeometricIntersection

/-! A full original simple period lists exactly its actual crossing lift axes. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

/-- Along one actual full period of `b`, the lifts of the normalized
simple geodesic `α` occur in a finite increasing sequence of length exactly
the original geometric intersection number. Distinct axes, including the
periodic closing axes, have disjoint actual ideal endpoints. -/
theorem exists_original_ordered_geodesic_crossings
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g)
    (hGeom : Unproved.Surfaces.ClosedCurveIntersectionGeometry R hg hR)
    (M : HyperbolicSurfaceModel R.toRiemannSurface)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (Q : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (α b : OriginalClosedGeodesic M)
    (hα : Function.Injective (α.periodic.lift : AddCircle (1 : ℝ) → X))
    (hb : Function.Injective (b.periodic.lift : AddCircle (1 : ℝ) → X))
    (hne : range α.curve ≠ range b.curve)
    (c d : EssentialSimpleCircle X) (hc : range c.val = range α.curve)
    (hd : range d.val = range b.curve)
    (hαaxis : range α.curve = LiZhongQC.adjustProjection M.halfPlaneCover Q ''
      (HalfPlaneLine.vertical 0).carrier) :
    ∃ n : ℕ, n = geometricIntersectionNumber R hg hR hGeom c.freeClass d.freeClass ∧
      Nonempty (NativeCrossingPeriodData (LiZhongQC.adjustProjection M.halfPlaneCover Q)
        (LiZhongQC.conjGroup Γ Q) (range α.curve) b.toLoop b.length.toReal n) := by
  classical
  let := R.toRiemannAtlas.toChartedSpace
  let p := LiZhongQC.adjustProjection M.halfPlaneCover Q
  let H := LiZhongQC.conjGroup Γ Q
  have hpQ : LiZhongQC.IsUniformization H p := LiZhongQC.adjustProjection_isUniformization hp Q
  obtain ⟨B, hB, hcov, γ, hγ, htrace, hperiod, hinj⟩ :=
    b.exists_normalized_simple_unit_axis_period hp hb Q
  let T := b.length.toReal
  let f : ℝ → X := p ∘ γ
  have hT : 0 < T := b.length_toReal_pos
  have hdeck (C : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hC : C ∈ H) (z : ℍ) :
      p (C • z) = p z := LiZhongQC.s30a_p_smul hpQ hC z
  have hβperiod : Function.Periodic f T := by
    intro t
    change p (γ (t + T)) = p (γ t)
    rw [hperiod, hdeck B hB]
  have hfinite : (range f ∩ range α.curve).Finite := by
    rw [htrace]
    exact b.finite_inter_of_trace_ne α hne.symm
  obtain ⟨a, haoff, τ, hτ, hcrossings⟩ :=
    exists_ordered_periodic_crossings f (range α.curve) T hT hβperiod hinj hfinite
  let n := (range f ∩ range α.curve).ncard
  have hn : n = geometricIntersectionNumber R hg hR hGeom c.freeClass d.freeClass := by
    change (range f ∩ range α.curve).ncard = _
    rw [htrace, inter_comm]
    exact α.intersection_ncard_eq_geometricIntersectionNumber R hg hR hGeom b hα hb hne c d hc hd
  let δ : ℝ → ℍ := fun t => γ (t + a)
  have hδrange : range δ = range γ := by
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      exact mem_range_self _
    · rintro ⟨t, rfl⟩
      exact ⟨t - a, by dsimp only [δ]; rw [sub_add_cancel]⟩
  have hadd : Isometry (fun t : ℝ => t + a) := Isometry.of_dist_eq (by
    intro s t
    simp only [Real.dist_eq, add_sub_add_right_eq_sub])
  have hδ : IsHGeodesicParam δ :=
    ⟨hγ.1.comp hadd, hδrange.symm ▸ hγ.2⟩
  have hδperiod (t : ℝ) : δ (t + T) = B • δ t := by
    change γ (t + T + a) = B • γ (t + a)
    rw [show t + T + a = (t + a) + T by ring]
    exact hperiod _
  have hδoff : p (δ 0) ∉ range α.curve := by
    change p (γ a) ∉ range α.curve at haoff
    simpa only [δ, zero_add] using haoff
  have hexhaustive : ∀ t ∈ Icc (0 : ℝ) T,
      p (δ t) ∈ range α.curve ↔ ∃ i, τ i = t := hcrossings
  have hchoose (i : Fin n) : ∃ C ∈ H,
      δ (τ i) ∈ range (fun r : ℝ => C • imaginaryAxisParam r) := by
    have hcross : p (δ (τ i)) ∈ range α.curve :=
      (hexhaustive (τ i) ⟨(hτ i).1.le, (hτ i).2.le⟩).mpr ⟨i, rfl⟩
    have hcross' : p (δ (τ i)) ∈ p '' (HalfPlaneLine.vertical 0).carrier := hαaxis ▸ hcross
    obtain ⟨v, hv, hpv⟩ := hcross'
    obtain ⟨C, hC, hCv⟩ := (hpQ.2.2.2 v (δ (τ i))).mp hpv
    obtain ⟨r, hr⟩ := imaginaryAxisParam_range.symm ▸ hv
    exact ⟨C, hC, r, (congrArg (fun z : ℍ => C • z) hr).trans hCv⟩
  choose normalizer hnormalizer hnormalizer_cross using hchoose
  let L (i : Fin n) := (HalfPlaneLine.vertical 0).realGLMap
    (Matrix.SpecialLinearGroup.mapGL ℝ (normalizer i))
  have hLrange (i : Fin n) : range (fun r : ℝ => normalizer i • imaginaryAxisParam r) =
      (L i).carrier := translated_imaginaryAxisParam_range _
  have hLtrace (i : Fin n) : p '' (L i).carrier = range α.curve := by
    rw [HalfPlaneLine.realGLMap_carrier, image_image]
    change (fun z : ℍ => p (normalizer i • z)) '' (HalfPlaneLine.vertical 0).carrier = _
    have he : (fun z : ℍ => p (normalizer i • z)) = p := funext (hdeck _ (hnormalizer i))
    rw [he]
    exact hαaxis.symm
  have hLcross (i : Fin n) : δ (τ i) ∈ (L i).carrier :=
    hLrange i ▸ hnormalizer_cross i
  have honce (K : HalfPlaneLine) (hK : p '' K.carrier ⊆ range α.curve)
      {s t : ℝ} (hs : δ s ∈ K.carrier) (ht : δ t ∈ K.carrier) : s = t := by
    by_contra hst
    have he : range δ = K.carrier := isHLine_eq_of_two_points hδ.2 K.isHLine
      (hδ.1.injective.ne hst) (mem_range_self s) (mem_range_self t) hs ht
    exact hδoff (hK ⟨δ 0, he ▸ mem_range_self 0, rfl⟩)
  have hpair : Pairwise (fun i j : Fin n => (L i).HDisjoint (L j)) := by
    intro i j hij
    apply α.complete_lift_lines_hDisjoint_adjustProjection hα Q (L i) (L j)
      (hLtrace i).subset (hLtrace j).subset
    intro he
    apply hij
    apply τ.injective
    exact honce (L i) (hLtrace i).subset (hLcross i) (he.symm ▸ hLcross j)
  have hclosing (i j : Fin n) : (L i).HDisjoint
      ((L j).realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ B)) := by
    let K := (L j).realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ B)
    have hKtrace : p '' K.carrier = range α.curve := by
      rw [HalfPlaneLine.realGLMap_carrier, image_image]
      change (fun z : ℍ => p (B • z)) '' (L j).carrier = _
      have he : (fun z : ℍ => p (B • z)) = p := funext (hdeck B hB)
      rw [he, hLtrace]
    apply α.complete_lift_lines_hDisjoint_adjustProjection hα Q (L i) K
      (hLtrace i).subset hKtrace.subset
    intro he
    have hKcross : δ (τ j + T) ∈ K.carrier := by
      rw [hδperiod, HalfPlaneLine.realGLMap_carrier]
      exact ⟨δ (τ j), hLcross j, rfl⟩
    have htime := honce (L i) (hLtrace i).subset (hLcross i) (he.symm ▸ hKcross)
    linarith [(hτ i).2, (hτ j).1]
  refine ⟨n, hn, ⟨{
    deck := B
    deck_mem := hB
    covers := hcov
    period_pos := hT
    clock := δ
    geodesic := hδ
    equivariance := hδperiod
    base_off := hδoff
    times := τ
    bounds := hτ
    exhaustive := hexhaustive
    normalizer := normalizer
    normalizer_mem := hnormalizer
    crossing := hnormalizer_cross
    trace := fun i => by rw [hLrange]; exact hLtrace i
    pairwise_disjoint := hpair
    closing_disjoint := hclosing }⟩⟩

end LowDimensionalTopology.Geometry.Surfaces
