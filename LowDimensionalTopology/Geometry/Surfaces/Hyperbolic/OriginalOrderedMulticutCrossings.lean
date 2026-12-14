module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.NativeMulticutCrossingPeriodData
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalMulticutLiftGeometry
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicGeometricIntersection
public import LowDimensionalTopology.Geometry.Surfaces.Topology.OrderedPeriodicCrossings

/-! One genuine simple period has an ordered labelled chain of all crossings
of a finite geodesic multicurve, including its repeated final lift. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

set_option backward.isDefEq.respectTransparency false in
theorem exists_original_multicut_crossing_period
    {ι : Type*} [Fintype ι] {X : Type} [TopologicalSpace X]
    {R : RiemannSurface X} (M : HyperbolicSurfaceModel R)
    (q : ι → OriginalClosedGeodesic M)
    (hq : ∀ i, Function.Injective ((q i).periodic.lift : AddCircle (1 : ℝ) → X))
    (hdis : Pairwise (fun i j => Disjoint (range (q i).curve) (range (q j).curve)))
    (b : OriginalClosedGeodesic M)
    (hb : Function.Injective (b.periodic.lift : AddCircle (1 : ℝ) → X))
    (hne : ∀ i, range b.curve ≠ range (q i).curve)
    (hcross : (range b.curve ∩ ⋃ i, range (q i).curve).Nonempty)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ M.halfPlaneCover) :
    ∃ (reference : ι → Matrix.SpecialLinearGroup (Fin 2) ℝ) (n : ℕ),
      (∀ i, M.halfPlaneCover '' range (fun r : ℝ => reference i • imaginaryAxisParam r) =
        range (q i).curve) ∧ 0 < n ∧ n = (range b.curve ∩ ⋃ i, range (q i).curve).ncard ∧
      Nonempty (NativeMulticutCrossingPeriodData M.halfPlaneCover Γ
        (fun i => range (q i).curve) reference b.toLoop b.length.toReal n) := by
  classical
  let := R.toRiemannAtlas.toChartedSpace
  choose reference href using fun i => (q i).exists_full_axis_frame hp
  obtain ⟨B, hB, htB, hBΓ, hcov, γ, hγ, _hγaxis, htrace, hperiod, hinj⟩ :=
    b.exists_simple_unit_axis_period hp hb
  let p := M.halfPlaneCover
  let Z : ι → Set X := fun i => range (q i).curve
  let T := b.length.toReal
  let f : ℝ → X := p ∘ γ
  have hftrace : range f = range b.curve := (range_comp p γ).trans htrace
  have hT : 0 < T := b.length_toReal_pos
  have hdeck (C : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hC : C ∈ Γ) (z : ℍ) :
      p (C • z) = p z := LiZhongQC.s30a_p_smul hp hC z
  have hfperiod : Function.Periodic f T := by
    intro t
    change p (γ (t + T)) = p (γ t)
    rw [hperiod, hdeck B hBΓ]
  have hfinite : (range f ∩ ⋃ i, Z i).Finite := by
    rw [inter_iUnion]
    exact Set.finite_iUnion fun i => hftrace.symm ▸ b.finite_inter_of_trace_ne (q i) (hne i)
  obtain ⟨a, haoff, τ, hτ, hcrossings⟩ :=
    exists_ordered_periodic_crossings f (⋃ i, Z i) T hT hfperiod hinj hfinite
  let n := (range f ∩ ⋃ i, Z i).ncard
  have hn : n = (range b.curve ∩ ⋃ i, range (q i).curve).ncard := by
    dsimp only [n]
    rw [hftrace]
  have hnpos : 0 < n := (Set.ncard_pos hfinite).mpr (hftrace.symm ▸ hcross)
  let δ : ℝ → ℍ := fun t => γ (t + a)
  have hδrange : range δ = range γ := by
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      exact mem_range_self _
    · rintro ⟨t, rfl⟩
      exact ⟨t - a, by dsimp only [δ]; rw [sub_add_cancel]⟩
  have hδ : IsHGeodesicParam δ :=
    ⟨hγ.1.comp (isometry_add_right a), hδrange.symm ▸ hγ.2⟩
  have hδperiod (t : ℝ) : δ (t + T) = B • δ t := by
    change γ (t + T + a) = B • γ (t + a)
    rw [show t + T + a = (t + a) + T by ring]
    exact hperiod _
  have hδoff : p (δ 0) ∉ ⋃ i, Z i := by
    simpa only [δ, f, Function.comp_apply, zero_add] using haoff
  have hexhaustive : ∀ t ∈ Icc (0 : ℝ) T, p (δ t) ∈ ⋃ i, Z i ↔ ∃ i, τ i = t := hcrossings
  have hchoose (i : Fin n) : ∃ (j : ι) (C : Matrix.SpecialLinearGroup (Fin 2) ℝ),
      C * (reference j)⁻¹ ∈ Γ ∧
      δ (τ i) ∈ range (fun r : ℝ => C • imaginaryAxisParam r) ∧
      p '' range (fun r : ℝ => C • imaginaryAxisParam r) = Z j := by
    have hi : p (δ (τ i)) ∈ ⋃ j, Z j :=
      (hexhaustive _ ⟨(hτ i).1.le, (hτ i).2.le⟩).mpr ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp hi
    change p (δ (τ i)) ∈ range (q j).curve at hj
    rw [← href j] at hj
    obtain ⟨v, ⟨r, rfl⟩, hv⟩ := hj
    obtain ⟨C, hC, hCv⟩ := (hp.2.2.2 (reference j • imaginaryAxisParam r) (δ (τ i))).mp hv
    refine ⟨j, C * reference j, ?_, ⟨r, ?_⟩, ?_⟩
    · simpa only [mul_assoc, mul_inv_cancel, mul_one] using hC
    · simpa only [mul_smul] using hCv
    · rw [show range (fun r : ℝ => (C * reference j) • imaginaryAxisParam r) =
          (C • · : ℍ → ℍ) '' range (fun r : ℝ => reference j • imaginaryAxisParam r) by
        rw [← range_comp]; congr 1; funext r; exact mul_smul _ _ _]
      rw [image_image]
      change (fun z : ℍ => p (C • z)) '' _ = _
      rw [show (fun z : ℍ => p (C • z)) = p from funext (hdeck C hC)]
      exact href j
  choose label normalizer hnormalizer hnormalizer_cross hnormalizer_trace using hchoose
  let L (i : Fin n) := (HalfPlaneLine.vertical 0).realGLMap
    (Matrix.SpecialLinearGroup.mapGL ℝ (normalizer i))
  have hLrange (i : Fin n) : range (fun r : ℝ => normalizer i • imaginaryAxisParam r) =
      (L i).carrier := translated_imaginaryAxisParam_range _
  have hLtrace (i : Fin n) : p '' (L i).carrier = Z (label i) := by
    rw [← hLrange]
    exact hnormalizer_trace i
  have hLcross (i : Fin n) : δ (τ i) ∈ (L i).carrier := hLrange i ▸ hnormalizer_cross i
  have honce (K : HalfPlaneLine) (hK : p '' K.carrier ⊆ ⋃ j, Z j)
      {s t : ℝ} (hs : δ s ∈ K.carrier) (ht : δ t ∈ K.carrier) : s = t := by
    by_contra hst
    have he : range δ = K.carrier := isHLine_eq_of_two_points hδ.2 K.isHLine
      (hδ.1.injective.ne hst) (mem_range_self s) (mem_range_self t) hs ht
    exact hδoff (hK ⟨δ 0, he ▸ mem_range_self 0, rfl⟩)
  have hseparate (i j : ι) (K N : HalfPlaneLine)
      (hK : p '' K.carrier = Z i) (hN : p '' N.carrier = Z j) (hne : K ≠ N) :
      K.HDisjoint N := by
    by_cases hij : i = j
    · subst j
      exact (q i).complete_lift_lines_hDisjoint (hq i) K N hK.subset hN.subset hne
    · exact (q i).complete_lift_lines_hDisjoint_of_disjoint_traces (q j) (hq i) (hq j)
        (hdis hij) K N hK.subset hN.subset
  have hpair : Pairwise (fun i j : Fin n => (L i).HDisjoint (L j)) := by
    intro i j hij
    apply hseparate (label i) (label j) (L i) (L j) (hLtrace i) (hLtrace j)
    intro he
    apply hij
    apply τ.injective
    exact honce (L i) ((hLtrace i).subset.trans (subset_iUnion Z (label i)))
      (hLcross i) (he.symm ▸ hLcross j)
  have hclosing (i j : Fin n) : (L i).HDisjoint
      ((L j).realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ B)) := by
    let K := (L j).realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ B)
    have hKtrace : p '' K.carrier = Z (label j) := by
      rw [HalfPlaneLine.realGLMap_carrier, image_image]
      change (fun z : ℍ => p (B • z)) '' (L j).carrier = _
      rw [show (fun z : ℍ => p (B • z)) = p from funext (hdeck B hBΓ), hLtrace]
    apply hseparate (label i) (label j) (L i) K (hLtrace i) hKtrace
    intro he
    have hKcross : δ (τ j + T) ∈ K.carrier := by
      rw [hδperiod, HalfPlaneLine.realGLMap_carrier]
      exact ⟨δ (τ j), hLcross j, rfl⟩
    have htime := honce (L i) ((hLtrace i).subset.trans (subset_iUnion Z (label i)))
      (hLcross i) (he.symm ▸ hKcross)
    linarith [(hτ i).2, (hτ j).1]
  have hlower (z : ℍ) : T ≤ dist z (B • z) := by
    have hlen : T = hTranslationLength (hSLIsometry B) := by
      rw [show T = b.length.toReal from rfl, b.length_eq_translationLength_of_covers hp B hBΓ htB hcov,
        ENNReal.toReal_ofReal (hHyperbolic_translationLength_pos B hB htB).le]
    rw [hlen]
    apply csInf_le (show BddBelow (range (hDisplacement (hSLIsometry B))) from
      ⟨0, by rintro _ ⟨w, rfl⟩; exact dist_nonneg⟩)
    exact ⟨z, rfl⟩
  let off : NativeOffCutMulticutCrossingPeriodData p Γ Z reference b.toLoop T n :=
    { deck := B
      deck_mem := hBΓ
      covers := hcov
      period_pos := hT
      displacement_lower := hlower
      clock := δ
      geodesic := hδ
      equivariance := hδperiod
      base_off := hδoff
      times := τ
      bounds := hτ
      exhaustive := hexhaustive
      label := label
      normalizer := normalizer
      normalizer_mem := hnormalizer
      crossing := hnormalizer_cross
      trace := hnormalizer_trace
      pairwise_disjoint := hpair
      closing_disjoint := hclosing }
  exact ⟨reference, n, href, hnpos, hn, ⟨off.toOnCut hnpos (hdeck B hBΓ)⟩⟩

end LowDimensionalTopology.Geometry.Surfaces
