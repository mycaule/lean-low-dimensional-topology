/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Topology.CollarClockExtension
public import LowDimensionalTopology.Geometry.Surfaces.Topology.OriginalClosedPantsBoundaryClocks
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedPantsCollars
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalWholePantsBoundaryGerms
/-! Actual standard pants boundary collars and simultaneous positive clock
correction, with the unchanged origin fixed on a whole open neighbourhood.
The collars are produced from the given actual closed-core comparison and
its native half-space atlas. Brown and circle-isotopy source notices remain
in the existing credited Tau Ceti and Google DeepMind imports. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open TauCeti Hyperbolic

/-- The unchanged origin of the literal closed planar pants. -/
def pantsClosedOrigin : pantsClosedPlanarRegion :=
  ⟨0, by norm_num [pantsClosedPlanarRegion]⟩

private theorem clock_mem_boundary (i : Fin 3) (v : Circle) :
    (pantsBoundaryClock i v).val ∈ pantsModelBoundaryCircle i := by
  fin_cases i
  · change ‖(pantsBoundaryClock 0 v).val‖ = 2
    rw [pantsBoundaryClock_zero, norm_smul, Real.norm_eq_abs, norm_mul,
      Complex.norm_I, v.norm_coe]
    norm_num
  · change ‖(pantsBoundaryClock 1 v).val + 1‖ = (1 : ℝ) / 2
    rw [pantsBoundaryClock_one, show (-1 : ℂ) + (1 / 2 : ℝ) • (v : ℂ) + 1 =
      (1 / 2 : ℝ) • (v : ℂ) by abel, norm_smul, Real.norm_eq_abs, v.norm_coe]
    norm_num
  · change ‖(pantsBoundaryClock 2 v).val - 1‖ = (1 : ℝ) / 2
    rw [pantsBoundaryClock_two, show (1 : ℂ) - (1 / 2 : ℝ) • (v : ℂ) - 1 =
      -((1 / 2 : ℝ) • (v : ℂ)) by abel, norm_neg, norm_smul, Real.norm_eq_abs, v.norm_coe]
    norm_num

private theorem clock_injective (i : Fin 3) : Function.Injective (pantsBoundaryClock i) := by
  intro v w he
  have hh := congrArg Subtype.val he
  apply Circle.ext
  fin_cases i
  · change (pantsBoundaryClock 0 v).val = (pantsBoundaryClock 0 w).val at hh
    rw [pantsBoundaryClock_zero, pantsBoundaryClock_zero, Complex.real_smul, Complex.real_smul] at hh
    exact mul_left_cancel₀ Complex.I_ne_zero (mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) hh)
  · change (pantsBoundaryClock 1 v).val = (pantsBoundaryClock 1 w).val at hh
    rw [pantsBoundaryClock_one, pantsBoundaryClock_one, Complex.real_smul, Complex.real_smul] at hh
    exact mul_left_cancel₀ (by norm_num : (((1 : ℝ) / 2 : ℝ) : ℂ) ≠ 0) (add_left_cancel hh)
  · change (pantsBoundaryClock 2 v).val = (pantsBoundaryClock 2 w).val at hh
    rw [pantsBoundaryClock_two, pantsBoundaryClock_two, Complex.real_smul, Complex.real_smul] at hh
    exact mul_left_cancel₀ (by norm_num : (((1 : ℝ) / 2 : ℝ) : ℂ) ≠ 0) (sub_right_injective hh)

private theorem clock_surjective_boundary (i : Fin 3) (z : pantsClosedPlanarRegion)
    (hz : z.val ∈ pantsModelBoundaryCircle i) : ∃ v, pantsBoundaryClock i v = z := by
  fin_cases i
  · change ‖z.val‖ = 2 at hz
    let v : Circle := ⟨(-Complex.I / 2) * z.val, by
      apply mem_sphere_zero_iff_norm.mpr
      rw [norm_mul, norm_div, norm_neg, Complex.norm_I, hz]
      norm_num⟩
    refine ⟨v, Subtype.ext ?_⟩
    change (pantsBoundaryClock 0 v).val = z.val
    rw [pantsBoundaryClock_zero, Complex.real_smul]
    change (2 : ℂ) * (Complex.I * ((-Complex.I / 2) * z.val)) = z.val
    calc
      _ = -(Complex.I * Complex.I) * z.val := by ring
      _ = z.val := by rw [Complex.I_mul_I]; ring
  · change ‖z.val + 1‖ = (1 : ℝ) / 2 at hz
    let v : Circle := ⟨2 * (z.val + 1), by
      apply mem_sphere_zero_iff_norm.mpr
      rw [norm_mul, hz]
      norm_num⟩
    refine ⟨v, Subtype.ext ?_⟩
    change (pantsBoundaryClock 1 v).val = z.val
    rw [pantsBoundaryClock_one, Complex.real_smul]
    change (-1 : ℂ) + (((1 : ℝ) / 2 : ℝ) : ℂ) * (2 * (z.val + 1)) = z.val
    norm_num
    ring
  · change ‖z.val - 1‖ = (1 : ℝ) / 2 at hz
    let v : Circle := ⟨2 * (1 - z.val), by
      apply mem_sphere_zero_iff_norm.mpr
      rw [norm_mul, show (1 : ℂ) - z.val = -(z.val - 1) by ring,
        norm_neg, hz]
      norm_num⟩
    refine ⟨v, Subtype.ext ?_⟩
    change (pantsBoundaryClock 2 v).val = z.val
    rw [pantsBoundaryClock_two, Complex.real_smul]
    change (1 : ℂ) - (((1 : ℝ) / 2 : ℝ) : ℂ) * (2 * (1 - z.val)) = z.val
    norm_num
    ring

private theorem standard_boundary_eq : GraphMinor.Surface.bd pantsClosedPlanarRegion =
    {z | z.val ∈ frontier pantsClosedPlanarRegion} := by
  ext z
  change ¬ GraphMinor.Surface.IsInteriorPoint z ↔ z.val ∈ frontier pantsClosedPlanarRegion
  rw [complexChartedSpace_isInteriorPoint_subtype_iff,
    isClosed_pantsClosedPlanarRegion.frontier_eq]
  exact (and_iff_right z.property).symm

private def standard_boundary_clock_map : (Σ _ : Fin 3, Circle) →
    GraphMinor.Surface.bd pantsClosedPlanarRegion := fun p =>
  ⟨pantsBoundaryClock p.1 p.2, by
    rw [standard_boundary_eq, frontier_pantsClosedPlanarRegion]
    exact mem_iUnion.mpr ⟨p.1, clock_mem_boundary p.1 p.2⟩⟩

private theorem standard_boundary_clock_map_bijective :
    Function.Bijective standard_boundary_clock_map := by
  constructor
  · rintro ⟨i, v⟩ ⟨j, w⟩ he
    have hh : pantsBoundaryClock i v = pantsBoundaryClock j w := congrArg Subtype.val he
    have hij : i = j := by
      by_contra hne
      exact disjoint_left.mp (pantsModelBoundaryCircle_pairwise_disjoint hne)
        (clock_mem_boundary i v) (congrArg Subtype.val hh ▸ clock_mem_boundary j w)
    subst j
    have hvw := clock_injective i hh
    subst w
    rfl
  · intro z
    have hz := (Set.ext_iff.mp standard_boundary_eq z.val).mp z.property
    rw [frontier_pantsClosedPlanarRegion] at hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    obtain ⟨v, hv⟩ := clock_surjective_boundary i z.val hi
    exact ⟨⟨i, v⟩, Subtype.ext hv⟩

private def standard_boundary_clock_homeomorph : (Σ _ : Fin 3, Circle) ≃ₜ
    GraphMinor.Surface.bd pantsClosedPlanarRegion :=
  (Equiv.ofBijective standard_boundary_clock_map standard_boundary_clock_map_bijective).toHomeomorphOfContinuousClosed
      (continuous_sigma fun i => (pantsBoundaryClock i).continuous.subtype_mk _)
      (continuous_sigma fun i => (pantsBoundaryClock i).continuous.subtype_mk _).isClosedMap


/-- A whole compact boundary collar can be shrunk away from an actual
point outside its boundary, with a whole open neighbourhood left untouched. -/
theorem exists_collar_avoiding_point
    {M N : Type*} [TopologicalSpace M] [T2Space M] [TopologicalSpace N] [CompactSpace N]
    (f : N → M) (c : N × Ico (0 : ℝ) 1 → M) (hc : IsCollar f c)
    (x : M) (hx : x ∉ range f) :
    ∃ d : N × Ico (0 : ℝ) 1 → M, IsCollar f d ∧
      ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ Disjoint V (range d) := by
  obtain ⟨r, hr, hr₁, hxr⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      x ∉ c '' {p : N × Ico (0 : ℝ) 1 | (p.2 : ℝ) ≤ r} := by
    by_cases hxc : x ∈ range c
    · obtain ⟨p, rfl⟩ := hxc
      have hp : 0 < (p.2 : ℝ) := lt_of_le_of_ne p.2.property.1
        (Ne.symm (fun h => hx (hc.apply_mem_range_iff.mpr h)))
      refine ⟨p.2 / 2, by positivity, by linarith [p.2.property.2], ?_⟩
      rintro ⟨q, hq, he⟩
      have heq := hc.isOpenEmbedding.injective he
      have hdepth := congrArg (fun z : N × Ico (0 : ℝ) 1 => (z.2 : ℝ)) heq
      change (q.2 : ℝ) ≤ (p.2 : ℝ) / 2 at hq
      linarith
    · exact ⟨1 / 2, by norm_num, by norm_num, fun h => hxc (image_subset_range c _ h)⟩
  let d := c ∘ Prod.map id (fun t : Ico (0 : ℝ) 1 =>
    (⟨r * t, mul_nonneg hr.le t.property.1,
      (mul_le_of_le_one_left t.property.1 hr₁.le).trans_lt t.property.2⟩ : Ico (0 : ℝ) 1))
  let C := c '' {p : N × Ico (0 : ℝ) 1 | (p.2 : ℝ) ≤ r}
  have hC : IsClosed C := (hc.isCompact_image_le hr₁).isClosed
  have hsub : range d ⊆ C := by
    rintro _ ⟨p, rfl⟩
    exact ⟨_, mul_le_of_le_one_right hr.le p.2.property.2.le, rfl⟩
  exact ⟨d, hc.scale r ⟨hr, hr₁.le⟩, Cᶜ, hC.isOpen_compl, hxr,
    disjoint_left.mpr (fun _ hy hd => hy (hsub hd))⟩

/-- An actual closed half-space surface comparison produces the three
literal standard-clock collars internally. Their entire images avoid an
open neighbourhood of the unchanged origin. No collar witness is supplied. -/
theorem exists_standard_pants_clock_collars_of_closed_comparison
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y]
    (E : Y ≃ₜ pantsClosedPlanarRegion) :
    ∃ c : Fin 3 → Circle × Ico (0 : ℝ) 1 → pantsClosedPlanarRegion,
      (∀ i, IsCollar (pantsBoundaryClock i) (c i)) ∧
      Pairwise (fun i j : Fin 3 => Disjoint (range (c i)) (range (c j))) ∧
      ∃ V : Set pantsClosedPlanarRegion, IsOpen V ∧ pantsClosedOrigin ∈ V ∧
        ∀ i, Disjoint V (range (c i)) := by
  let : CompactSpace pantsClosedPlanarRegion :=
    isCompact_iff_compactSpace.mp isCompact_pantsClosedPlanarRegion
  let : ChartedSpace (EuclideanHalfSpace 2) pantsClosedPlanarRegion := E.chartedSpace
  let : CompactSpace (GraphMinor.Surface.bd pantsClosedPlanarRegion) :=
    standard_boundary_clock_homeomorph.compactSpace
  obtain ⟨d₀, hd₀⟩ := isCollared_iff.mp (halfSpaceChartedSpace_boundary_isCollared
    (Y := pantsClosedPlanarRegion))
  have hpoint : pantsClosedOrigin ∉ range
      (Subtype.val : GraphMinor.Surface.bd pantsClosedPlanarRegion → pantsClosedPlanarRegion) := by
    rintro ⟨z, hz⟩
    have hi : GraphMinor.Surface.IsInteriorPoint pantsClosedOrigin :=
      (complexChartedSpace_isInteriorPoint_subtype_iff _ _).mpr (by
        rw [interior_pantsClosedPlanarRegion]
        norm_num [pantsClosedOrigin, pantsPlanarRegion])
    exact z.property (hz ▸ hi)
  obtain ⟨d, hd, V, hV, h0V, hVd⟩ := exists_collar_avoiding_point
    Subtype.val d₀ hd₀ pantsClosedOrigin hpoint
  let c (i : Fin 3) (p : Circle × Ico (0 : ℝ) 1) :=
    d (standard_boundary_clock_homeomorph ⟨i, p.1⟩, p.2)
  have hc (i : Fin 3) : IsCollar (pantsBoundaryClock i) (c i) :=
    (hd.comp_homeomorph standard_boundary_clock_homeomorph).comp_isOpenEmbedding
      (IsOpenEmbedding.sigmaMk (i := i))
  have hdis : Pairwise (fun i j : Fin 3 => Disjoint (range (c i)) (range (c j))) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    have hpq := hd.isOpenEmbedding.injective hq
    have he := standard_boundary_clock_homeomorph.injective (congrArg Prod.fst hpq)
    exact hij (congrArg Sigma.fst he).symm
  refine ⟨c, hc, hdis, V, hV, h0V, fun i => ?_⟩
  apply hVd.mono_right
  rintro _ ⟨p, rfl⟩
  exact mem_range_self _


/-- All three prescribed positive changes of the original standard clocks
are realized by an ambient isotopy fixing an open neighbourhood of the
actual origin. The collars are produced, not supplied as certificates. -/
theorem exists_standard_pants_clock_isotopy_of_closed_comparison
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y]
    (E : Y ≃ₜ pantsClosedPlanarRegion) (h : Fin 3 → Circle ≃ₜ Circle)
    (hdeg : ∀ i, Homeomorph.circleOrientationHom (h i) = 1) :
    ∃ Ψ : AmbientIsotopy pantsClosedPlanarRegion,
      (∀ i x, Ψ.finalHomeomorph (pantsBoundaryClock i x) = pantsBoundaryClock i (h i x)) ∧
      ∃ V : Set pantsClosedPlanarRegion, IsOpen V ∧ pantsClosedOrigin ∈ V ∧
        ∀ t z, z ∈ V → Ψ.toContinuousMap (t, z) = z := by
  obtain ⟨c, hc, hdis, V, hV, h0V, hVc⟩ :=
    exists_standard_pants_clock_collars_of_closed_comparison E
  obtain ⟨Ψ, hb, hout, _hdeep⟩ :=
    exists_three_disjoint_circle_collar_clock_isotopy
      (fun i => pantsBoundaryClock i) c hc hdis h hdeg
  refine ⟨Ψ, hb, V, hV, h0V, fun t z hz => hout t z ?_⟩
  intro hzc
  obtain ⟨i, hi⟩ := mem_iUnion.mp hzc
  exact disjoint_left.mp (hVc i) hz hi

/-- The actual native hyperbolic pants data themselves supply every
half-space chart and every boundary collar needed by the clock correction.
No whole target pants decomposition, collar witness or smoothing is assumed. -/
theorem exists_native_closed_pants_clock_isotopy
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (U : Set X) (hP : IsHyperbolicPairOfPants M U)
    (hdisc : IsPreconnected (M.discCover ⁻¹' U))
    (E : closure U ≃ₜ pantsClosedPlanarRegion) (h : Fin 3 → Circle ≃ₜ Circle)
    (hdeg : ∀ i, Homeomorph.circleOrientationHom (h i) = 1) :
    ∃ Ψ : AmbientIsotopy pantsClosedPlanarRegion,
      (∀ i x, Ψ.finalHomeomorph (pantsBoundaryClock i x) = pantsBoundaryClock i (h i x)) ∧
      ∃ V : Set pantsClosedPlanarRegion, IsOpen V ∧ pantsClosedOrigin ∈ V ∧
        ∀ t z, z ∈ V → Ψ.toContinuousMap (t, z) = z := by
  obtain ⟨hreg, hline⟩ := hP.actual_preimage_regular_line_germs M U hdisc
  let : ChartedSpace (EuclideanHalfSpace 2) (closure U) :=
    M.closedRegionChartedSpace U hP.1 hreg hline
  exact exists_standard_pants_clock_isotopy_of_closed_comparison E h hdeg


/-- The original open subset and the same points in its closed carrier,
with the literal unchanged subtype topologies. -/
def openSubsetClosedCarrierHomeomorph
    {X : Type*} [TopologicalSpace X] (U S : Set X) (hUS : U ⊆ S) :
    U ≃ₜ {z : S | z.val ∈ U} where
  toFun z := ⟨⟨z.val, hUS z.property⟩, z.property⟩
  invFun z := ⟨z.val.val, z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The literal open planar pants sits inside its unchanged closed core. -/
def pantsOpenClosedInteriorHomeomorph :
    pantsPlanarRegion ≃ₜ {z : pantsClosedPlanarRegion | z.val ∈ pantsPlanarRegion} :=
  openSubsetClosedCarrierHomeomorph pantsPlanarRegion pantsClosedPlanarRegion
    pantsPlanarRegion_subset_closed

/-- Every whole closed comparison of actual native pants preserves its
whole original open interior. No extension theorem for open maps is used. -/
theorem native_closed_pants_comparison_mem_open_iff
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (U : Set X) (hP : IsHyperbolicPairOfPants M U)
    (hdisc : IsPreconnected (M.discCover ⁻¹' U))
    (E : closure U ≃ₜ pantsClosedPlanarRegion) (q : closure U) :
    (E q).val ∈ pantsPlanarRegion ↔ q.val ∈ U := by
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨hreg, _hline⟩ := hP.actual_preimage_regular_line_germs M U hdisc
  have hreg' : interior (closure U) = U := by
    apply M.halfPlaneCover_surjective.preimage_injective
    rw [M.halfPlaneCover_covering.isOpenMap.preimage_interior_eq_interior_preimage
      M.halfPlaneCover_covering.continuous,
      M.halfPlaneCover_covering.isOpenMap.preimage_closure_eq_closure_preimage
        M.halfPlaneCover_covering.continuous]
    exact hreg
  have hh := GraphMinor.Surface.isInteriorPoint_homeomorph_iff E q
  rw [complexChartedSpace_isInteriorPoint_subtype_iff,
    complexChartedSpace_isInteriorPoint_subtype_iff,
    interior_pantsClosedPlanarRegion, hreg'] at hh
  exact hh

/-- The same literal native closed-core comparison restricts to an actual
homeomorphism of the original open interiors. -/
def nativeClosedPantsOpenHomeomorph
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (U : Set X) (hP : IsHyperbolicPairOfPants M U)
    (hdisc : IsPreconnected (M.discCover ⁻¹' U))
    (E : closure U ≃ₜ pantsClosedPlanarRegion) : U ≃ₜ pantsPlanarRegion :=
  (openSubsetClosedCarrierHomeomorph U (closure U) subset_closure).trans
    ((E.subtype (fun q => (native_closed_pants_comparison_mem_open_iff M U hP hdisc E q).symm)).trans
      pantsOpenClosedInteriorHomeomorph.symm)

@[simp]
theorem nativeClosedPantsOpenHomeomorph_apply
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (U : Set X) (hP : IsHyperbolicPairOfPants M U)
    (hdisc : IsPreconnected (M.discCover ⁻¹' U))
    (E : closure U ≃ₜ pantsClosedPlanarRegion) (u : U) :
    (nativeClosedPantsOpenHomeomorph M U hP hdisc E u).val =
      (E ⟨u.val, subset_closure u.property⟩).val := rfl

end LowDimensionalTopology.Geometry.Surfaces
