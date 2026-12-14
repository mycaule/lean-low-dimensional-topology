module

public import LowDimensionalTopology.Geometry.Fuchsian.FundamentalDomain.Side.HyperbolicSideNecessity
public import LowDimensionalTopology.Geometry.Teichmuller.CircleRepresentativeLoops

/-!
# Periodic connectors lifted from embedded circles

Injectivity of the supplied circle distinguishes the interior parameters of
its lifted full traversal. The genuine free deck action then distinguishes
all cyclic cosets of that lift. Existing periodic-trace and crossing results
give simplicity of the entire hyperbolic axis in a dilation coordinate.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Metric
open scoped Topology UpperHalfPlane Pointwise OnePoint

namespace LowDimensionalTopology.Geometry.Fuchsian
open LowDimensionalTopology.Geometry.Hyperbolic
  LowDimensionalTopology.Geometry.Mobius
  LowDimensionalTopology.Geometry.Surfaces

private theorem circle_fullTurn_injOn :
    InjOn (fun t : ℝ => Circle.exp (2 * Real.pi * t)) (Ico 0 1) := by
  intro s hs t ht he
  apply mul_left_cancel₀ (ne_of_gt Real.two_pi_pos)
  exact Circle.exp_injOn_Ico (a := 0) (b := 2 * Real.pi) (by simp)
    ⟨mul_nonneg Real.two_pi_pos.le hs.1,
      by simpa only [mul_one] using mul_lt_mul_of_pos_left hs.2 Real.two_pi_pos⟩
    ⟨mul_nonneg Real.two_pi_pos.le ht.1,
      by simpa only [mul_one] using mul_lt_mul_of_pos_left ht.2 Real.two_pi_pos⟩ he

/-- The full lift of an actual embedded circle has no intersection with a
translate from a different cyclic coset. Both the lift and its deck element
are supplied by the original covering, with their original full period. -/
theorem cyclic_circle_connector_disjoint
    {G Y X : Type*} [Group G] [MulAction G Y]
    [TopologicalSpace X] (p : Y → X)
    (hp : ∀ (a : G) (y : Y), p (a • y) = p y)
    (hfree : ∀ (a : G) (y : Y), a • y = y → a = 1)
    (c : C(Circle, X)) (hc : Function.Injective c)
    (f : G) (γ : ℝ → Y)
    (hproj : ∀ t ∈ Icc (0 : ℝ) 1,
      p (γ t) = c (Circle.exp (2 * Real.pi * t)))
    (hend : γ 1 = f • γ 0) (a : G) (ha : a ∉ Subgroup.zpowers f) :
    Disjoint (cyclicOrbitTrace f (γ '' Icc (0 : ℝ) 1))
      ((a • ·) '' cyclicOrbitTrace f (γ '' Icc (0 : ℝ) 1)) := by
  let D : Set Y := γ '' Ioo (0 : ℝ) 1
  have hpacking (b d : G) (x y : Y) (hx : x ∈ D) (hy : y ∈ D)
      (he : b • x = d • y) : b = d := by
    obtain ⟨s, hs, rfl⟩ := hx
    obtain ⟨t, ht, rfl⟩ := hy
    have heproj : p (γ s) = p (γ t) := by
      rw [← hp b (γ s), ← hp d (γ t), he]
    rw [hproj s ⟨hs.1.le, hs.2.le⟩,
      hproj t ⟨ht.1.le, ht.2.le⟩] at heproj
    have hst := circle_fullTurn_injOn ⟨hs.1.le, hs.2⟩ ⟨ht.1.le, ht.2⟩ (hc heproj)
    subst t
    have hfix : (d⁻¹ * b) • γ s = γ s := by
      rw [mul_smul, he, inv_smul_smul]
    exact (inv_mul_eq_one.mp (hfree (d⁻¹ * b) (γ s) hfix)).symm
  have havoid (b : G) : b • γ 0 ∉ D := by
    rintro ⟨t, ht, he⟩
    have heproj : p (γ t) = p (γ 0) := by rw [he, hp]
    rw [hproj t ⟨ht.1.le, ht.2.le⟩, hproj 0 ⟨le_rfl, zero_le_one⟩] at heproj
    have ht0 := circle_fullTurn_injOn ⟨ht.1.le, ht.2⟩ ⟨le_rfl, zero_lt_one⟩ (hc heproj)
    exact ht.1.ne' ht0
  have hC : γ '' Icc (0 : ℝ) 1 ⊆ D ∪ {γ 0, f • γ 0} := by
    rintro y ⟨t, ht, rfl⟩
    rcases eq_or_lt_of_le ht.1 with hzero | hzero
    · exact Or.inr (Or.inl (congrArg γ hzero.symm))
    · rcases lt_or_eq_of_le ht.2 with hone | hone
      · exact Or.inl ⟨t, ⟨hzero, hone⟩, rfl⟩
      · exact Or.inr (Or.inr ((congrArg γ hone).trans hend))
  apply Set.disjoint_iff_inter_eq_empty.mpr
  apply Set.not_nonempty_iff_eq_empty.mp
  intro hmeet
  exact ha (cyclic_connector_intersection_forces_zpower f a hpacking havoid
    (fun b hb => hfree b (γ 0) hb) hC hmeet)

variable {H : Subgroup complexMobiusGroup} (P : HalfPlaneFuchsianGroup H)

/-- A genuine full traversal of an embedded circle forces simplicity of its
hyperbolic axis. The disjointness conclusion is derived from the supplied
circle and free projection, rather than imposed on the lifted trace. -/
theorem HalfPlaneFuchsianGroup.dilation_isSimple_of_circleLift
    (l : ℝ) (hl : 0 < l) (hfH : stableAxisDilation l ∈ H)
    {X : Type*} [TopologicalSpace X] (p : ℍ → X)
    (hp : letI := P.nativeAction
      ∀ (a : H) (z : ℍ), p (a • z) = p z)
    (hfree : letI := P.nativeAction
      ∀ (a : H) (z : ℍ), a • z = z → a = 1)
    (c : C(Circle, X)) (hc : Function.Injective c)
    (γ : ℝ → ℍ) (hγ : ContinuousOn γ (Icc 0 1))
    (hproj : ∀ t ∈ Icc (0 : ℝ) 1,
      p (γ t) = c (Circle.exp (2 * Real.pi * t)))
    (hend : letI := P.nativeAction
      γ 1 = (⟨stableAxisDilation l, hfH⟩ : H) • γ 0) :
    IsSimple H (stableAxisDilation l) := by
  let : MulAction H ℍ := P.nativeAction
  let f : H := ⟨stableAxisDilation l, hfH⟩
  let C := γ '' Icc (0 : ℝ) 1
  let S := cyclicOrbitTrace f C
  have hCc : IsCompact C := isCompact_Icc.image_of_continuousOn hγ
  have hCp : IsPreconnected C := isPreconnected_Icc.image γ hγ
  have hzeroC : γ 0 ∈ C := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have honeC : f • γ 0 ∈ C := ⟨1, ⟨zero_le_one, le_rfl⟩, hend⟩
  have hSc : IsClosed S := P.dilation_connector_trace_isClosed l hl hfH hCc
  have hSp : IsPreconnected S :=
    P.dilation_connector_trace_preconnected l hfH hCp hzeroC honeC
  have hzero : ((0 : ℂ) : ExtendedComplex) ∈ closure (halfPlaneBoundaryPoint '' S) :=
    P.dilation_trace_zero_mem_closure l hl hfH ⟨γ 0, hzeroC⟩
  have hinfty : (∞ : ExtendedComplex) ∈ closure (halfPlaneBoundaryPoint '' S) :=
    P.dilation_trace_infty_mem_closure l hl hfH ⟨γ 0, hzeroC⟩
  have hbound : closure (halfPlaneBoundaryPoint '' S) ∩ complexRealAxis ⊆
      ({((0 : ℂ) : ExtendedComplex), ∞} : Set ExtendedComplex) := by
    rintro z ⟨hz, hzR⟩
    exact P.dilation_connector_trace_boundary l hfH hCc z hz hzR
  apply P.dilation_isSimple_of_native_axis_stable l hl hfH
  intro a
  by_cases heq : (a • · : ℍ → ℍ) '' (HalfPlaneLine.vertical 0).carrier =
      (HalfPlaneLine.vertical 0).carrier
  · exact Or.inl heq
  · right
    by_contra hndis
    obtain ⟨z, ⟨w, hw, rfl⟩, hzaxis⟩ := Set.not_disjoint_iff.mp hndis
    obtain ⟨A, hA⟩ := mobius_preserves_halfPlane_exists_SL a.val (P.preserves a)
    have hact : (a • · : ℍ → ℍ) = (A • · : ℍ → ℍ) :=
      funext (P.nativeAction_realSL a A hA)
    rw [hact] at heq hzaxis
    have hprod := axisSL_crossing_product_neg A heq hw hzaxis
    obtain ⟨z, hz, hz'⟩ :=
      realSL_crossing_traces_intersect hSc hSp hzero hinfty hbound A hprod
    have hnot : a ∉ Subgroup.zpowers f := by
      intro ha
      apply heq
      rw [← hact]
      exact P.dilation_zpower_axis_image l hfH a ha
    have hdis := cyclic_circle_connector_disjoint p hp hfree c hc f γ hproj hend a hnot
    change Disjoint S ((a • · : ℍ → ℍ) '' S) at hdis
    rw [hact] at hdis
    exact Set.disjoint_left.mp hdis hz hz'

end LowDimensionalTopology.Geometry.Fuchsian
