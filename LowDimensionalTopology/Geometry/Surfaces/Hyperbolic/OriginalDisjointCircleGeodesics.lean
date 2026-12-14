module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.CircleCoverNormalizedTrace
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.TwoPeriodicTraceCrossing
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalHyperbolicDeckGeodesic
public import LowDimensionalTopology.Geometry.Teichmuller.CircleNullHomotopyDescent

/-!
# Geodesic images of disjoint original circles

The two original full covering lifts have disjoint projections. The crossing
theorem for two independent periodic traces therefore excludes transverse
crossings of every pair of translated axes. The actual original geodesics in
those full free classes consequently have equal or disjoint geometric images.
The equality case retains parallel circles in the same unoriented class.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Topology UpperHalfPlane OnePoint Pointwise

namespace LowDimensionalTopology.Geometry.Fuchsian
open LowDimensionalTopology.Geometry.Hyperbolic
  LowDimensionalTopology.Geometry.Mobius
  LowDimensionalTopology.Geometry.Surfaces
  LowDimensionalTopology.Geometry.Teichmuller

/-- Disjoint original circle images exclude crossing of every pair of their
actual hyperbolic covering axes. Coincidence remains an allowed conclusion. -/
theorem axes_eq_or_disjoint_of_disjoint_circle_covers
    {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [T2Space X]
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : ℍ → X}
    (hp : LiZhongQC.IsUniformization Γ p)
    (c d : C(Circle, X)) (hdis : Disjoint (range c) (range d))
    (A B : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hAΓ : A ∈ Γ) (hBΓ : B ∈ Γ)
    (hA : realSLMobius A ≠ 1) (hB : realSLMobius B ≠ 1)
    (htA : 4 < (Matrix.trace A.val) ^ 2) (htB : 4 < (Matrix.trace B.val) ^ 2)
    (hcovA : LiZhongQC.Covers p A (circleRepresentativeLoop c))
    (hcovB : LiZhongQC.Covers p B (circleRepresentativeLoop d))
    (C : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hCΓ : C ∈ Γ) :
    (C • · : ℍ → ℍ) '' (hHyperbolicAxis B hB htB).carrier =
        (hHyperbolicAxis A hA htA).carrier ∨
      Disjoint ((C • · : ℍ → ℍ) '' (hHyperbolicAxis B hB htB).carrier)
        (hHyperbolicAxis A hA htA).carrier := by
  obtain ⟨Q, S, hImageA, hSc, hSp, hSzero, hSinfty, hSboundary, hSproj⟩ :=
    exists_normalized_periodic_trace_of_covers_circle hp c A hAΓ hA htA hcovA
  obtain ⟨V, T, hImageB, hTc, hTp, hTzero, hTinfty, hTboundary, hTproj⟩ :=
    exists_normalized_periodic_trace_of_covers_circle hp d B hBΓ hB htB hcovB
  let D := Q * C * V⁻¹
  have hcoord (w : ℍ) : p (Q⁻¹ • (D • w)) = p (V⁻¹ • w) := by
    change p (Q⁻¹ • ((Q * C * V⁻¹) • w)) = p (V⁻¹ • w)
    rw [mul_smul, mul_smul, inv_smul_smul]
    exact LiZhongQC.s30a_p_smul hp hCΓ _
  have hST : Disjoint S ((D • · : ℍ → ℍ) '' T) := by
    apply Set.disjoint_left.mpr
    rintro z hz ⟨w, hw, rfl⟩
    have hc := hSproj (D • w) hz
    rw [hcoord] at hc
    exact Set.disjoint_left.mp hdis hc (hTproj w hw)
  have hImageC :
      (Q • · : ℍ → ℍ) '' ((C • · : ℍ → ℍ) '' (hHyperbolicAxis B hB htB).carrier) =
        (D • · : ℍ → ℍ) '' (HalfPlaneLine.vertical 0).carrier := by
    rw [← hImageB, image_image, image_image]
    congr 1
    funext z
    change Q • (C • z) = (Q * C * V⁻¹) • (V • z)
    rw [mul_smul, mul_smul, inv_smul_smul]
  rcases realSL_axes_eq_or_disjoint_of_two_traces_disjoint
      hSc hSp hSzero hSinfty hSboundary hTc hTp hTzero hTinfty hTboundary D hST with
    heq | hsep
  · left
    apply Set.image_injective.mpr (MulAction.injective Q)
    rw [hImageC, hImageA, heq]
  · right
    apply Set.disjoint_left.mpr
    intro z hzB hzA
    apply Set.disjoint_left.mp hsep
    · rw [← hImageC]
      exact mem_image_of_mem _ hzB
    · rw [← hImageA]
      exact mem_image_of_mem _ hzA

end LowDimensionalTopology.Geometry.Fuchsian

namespace LowDimensionalTopology.Geometry.Surfaces
open LowDimensionalTopology.Geometry.Hyperbolic
  LowDimensionalTopology.Geometry.Teichmuller

/-- A cover of the original essential circle determines the geometric trace
of every actual geodesic in that same full free class. -/
theorem OriginalClosedGeodesic.trace_eq_axis_image_of_circle_freeHomotopy
    {X : Type} [TopologicalSpace X] [CompactSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hp : let := R.toRiemannAtlas.toChartedSpace
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (c : EssentialSimpleCircle X)
    (hfree : LiZhongQC.FreelyHomotopic (circleRepresentativeLoop c.val) q.toLoop)
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hAΓ : A ∈ Γ)
    (hA : realSLMobius A ≠ 1) (ht : 4 < (Matrix.trace A.val) ^ 2)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A (circleRepresentativeLoop c.val)) :
    range q.curve = M.halfPlaneCover '' (hHyperbolicAxis A hA ht).carrier := by
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨a, hacov, hatrace, _haunique⟩ :=
    M.exists_original_closed_geodesic_of_hyperbolic_deck A
      (LiZhongQC.s30a_p_smul hp hAΓ) hA ht
  have hca : LiZhongQC.FreelyHomotopic (circleRepresentativeLoop c.val) a.toLoop :=
    LiZhongQC.s30a_fh_of_conj hp hAΓ Γ.one_mem (κ := 1)
      (fun _ => by simp) hcov hacov
  have hanon : ¬ IsNullHomotopicLoop a.toLoop := by
    rintro ⟨x, hx⟩
    exact essentialSimpleCircle_loop_not_null c ⟨x, LiZhongQC.s30b_fh_trans hca hx⟩
  have haq := a.trace_eq_of_freelyHomotopic q hanon
    (LiZhongQC.s30b_fh_trans (LiZhongQC.s30b_fh_symm hca) hfree)
  exact haq.symm.trans hatrace

/-- Geodesics in the exact full free classes of disjoint essential embedded
circles have equal or disjoint images on the same original surface. -/
theorem OriginalClosedGeodesic.trace_eq_or_disjoint_of_disjoint_circle_representatives
    {X : Type} [TopologicalSpace X] [CompactSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q r : OriginalClosedGeodesic M)
    (c d : EssentialSimpleCircle X)
    (hc : LiZhongQC.FreelyHomotopic (circleRepresentativeLoop c.val) q.toLoop)
    (hd : LiZhongQC.FreelyHomotopic (circleRepresentativeLoop d.val) r.toLoop)
    (hdis : Disjoint (range c.val) (range d.val)) :
    range q.curve = range r.curve ∨ Disjoint (range q.curve) (range r.curve) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.t2Space
  obtain ⟨Γ, _hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  obtain ⟨A, hAΓ, hcovA, _hAH, hA, htA⟩ := exists_hyperbolic_cover_of_not_null hp
    (circleRepresentativeLoop c.val) (essentialSimpleCircle_loop_not_null c)
  obtain ⟨B, hBΓ, hcovB, _hBH, hB, htB⟩ := exists_hyperbolic_cover_of_not_null hp
    (circleRepresentativeLoop d.val) (essentialSimpleCircle_loop_not_null d)
  have hq := q.trace_eq_axis_image_of_circle_freeHomotopy hp c hc A hAΓ hA htA hcovA
  have hr := r.trace_eq_axis_image_of_circle_freeHomotopy hp d hd B hBΓ hB htB hcovB
  by_cases heq : range q.curve = range r.curve
  · exact Or.inl heq
  · right
    apply Set.disjoint_left.mpr
    intro x hxq hxr
    rw [hq] at hxq
    rw [hr] at hxr
    obtain ⟨u, hu, hpu⟩ := hxq
    obtain ⟨v, hv, hpv⟩ := hxr
    obtain ⟨C, hCΓ, hCv⟩ := (hp.2.2.2 v u).mp (hpv.trans hpu.symm)
    rcases Fuchsian.axes_eq_or_disjoint_of_disjoint_circle_covers hp c.val d.val hdis
        A B hAΓ hBΓ hA hB htA htB hcovA hcovB C hCΓ with haxes | hsep
    · have himages : M.halfPlaneCover '' (hHyperbolicAxis A hA htA).carrier =
          M.halfPlaneCover '' (hHyperbolicAxis B hB htB).carrier := by
        rw [← haxes, image_image]
        exact congrArg (fun F : ℍ → X => F '' (hHyperbolicAxis B hB htB).carrier)
          (funext (LiZhongQC.s30a_p_smul hp hCΓ))
      exact heq (hq.trans (himages.trans hr.symm))
    · exact Set.disjoint_left.mp hsep ⟨v, hv, hCv⟩ hu

/-- Distinct geodesic images are disjoint when their exact full free classes
admit the supplied disjoint original embedded-circle representatives. -/
theorem OriginalClosedGeodesic.disjoint_of_disjoint_circle_representatives_of_trace_ne
    {X : Type} [TopologicalSpace X] [CompactSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q r : OriginalClosedGeodesic M)
    (c d : EssentialSimpleCircle X)
    (hc : LiZhongQC.FreelyHomotopic (circleRepresentativeLoop c.val) q.toLoop)
    (hd : LiZhongQC.FreelyHomotopic (circleRepresentativeLoop d.val) r.toLoop)
    (hdis : Disjoint (range c.val) (range d.val))
    (hne : range q.curve ≠ range r.curve) : Disjoint (range q.curve) (range r.curve) :=
  (q.trace_eq_or_disjoint_of_disjoint_circle_representatives r c d hc hd hdis).resolve_left hne

end LowDimensionalTopology.Geometry.Surfaces
