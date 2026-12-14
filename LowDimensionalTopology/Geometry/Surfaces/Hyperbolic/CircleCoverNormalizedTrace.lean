module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.SimpleCirclePeriodicConnector
public import LowDimensionalTopology.Geometry.Fuchsian.Action.SourceHalfPlaneGroup
public import LowDimensionalTopology.Geometry.Fuchsian.Axis.PrimitiveAxisIntersection
public import LowDimensionalTopology.Geometry.Fuchsian.Displacement.EllipticFree.EllipticFreeDisplacementBounds

/-!
# The normalized trace of a supplied full circle lift

The actual full covering witness gives a compact connector. Its cyclic
translates form the existing completed trace with endpoints zero and infinity.
The projection of every point of that trace belongs to the original circle.
No injectivity or primitivity assumption is needed for this transport.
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

/-- A supplied full circle lift yields a normalized completed trace projecting
into that same circle. Both the normalization of the actual geodesic axis and
all endpoint facts are conclusions of the original covering data. -/
theorem exists_normalized_periodic_trace_of_covers_circle
    {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [T2Space X]
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : ℍ → X}
    (hp : LiZhongQC.IsUniformization Γ p)
    (c : C(Circle, X)) (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hAΓ : A ∈ Γ) (hA : realSLMobius A ≠ 1)
    (ht : 4 < (Matrix.trace A.val) ^ 2)
    (hcov : LiZhongQC.Covers p A (circleRepresentativeLoop c)) :
    ∃ (Q : Matrix.SpecialLinearGroup (Fin 2) ℝ) (S : Set ℍ),
      (Q • · : ℍ → ℍ) '' (hHyperbolicAxis A hA ht).carrier =
        (HalfPlaneLine.vertical 0).carrier ∧
      IsClosed S ∧ IsPreconnected S ∧
      ((0 : ℂ) : ExtendedComplex) ∈ closure (halfPlaneBoundaryPoint '' S) ∧
      (∞ : ExtendedComplex) ∈ closure (halfPlaneBoundaryPoint '' S) ∧
      closure (halfPlaneBoundaryPoint '' S) ∩ complexRealAxis ⊆
        ({((0 : ℂ) : ExtendedComplex), ∞} : Set ExtendedComplex) ∧
      ∀ z ∈ S, p (Q⁻¹ • z) ∈ range c := by
  have hAH : MobiusHyperbolic (realSLMobius A) :=
    (realSLMobius_hyperbolic_iff A hA).mpr ht
  obtain ⟨Q, s, hs, hQA⟩ := realSLMobius_hyperbolic_positive_log_normal_form A hAH
  let ΓQ := LiZhongQC.conjGroup Γ Q
  let pQ := LiZhongQC.adjustProjection p Q
  have hpQ : LiZhongQC.IsUniformization ΓQ pQ :=
    LiZhongQC.adjustProjection_isUniformization hp Q
  let H := ΓQ.map realSLMobius
  let P : HalfPlaneFuchsianGroup H := sourceHalfPlaneFuchsianGroup
    (LiZhongQC.utm_x2_isFuchsian hpQ)
  let : MulAction H ℍ := P.nativeAction
  let B := Q * A * Q⁻¹
  have hBΓ : B ∈ ΓQ := LiZhongQC.s30l_mem_conjGroup.mpr ⟨A, hAΓ, rfl⟩
  have hBdil : realSLMobius B = stableAxisDilation (2 * s) :=
    hQA.trans ((realSLMobius_logDilation s).trans
      (realSLMobius_verticalDilation (Real.exp (2 * s)) (Real.exp_pos _)))
  have hfH : stableAxisDilation (2 * s) ∈ H :=
    hBdil ▸ Subgroup.mem_map.mpr ⟨B, hBΓ, rfl⟩
  let f : H := ⟨stableAxisDilation (2 * s), hfH⟩
  have hdeck (g : H) (z : ℍ) : pQ (g • z) = pQ z := by
    obtain ⟨D, hD, hDg⟩ := Subgroup.mem_map.mp g.property
    rw [P.nativeAction_realSL g D hDg]
    exact LiZhongQC.s30a_p_smul hpQ hD z
  obtain ⟨γ, hγ, hproj, hend⟩ := hcov
  let δ : ℝ → ℍ := fun t => Q • γ t
  have hδ : ContinuousOn δ (Icc 0 1) :=
    (continuous_const_smul Q).comp_continuousOn hγ
  have hδproj (t : ℝ) (htI : t ∈ Icc (0 : ℝ) 1) :
      pQ (δ t) = c (Circle.exp (2 * Real.pi * t)) := by
    change p (Q⁻¹ • (Q • γ t)) = c (Circle.exp (2 * Real.pi * t))
    rw [inv_smul_smul, hproj t htI, Path.extend_apply _ htI]
    exact (congrFun (Path.map_coe Circle.expLoop c.continuous) ⟨t, htI⟩).trans
      (congrArg c (Circle.expLoop_apply ⟨t, htI⟩))
  have hδend : δ 1 = f • δ 0 := by
    rw [P.nativeAction_realSL f B hBdil]
    change Q • γ 1 = (Q * A * Q⁻¹) • (Q • γ 0)
    rw [hend, mul_smul, mul_smul, inv_smul_smul]
  let C := δ '' Icc (0 : ℝ) 1
  let S := cyclicOrbitTrace f C
  have hCc : IsCompact C := isCompact_Icc.image_of_continuousOn hδ
  have hCp : IsPreconnected C := isPreconnected_Icc.image δ hδ
  have hzeroC : δ 0 ∈ C := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have honeC : f • δ 0 ∈ C := ⟨1, ⟨zero_le_one, le_rfl⟩, hδend⟩
  have hB : realSLMobius B ≠ 1 := hSL_nontrivial_conjugation A Q hA
  have htB : 4 < (Matrix.trace B.val) ^ 2 := by
    change 4 < (Matrix.trace (Q * A * Q⁻¹).val) ^ 2
    rwa [hSL_trace_conjugation]
  have hBaxis := dilation_hyperbolic_axis_eq_vertical B hB htB (2 * s) hBdil
  have hImageA : (Q • · : ℍ → ℍ) '' (hHyperbolicAxis A hA ht).carrier =
      (HalfPlaneLine.vertical 0).carrier := by
    rw [← hBaxis, hHyperbolicAxis_conjugation A Q hA ht,
      HalfPlaneLine.realGLMap_carrier]
    rfl
  refine ⟨Q, S, hImageA,
    P.dilation_connector_trace_isClosed (2 * s) (by positivity) hfH hCc,
    P.dilation_connector_trace_preconnected (2 * s) hfH hCp hzeroC honeC,
    P.dilation_trace_zero_mem_closure (2 * s) (by positivity) hfH ⟨δ 0, hzeroC⟩,
    P.dilation_trace_infty_mem_closure (2 * s) (by positivity) hfH ⟨δ 0, hzeroC⟩,
    ?_, ?_⟩
  · rintro z ⟨hz, hzR⟩
    exact P.dilation_connector_trace_boundary (2 * s) hfH hCc z hz hzR
  · intro z hz
    obtain ⟨n, hn⟩ := mem_iUnion.mp hz
    obtain ⟨y, hy, rfl⟩ := hn
    obtain ⟨t, htI, rfl⟩ := hy
    change pQ ((f ^ n) • δ t) ∈ range c
    rw [hdeck, hδproj t htI]
    exact mem_range_self _

end LowDimensionalTopology.Geometry.Fuchsian
