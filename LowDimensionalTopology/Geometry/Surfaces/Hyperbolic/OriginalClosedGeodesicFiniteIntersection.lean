module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalClosedGeodesicLength
public import LowDimensionalTopology.Geometry.Fuchsian.Action.SourceHalfPlaneGroup
public import LowDimensionalTopology.Geometry.DiscreteGroups.Action.AxisTranslateLocalFiniteness

/-!
# Finite intersections of distinct original closed-geodesic images

One actual lifted hyperbolic axis has a compact core whose projection covers
the entire original closed geodesic. Only finitely many distinct translates
of the other actual axis meet this core. Distinct projected images exclude
coincident axes, so each intersection contains at most one point.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Topology UpperHalfPlane MatrixGroups Pointwise

namespace LowDimensionalTopology.Geometry.Surfaces
open LowDimensionalTopology.Geometry.Hyperbolic
  LowDimensionalTopology.Geometry.Mobius
  LowDimensionalTopology.Geometry.Fuchsian
  LowDimensionalTopology.Geometry.DiscreteGroups.Action

/-- Two actual original closed geodesics with distinct geometric images
meet in finitely many original surface points. Their given parametrizations
and complete periods are unrestricted, including proper-power traversals. -/
theorem OriginalClosedGeodesic.finite_inter_of_trace_ne
    {X : Type*} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q r : OriginalClosedGeodesic M)
    (hneq : range q.curve ≠ range r.curve) :
    (range q.curve ∩ range r.curve).Finite := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.t2Space
  obtain ⟨Γ, _hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  obtain ⟨A, hAΓ, hcovA, hA, htA⟩ := q.exists_actual_hyperbolic_cover hp
  obtain ⟨B, hBΓ, hcovB, hB, htB⟩ := r.exists_actual_hyperbolic_cover hp
  let H := Γ.map realSLMobius
  let P : HalfPlaneFuchsianGroup H := sourceHalfPlaneFuchsianGroup
    (LiZhongQC.utm_x2_isFuchsian hp)
  let : MulAction H ℍ := P.nativeAction
  let L := hHyperbolicAxis A hA htA
  let N := hHyperbolicAxis B hB htB
  have hAH : realSLMobius A ∈ H := Subgroup.mem_map.mpr ⟨A, hAΓ, rfl⟩
  have hBH : realSLMobius B ∈ H := Subgroup.mem_map.mpr ⟨B, hBΓ, rfl⟩
  have hq : range q.curve = M.halfPlaneCover '' L.carrier :=
    q.trace_eq_axis_image_of_covers hp A hAΓ hA htA hcovA
  have hr : range r.curve = M.halfPlaneCover '' N.carrier :=
    r.trace_eq_axis_image_of_covers hp B hBΓ hB htB hcovB
  have hdeck (g : H) (z : ℍ) : M.halfPlaneCover (g • z) = M.halfPlaneCover z := by
    obtain ⟨D, hD, hDg⟩ := Subgroup.mem_map.mp g.property
    rw [P.nativeAction_realSL g D hDg]
    exact LiZhongQC.s30a_p_smul hp hD z
  have hdeckImage (g : H) (S : Set ℍ) :
      M.halfPlaneCover '' ((g • · : ℍ → ℍ) '' S) = M.halfPlaneCover '' S := by
    rw [← image_comp]
    exact congrArg (fun F : ℍ → X => F '' S) (funext (hdeck g))
  obtain ⟨C, hC, hCL, _hAstable, hcover⟩ := P.hyperbolic_axis_compact_core A hAH hA htA
  have hcore : M.halfPlaneCover '' C = range q.curve := by
    rw [hq]
    apply subset_antisymm (image_mono hCL)
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨k, w, hw, hkw⟩ := hcover z hz
    refine ⟨w, hw, ?_⟩
    rw [← hkw, hdeck]
  let J : Set (Set ℍ) := {T | T ∈ translatedSubsetFamily (G := H) N.carrier ∧
    (T ∩ C).Nonempty}
  have hJ : J.Finite := P.hyperbolic_axis_translates_compact_finite B hBH hB htB C hC
  have hfinite (T : Set ℍ) (hT : T ∈ J) : (T ∩ C).Finite := by
    obtain ⟨g, rfl⟩ := hT.1
    obtain ⟨D, _hDΓ, hDg⟩ := Subgroup.mem_map.mp g.property
    let N' := N.realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ D)
    have hact : (g • · : ℍ → ℍ) = (D • · : ℍ → ℍ) :=
      funext (P.nativeAction_realSL g D hDg)
    have hN' : N'.carrier = (g • · : ℍ → ℍ) '' N.carrier := by
      rw [HalfPlaneLine.realGLMap_carrier]
      exact congrArg (fun F : ℍ → ℍ => F '' N.carrier) hact.symm
    have hNL : N' ≠ L := by
      intro he
      apply hneq
      calc
        range q.curve = M.halfPlaneCover '' L.carrier := hq
        _ = M.halfPlaneCover '' N'.carrier := by rw [he]
        _ = M.halfPlaneCover '' ((g • · : ℍ → ℍ) '' N.carrier) := by rw [hN']
        _ = M.halfPlaneCover '' N.carrier := hdeckImage g N.carrier
        _ = range r.curve := hr.symm
    apply (HalfPlaneLine.inter_subsingleton hNL).finite.subset
    rintro z ⟨hz, hzC⟩
    exact ⟨hN'.symm ▸ hz, hCL hzC⟩
  have hU : (⋃ T ∈ J, T ∩ C).Finite := hJ.biUnion hfinite
  apply (hU.image M.halfPlaneCover).subset
  rintro x ⟨hxq, hxr⟩
  have hxC : x ∈ M.halfPlaneCover '' C := hcore.symm ▸ hxq
  obtain ⟨z, hzC, hpz⟩ := hxC
  obtain ⟨w, hwN, hpw⟩ := hr ▸ hxr
  obtain ⟨D, hDΓ, hDw⟩ := (hp.2.2.2 w z).mp (hpw.trans hpz.symm)
  let d : H := ⟨realSLMobius D, Subgroup.mem_map.mpr ⟨D, hDΓ, rfl⟩⟩
  have hdz : d • w = z := (P.nativeAction_realSL d D rfl w).trans hDw
  let T : Set ℍ := (d • · : ℍ → ℍ) '' N.carrier
  have hzT : z ∈ T := ⟨w, hwN, hdz⟩
  have hTJ : T ∈ J := ⟨⟨d, rfl⟩, ⟨z, hzT, hzC⟩⟩
  refine ⟨z, ?_, hpz⟩
  exact mem_iUnion.mpr ⟨T, mem_iUnion.mpr ⟨hTJ, ⟨hzT, hzC⟩⟩⟩

end LowDimensionalTopology.Geometry.Surfaces
