module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalHyperbolicDeckGeodesic
public import LowDimensionalTopology.Geometry.Fuchsian.Action.SourceHalfPlaneGroup
public import LowDimensionalTopology.Geometry.Fuchsian.Collar.CanonicalCollarModels
public import LowDimensionalTopology.Geometry.DiscreteGroups.Elementary.DiscCyclicGroups

/-!
# Simple primitive axes on the original hyperbolic surface

The existing actual axis stabilizer is cyclic. A common boundary fixed point
and primitivity identify it with the powers of the same supplied matrix.
The actual unit-speed axis and its full translation period then project to
a single traversal on the unchanged original surface.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Topology UpperHalfPlane MatrixGroups Pointwise

namespace LowDimensionalTopology.Geometry.Fuchsian
open LowDimensionalTopology.Geometry.Hyperbolic
  LowDimensionalTopology.Geometry.Mobius
  LowDimensionalTopology.Geometry.Surfaces
  LowDimensionalTopology.Geometry.DiscreteGroups

/-- A simple primitive hyperbolic element generates its entire actual axis
stabilizer in a half-plane group without elliptics. The cyclicity and common
fixed point are the existing geometric stabilizer results. -/
theorem nativeHyperbolicAxisSphere_stabilizer_of_primitive
    {H : Subgroup complexMobiusGroup} (P : HalfPlaneFuchsianGroup H)
    (hE : IsEllipticFree H) (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hs : IsSimple H (realSLMobius A)) (hprim : IsPrimitive H (realSLMobius A)) :
    mobiusSetStabilizer H (nativeHyperbolicAxisSphere A hs.2.1) =
      Subgroup.zpowers (realSLMobius A) := by
  let K := mobiusSetStabilizer H (nativeHyperbolicAxisSphere A hs.2.1)
  let : IsCyclic K := (canonicalAxisSubset_circle P hE A hs).1
  let : CommGroup K := IsCyclic.commGroup
  have hAK : realSLMobius A ∈ K :=
    ⟨hs.1, nativeHyperbolicAxisSphere_self_image A hs.2.1⟩
  obtain ⟨w, hw⟩ := abelian_noElliptic_common_boundary_fixed K
    (fun f g => Commute.all f g) (fun f hf => hE ⟨f, hf.1⟩)
  have hwA := hprim.generates w (hw (realSLMobius A) hAK)
  apply le_antisymm
  · intro f hf
    rw [hwA, mem_mobiusBoundaryStabilizer]
    exact ⟨hf.1, hw f hf⟩
  · exact Subgroup.zpowers_le.mpr hAK

end LowDimensionalTopology.Geometry.Fuchsian

namespace LowDimensionalTopology.Geometry.Surfaces
open LowDimensionalTopology.Geometry.Hyperbolic
  LowDimensionalTopology.Geometry.Mobius
  LowDimensionalTopology.Geometry.DiscreteGroups

private theorem originalPrimitive_integer_equivariance
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (f : ℝ → ℍ)
    (hperiod : ∀ t : ℝ, f (t + 1) = A • f t) (n : ℤ) (t : ℝ) :
    A ^ n • f t = f (t + (n : ℝ)) := by
  have hstep (s : ℝ) : A • f s = f (s + 1) := (hperiod s).symm
  have hinv (s : ℝ) : A⁻¹ • f s = f (s - 1) := by
    calc
      A⁻¹ • f s = A⁻¹ • f ((s - 1) + 1) := by rw [sub_add_cancel]
      _ = A⁻¹ • (A • f (s - 1)) := by rw [hperiod]
      _ = f (s - 1) := inv_smul_smul A _
  induction n using Int.induction_on generalizing t with
  | zero => simp
  | succ n ih =>
    rw [zpow_add, zpow_one, mul_smul, hstep, ih]
    congr 1
    push_cast
    ring
  | pred n ih =>
    rw [zpow_sub, zpow_one, mul_smul, hinv, ih]
    congr 1
    push_cast
    ring

/-- The supplied simple primitive matrix produces an actual original closed
geodesic whose full period-circle map is injective. The same matrix covers
that entire original period. -/
theorem HyperbolicSurfaceModel.exists_original_simple_closed_geodesic_of_simple_primitive_deck
    {X : Type*} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hp : let := R.toRiemannAtlas.toChartedSpace
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hAΓ : A ∈ Γ)
    (hA : realSLMobius A ≠ 1) (ht : 4 < (Matrix.trace A.val) ^ 2)
    (hs : Fuchsian.IsSimple (Γ.map realSLMobius) (realSLMobius A))
    (hprim : Fuchsian.IsPrimitive (Γ.map realSLMobius) (realSLMobius A)) :
    ∃ q : OriginalClosedGeodesic M,
      LiZhongQC.Covers M.halfPlaneCover A q.toLoop ∧
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.t2Space
  let P := Fuchsian.sourceHalfPlaneFuchsianGroup (LiZhongQC.utm_x2_isFuchsian hp)
  have hE : IsEllipticFree (Γ.map realSLMobius) := by
    intro f hf
    obtain ⟨E, hEΓ, hEf⟩ := Subgroup.mem_map.mp f.property
    have hEll : MobiusElliptic (realSLMobius E) := by
      rw [hEf]
      exact hf
    have htr := (realSLMobius_elliptic_iff E hEll.1).mp hEll
    have hsmall : |E 0 0 + E 1 1| < 2 := by
      apply abs_lt_of_sq_lt_sq ?_ (by norm_num)
      simpa only [Matrix.trace_fin_two, show (2 : ℝ) ^ 2 = 4 by norm_num] using htr
    obtain ⟨τ, hτ⟩ := LiZhongQC.s27g_elliptic_fixed hsmall
    rcases LiZhongQC.s27g_actsFreely hp E hEΓ τ hτ with he | he
    · rw [he] at htr
      norm_num [Matrix.trace_fin_two] at htr
    · rw [he] at htr
      norm_num [Matrix.SpecialLinearGroup.coe_neg, Matrix.trace_fin_two] at htr
  have hstable := Fuchsian.nativeHyperbolicAxisSphere_simple_stable P hE A hs
  have hgen := Fuchsian.nativeHyperbolicAxisSphere_stabilizer_of_primitive P hE A hs hprim
  have hdeck (z : ℍ) : M.halfPlaneCover (A • z) = M.halfPlaneCover z :=
    LiZhongQC.s30a_p_smul hp hAΓ z
  obtain ⟨γ, hγ, hγaxis, hT, hperiod⟩ := exists_unitSpeed_axis_with_actual_period A hA ht
  let T := hTranslationLength (hSLIsometry A)
  let f : ℝ → ℍ := fun t => γ (T * t)
  have hfperiod (t : ℝ) : f (t + 1) = A • f t := by
    change γ (T * (t + 1)) = A • γ (T * t)
    rw [mul_add, mul_one, hperiod]
  have hfinj : Function.Injective f := by
    intro s t hst
    exact mul_left_cancel₀ hT.ne' (hγ.1.injective hst)
  have hfull : range f = (hHyperbolicAxis A hA ht).carrier := by
    rw [← hγaxis]
    apply subset_antisymm
    · rintro _ ⟨t, rfl⟩
      exact ⟨T * t, rfl⟩
    · rintro _ ⟨s, rfl⟩
      refine ⟨s / T, ?_⟩
      change γ (T * (s / T)) = γ s
      exact congrArg γ (mul_div_cancel₀ s (show T ≠ 0 from hT.ne'))
  have hmem (t : ℝ) : halfPlaneBoundaryPoint (f t) ∈
      Fuchsian.nativeHyperbolicAxisSphere A hs.2.1 :=
    ⟨f t, hfull ▸ mem_range_self t, rfl⟩
  let q : OriginalClosedGeodesic M :=
    { curve := M.halfPlaneCover ∘ f
      locallyMinimizing := by
        simpa only [zero_add, Function.comp_def, f] using
          M.original_locallyMinimizingArc_projected_affine_geodesic hγ 0 T hT
      periodic := by
        intro t
        change M.halfPlaneCover (f (t + 1)) = M.halfPlaneCover (f t)
        rw [hfperiod, hdeck] }
  have hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop := by
    refine ⟨f, (hγ.1.continuous.comp (continuous_const.mul continuous_id)).continuousOn, ?_, ?_⟩
    · intro t htI
      rw [Path.extend_apply q.toLoop.2 htI]
      rfl
    · simpa only [zero_add] using hfperiod 0
  refine ⟨q, hcov, ?_⟩
  intro a b
  refine Quotient.inductionOn₂ a b ?_
  intro s t hst
  change M.halfPlaneCover (f s) = M.halfPlaneCover (f t) at hst
  obtain ⟨C, hCΓ, hCst⟩ := (hp.2.2.2 (f s) (f t)).mp hst
  have hCH : realSLMobius C ∈ Γ.map realSLMobius :=
    Subgroup.mem_map.mpr ⟨C, hCΓ, rfl⟩
  have hmove : (realSLMobius C).val (halfPlaneBoundaryPoint (f s)) =
      halfPlaneBoundaryPoint (f t) :=
    (realSLMobius_action C (f s)).trans (congrArg halfPlaneBoundaryPoint hCst)
  have hCstab := mobiusStableSet_mem_stabilizer_of_intersection hstable _ hCH
    ⟨halfPlaneBoundaryPoint (f t), ⟨halfPlaneBoundaryPoint (f s), hmem s, hmove⟩, hmem t⟩
  rw [hgen] at hCstab
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hCstab
  have hact : A ^ n • f s = f t := by
    apply halfPlaneBoundaryPoint_injective
    calc
      halfPlaneBoundaryPoint (A ^ n • f s) =
          (realSLMobius (A ^ n)).val (halfPlaneBoundaryPoint (f s)) :=
        (realSLMobius_action (A ^ n) (f s)).symm
      _ = (realSLMobius C).val (halfPlaneBoundaryPoint (f s)) := by rw [map_zpow, hn]
      _ = halfPlaneBoundaryPoint (f t) := hmove
  have hts : t = s + (n : ℝ) := hfinj
    (hact.symm.trans (originalPrimitive_integer_equivariance A f hfperiod n s))
  have hnzero : ((n : ℝ) : AddCircle (1 : ℝ)) = 0 :=
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨n, by simp⟩
  change (s : AddCircle (1 : ℝ)) = (t : AddCircle (1 : ℝ))
  rw [hts, AddCircle.coe_add, hnzero, add_zero]

end LowDimensionalTopology.Geometry.Surfaces
