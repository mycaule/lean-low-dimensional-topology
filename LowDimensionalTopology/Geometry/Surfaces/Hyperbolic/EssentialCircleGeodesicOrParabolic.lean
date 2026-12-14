module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNoncompactGeodesicCircle
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.SimpleClosedGeodesicRepresentatives
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalDilationCover
public import LowDimensionalTopology.Geometry.Fuchsian.Dirichlet.Boundary.DirichletBoundaryEndpoints

/-! Every actual essential embedded circle has either parabolic holonomy
or an actual single-traversal simple geodesic in the same free class. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius Fuchsian Teichmuller

/-- The alternative retains the original circle, the original covering,
and the original oriented free class on a possibly noncompact quotient. -/
theorem essential_circle_parabolic_or_simple_geodesic
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hp : let := R.toRiemannAtlas.toChartedSpace
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (c : EssentialSimpleCircle X) :
    (∃ A : Matrix.SpecialLinearGroup (Fin 2) ℝ, A ∈ Γ ∧
      MobiusParabolic (realSLMobius A) ∧
      LiZhongQC.Covers M.halfPlaneCover A (circleRepresentativeLoop c.val)) ∨
      ∃ q : OriginalClosedGeodesic M,
        Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧
        LiZhongQC.FreelyHomotopic (circleRepresentativeLoop c.val) q.toLoop := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.t2Space
  obtain ⟨A, hAΓ, hcov⟩ := LiZhongQC.s30a_exists_covers hp (circleRepresentativeLoop c.val)
  have hA : realSLMobius A ≠ 1 := fun h => essentialSimpleCircle_loop_not_null c
    ((isNullHomotopicLoop_iff_cover_eq_one hp hAΓ hcov).mpr h)
  let f := cayleyMobius * realSLMobius A * cayleyMobius⁻¹
  have hf : f ∈ M.group := M.cayley_conjugate_mem_group_of_deck A
    (fun z => LiZhongQC.s30a_p_smul hp hAΓ z)
  have hfn : f ≠ 1 := by
    intro h
    apply hA
    have he := congrArg (fun g => cayleyMobius⁻¹ * g * cayleyMobius) h
    simpa only [f, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left, inv_mul_cancel, mul_one, one_mul] using he
  rcases mobius_nonidentity_type_trichotomy f hfn with hpar | hlox | hell
  · left
    refine ⟨A, hAΓ, ?_, hcov⟩
    exact (mobiusParabolic_isConj (isConj_iff.mpr ⟨cayleyMobius, rfl⟩)).mpr hpar
  · right
    let D := originalHyperbolicDiscGroup M
    have hh : MobiusHyperbolic f := D.asFuchsianDisc.loxodromic_hyperbolic ⟨f, hf⟩ hlox
    have hAh : MobiusHyperbolic (realSLMobius A) :=
      (mobiusHyperbolic_isConj (isConj_iff.mpr ⟨cayleyMobius, rfl⟩)).mpr hh
    have ht := (realSLMobius_hyperbolic_iff A hA).mp hAh
    obtain ⟨q, hqcov, hq⟩ := M.exists_original_simple_closed_geodesic_of_simple_primitive_deck
      hp A hAΓ hA ht
      (isSimple_of_covers_embeddedCircle hp c.val c.property.1 A hAΓ hA ht hcov)
      (isPrimitive_of_covers_embeddedCircle hp c.val c.property.1 A hAΓ hA ht hcov)
    exact ⟨q, hq, LiZhongQC.s30a_fh_of_conj hp hAΓ Γ.one_mem
      (κ := 1) (fun _ => by simp) hcov hqcov⟩
  · exact (M.no_elliptic f hf hfn hell).elim

end LowDimensionalTopology.Geometry.Surfaces
