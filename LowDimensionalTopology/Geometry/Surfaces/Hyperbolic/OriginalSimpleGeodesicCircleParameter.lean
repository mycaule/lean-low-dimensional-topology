module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSimpleGeodesicCircle

/-! Exact full-period circle parameters for actual simple closed geodesics. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped unitInterval

namespace LowDimensionalTopology.Geometry.Surfaces
open LowDimensionalTopology.Geometry.Teichmuller

/-- The actual circle retains the given real clock at every real parameter,
in addition to its image and original free class. -/
theorem OriginalClosedGeodesic.exists_essentialSimpleCircle_parameter
    {X : Type} [TopologicalSpace X] [CompactSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X)) :
    ∃ c : EssentialSimpleCircle X,
      (∀ t : ℝ, c.val (Circle.exp (2 * Real.pi * t)) = q.curve t) ∧
      range c.val = range q.curve ∧
        LiZhongQC.FreelyHomotopic (circleRepresentativeLoop c.val) q.toLoop := by
  let e : AddCircle (1 : ℝ) ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  have hcont : Continuous (q.periodic.lift : AddCircle (1 : ℝ) → X) :=
    continuous_coinduced_dom.2 q.continuous
  let c : C(Circle, X) :=
    ⟨fun z => q.periodic.lift (e.symm z), hcont.comp e.symm.continuous⟩
  have hexp (t : ℝ) : e (t : AddCircle (1 : ℝ)) = Circle.exp (2 * Real.pi * t) := by
    dsimp only [e]
    rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
    simp only [div_one]
  have hparam (t : ℝ) : c (Circle.exp (2 * Real.pi * t)) = q.curve t := by
    change q.periodic.lift (e.symm (Circle.exp (2 * Real.pi * t))) = q.curve t
    simpa only [← hexp t, e.symm_apply_apply] using q.periodic.lift_coe t
  have hfree : LiZhongQC.FreelyHomotopic (circleRepresentativeLoop c) q.toLoop := by
    apply LiZhongQC.s30b_fh_of_eq
    intro t
    change c (Circle.expLoop t) = q.curve (t : ℝ)
    rw [Circle.expLoop_apply]
    exact hparam (t : ℝ)
  have hrange : range c = range q.curve := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨t, ht⟩ := Circle.exp_surjective z
      refine ⟨t / (2 * Real.pi), ?_⟩
      rw [← hparam, mul_div_cancel₀ t (by positivity : (2 * Real.pi : ℝ) ≠ 0), ht]
    · rintro ⟨t, rfl⟩
      exact ⟨Circle.exp (2 * Real.pi * t), hparam t⟩
  have hnon : ¬ c.Nullhomotopic := by
    intro hc
    obtain ⟨x, hx⟩ := circleRepresentativeLoop_null_of_null hc
    exact q.not_isNullHomotopicLoop
      ⟨x, LiZhongQC.s30b_fh_trans (LiZhongQC.s30b_fh_symm hfree) hx⟩
  exact ⟨⟨c, hq.comp e.symm.injective, hnon⟩, hparam, hrange, hfree⟩

end LowDimensionalTopology.Geometry.Surfaces
