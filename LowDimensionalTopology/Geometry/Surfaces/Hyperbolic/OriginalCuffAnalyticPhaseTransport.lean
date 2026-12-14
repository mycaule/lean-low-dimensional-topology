/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNTargetIntrinsicComparison
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCuffOrientedFreeClass

/-! A genuine whole analytic comparison and the oriented full free class
transport the actual cuff trace and full BV phase. The original clocks need
not agree pointwise; the positive full-period reparametrization is derived. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic LiZhongQC

/-- Whole analytic transport of an oriented simple cuff determines its
actual trace homeomorphism, full BV length, and every ordered foot phase.
No target clock, trace, length, or phase equation is an input. -/
theorem OriginalClosedGeodesic.exists_phase_preserving_trace_homeomorph_of_analytic_comparison
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {S : RiemannSurface Y}
    {M : HyperbolicSurfaceModel R} {N : HyperbolicSurfaceModel S}
    (q : OriginalClosedGeodesic M) (r : OriginalClosedGeodesic N)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (hr : Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → Y))
    (F : X ≃ₜ Y) (hF : RiemannAnalyticMap R.toRiemannAtlas S.toRiemannAtlas F)
    (hfree : FreelyHomotopic ⟨F q.toLoop.1, q.toLoop.2.map F.continuous⟩ r.toLoop) :
    r.length = q.length ∧ ∃ T : range q.curve ≃ₜ range r.curve,
      (∀ c, (T c).val = F c.val) ∧
      ∀ c₀ c₁, originalCuffTwistPhase r hr (T c₀) (T c₁) =
        originalCuffTwistPhase q hq c₀ c₁ := by
  obtain ⟨A, hA⟩ := M.exists_analyticHomeomorph_realSL N F hF
  obtain ⟨u, hu, hpoint, hutrace, _hulength⟩ :=
    q.exists_simple_image_of_covering_isometry hq F (hSLIsometry A) hA
  have huq : FreelyHomotopic u.toLoop ⟨F q.toLoop.1, q.toLoop.2.map F.continuous⟩ :=
    s30b_fh_of_eq (fun a => hpoint a)
  have hur := s30b_fh_trans huq hfree
  have htrace : F '' range q.curve = range r.curve :=
    hutrace.symm.trans (u.trace_eq_of_freelyHomotopic_general r hur)
  let T : range q.curve ≃ₜ range r.curve :=
    (F.image (range q.curve)).trans (Homeomorph.setCongr htrace)
  refine ⟨q.length_eq_of_analytic_comparison_trace r hq hr F hF htrace, T,
    fun _ => rfl, ?_⟩
  intro c₀ c₁
  let b₀ := originalCuffMappedFoot q u F hpoint c₀
  let b₁ := originalCuffMappedFoot q u F hpoint c₁
  have htransport := (originalCuffTwistPhase_of_covering_isometry q u hq hu F
    (hSLIsometry A) hA hpoint).2 c₀ c₁
  have hphase := u.phase_eq_of_freelyHomotopic r hu hr hur b₀ b₁
  have hfoot₀ : originalCuffSameTraceFoot u r
      (u.trace_eq_of_freelyHomotopic_general r hur) b₀ = T c₀ := Subtype.ext rfl
  have hfoot₁ : originalCuffSameTraceFoot u r
      (u.trace_eq_of_freelyHomotopic_general r hur) b₁ = T c₁ := Subtype.ext rfl
  rw [hfoot₀, hfoot₁] at hphase
  exact hphase.symm.trans htransport

end LowDimensionalTopology.Geometry.Surfaces
