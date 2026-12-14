/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNIntrinsicShortestSeamTransport
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNCuffPermutationIsometry

/-! Genuine whole intrinsic analytic comparisons preserving the actual
cuff labels preserve full BV lengths and identify target selected shortest
feet. These conclusions are derived, rather than supplied as certificates. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

/-- Matching actual simple cuff traces under a whole analytic comparison
preserves their full BV lengths, with arbitrary original clocks. -/
theorem OriginalClosedGeodesic.length_eq_of_analytic_comparison_trace
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {S : RiemannSurface Y}
    {M : HyperbolicSurfaceModel R} {N : HyperbolicSurfaceModel S}
    (q : OriginalClosedGeodesic M) (r : OriginalClosedGeodesic N)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (hr : Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → Y))
    (F : X ≃ₜ Y) (hF : RiemannAnalyticMap R.toRiemannAtlas S.toRiemannAtlas F)
    (htrace : F '' range q.curve = range r.curve) : r.length = q.length := by
  obtain ⟨A, hA⟩ := M.exists_analyticHomeomorph_realSL N F hF
  obtain ⟨u, hu, _hcurve, hutrace, hulength⟩ :=
    q.exists_simple_image_of_covering_isometry hq F (hSLIsometry A) hA
  exact (u.length_eq_of_simple_trace_eq r hu hr (hutrace.trans htrace)).symm.trans hulength

end LowDimensionalTopology.Geometry.Surfaces

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic

/-- A whole analytic comparison matching actual intrinsic cuff labels
preserves the prescribed original global full BV cuff lengths as well. -/
theorem OriginalFNIntrinsicPants.global_cuff_length_eq_of_analytic_comparison
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : ClosedRiemannSurface X} {S : ClosedRiemannSurface Y}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {N : HyperbolicSurfaceModel S.toRiemannSurface}
    {C : Set X} {U : Set Y}
    {cuffM : Fin 3 → OriginalClosedGeodesic M} {cuffN : Fin 3 → OriginalClosedGeodesic N}
    (D : OriginalFNIntrinsicPants M C cuffM) (E : OriginalFNIntrinsicPants N U cuffN)
    (hsimpleM : ∀ i, Function.Injective ((cuffM i).periodic.lift : AddCircle (1 : ℝ) → X))
    (hsimpleN : ∀ i, Function.Injective ((cuffN i).periodic.lift : AddCircle (1 : ℝ) → Y))
    (F : D.Extension ≃ₜ E.Extension)
    (hF : RiemannAnalyticMap D.riemannSurface.toRiemannAtlas E.riemannSurface.toRiemannAtlas F)
    (hlabel : ∀ i, F '' range (D.cuff i).curve = range (E.cuff i).curve)
    (i : Fin 3) : (cuffN i).length = (cuffM i).length := by
  calc
    (cuffN i).length = (E.cuff i).length := (E.cuff_length_eq_global hsimpleN i).symm
    _ = (D.cuff i).length := (D.cuff i).length_eq_of_analytic_comparison_trace
      (E.cuff i) (D.simple i) (E.simple i) F hF (hlabel i)
    _ = (cuffM i).length := D.cuff_length_eq_global hsimpleM i

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : ClosedRiemannSurface X} {S : ClosedRiemannSurface Y}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {N : HyperbolicSurfaceModel S.toRiemannSurface}
    {g : ℕ} {inc : OriginalFNCuffIncidence g}

/-- Genuine whole analytic comparisons between the two prescribed pants
families, matching every actual cuff label, determine all original global
cuff lengths without any length or parameter-matching premise. -/
theorem OriginalFNRealization.cuff_lengths_eq_of_intrinsic_analytic_comparisons
    (D : OriginalFNRealization M inc) (E : OriginalFNRealization N inc)
    (F : ∀ a, (D.pants a).Extension ≃ₜ (E.pants a).Extension)
    (hF : ∀ a, RiemannAnalyticMap (D.pants a).riemannSurface.toRiemannAtlas
      (E.pants a).riemannSurface.toRiemannAtlas (F a))
    (hlabel : ∀ a i, F a '' range ((D.pants a).cuff i).curve = range ((E.pants a).cuff i).curve)
    (j : Fin (3 * g - 3)) : (E.cuff j).length = (D.cuff j).length := by
  let k := inc.copy (j, 0)
  have hh := (D.pants k.1).global_cuff_length_eq_of_analytic_comparison (E.pants k.1)
    (fun i => D.simple (inc.copy.symm (k.1, i)).1)
    (fun i => E.simple (inc.copy.symm (k.1, i)).1) (F k.1) (hF k.1) (hlabel k.1) k.2
  simpa only [k, Prod.eta, Equiv.symm_apply_apply] using hh

/-- A whole intrinsic analytic comparison preserving the kernel and the
ordered cuff labels transports the actually selected shortest seam foot.
No target-foot equation is assumed. -/
theorem OriginalFNRealization.foot_value_eq_of_intrinsic_analytic_comparisons
    (D : OriginalFNRealization M inc) (E : OriginalFNRealization N inc)
    (F : ∀ a, (D.pants a).Extension ≃ₜ (E.pants a).Extension)
    (hF : ∀ a, RiemannAnalyticMap (D.pants a).riemannSurface.toRiemannAtlas
      (E.pants a).riemannSurface.toRiemannAtlas (F a))
    (hK : ∀ a, F a '' (D.pants a).kernel = (E.pants a).kernel)
    (hlabel : ∀ a i, F a '' range ((D.pants a).cuff i).curve = range ((E.pants a).cuff i).curve)
    (s : Fin (3 * g - 3) × Fin 2) :
    (E.foot s).val = (E.pants (inc.copy s).1).projection
      (F (inc.copy s).1 ((D.seam s).curve 0)) := by
  let a := (inc.copy s).1
  have hends := (D.pants a).shortest_c1_seam_endpoints_eq_of_analytic_comparison
    (E.pants a) (F a) (hF a) (hK a) (hlabel a)
    (inc.copy s).2 (inc.other s) (inc.other_ne s).symm
    (D.seam s) (E.seam s) (D.seam_start s) (D.seam_end s) (E.seam_start s) (E.seam_end s)
    (D.seam_minimal s) (E.seam_minimal s)
  exact (congrArg (E.pants a).projection hends.1).symm

/-- The actual target phase is computed at the images of the original
selected feet through these genuine whole intrinsic comparisons. Both
copies remain separately labelled even when they share one pants piece. -/
theorem OriginalFNRealization.exists_target_phase_feet_of_intrinsic_analytic_comparisons
    (D : OriginalFNRealization M inc) (E : OriginalFNRealization N inc)
    (F : ∀ a, (D.pants a).Extension ≃ₜ (E.pants a).Extension)
    (hF : ∀ a, RiemannAnalyticMap (D.pants a).riemannSurface.toRiemannAtlas
      (E.pants a).riemannSurface.toRiemannAtlas (F a))
    (hK : ∀ a, F a '' (D.pants a).kernel = (E.pants a).kernel)
    (hlabel : ∀ a i, F a '' range ((D.pants a).cuff i).curve = range ((E.pants a).cuff i).curve)
    (j : Fin (3 * g - 3)) :
    ∃ c : Fin 2 → range (E.cuff j).curve,
      (∀ b, (c b).val = (E.pants (inc.copy (j, b)).1).projection
        (F (inc.copy (j, b)).1 ((D.seam (j, b)).curve 0))) ∧
      originalCuffTwistPhase (E.cuff j) (E.simple j) (c 0) (c 1) = E.phase j := by
  refine ⟨fun b => E.foot (j, b), ?_, rfl⟩
  intro b
  exact D.foot_value_eq_of_intrinsic_analytic_comparisons E F hF hK hlabel (j, b)

end LowDimensionalTopology.Geometry.Teichmuller
