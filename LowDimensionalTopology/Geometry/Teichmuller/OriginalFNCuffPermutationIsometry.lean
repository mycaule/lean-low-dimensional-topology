/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalPantsProjectedGeodesics
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSimpleGeodesicTraceLength
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsLengthUniqueness
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsIsometricTransport
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.AnalyticHomeomorphMetricTransport
/-! Actual intrinsic full cuff lengths equal their prescribed original
global lengths. Thus a permutation among copies with the same global trace
is realized by a genuine whole analytic isometry of the intrinsic extension.
This isometry is used to transport seams; it does not assert that the
original ambient projection commutes with this permutation. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic
variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
  {M : HyperbolicSurfaceModel R.toRiemannSurface} {C : Set X}
  {globalCuff : Fin 3 → OriginalClosedGeodesic M}

theorem OriginalFNIntrinsicPants.cuff_length_eq_global
    (D : OriginalFNIntrinsicPants M C globalCuff)
    (hg : ∀ i, Function.Injective ((globalCuff i).periodic.lift : AddCircle (1 : ℝ) → X))
    (i : Fin 3) : (D.cuff i).length = (globalCuff i).length := by
  obtain ⟨S, hS⟩ := D.exists_projection_realSL
  obtain ⟨q, _hq, hsimple, htrace, _hprefix, hlen⟩ := D.projected_cuff_as_original_geodesic S hS i
  exact hlen.symm.trans (q.length_eq_of_simple_trace_eq (globalCuff i) hsimple (hg i) htrace)

set_option backward.isDefEq.respectTransparency false in
theorem OriginalFNIntrinsicPants.exists_cuff_permutation_isometry
    (D : OriginalFNIntrinsicPants M C globalCuff)
    (hg : ∀ i, Function.Injective ((globalCuff i).periodic.lift : AddCircle (1 : ℝ) → X))
    (perm : Equiv.Perm (Fin 3))
    (hperm : ∀ i, range (globalCuff (perm i)).curve = range (globalCuff i).curve) :
    ∃ (F : D.Extension ≃ₜ D.Extension) (A : Matrix.SpecialLinearGroup (Fin 2) ℝ),
      RiemannAnalyticMap D.riemannSurface.toRiemannAtlas D.riemannSurface.toRiemannAtlas F ∧
      F '' D.kernel = D.kernel ∧ F '' closure D.kernel = closure D.kernel ∧
      (∀ i, F '' range (D.cuff i).curve = range (D.cuff (perm i)).curve) ∧
      (∀ u, D.model.halfPlaneCover (A • u) = F (D.model.halfPlaneCover u)) ∧
      ∀ x y, D.model.distance (F x) (F y) = D.model.distance x y := by
  let N := pantsNielsenExtensionModel M C D.seed
  obtain ⟨S, hS, _hSproj⟩ := D.exists_canonical_projection_realSL
  have hb (i : Fin 3) : ∃ b : OriginalClosedGeodesic N,
      Function.Injective (b.periodic.lift : AddCircle (1 : ℝ) → D.Extension) ∧
      range b.curve = range (D.cuff i).curve ∧ b.length = (D.cuff i).length := by
    obtain ⟨b, hsimple, _hpoint, htrace, hlen⟩ :=
      (D.cuff i).exists_simple_image_of_covering_isometry (D.simple i)
        (Homeomorph.refl D.Extension) (hSLIsometry S) hS
    exact ⟨b, hsimple, by simpa using htrace, hlen⟩
  choose b hb using hb
  have hlen (i : Fin 3) : (b i).length = (b (perm i)).length := by
    calc
      (b i).length = (D.cuff i).length := (hb i).2.2
      _ = (globalCuff i).length := D.cuff_length_eq_global hg i
      _ = (globalCuff (perm i)).length :=
        (globalCuff i).length_eq_of_simple_trace_eq (globalCuff (perm i))
          (hg i) (hg (perm i)) (hperm i).symm
      _ = (D.cuff (perm i)).length := (D.cuff_length_eq_global hg (perm i)).symm
      _ = (b (perm i)).length := (hb (perm i)).2.2.symm
  have hKall : range (fun i => range (D.cuff (perm i)).curve) =
      {T | ∃ x ∈ frontier D.kernel, connectedComponentIn (frontier D.kernel) x = T} := by
    rw [← D.frontier_census]
    ext V
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨perm i, rfl⟩
    · rintro ⟨i, rfl⟩
      refine ⟨perm.symm i, ?_⟩
      change range (D.cuff (perm (perm.symm i))).curve = range (D.cuff i).curve
      rw [perm.apply_symm_apply]
  obtain ⟨_hconf, F, hFana, hFK, hFcuff⟩ :=
    originalPants_equivalence_of_intrinsic_cuff_lengths_proved M M C C D.pants D.pants
      D.seed D.seed (fun i => range (D.cuff i).curve) (fun i => range (D.cuff (perm i)).curve)
      D.distinct (D.distinct.comp perm.injective) D.frontier_census hKall
      ⟨b, fun i => b (perm i), fun i => ⟨(hb i).1, (hb i).2.1⟩,
        fun i => ⟨(hb (perm i)).1, (hb (perm i)).2.1⟩, hlen⟩
  obtain ⟨A, hA⟩ := D.model.exists_analyticHomeomorph_realSL D.model F hFana
  refine ⟨F, A, hFana, hFK, ?_, hFcuff, hA, ?_⟩
  · rw [F.image_closure, hFK]
  · exact D.model.analyticHomeomorph_distance D.model F hFana

end LowDimensionalTopology.Geometry.Teichmuller
