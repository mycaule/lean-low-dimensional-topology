/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ParabolicCuspPath
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicDiscPeriod

import all LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicDiscPeriod

/-! Homotope an actual parabolic circle into arbitrarily small neighborhoods of the corresponding completed cusp. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Teichmuller Mobius

open Fuchsian
variable {H : Subgroup complexMobiusGroup}

/-- Descend a loop with literally equal endpoints through the standard
positive circle traversal, preserving its entire range. -/
theorem exists_circle_descent_of_equal_endpoints {X : Type} [TopologicalSpace X]
    (p : C(I, X)) (hp : p 0 = p 1) :
    ∃ d : C(Circle, X), (∀ t : I, d (Circle.expLoop t) = p t) ∧ range d = range p := by
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let J := Icc (0 : ℝ) (0 + 1)
  let κ : J → I := fun t => ⟨t.1, by simpa only [J, zero_add] using t.2⟩
  let Q := Quot (AddCircle.EndpointIdent (1 : ℝ) 0)
  let F : C(J, X) := ⟨p ∘ κ, p.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  let ψ : C(Q, X) := ⟨Quot.lift F (by
    rintro _ _ ⟨⟩
    simpa [F, κ] using hp), continuous_quot_lift _ F.continuous⟩
  let e : Circle ≃ₜ Q :=
    (AddCircle.homeomorphCircle (T := 1) one_ne_zero).symm.trans (AddCircle.homeoIccQuot (1 : ℝ) 0)
  let d : C(Circle, X) := ψ.comp ⟨e, e.continuous⟩
  have h (t : J) : Circle.expLoop (κ t) = e.symm (Quot.mk _ t) := by
    rw [Circle.expLoop_apply]
    change Circle.exp (2 * Real.pi * (κ t : ℝ)) =
      AddCircle.homeomorphCircle (T := 1) one_ne_zero (t.1 : AddCircle (1 : ℝ))
    rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
    simp [κ]
  have ha (t : I) : d (Circle.expLoop t) = p t := by
    let u : J := ⟨t, by simpa only [J, zero_add] using t.2⟩
    change ψ (e (Circle.expLoop (κ u))) = p t
    rw [h, e.apply_symm_apply]
    rfl
  refine ⟨d, ha, subset_antisymm ?_ ?_⟩
  · rintro _ ⟨z, rfl⟩
    obtain ⟨v, rfl⟩ := e.symm.surjective z
    induction v using Quot.ind with
    | _ t => exact ⟨κ t, (ha (κ t)).symm.trans (congrArg d (h t))⟩
  · rintro _ ⟨t, rfl⟩
    exact ⟨_, ha t⟩

set_option backward.isDefEq.respectTransparency false in
/-- No simplicity or primitive-period hypothesis is needed. The same
parabolic deck element realizes the transported loop on the original quotient. -/
theorem exists_parabolic_cusp_representative (P : UnitDiscFuchsianGroup H)
    (hno : ∀ f ∈ H, f ≠ 1 → ¬ MobiusElliptic f)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hp : let := (threeBoundaryQuotientRiemannSurface P).toRiemannAtlas.toChartedSpace
      LiZhongQC.IsUniformization Γ (threeBoundaryQuotientModel P hno).halfPlaneCover)
    (c : C(Circle, MobiusDomainQuotient P.domain)) (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hAΓ : A ∈ Γ) (hpar : MobiusParabolic (realSLMobius A))
    (hcA : LiZhongQC.Covers (threeBoundaryQuotientModel P hno).halfPlaneCover A
      (circleRepresentativeLoop c)) :
    ∃ k : FuchsianCyclicConjugacyClasses P.asFuchsianDisc .parabolic,
      ∀ V ∈ 𝓝 (fuchsianCuspCompletionPoint P.asFuchsianDisc k),
        ∃ d : C(Circle, MobiusDomainQuotient P.domain), c.Homotopic d ∧
          fuchsianCuspCompletionOld P.asFuchsianDisc '' range d ⊆ V := by
  let := (threeBoundaryQuotientRiemannSurface P).toRiemannAtlas.toChartedSpace
  let M := threeBoundaryQuotientModel P hno
  have hdeck : ∀ z, M.halfPlaneCover (A • z) = M.halfPlaneCover z :=
    fun z => ((hp.2.2.2 z (A • z)).mpr ⟨A, hAΓ, rfl⟩).symm
  let f : H := ⟨_, M.cayley_conjugate_mem_group_of_deck A hdeck⟩
  have hf : MobiusParabolic f.val :=
    (mobiusParabolic_isConj (isConj_iff.mpr ⟨cayleyMobius, rfl⟩)).mp hpar
  obtain ⟨k, hk⟩ := exists_parabolic_path_in_cusp P.asFuchsianDisc f hf
  refine ⟨k, fun V hv => ?_⟩
  obtain ⟨p, he, hs⟩ := hk V hv
  let q : C(I, ℍ) := ⟨periodDiscCoordinate.symm ∘ p,
    periodDiscCoordinate.symm.continuous.comp p.continuous⟩
  have hq (t : I) : periodDiscCoordinate (q t) = p t := periodDiscCoordinate.apply_symm_apply _
  have hq1 : q 1 = A • q 0 := by
    apply periodDiscCoordinate.injective
    apply Subtype.ext
    rw [periodDiscCoordinate_smul, hq, hq]
    exact he
  let u : C(I, MobiusDomainQuotient P.domain) :=
    ⟨M.halfPlaneCover ∘ q, M.halfPlaneCover_covering.continuous.comp q.continuous⟩
  have hu : u 0 = u 1 := by
    change M.halfPlaneCover (q 0) = M.halfPlaneCover (q 1)
    rw [hq1, hdeck]
  obtain ⟨d, hd, hr⟩ := exists_circle_descent_of_equal_endpoints u hu
  refine ⟨d, (circleRepresentativeLoop_freelyHomotopic_iff c d).mp
    (LiZhongQC.s30a_fh_bwd hp hAΓ hcA q hq1 _ hd), ?_⟩
  rw [hr]
  rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
  change fuchsianCuspCompletionOld P.asFuchsianDisc
    (mobiusDomainProjection P.domain (periodDiscCoordinate (q t))) ∈ V
  rw [hq]
  exact hs t


end LowDimensionalTopology.Geometry.Surfaces
