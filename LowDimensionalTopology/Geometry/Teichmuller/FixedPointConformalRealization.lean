/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeComplexMinimizers
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.AnalyticAutomorphismGroup
public import LowDimensionalTopology.Geometry.Teichmuller.SourceQCModularAction
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! A common fixed point of the original QC modular action gives a coherent
faithful action by actual analytic automorphisms. Coherence comes from
uniqueness within a free homotopy class, rather than arbitrary choices of
periodic representatives. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC

universe u

/-- Higher-genus analytic automorphisms in the same free homotopy class
are equal as actual homeomorphisms. -/
theorem analyticAutomorphism_eq_of_homotopic
    {X : Type u} [TopologicalSpace X] (S : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hS : S.HasGenus g)
    (f k : S.toRiemannAtlas.analyticAutomorphismSubgroup)
    (hh : ContinuousMap.Homotopic (ContinuousMap.ofClass f.val)
      (ContinuousMap.ofClass k.val)) : f = k := by
  let := S.toRiemannAtlas.toChartedSpace
  let := S.toRiemannAtlas.isManifold
  let := S.t2Space
  let := S.connectedSpace
  let := S.compactSpace
  have hf := (analyticHomeomorph_iff_sourceBiholomorphic _ _ f.val).mp f.property
  have hk := (analyticHomeomorph_iff_sourceBiholomorphic _ _ k.val).mp k.property
  have hcomp : IsBiholomorphic (f.val.trans k.val.symm : X ≃ₜ X) :=
    hk.homeomorph_symm.comp hf
  have hc := (ContinuousMap.Homotopic.refl
    (ContinuousMap.ofClass k.val.symm)).comp hh
  have he : (ContinuousMap.ofClass k.val.symm).comp (ContinuousMap.ofClass k.val) =
      ContinuousMap.id X := by
    ext x
    exact k.val.symm_apply_apply x
  rw [he] at hc
  have hid := thm23_1_cor hg (S.hasSourceGenus hS) (f.val.trans k.val.symm) hcomp hc
  apply Subtype.ext
  apply Homeomorph.ext
  intro x
  have hx : k.val.symm (f.val x) = x := congrFun hid x
  exact (k.val.apply_symm_apply (f.val x)).symm.trans (congrArg k.val hx)

namespace NativeMinimizers

variable {X : Type u} [TopologicalSpace X] {R : ClosedRiemannSurface X}

/-- A modular map fixing the actual marked point has a conformal
representative on that same identity-marked complex structure. -/
theorem exists_analytic_representative_of_fixes_point
    (σ : PositiveComplexStructure R) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isManifold
    ∀ f : SourceQCModular.Aut X, SourceQCModular.mk f • σ.point = σ.point →
      ∃ a : σ.surface.toRiemannAtlas.analyticAutomorphismSubgroup,
        ContinuousMap.Homotopic (ContinuousMap.ofClass a.val)
          (SourceQCModular.continuousMap f) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  dsimp only
  intro f hfix
  change (Quot.mk _ (SourceReferenceChange.marked f.val f.property σ.marked.toSource) :
    TeichSpace X) = Quot.mk _ σ.marked.toSource at hfix
  obtain ⟨a, ha, hh⟩ := s29_m_equiv_of_eq hfix
  have han : RiemannAnalyticMap σ.surface.toRiemannAtlas σ.surface.toRiemannAtlas a :=
    (analyticHomeomorph_iff_sourceBiholomorphic _ _ a).mpr ha
  have hc := hh.comp (ContinuousMap.Homotopic.refl (SourceQCModular.continuousMap f))
  have he₀ : (((SourceReferenceChange.marked f.val f.property σ.marked.toSource).marking.trans a :
      X ≃ₜ X) : C(X, X)).comp (SourceQCModular.continuousMap f) =
        ContinuousMap.ofClass a := by
    ext x
    change a (σ.identity.toHomeomorph (f.val.symm (f.val x))) = a x
    rw [σ.identity_map]
    exact congrArg a (f.val.symm_apply_apply x)
  have he₁ : (ContinuousMap.ofClass (σ.marked.toSource.marking : X ≃ₜ X)).comp
      (SourceQCModular.continuousMap f) = SourceQCModular.continuousMap f := by
    ext x
    change σ.identity.toHomeomorph (f.val x) = f.val x
    rw [σ.identity_map]
    rfl
  have hc' : ContinuousMap.Homotopic
      ((((SourceReferenceChange.marked f.val f.property σ.marked.toSource).marking.trans a :
        X ≃ₜ X) : C(X, X)).comp (SourceQCModular.continuousMap f))
      ((ContinuousMap.ofClass (σ.marked.toSource.marking : X ≃ₜ X)).comp
        (SourceQCModular.continuousMap f)) := hc
  rw [he₀, he₁] at hc'
  exact ⟨⟨a, han⟩, hc'⟩

/-- Every subgroup fixing a common original Teichmuller point has a
faithful conformal realization with the required marking homotopies.
No finiteness or cyclicity is needed for this implication. -/
theorem faithful_conformalRealization_of_commonFixedPoint
    (R : ClosedRiemannSurface X) {g : ℕ} (hg : 1 < g) (hR : R.HasGenus g) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isManifold
    ∀ (C : Subgroup (SourceQCModular.ModularGroup X)) (p : TeichSpace X),
      (∀ c : C, c.val • p = p) →
      ∃ (M : MarkedRiemannSurface.{u, u} R)
        (ρ : C →* M.surface.toRiemannAtlas.analyticAutomorphismSubgroup),
        Function.Injective ρ ∧ ∀ (c : C) (f : SourceQCModular.Aut X),
          SourceQCModular.mk f = c.val →
          ContinuousMap.Homotopic ((ContinuousMap.ofClass (ρ c).val).comp M.markingMap)
            (M.markingMap.comp (SourceQCModular.continuousMap f)) := by
  classical
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  dsimp only
  intro C p hp
  obtain ⟨σ, hσ⟩ := PositiveComplexStructure.point_surjective (R := R) hg hR p
  have hex (c : C) : ∃ f : SourceQCModular.Aut X, SourceQCModular.mk f = c.val :=
    QuotientGroup.mk'_surjective (SourceQCModular.homotopyIdentitySubgroup X) c.val
  choose f hf using hex
  have hexan (c : C) : ∃ a : σ.surface.toRiemannAtlas.analyticAutomorphismSubgroup,
      ContinuousMap.Homotopic (ContinuousMap.ofClass a.val)
        (SourceQCModular.continuousMap (f c)) := by
    apply exists_analytic_representative_of_fixes_point σ (f c)
    rw [hf c, hσ]
    exact hp c
  choose a ha using hexan
  have hhom (c : C) (k : SourceQCModular.Aut X) (hk : SourceQCModular.mk k = c.val) :
      ContinuousMap.Homotopic (ContinuousMap.ofClass (a c).val)
        (SourceQCModular.continuousMap k) :=
    (ha c).trans ((SourceQCModular.mk_eq_mk_iff_homotopic (f c) k).mp ((hf c).trans hk.symm))
  have haone : a 1 = 1 := by
    apply analyticAutomorphism_eq_of_homotopic σ.surface hg hR
    exact hhom 1 1 rfl
  have hamul (c d : C) : a (c * d) = a c * a d := by
    apply analyticAutomorphism_eq_of_homotopic σ.surface hg hR
    have hh := hhom (c * d) (f c * f d) (by
      change (QuotientGroup.mk' (SourceQCModular.homotopyIdentitySubgroup X))
        (f c * f d) = c.val * d.val
      rw [map_mul]
      exact congrArg₂ (· * ·) (hf c) (hf d))
    exact hh.trans ((ha c).comp (ha d)).symm
  let ρ : C →* σ.surface.toRiemannAtlas.analyticAutomorphismSubgroup :=
    { toFun := a
      map_one' := haone
      map_mul' := hamul }
  have hρinj : Function.Injective ρ := by
    intro c d hcd
    have hcont : ContinuousMap.ofClass (a c).val = ContinuousMap.ofClass (a d).val :=
      congrArg (fun k : σ.surface.toRiemannAtlas.analyticAutomorphismSubgroup =>
        ContinuousMap.ofClass k.val) hcd
    have hfh : ContinuousMap.Homotopic (SourceQCModular.continuousMap (f c))
        (SourceQCModular.continuousMap (f d)) := by
      have hc := ha c
      rw [hcont] at hc
      exact hc.symm.trans (ha d)
    apply Subtype.ext
    exact (hf c).symm.trans
      (((SourceQCModular.mk_eq_mk_iff_homotopic (f c) (f d)).mpr hfh).trans (hf d))
  refine ⟨σ.marked, ρ, hρinj, ?_⟩
  intro c k hk
  change ContinuousMap.Homotopic
    ((ContinuousMap.ofClass (a c).val).comp (ContinuousMap.ofClass σ.identity.toHomeomorph))
    ((ContinuousMap.ofClass σ.identity.toHomeomorph).comp (SourceQCModular.continuousMap k))
  rw [σ.identity_map]
  change ContinuousMap.Homotopic (ContinuousMap.ofClass (a c).val)
    (SourceQCModular.continuousMap k)
  exact hhom c k hk

end NativeMinimizers
end LowDimensionalTopology.Geometry.Teichmuller
