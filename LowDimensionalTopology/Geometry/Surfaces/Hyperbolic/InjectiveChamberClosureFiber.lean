module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedPantsTwoNativeSides
public import Mathlib.Data.Set.Card

/-! Closure fibres inject into the genuine adjacent native chambers. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

/-- If the actual covering is injective on a chamber, each distinct point
of a closure fibre gives a distinct native chamber adjacent to any chosen
lift of that fibre. Equality on the open chamber extends to its closure. -/
theorem HyperbolicSurfaceModel.encard_closure_fiber_le_adjacent
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (Z : Set X) (z : M.halfPlaneCover ⁻¹' Zᶜ)
    (hinj : InjOn M.halfPlaneCover
      (connectedComponentIn (M.halfPlaneCover ⁻¹' Zᶜ) z.val)) (u : ℍ) :
    (closure (connectedComponentIn (M.halfPlaneCover ⁻¹' Zᶜ) z.val) ∩
      M.halfPlaneCover ⁻¹' {M.halfPlaneCover u}).encard ≤
      (nativeCutAdjacentComponents (M.halfPlaneCover ⁻¹' Z) u).encard := by
  classical
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  let V := M.halfPlaneCover ⁻¹' Zᶜ
  let U := connectedComponentIn V z.val
  let B := closure U ∩ M.halfPlaneCover ⁻¹' {M.halfPlaneCover u}
  have hdeck (v : B) : ∃ g ∈ Γ, g • u = v.val :=
    (hp.2.2.2 u v.val).mp v.property.2.symm
  choose g hg hgu using hdeck
  let G (v : B) := (hSLIsometry (g v)).toHomeomorph
  have hproject (v : B) (a : ℍ) : M.halfPlaneCover (G v a) = M.halfPlaneCover a :=
    (hΓ (g v)).mp (hg v) a
  have hprojectInv (v : B) (a : ℍ) :
      M.halfPlaneCover ((G v).symm a) = M.halfPlaneCover a := by
    simpa only [(G v).apply_symm_apply] using (hproject v ((G v).symm a)).symm
  have hpre (v : B) : (G v).symm '' V = V := by
    apply subset_antisymm
    · rintro _ ⟨a, ha, rfl⟩
      change M.halfPlaneCover ((G v).symm a) ∈ Zᶜ
      rwa [hprojectInv]
    · intro a ha
      refine ⟨G v a, ?_, (G v).symm_apply_apply a⟩
      change M.halfPlaneCover (G v a) ∈ Zᶜ
      rwa [hproject]
  let D (v : B) : Set ℍ := (G v).symm '' U
  have hDcomponent (v : B) :
      D v = connectedComponentIn V ((G v).symm z.val) := by
    change (G v).symm '' connectedComponentIn V z.val = _
    rw [(G v).symm.image_connectedComponentIn z.property, hpre]
  have huD (v : B) : u ∈ closure (D v) := by
    rw [show D v = (G v).symm '' U from rfl, ← (G v).symm.image_closure]
    refine ⟨v.val, v.property.1, ?_⟩
    have he : G v u = v.val := hgu v
    rw [← he, (G v).symm_apply_apply]
  have hDadj (v : B) : D v ∈ nativeCutAdjacentComponents (M.halfPlaneCover ⁻¹' Z) u := by
    refine ⟨(G v).symm z.val, ?_, (hDcomponent v).symm, huD v⟩
    change M.halfPlaneCover ((G v).symm z.val) ∈ Zᶜ
    rw [hprojectInv]
    exact z.property
  have hDinj : Function.Injective D := by
    intro v w hvw
    have htoU (v : B) {a : ℍ} (ha : a ∈ D v) : G v a ∈ U := by
      obtain ⟨b, hb, rfl⟩ := ha
      simpa only [(G v).apply_symm_apply] using hb
    have heq : EqOn (G v) (G w) (D v) := by
      intro a ha
      apply hinj (htoU v ha) (htoU w (hvw ▸ ha))
      rw [hproject, hproject]
    have he := heq.closure (G v).continuous (G w).continuous (huD v)
    apply Subtype.ext
    exact (hgu v).symm.trans (he.trans (hgu w))
  have hcard := Set.encard_mono (show range D ⊆
      nativeCutAdjacentComponents (M.halfPlaneCover ⁻¹' Z) u from
        by rintro C ⟨v, rfl⟩; exact hDadj v)
  rw [hDinj.encard_range, ENat.card_coe_set_eq] at hcard
  exact hcard

end LowDimensionalTopology.Geometry.Surfaces
