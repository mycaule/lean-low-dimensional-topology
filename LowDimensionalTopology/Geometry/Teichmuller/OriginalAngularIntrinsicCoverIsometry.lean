/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularConvexLift
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalPantsProjectedCuffPeriods
public import LowDimensionalTopology.Geometry.Hyperbolic.Isometry.Displacement.DisplacementFunctions

/-! Lift an actual ambient covering isometry into the prescribed target
pants' own native model. The original projection frame and covering-lift
uniqueness determine a single positive matrix on the entire convex source
region, then continuity retains the same square on its whole closure. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

/-- The specified target's own native projection admits the same actual
isometry square on the full closed source region. Its continuous lift and
deck adjustment are constructed using the original covering, not assumed. -/
theorem exists_intrinsic_realSL_closed_square_of_ambient_square
    {Y : Type} [TopologicalSpace Y] {R : ClosedRiemannSurface Y}
    {N : HyperbolicSurfaceModel R.toRiemannSurface} {C : Set Y}
    {cuff : Fin 3 → OriginalClosedGeodesic N}
    (P : OriginalFNIntrinsicPants N C cuff)
    {U : Set ℍ} (ho : IsOpen U) (hc : HConvex U) (hn : U.Nonempty)
    (f : ℍ → P.Extension) (hf : ContinuousOn f (closure U))
    (A : Deck)
    (hambient : ∀ z ∈ U, N.halfPlaneCover (A • z) = P.projection (f z)) :
    ∃ B : Deck, ∀ z ∈ closure U, P.model.halfPlaneCover (B • z) = f z := by
  let := R.toRiemannAtlas.toChartedSpace
  let := P.riemannSurface.t2Space
  let : PreconnectedSpace U := Subtype.preconnectedSpace hc.isPreconnected
  obtain ⟨G, hG, hcover⟩ := exists_native_cover_lift_on_hConvex P.model ho hc hn f
    (hf.mono subset_closure)
  obtain ⟨S, hS⟩ := P.exists_projection_realSL
  obtain ⟨Γ, hΓ, hp⟩ := N.exists_halfPlaneCover_uniformization
  let a : U := ⟨hn.choose, hn.choose_spec⟩
  have hcomp (z : U) : N.halfPlaneCover (S • G z) = N.halfPlaneCover (A • z) := by
    rw [← hS, hcover z z.property]
    exact (hambient z z.property).symm
  obtain ⟨D, hD, hDa⟩ := (hp.2.2.2 (A • a.val) (S • G a)).mp (hcomp a).symm
  let g₁ : C(U, ℍ) := ⟨fun z => S • G z,
    (hSLIsometry S).continuous.comp (continuousOn_iff_continuous_domRestrict.mp hG)⟩
  let g₂ : C(U, ℍ) := ⟨fun z => (D * A) • z.val,
    (hSLIsometry (D * A)).continuous.comp continuous_subtype_val⟩
  have he : (g₁ : U → ℍ) = g₂ := by
    apply N.halfPlaneCover_covering.eq_of_comp_eq g₁.continuous g₂.continuous ?_ a ?_
    · funext z
      change N.halfPlaneCover (S • G z) = N.halfPlaneCover ((D * A) • z.val)
      rw [mul_smul, (hΓ D).mp hD]
      exact hcomp z
    · change S • G a = (D * A) • a.val
      rw [mul_smul]
      exact hDa.symm
  let B := S⁻¹ * (D * A)
  have hBG (z : ℍ) (hz : z ∈ U) : B • z = G z := by
    have hh : S • G z = (D * A) • z := congrFun he ⟨z, hz⟩
    calc
      B • z = S⁻¹ • ((D * A) • z) := mul_smul _ _ _
      _ = S⁻¹ • (S • G z) := congrArg (fun w : ℍ => S⁻¹ • w) hh.symm
      _ = G z := inv_smul_smul S (G z)
  have heq : EqOn (fun z : ℍ => P.model.halfPlaneCover (B • z)) f U := by
    intro z hz
    exact (congrArg P.model.halfPlaneCover (hBG z hz)).trans (hcover z hz)
  have hcont : Continuous (fun z : ℍ => P.model.halfPlaneCover (B • z)) :=
    P.model.halfPlaneCover_covering.continuous.comp (hSLIsometry B).continuous
  exact ⟨B, heq.of_subset_closure hcont.continuousOn hf subset_closure Subset.rfl⟩

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : ClosedRiemannSurface X} {T : ClosedRiemannSurface Y}
    {M : HyperbolicSurfaceModel R.toRiemannSurface}
    {N : HyperbolicSurfaceModel T.toRiemannSurface}
    {C : Set X} {V : Set Y}
    {cq : Fin 3 → OriginalClosedGeodesic M} {cr : Fin 3 → OriginalClosedGeodesic N}

/-- The actual closed source correction followed by the genuine
topological comparison into the target's own extension. -/
def correctedIntrinsicCoverMap (P : OriginalFNIntrinsicPants M C cq)
    (E : OriginalFNIntrinsicPants N V cr)
    (H : closure P.kernel ≃ₜ closure P.kernel) (F : P.Extension ≃ₜ E.Extension) :
    ℍ → E.Extension := by
  classical
  exact fun z => if hz : P.model.halfPlaneCover z ∈ closure P.kernel then
    F (H ⟨P.model.halfPlaneCover z, hz⟩).val else F (P.model.halfPlaneCover z)

theorem correctedIntrinsicCoverMap_apply (P : OriginalFNIntrinsicPants M C cq)
    (E : OriginalFNIntrinsicPants N V cr)
    (H : closure P.kernel ≃ₜ closure P.kernel) (F : P.Extension ≃ₜ E.Extension)
    (z : ℍ) (hz : P.model.halfPlaneCover z ∈ closure P.kernel) :
    correctedIntrinsicCoverMap P E H F z = F (H ⟨P.model.halfPlaneCover z, hz⟩).val := by
  classical
  exact dite_eq_left hz

/-- The actual map into the target's own extension is continuous on the
whole closed source lift, without requiring the comparison to be smooth. -/
theorem correctedIntrinsicCoverMap_continuousOn_closed
    (P : OriginalFNIntrinsicPants M C cq) (E : OriginalFNIntrinsicPants N V cr)
    (H : closure P.kernel ≃ₜ closure P.kernel) (F : P.Extension ≃ₜ E.Extension) :
    ContinuousOn (correctedIntrinsicCoverMap P E H F)
      (P.model.halfPlaneCover ⁻¹' closure P.kernel) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  let lift : (P.model.halfPlaneCover ⁻¹' closure P.kernel) → closure P.kernel :=
    fun z => ⟨P.model.halfPlaneCover z, z.property⟩
  have hlift : Continuous lift :=
    (P.model.halfPlaneCover_covering.continuous.comp continuous_subtype_val).subtype_mk _
  have hcont := F.continuous.comp (continuous_subtype_val.comp (H.continuous.comp hlift))
  exact hcont.congr (fun z => (correctedIntrinsicCoverMap_apply P E H F z z.property).symm)

/-- An actual ambient angular isometry and the genuine topological
target-pants comparison determine a positive native isometry into that
same target's OWN model, with the same correction on every boundary point. -/
theorem exists_corrected_intrinsic_closed_cover_square
    (P : OriginalFNIntrinsicPants M C cq) (E : OriginalFNIntrinsicPants N V cr)
    (H : closure P.kernel ≃ₜ closure P.kernel) (F : P.Extension ≃ₜ E.Extension)
    (m : X ≃ₜ Y) (hF : ∀ y, E.projection (F y) = m (P.projection y))
    (A : Deck) (hA : ∀ z, P.model.halfPlaneCover z ∈ closure P.kernel →
      N.halfPlaneCover (A • z) = correctedPantsCoverMap P H m z) :
    ∃ B : Deck, ∀ z (hz : P.model.halfPlaneCover z ∈ closure P.kernel),
      E.model.halfPlaneCover (B • z) = F (H ⟨P.model.halfPlaneCover z, hz⟩).val := by
  let U := P.model.halfPlaneCover ⁻¹' P.kernel
  have hcl : closure U = P.model.halfPlaneCover ⁻¹' closure P.kernel :=
    (P.model.halfPlaneCover_covering.isOpenMap.preimage_closure_eq_closure_preimage
      P.model.halfPlaneCover_covering.continuous P.kernel).symm
  obtain ⟨ho, hc, hn⟩ := OriginalFNIntrinsicPants.native_kernel_lift_geometry P
  have hf : ContinuousOn (correctedIntrinsicCoverMap P E H F) (closure U) := by
    rw [hcl]
    exact correctedIntrinsicCoverMap_continuousOn_closed P E H F
  obtain ⟨B, hB⟩ := exists_intrinsic_realSL_closed_square_of_ambient_square E ho hc hn
    (correctedIntrinsicCoverMap P E H F) hf A (fun z hz => by
      have hzcl : P.model.halfPlaneCover z ∈ closure P.kernel := subset_closure hz
      rw [correctedIntrinsicCoverMap_apply P E H F z hzcl, hF,
        ← correctedPantsCoverMap_apply P H m z hzcl]
      exact hA z hzcl)
  refine ⟨B, fun z hz => ?_⟩
  have hzcl : z ∈ closure U := hcl.symm ▸ hz
  exact (hB z hzcl).trans (correctedIntrinsicCoverMap_apply P E H F z hz)

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
