module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedCuffMap
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalMulticutGapTransport

/-! Each literal multicuff crossing gap selects one actual indexed FN
pants. Marked period transport retains that same original pants index. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

namespace OriginalFNRealization

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ} {inc : OriginalFNCuffIncidence g}
    (D : OriginalFNRealization M inc) {Γ : Subgroup Deck} {reference : Fin (3 * g - 3) → Deck}
    {b : LiZhongQC.Loop X} {T : ℝ} {n : ℕ}
    (d : NativeMulticutCrossingPeriodData M.halfPlaneCover Γ
      (fun j => range (D.cuff j).curve) reference b T n)

def gapPantsIndex (i : Fin n) : Fin (2 * g - 2) :=
  D.component.symm ⟨d.gapPiece i, d.gapPiece_mem i⟩

@[simp] theorem component_gapPantsIndex (i : Fin n) :
    (D.component (D.gapPantsIndex d i)).val = d.gapPiece i :=
  congrArg Subtype.val (D.component.apply_symm_apply ⟨d.gapPiece i, d.gapPiece_mem i⟩)

theorem gapPiece_isHyperbolicPairOfPants (i : Fin n) : IsHyperbolicPairOfPants M (d.gapPiece i) := by
  rw [← D.component_gapPantsIndex d i]
  exact (D.pants (D.gapPantsIndex d i)).pants

theorem gapSeed_mem_indexed_pants (i : Fin n) :
    M.halfPlaneCover (d.gapSeed i).val ∈ (D.component (D.gapPantsIndex d i)).val := by
  rw [D.component_gapPantsIndex]
  exact (d.gapSeed i).property

theorem liftedGapPiece_eq_component_preimage_indexed_pants (i : Fin n) :
    d.liftedGapPiece i =
      connectedComponentIn (M.halfPlaneCover ⁻¹' (D.component (D.gapPantsIndex d i)).val)
        (d.gapSeed i).val := by
  rw [D.component_gapPantsIndex]
  exact d.liftedGapPiece_eq_component_preimage_gapPiece i

end OriginalFNRealization

namespace OriginalFNMarkedTransport

set_option backward.isDefEq.respectTransparency false in
theorem gapPantsIndex_eq_of_period_transport
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ} {inc : OriginalFNCuffIncidence g}
    {D₀ : OriginalFNRealization M inc} {m : MarkedRiemannSurface.{0, 0} R}
    {N : HyperbolicSurfaceModel m.surface.toRiemannSurface} {D : OriginalFNRealization N inc}
    (t : OriginalFNMarkedTransport D₀ m D)
    {Γ Δ : Subgroup Deck} {reference reference' : Fin (3 * g - 3) → Deck}
    {b : LiZhongQC.Loop X} {b' : LiZhongQC.Loop m.carrier} {T U : ℝ} {n : ℕ}
    (d : NativeMulticutCrossingPeriodData M.halfPlaneCover Γ
      (fun j => range (D₀.cuff j).curve) reference b T n)
    (d' : NativeMulticutCrossingPeriodData N.halfPlaneCover Δ
      (fun j => range (D.cuff j).curve) reference' b' U n)
    (F : ℍ ≃ₜ ℍ) (hF : ∀ z, N.halfPlaneCover (F z) = t.map (M.halfPlaneCover z))
    (hframes : ∀ j, F '' range (fun u : ℝ => d.normalizer j • imaginaryAxisParam u) =
      range (fun u : ℝ => d'.normalizer j • imaginaryAxisParam u))
    (i : Fin n) : D.gapPantsIndex d' i = D₀.gapPantsIndex d i := by
  have hdis : Pairwise (fun j k => Disjoint (range (D₀.cuff j).curve) (range (D₀.cuff k).curve)) := by
    intro j k hjk
    exact D₀.decomposing.pairwise_disjoint (mem_range_self j) (mem_range_self k) (D₀.distinct.ne hjk)
  have hgap := NativeMulticutCrossingPeriodData.gapPiece_image_of_homeomorphic_periods
    D₀.cuff D.cuff D₀.simple D.simple hdis d d' t.map F hF t.map_image_cuff hframes i
  apply D.component.injective
  apply Subtype.ext
  rw [D.component_gapPantsIndex, ← hgap, ← D₀.component_gapPantsIndex d i]
  exact t.component_image _

end OriginalFNMarkedTransport
end LowDimensionalTopology.Geometry.Teichmuller
