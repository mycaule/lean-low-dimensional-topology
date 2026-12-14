/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.FixedSourceBasedLoopCovers
public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalWordDeck

/-! The four actual polygon words are retained through their complete
covering paths. Chronological path concatenation and opposite-valued
endpoint monodromy cancel, giving the same ordered matrix products.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces Surfaces.HandlePresentation

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X} {g : ℕ}
variable {hg : 1 < g} {e : X ≃ₜ PolygonQuotient g}
variable {m : MarkedRiemannSurface.{0, 0} R}

namespace NormalizedCanonicalFuchsianModel

/-- Equality with the full endpoint monodromy on an actual target based loop. -/
def BasedLoopMatrixAction (P : NormalizedCanonicalFuchsianModel hg e m)
    (β : Path ((m.marking.toHomeomorph.symm.trans e).symm (boundaryBase g).val)
      ((m.marking.toHomeomorph.symm.trans e).symm (boundaryBase g).val))
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) : Prop :=
  ∀ z : ℍ, A • z =
    ((P.model.markedPolygonCoverEquiv (m.marking.toHomeomorph.symm.trans e)
      P.liftBase P.liftBase_proj) (pathClass β)).unop • z

theorem BasedLoopMatrixAction.trans (P : NormalizedCanonicalFuchsianModel hg e m)
    {β δ : Path ((m.marking.toHomeomorph.symm.trans e).symm (boundaryBase g).val)
      ((m.marking.toHomeomorph.symm.trans e).symm (boundaryBase g).val)}
    {A B : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (hA : P.BasedLoopMatrixAction β A) (hB : P.BasedLoopMatrixAction δ B) :
    P.BasedLoopMatrixAction (β.trans δ) (A * B) := by
  intro z
  simp only [pathClass_trans, map_mul, MulOpposite.unop_mul, mul_smul]
  rw [hA, hB]

theorem BasedLoopMatrixAction.symm (P : NormalizedCanonicalFuchsianModel hg e m)
    {β : Path ((m.marking.toHomeomorph.symm.trans e).symm (boundaryBase g).val)
      ((m.marking.toHomeomorph.symm.trans e).symm (boundaryBase g).val)}
    {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} (hA : P.BasedLoopMatrixAction β A) :
    P.BasedLoopMatrixAction β.symm A⁻¹ := by
  intro z
  simp only [pathClass_symm, map_inv, MulOpposite.unop_inv]
  let D := ((P.model.markedPolygonCoverEquiv (m.marking.toHomeomorph.symm.trans e)
    P.liftBase P.liftBase_proj) (pathClass β)).unop
  change A⁻¹ • z = D⁻¹ • z
  calc
    A⁻¹ • z = A⁻¹ • (D • (D⁻¹ • z)) := by rw [smul_inv_smul]
    _ = A⁻¹ • (A • (D⁻¹ • z)) := congrArg (fun p : ℍ => A⁻¹ • p) (hA _).symm
    _ = D⁻¹ • z := inv_smul_smul A _

theorem basedLoopMatrixAction_polygon (P : NormalizedCanonicalFuchsianModel hg e m)
    (d : Edge g) :
    P.BasedLoopMatrixAction (markedPolygonLoop (m.marking.toHomeomorph.symm.trans e) d)
      (P.matrices d) := P.represents d

/-- Mapping the original two paths retains their chronological product. -/
theorem basedLoopMatrixAction_map_trans (P : NormalizedCanonicalFuchsianModel hg e m)
    (β δ : Path (boundaryBase g).val (boundaryBase g).val)
    {A B : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (hA : P.BasedLoopMatrixAction (β.map (e.symm.trans m.marking.toHomeomorph).continuous) A)
    (hB : P.BasedLoopMatrixAction (δ.map (e.symm.trans m.marking.toHomeomorph).continuous) B) :
    P.BasedLoopMatrixAction ((β.trans δ).map (e.symm.trans m.marking.toHomeomorph).continuous)
      (A * B) := by
  have he := Path.map_trans β δ (e.symm.trans m.marking.toHomeomorph).continuous
  exact he.symm ▸ BasedLoopMatrixAction.trans P hA hB

/-- Mapping the inverse original path retains its inverse endpoint matrix. -/
theorem basedLoopMatrixAction_map_symm (P : NormalizedCanonicalFuchsianModel hg e m)
    (β : Path (boundaryBase g).val (boundaryBase g).val)
    {A : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (hA : P.BasedLoopMatrixAction (β.map (e.symm.trans m.marking.toHomeomorph).continuous) A) :
    P.BasedLoopMatrixAction (β.symm.map (e.symm.trans m.marking.toHomeomorph).continuous) A⁻¹ := by
  have he := Path.map_symm β (e.symm.trans m.marking.toHomeomorph).continuous
  exact he.symm ▸ BasedLoopMatrixAction.symm P hA

/-- Actual monodromy supplies a full covering path for the same loop. -/
theorem covers_of_basedLoopMatrixAction (P : NormalizedCanonicalFuchsianModel hg e m)
    {β : Path ((m.marking.toHomeomorph.symm.trans e).symm (boundaryBase g).val)
      ((m.marking.toHomeomorph.symm.trans e).symm (boundaryBase g).val)}
    {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} (hA : P.BasedLoopMatrixAction β A) :
    LiZhongQC.Covers P.model.halfPlaneCover A ⟨_, β⟩ := by
  let L := P.model.halfPlaneCover_covering.liftPath β P.liftBase
    (β.source.trans P.liftBase_proj.symm)
  have hL (t : unitInterval) : P.model.halfPlaneCover (L t) = β t :=
    congrFun (P.model.halfPlaneCover_covering.liftPath_lifts _ _ _) t
  have hL0 : L 0 = P.liftBase := P.model.halfPlaneCover_covering.liftPath_zero _ _ _
  have hL1 : L 1 = A • P.liftBase := by
    let q := covering_deck_isQuotientCoveringMap P.model.halfPlaneCover_covering
      P.model.halfPlaneCover_surjective
    exact (q.unop_fundamentalGroupToMulOpposite_smul
      (e := ⟨P.liftBase, P.liftBase_proj⟩) (γ := pathClass β)).symm.trans (hA _).symm
  refine ⟨fun t => L (Set.projIcc 0 1 zero_le_one t),
    (L.continuous.comp continuous_projIcc).continuousOn, fun t _ => ?_, ?_⟩
  · rw [hL]
    rfl
  · change L (Set.projIcc (0 : ℝ) 1 zero_le_one 1) =
      A • L (Set.projIcc (0 : ℝ) 1 zero_le_one 0)
    rw [Set.projIcc_right, Set.projIcc_left]
    change L (1 : unitInterval) = A • L (0 : unitInterval)
    rw [hL1, hL0]

/-- The same actual endpoint matrix acts by a true deck transformation. -/
theorem preserves_cover_of_basedLoopMatrixAction (P : NormalizedCanonicalFuchsianModel hg e m)
    {β : Path ((m.marking.toHomeomorph.symm.trans e).symm (boundaryBase g).val)
      ((m.marking.toHomeomorph.symm.trans e).symm (boundaryBase g).val)}
    {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} (hA : P.BasedLoopMatrixAction β A) :
    ∀ z : ℍ, P.model.halfPlaneCover (A • z) = P.model.halfPlaneCover z := by
  intro z
  rw [hA]
  exact deck.proj_smul _ z

end NormalizedCanonicalFuchsianModel
end LowDimensionalTopology.Geometry.Teichmuller
