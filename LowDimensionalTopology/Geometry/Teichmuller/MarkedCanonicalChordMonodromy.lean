module

public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalHandleChordTracking
public import LowDimensionalTopology.Geometry.Teichmuller.NormalizedCanonicalFuchsianModel

/-!
# Chord monodromy for the prescribed canonical marking

Both midpoint chords use the lift of one shared radial basepath from the
prescribed polygon vertex. Their endpoint decks are identified with words
in that same marking's final pair; no independently chosen marking occurs.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces
open HandlePresentation

private theorem endpoint_monodromy_common_basepath
    {X Y G : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Group G] [MulAction G Y] {p : Y → X}
    (hp : IsQuotientCoveringMap p G) {c v : X}
    (r : Path c v) (L : Path c c) (ev : p ⁻¹' {v}) :
    hp.fundamentalGroupToMulOpposite
        (hp.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk r.symm) ev) (pathClass L) =
      hp.fundamentalGroupToMulOpposite ev (pathClass (r.symm.trans (L.trans r))) := by
  let ec := hp.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk r.symm) ev
  let d := (hp.fundamentalGroupToMulOpposite ev
    (pathClass (r.symm.trans (L.trans r)))).unop
  have hbase : hp.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk r) ec = ev := by
    dsimp only [ec]
    rw [← hp.isCoveringMap.monodromy_trans_apply, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.symm_trans, hp.isCoveringMap.monodromy_refl]
    rfl
  have hend : hp.toPermFiber v d ev = hp.isCoveringMap.monodromy
      (Path.Homotopic.Quotient.mk (r.symm.trans (L.trans r))) ev := by
    apply Subtype.ext
    exact hp.unop_fundamentalGroupToMulOpposite_smul
      (e := ev) (γ := pathClass (r.symm.trans (L.trans r)))
  have heq : hp.toPermFiber c d ec =
      hp.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk L) ec := by
    apply (hp.isCoveringMap.monodromy_bijective (Path.Homotopic.Quotient.mk r)).injective
    rw [hp.monodromy_toPermFiber, hbase]
    rw [← hp.isCoveringMap.monodromy_trans_apply,
      ← hp.isCoveringMap.monodromy_trans_apply]
    simpa only [Path.Homotopic.Quotient.mk_trans] using hend
  apply hp.fundamentalGroupToMulOpposite_apply_eq_iff.mpr
  exact congrArg Subtype.val heq

variable {X : Type*} [TopologicalSpace X] {R : RiemannSurface X} {g : ℕ}

/-- The two actual chord endpoint decks, at the endpoint of the same lifted
radial basepath, are exact words in the given marking's side endpoint decks. -/
theorem HyperbolicSurfaceModel.markedPolygon_chord_monodromy
    (M : HyperbolicSurfaceModel R) (e : X ≃ₜ PolygonQuotient g)
    (z₀ : ℍ) (hz₀ : M.halfPlaneCover z₀ = e.symm (boundaryBase g).val) (i : Fin g) :
    let q := covering_deck_isQuotientCoveringMap M.halfPlaneCover_covering
      M.halfPlaneCover_surjective
    let r := (HandleChord.sharedRadialPath i).map e.symm.continuous
    let zc := M.halfPlaneCover_covering.monodromy
      (Path.Homotopic.Quotient.mk r.symm) ⟨z₀, hz₀⟩
    (q.fundamentalGroupEquiv zc
        (pathClass ((HandleChord.aChord i).map e.symm.continuous))).unop =
      (M.markedPolygonEndpointDeck e z₀ hz₀ (i, (1 : Fin 2)))⁻¹ ∧
    (q.fundamentalGroupEquiv zc
        (pathClass ((HandleChord.bChord i).map e.symm.continuous))).unop =
      M.markedPolygonEndpointDeck e z₀ hz₀ (i, (1 : Fin 2)) *
        M.markedPolygonEndpointDeck e z₀ hz₀ (i, (0 : Fin 2)) *
        (M.markedPolygonEndpointDeck e z₀ hz₀ (i, (1 : Fin 2)))⁻¹ := by
  let q := covering_deck_isQuotientCoveringMap M.halfPlaneCover_covering
    M.halfPlaneCover_surjective
  let r := (HandleChord.sharedRadialPath i).map e.symm.continuous
  let a := (HandleChord.aChord i).map e.symm.continuous
  let b := (HandleChord.bChord i).map e.symm.continuous
  let La := markedPolygonLoop e (i, (0 : Fin 2))
  let Lb := markedPolygonLoop e (i, (1 : Fin 2))
  let ev : M.halfPlaneCover ⁻¹' {e.symm (boundaryBase g).val} := ⟨z₀, hz₀⟩
  let ec := M.halfPlaneCover_covering.monodromy (Path.Homotopic.Quotient.mk r.symm) ev
  have h := HandleChord.chord_path_classes i
  let f : C(PolygonQuotient g, X) := ⟨e.symm, e.symm.continuous⟩
  have ha : (r.symm.trans (a.trans r)).Homotopic Lb.symm := by
    have hh := (Path.Homotopic.Quotient.eq.mp h.1).map f
    simpa only [r, a, Lb, markedPolygonLoop, f, Path.map_trans, Path.map_symm] using hh
  have hb : (r.symm.trans (b.trans r)).Homotopic (Lb.trans (La.trans Lb.symm)) := by
    have hh := (Path.Homotopic.Quotient.eq.mp h.2).map f
    simpa only [r, b, La, Lb, markedPolygonLoop, f, Path.map_trans, Path.map_symm] using hh
  have hca : pathClass (r.symm.trans (a.trans r)) = (pathClass Lb)⁻¹ := by
    apply CategoryTheory.End.ext
    exact Path.Homotopic.Quotient.eq.mpr ha
  have hcb : pathClass (r.symm.trans (b.trans r)) =
      (pathClass Lb)⁻¹ * pathClass La * pathClass Lb := by
    rw [← pathClass_symm, ← pathClass_trans, ← pathClass_trans]
    apply CategoryTheory.End.ext
    exact Path.Homotopic.Quotient.eq.mpr hb
  change (q.fundamentalGroupToMulOpposite ec (pathClass a)).unop = _ ∧
    (q.fundamentalGroupToMulOpposite ec (pathClass b)).unop = _
  constructor
  · rw [endpoint_monodromy_common_basepath q r a ev, hca, map_inv,
      MulOpposite.unop_inv]
    rfl
  · rw [endpoint_monodromy_common_basepath q r b ev, hcb, map_mul, map_mul, map_inv,
      MulOpposite.unop_mul, MulOpposite.unop_mul, MulOpposite.unop_inv]
    rfl

end LowDimensionalTopology.Geometry.Surfaces

namespace LowDimensionalTopology.Geometry.Teichmuller.NormalizedCanonicalFuchsianModel
open Surfaces Surfaces.HandlePresentation

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X} {g : ℕ}
variable {hg : 1 < g} {e : X ≃ₜ PolygonQuotient g} {m : MarkedRiemannSurface.{0, 0} R}

/-- The exact original normalized model represents both chord endpoint decks
at the endpoint of one shared lifted radial path, using its given final matrices. -/
theorem last_chord_monodromy (P : NormalizedCanonicalFuchsianModel hg e m) :
    let eP := m.marking.toHomeomorph.symm.trans e
    let q := covering_deck_isQuotientCoveringMap P.model.halfPlaneCover_covering
      P.model.halfPlaneCover_surjective
    let r := (HandleChord.sharedRadialPath (finalHandle hg)).map eP.symm.continuous
    let zc := P.model.halfPlaneCover_covering.monodromy
      (Path.Homotopic.Quotient.mk r.symm) ⟨P.liftBase, P.liftBase_proj⟩
    ∀ z : ℍ,
      (q.fundamentalGroupEquiv zc
          (pathClass ((HandleChord.aChord (finalHandle hg)).map eP.symm.continuous))).unop • z =
        (P.matrices (finalHandle hg, (1 : Fin 2)))⁻¹ • z ∧
      (q.fundamentalGroupEquiv zc
          (pathClass ((HandleChord.bChord (finalHandle hg)).map eP.symm.continuous))).unop • z =
        (P.matrices (finalHandle hg, (1 : Fin 2)) *
          P.matrices (finalHandle hg, (0 : Fin 2)) *
          (P.matrices (finalHandle hg, (1 : Fin 2)))⁻¹) • z := by
  let eP := m.marking.toHomeomorph.symm.trans e
  let Db := P.model.markedPolygonEndpointDeck eP P.liftBase P.liftBase_proj
    (finalHandle hg, (1 : Fin 2))
  have h := P.model.markedPolygon_chord_monodromy eP P.liftBase P.liftBase_proj (finalHandle hg)
  have hinv (z : ℍ) : (P.matrices (finalHandle hg, (1 : Fin 2)))⁻¹ • z = Db⁻¹ • z := by
    apply (MulAction.toPerm (P.matrices (finalHandle hg, (1 : Fin 2)))).injective
    change P.matrices (finalHandle hg, (1 : Fin 2)) •
        ((P.matrices (finalHandle hg, (1 : Fin 2)))⁻¹ • z) =
      P.matrices (finalHandle hg, (1 : Fin 2)) • (Db⁻¹ • z)
    rw [smul_inv_smul, P.represents]
    exact (smul_inv_smul Db z).symm
  dsimp only
  intro z
  constructor
  · rw [h.1]
    exact (hinv z).symm
  · rw [h.2]
    simp only [mul_smul, P.represents, hinv]
    rfl

end LowDimensionalTopology.Geometry.Teichmuller.NormalizedCanonicalFuchsianModel
