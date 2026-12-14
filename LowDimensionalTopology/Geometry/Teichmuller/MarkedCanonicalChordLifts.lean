module

public import LowDimensionalTopology.Geometry.Teichmuller.MarkedCanonicalChordMonodromy

/-!
# Actual equivariant lifts of the prescribed midpoint chords

The period-one loop of each original path lifts through the given covering.
Uniqueness of lifts identifies its shift by one with its actual endpoint deck.
Both prescribed handle chords retain the same lift of the shared radial path.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces.HandleChord
open HandlePresentation

/-- The period-one extension of the actual path, including its common endpoint. -/
def periodicLoop {X : Type*} [TopologicalSpace X] {x : X} (L : Path x x) : C(ℝ, X) :=
  ⟨fun t => AddCircle.liftIco (1 : ℝ) 0 L.extend (t : AddCircle (1 : ℝ)),
    (AddCircle.liftIco_zero_continuous
      (L.extend_zero.trans L.extend_one.symm) L.continuous_extend.continuousOn).comp
        (AddCircle.continuous_mk' (1 : ℝ))⟩

/-- The periodic extension retains every parameter of the original closed path. -/
theorem periodicLoop_apply {X : Type*} [TopologicalSpace X] {x : X}
    (L : Path x x) (t : unitInterval) : periodicLoop L t = L t := by
  change AddCircle.liftIco (1 : ℝ) 0 L.extend (t.val : AddCircle (1 : ℝ)) = L t
  rcases eq_or_lt_of_le t.property.2 with ht | ht
  · have ht' : t = 1 := Subtype.ext ht
    subst t
    rw [Icc.coe_one, AddCircle.coe_period]
    rw [show (0 : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ)) from rfl,
      AddCircle.liftIco_zero_coe_apply (by norm_num : (0 : ℝ) ∈ Ico 0 1),
      L.extend_zero, L.target]
  · rw [AddCircle.liftIco_zero_coe_apply ⟨t.property.1, ht⟩, L.extend_extends']

/-- Integer translation by one does not change the original periodic loop. -/
theorem periodicLoop_periodic {X : Type*} [TopologicalSpace X] {x : X}
    (L : Path x x) : Function.Periodic (periodicLoop L) 1 := by
  intro t
  change AddCircle.liftIco (1 : ℝ) 0 L.extend ((t + 1 : ℝ) : AddCircle (1 : ℝ)) =
    AddCircle.liftIco (1 : ℝ) 0 L.extend (t : AddCircle (1 : ℝ))
  rw [AddCircle.coe_add_period]

/-- The original path evaluated at the fractional part gives the entire periodic loop. -/
theorem periodicLoop_fract {X : Type*} [TopologicalSpace X] {x : X}
    (L : Path x x) (t : ℝ) :
    periodicLoop L t = L ⟨Int.fract t, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩ := by
  change AddCircle.liftIco (1 : ℝ) 0 L.extend (t : AddCircle (1 : ℝ)) = _
  rw [← AddCircle.coe_fract t,
    AddCircle.liftIco_zero_coe_apply ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩,
    L.extend_apply ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩]

/-- Mapping a path and taking its period-one extension commute pointwise. -/
theorem periodicLoop_map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} (L : Path x x) {f : X → Y} (hf : Continuous f) (t : ℝ) :
    periodicLoop (L.map hf) t = f (periodicLoop L t) := by
  rw [periodicLoop_fract, periodicLoop_fract]
  rfl

/-- A closed path has an actual real-line lift equivariant under its endpoint deck. -/
theorem exists_periodic_lift
    {X Y G : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Group G] [MulAction G Y]
    {p : Y → X} (hp : IsQuotientCoveringMap p G) {x : X}
    (L : Path x x) (e : p ⁻¹' {x}) :
    ∃ a : C(ℝ, Y), a 0 = e ∧ (∀ t, p (a t) = periodicLoop L t) ∧
      ∀ t, a (t + 1) =
        (hp.fundamentalGroupToMulOpposite e (pathClass L)).unop • a t := by
  have hzero : periodicLoop L 0 = x := (periodicLoop_apply L 0).trans L.source
  obtain ⟨a, ⟨ha0, hpa⟩, _⟩ := hp.isCoveringMap.existsUnique_continuousMap_lifts
    (periodicLoop L) 0 e (e.property.trans hzero.symm)
  let d := (hp.fundamentalGroupToMulOpposite e (pathClass L)).unop
  have haI : (fun t : unitInterval => a t) =
      hp.isCoveringMap.liftPath L.toContinuousMap e (L.source.trans e.property.symm) := by
    apply (hp.isCoveringMap.eq_liftPath_iff (L.source.trans e.property.symm)).mpr
    exact ⟨a.continuous.comp continuous_subtype_val,
      funext (fun t => (congrFun hpa t).trans (periodicLoop_apply L t)), ha0⟩
  have ha1 : a 1 = d • (e : Y) := by
    calc
      a 1 = hp.isCoveringMap.liftPath L.toContinuousMap e
          (L.source.trans e.property.symm) 1 := congrFun haI 1
      _ = d • (e : Y) :=
        (hp.unop_fundamentalGroupToMulOpposite_smul (e := e) (γ := pathClass L)).symm
  have hper : (fun t : ℝ => a (t + 1)) = fun t : ℝ => d • a t := by
    apply hp.isCoveringMap.eq_of_comp_eq
      (a.continuous.comp (continuous_id.add continuous_const))
      (hp.toContinuousConstSMul.continuous_const_smul d |>.comp a.continuous)
      ?_ 0 ?_
    · funext t
      change p (a (t + 1)) = p (d • a t)
      rw [hp.map_smul]
      calc
        p (a (t + 1)) = periodicLoop L (t + 1) := congrFun hpa (t + 1)
        _ = periodicLoop L t := periodicLoop_periodic L t
        _ = p (a t) := (congrFun hpa t).symm
    · change a (0 + 1) = d • a 0
      simpa only [zero_add, ha0] using ha1
  exact ⟨a, ha0, fun t => congrFun hpa t, fun t => congrFun hper t⟩

end LowDimensionalTopology.Geometry.Surfaces.HandleChord

namespace LowDimensionalTopology.Geometry.Teichmuller.NormalizedCanonicalFuchsianModel
open Surfaces Surfaces.HandlePresentation Surfaces.HandleChord

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X} {g : ℕ}
variable {hg : 1 < g} {e : X ≃ₜ PolygonQuotient g} {m : MarkedRiemannSurface.{0, 0} R}

/-- The two prescribed midpoint chords have continuous equivariant lifts through
the same actual endpoint of the lifted radial basepath. -/
theorem exists_last_chord_lifts (P : NormalizedCanonicalFuchsianModel hg e m) :
    let eP := m.marking.toHomeomorph.symm.trans e
    let r := (sharedRadialPath (finalHandle hg)).map eP.symm.continuous
    let zc := P.model.halfPlaneCover_covering.monodromy
      (Path.Homotopic.Quotient.mk r.symm) ⟨P.liftBase, P.liftBase_proj⟩
    ∃ a b : C(ℝ, ℍ), a 0 = zc ∧ b 0 = zc ∧
      (∀ t, P.model.halfPlaneCover (a t) =
        eP.symm (periodicLoop (aChord (finalHandle hg)) t)) ∧
      (∀ t, P.model.halfPlaneCover (b t) =
        eP.symm (periodicLoop (bChord (finalHandle hg)) t)) ∧
      (∀ t, a (t + 1) = (P.matrices (finalHandle hg, (1 : Fin 2)))⁻¹ • a t) ∧
      ∀ t, b (t + 1) = (P.matrices (finalHandle hg, (1 : Fin 2)) *
        P.matrices (finalHandle hg, (0 : Fin 2)) *
        (P.matrices (finalHandle hg, (1 : Fin 2)))⁻¹) • b t := by
  let eP := m.marking.toHomeomorph.symm.trans e
  let q := covering_deck_isQuotientCoveringMap P.model.halfPlaneCover_covering
    P.model.halfPlaneCover_surjective
  let r := (sharedRadialPath (finalHandle hg)).map eP.symm.continuous
  let zc := P.model.halfPlaneCover_covering.monodromy
    (Path.Homotopic.Quotient.mk r.symm) ⟨P.liftBase, P.liftBase_proj⟩
  obtain ⟨a, ha0, hpa, ha⟩ := exists_periodic_lift q
    ((aChord (finalHandle hg)).map eP.symm.continuous) zc
  obtain ⟨b, hb0, hpb, hb⟩ := exists_periodic_lift q
    ((bChord (finalHandle hg)).map eP.symm.continuous) zc
  refine ⟨a, b, ha0, hb0, ?_, ?_, ?_, ?_⟩
  · intro t
    exact (hpa t).trans (periodicLoop_map _ _ t)
  · intro t
    exact (hpb t).trans (periodicLoop_map _ _ t)
  · intro t
    rw [ha t]
    exact (P.last_chord_monodromy (a t)).1
  · intro t
    rw [hb t]
    exact (P.last_chord_monodromy (b t)).2

end LowDimensionalTopology.Geometry.Teichmuller.NormalizedCanonicalFuchsianModel
