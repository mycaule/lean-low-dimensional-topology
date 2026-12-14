module
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalPantsGlobalCopyPhase
/-!
# Actual reference-cuff side action of the given FN reflection

The actual three-copy permutations of every original pants component are
conjugated through the unchanged incidence equivalence. Whole global cuff
preservation and the original distinct census prove that the resulting
permutation preserves each global cuff number. Its restriction is an actual
permutation of that cuff's two sides, so fixed-side status is independent of
the side chosen. The produced same quotient maps and actual global BV phase
law retain this precise incidence action. No selected seam or full marked
squared-phase conclusion is assumed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
namespace LowDimensionalTopology.Geometry.Teichmuller

def cuffSideRestriction {J : Type*} (e : Equiv.Perm (J × Fin 2))
    (hfirst : ∀ x, (e x).1 = x.1) (j : J) : Equiv.Perm (Fin 2) :=
  let E : Fin 2 ≃ {x : J × Fin 2 // x.1 = j} :=
    { toFun := fun b => ⟨(j, b), rfl⟩
      invFun := fun x => x.val.2
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨k, b⟩, hk⟩
        apply Subtype.ext
        exact Prod.ext hk.symm rfl }
  E.trans ((e.subtypeEquiv (p := fun x => x.1 = j) (q := fun x => x.1 = j)
    (fun x => by rw [hfirst x])).trans E.symm)

theorem cuffSideRestriction_apply {J : Type*} (e : Equiv.Perm (J × Fin 2))
    (hfirst : ∀ x, (e x).1 = x.1) (j : J) (b : Fin 2) :
    cuffSideRestriction e hfirst j b = (e (j, b)).2 := rfl

theorem finTwo_perm_fixed_iff_identity (e : Equiv.Perm (Fin 2)) (i : Fin 2) :
    e i = i ↔ e = Equiv.refl (Fin 2) := by
  decide +revert

theorem cuffSide_fixed_iff_identity {J : Type*} (e : Equiv.Perm (J × Fin 2))
    (hfirst : ∀ x, (e x).1 = x.1) (j : J) (b : Fin 2) :
    e (j, b) = (j, b) ↔ cuffSideRestriction e hfirst j = Equiv.refl (Fin 2) := by
  have he : e (j, b) = (j, cuffSideRestriction e hfirst j b) := Prod.ext (hfirst _) rfl
  rw [he, Prod.mk.injEq]
  simp only [true_and]
  exact finTwo_perm_fixed_iff_identity _ _


open Surfaces Hyperbolic Mobius
variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
  {M : HyperbolicSurfaceModel R.toRiemannSurface}

theorem OriginalFNRealization.exists_given_reflection_side_action
    {g : ℕ} {inc : OriginalFNCuffIncidence g}
    (D : OriginalFNRealization M inc) (J : X ≃ₜ X)
    (hJ : @LiZhongQC.IsAnticonformalInvolution X inferInstance
      R.toRiemannAtlas.toChartedSpace J)
    (hJpants : ∀ a, J '' (D.component a).val = (D.component a).val)
    (hJcuffs : ∀ j, J '' range (D.cuff j).curve = range (D.cuff j).curve) :
    ∃ (sideAction : Equiv.Perm (Fin (3 * g - 3) × Fin 2))
      (F : ∀ a, (D.pants a).Extension ≃ₜ (D.pants a).Extension)
      (perms : Fin (2 * g - 2) → Equiv.Perm (Fin 3)),
      (∀ a x, (D.pants a).projection (F a x) = J ((D.pants a).projection x)) ∧
      (∀ a, Function.Involutive (F a)) ∧
      (∀ a, F a '' closure (D.pants a).kernel = closure (D.pants a).kernel) ∧
      (∀ a i, F a '' range ((D.pants a).cuff i).curve =
        range ((D.pants a).cuff (perms a i)).curve) ∧
      (∀ s, inc.copy (sideAction s) = ((inc.copy s).1, perms (inc.copy s).1 (inc.copy s).2)) ∧
      (∀ s, (sideAction s).1 = s.1) ∧
      ∀ j (side : Fin 2) (c₀ c₁ : range (D.cuff j).curve),
        originalCuffTwistPhase (D.cuff j) (D.simple j)
          (originalCuffReflectionFoot (D.cuff j) J (hJcuffs j) c₀)
          (originalCuffReflectionFoot (D.cuff j) J (hJcuffs j) c₁) =
        if sideAction (j, side) = (j, side)
        then (originalCuffTwistPhase (D.cuff j) (D.simple j) c₀ c₁)⁻¹
        else originalCuffTwistPhase (D.cuff j) (D.simple j) c₀ c₁ := by
  classical
  have hlocal (a : Fin (2 * g - 2)) :=
    (D.pants a).exists_given_reflection_global_copy_phase_law J hJ (hJpants a)
      (fun i => D.simple (inc.copy.symm (a, i)).1)
      (fun i => hJcuffs (inc.copy.symm (a, i)).1)
  choose F perms matrix hneg hprojection hinv hK hcl hcopies hcover hdist hphase using hlocal
  let E : Equiv.Perm (Fin (2 * g - 2) × Fin 3) :=
    { toFun := fun x => (x.1, perms x.1 x.2)
      invFun := fun x => (x.1, (perms x.1).symm x.2)
      left_inv := by
        rintro ⟨a, i⟩
        exact Prod.ext rfl ((perms a).symm_apply_apply i)
      right_inv := by
        rintro ⟨a, i⟩
        exact Prod.ext rfl ((perms a).apply_symm_apply i) }
  let sideAction : Equiv.Perm (Fin (3 * g - 3) × Fin 2) :=
    inc.copy.trans (E.trans inc.copy.symm)
  have hcopy (s : Fin (3 * g - 3) × Fin 2) :
      inc.copy (sideAction s) = ((inc.copy s).1, perms (inc.copy s).1 (inc.copy s).2) :=
    inc.copy.apply_symm_apply _
  have hfirst (s : Fin (3 * g - 3) × Fin 2) : (sideAction s).1 = s.1 := by
    have hl := ((D.pants (inc.copy s).1).reflection_boundary_labels J
      (F (inc.copy s).1) (perms (inc.copy s).1) (hprojection (inc.copy s).1)
      (hcopies (inc.copy s).1) (inc.copy s).2).symm.trans
        (hJcuffs (inc.copy.symm ((inc.copy s).1, (inc.copy s).2)).1)
    have hi := D.distinct hl
    change (inc.copy.symm ((inc.copy s).1, perms (inc.copy s).1 (inc.copy s).2)).1 = s.1
    exact hi.trans (congrArg Prod.fst (inc.copy.symm_apply_apply s))
  refine ⟨sideAction, F, perms, hprojection, hinv, hcl, hcopies, hcopy, hfirst, ?_⟩
  intro j side c₀ c₁
  let a := (inc.copy (j, 0)).1
  let i := (inc.copy (j, 0)).2
  have hback : inc.copy.symm (a, i) = (j, 0) := inc.copy.symm_apply_apply (j, 0)
  have hcondition : perms a i = i ↔ sideAction (j, 0) = (j, 0) := by
    constructor
    · intro hi
      apply inc.copy.injective
      rw [hcopy]
      change (a, perms a i) = (a, i)
      rw [hi]
    · intro hi
      have he := congrArg inc.copy hi
      rw [hcopy] at he
      exact congrArg Prod.snd he
  have hp := hphase a i
  have hindex : (inc.copy.symm (a, i)).1 = j := congrArg Prod.fst hback
  rw [hindex] at hp
  have hsides : sideAction (j, 0) = (j, 0) ↔ sideAction (j, side) = (j, side) :=
    (cuffSide_fixed_iff_identity sideAction hfirst j 0).trans
      (cuffSide_fixed_iff_identity sideAction hfirst j side).symm
  simpa only [hcondition, hsides] using hp c₀ c₁

end LowDimensionalTopology.Geometry.Teichmuller
