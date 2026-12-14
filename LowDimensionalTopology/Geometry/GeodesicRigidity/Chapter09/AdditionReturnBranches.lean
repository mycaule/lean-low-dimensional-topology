module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter09.AdditionPencil
public import Mathlib.Topology.Algebra.Group.Quotient

@[expose] public section
noncomputable section

open Set Metric Matrix
open scoped UpperHalfPlane MatrixGroups Topology OnePoint

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.ArcReturn

open Hyperbolic Surfaces

def ReturnBranchesOn (H : ℝ → ℝ) (J : Set ℝ) (g : PSL(2, ℝ)) : Prop :=
  ∃ P : Set PGL(2, ℝ), P.Countable ∧ ∀ t ∈ J, ∃ y : ℝ,
    Matrix.ProjectiveSpecialLinearGroup.toPGL g • (t : OnePoint ℝ) = (y : OnePoint ℝ) ∧
    ∃ p ∈ P, p • (H t : OnePoint ℝ) = (H y : OnePoint ℝ)

theorem toPGL_apply_of_projective_parameter {g : PSL(2, ℝ)} {u v : ℝ}
    (h : g • parameterPoint u = parameterPoint v) :
    ProjectiveSpecialLinearGroup.toPGL g • (u : OnePoint ℝ) = (v : OnePoint ℝ) := by
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective g
  rw [ProjectiveSpecialLinearGroup.toPGL_mk, OnePoint.pglMk_smul]
  apply (OnePoint.equivProjectivization ℝ).injective
  rw [OnePoint.equivProjectivization_smul]
  have hsmul (v : Line) : SpecialLinearGroup.toGL A • v = A • v := rfl
  simpa only [OnePoint.equivProjectivization_apply_coe, parameterPoint, param,
    ProjectiveSpecialLinearGroup.smul_proj_mk, Projectivization.smul_mk, hsmul] using h

def translationSL (t : ℝ) : SL(2, ℝ) := ⟨!![1,t;0,1], by simp⟩

def translationPSL (t : ℝ) : PSL(2, ℝ) := (translationSL t : PSL(2, ℝ))

theorem translationPSL_zero : translationPSL 0 = 1 := by
  have h : translationSL 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [translationPSL,h]
  rfl

theorem continuous_translationPSL : Continuous translationPSL := by
  have h : Continuous fun t : ℝ => (!![1,t;0,1] : Mat) := by
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> first | exact continuous_id | exact continuous_const
  exact QuotientGroup.continuous_mk.comp (h.subtype_mk (fun t => by simp))

theorem translationPSL_at (t x : ℝ) :
    ProjectiveSpecialLinearGroup.toPGL (translationPSL t) • (x : OnePoint ℝ) =
      ((x+t : ℝ) : OnePoint ℝ) := by
  rw [translationPSL, ProjectiveSpecialLinearGroup.toPGL_mk, OnePoint.pglMk_smul,
    OnePoint.smul_some_eq_ite]
  have entry (i j : Fin 2) :
      SpecialLinearGroup.toGL (translationSL t) i j = (!![1,t;0,1] : Mat) i j := rfl
  simp [entry]

private def representative (p : PGL(2, ℝ)) : GL (Fin 2) ℝ :=
  (ProjGenLinGroup.mk_surjective p).choose

private theorem class_representative (p : PGL(2, ℝ)) :
    matrixProjectivity (representative p).val = p := by
  rw [matrixProjectivity, dite_eq_left (representative p).det_ne_zero]
  have h : GeneralLinearGroup.mkOfDetNeZero (representative p).val (representative p).det_ne_zero =
      representative p := Units.ext rfl
  rw [h]
  exact (ProjGenLinGroup.mk_surjective p).choose_spec

theorem add_exceptional_branches (H : ℝ → ℝ) {x ε : ℝ} (he : 0 < ε) {J : Set ℝ}
    (hin : ∀ b ∈ ball (0 : ℝ) ε, x+b ∈ J)
    {G : Set PSL(2, ℝ)} (hG : IsOpen G) (h1 : (1 : PSL(2, ℝ)) ∈ G)
    (hret : ∀ g ∈ G, ReturnBranchesOn H J g)
    {B : Set (ball (0 : ℝ) ε)} (hB : B.Countable) {P : Set (Mat × Mat)} (hP : P.Countable)
    (hp : ∀ a : ball (0 : ℝ) ε, a ∉ B → ∀ b ∈ ball (0 : ℝ) ε, ∃ p ∈ P,
      RealizesRealPencil p (H (x+a)) (H (x+b)) (H (x+(a+b)))) :
    ∃ e > 0, e ≤ ε ∧ ∃ Q : Set (Mat × Mat), Q.Countable ∧ ∀ a ∈ ball (0 : ℝ) e,
      ∀ b ∈ ball (0 : ℝ) e, ∃ p ∈ Q, RealizesRealPencil p (H (x+a)) (H (x+b)) (H (x+(a+b))) := by
  classical
  have hzero : translationPSL 0 ∈ G := by rwa [translationPSL_zero]
  obtain ⟨d,hd,hsmall⟩ := Metric.mem_nhds_iff.mp
    ((hG.preimage continuous_translationPSL).mem_nhds hzero)
  let e := min d ε
  have he' : 0 < e := lt_min hd he
  have incl : ball (0 : ℝ) e ⊆ ball 0 ε := ball_subset_ball (min_le_right _ _)
  let j := Set.inclusion incl
  have hj : Function.Injective j := Set.inclusion_injective incl
  let F := j ⁻¹' B
  let : Countable F := (hB.preimage hj).to_subtype
  have hF (a : F) : ReturnBranchesOn H J (translationPSL a.val.val) :=
    hret _ (hsmall (ball_subset_ball (min_le_left _ _) a.val.property))
  choose ps hc hact using hF
  let T := ⋃ a : F, ps a
  have hT : T.Countable := countable_iUnion hc
  let constant := fun p : PGL(2, ℝ) => ((0 : Mat), (representative p).val)
  refine ⟨e,he',min_le_right _ _,P ∪ constant '' T,hP.union (hT.image constant),?_⟩
  intro a ha b hb
  let aa : ball (0 : ℝ) e := ⟨a,ha⟩
  by_cases hn : j aa ∈ B
  · let i : F := ⟨aa,hn⟩
    obtain ⟨y,hy,p,hpt,hp'⟩ := hact i (x+b) (hin b (incl hb))
    have hy' : y = x+(a+b) := by
      have h := (OnePoint.coe_injective ((translationPSL_at a (x+b)).symm.trans hy)).symm
      simpa only [add_assoc, add_comm b a] using h
    refine ⟨constant p,Or.inr ⟨p,mem_iUnion.mpr ⟨i,hpt⟩,rfl⟩,?_⟩
    change ((H (x+a)) • (0 : Mat) + (representative p).val).det ≠ 0 ∧ _
    simp only [constant,smul_zero,zero_add,class_representative]
    exact ⟨(representative p).det_ne_zero,hy' ▸ hp'⟩
  · obtain ⟨p,ht,hp'⟩ := hp (j aa) hn b (incl hb)
    exact ⟨p,Or.inl ht,hp'⟩

end LowDimensionalTopology.Geometry.GeodesicRigidity.ArcReturn
