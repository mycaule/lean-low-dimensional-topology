module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter09.AdditionReturnBranches
public import Mathlib.SetTheory.Cardinal.Subfield

@[expose] public section
noncomputable section

open Set Metric Matrix Filter
open scoped UpperHalfPlane MatrixGroups Topology OnePoint

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.ArcReturn

theorem countable_pencil_coefficient_field (P : Set (Mat × Mat)) (hP : P.Countable) :
    ∃ F : Subfield ℝ, Countable F ∧ ∀ p ∈ P, ∀ i j, p.1 i j ∈ F ∧ p.2 i j ∈ F := by
  let := hP.to_subtype
  let vals := fun q : P × Bool × Fin 2 × Fin 2 =>
    (if q.2.1 then q.1.val.1 else q.1.val.2) q.2.2.1 q.2.2.2
  let F := Subfield.closure (range vals)
  have hvals := Cardinal.le_aleph0_iff_set_countable.mpr (countable_range vals)
  have hcount : Countable F := Cardinal.mk_le_aleph0_iff.mp
    ((Subfield.cardinalMk_closure_le_max (range vals)).trans (max_le hvals le_rfl))
  refine ⟨F,hcount,fun p hp i j => ?_⟩
  exact ⟨Subfield.subset_closure ⟨(⟨p,hp⟩,true,i,j),rfl⟩,
    Subfield.subset_closure ⟨(⟨p,hp⟩,false,i,j),rfl⟩⟩

theorem centered_return_branches (H : ℝ → ℝ) {J : Set ℝ} {G : Set PSL(2, ℝ)}
    (hG : IsOpen G) (hg1 : (1 : PSL(2, ℝ)) ∈ G) (hg : ∀ g ∈ G, ReturnBranchesOn H J g)
    (x : ℝ) (I : Set ℝ) (hi : ∀ t ∈ I, x+t ∈ J) :
    ∀ᶠ g : PSL(2, ℝ) in 𝓝 1, ReturnBranchesOn (fun t => H (x+t)) I g := by
  let A := translationPSL x
  let C := fun g : PSL(2, ℝ) => A*g*A⁻¹
  have hc : Continuous C := (continuous_const.mul continuous_id).mul continuous_const
  have hone : C 1 ∈ G := by simpa [C] using hg1
  filter_upwards [(hG.preimage hc).mem_nhds hone] with g hgg
  obtain ⟨P,hP,hp⟩ := hg (C g) hgg
  refine ⟨P,hP,fun t ht => ?_⟩
  obtain ⟨y,hy,p,hp',he⟩ := hp (x+t) (hi t ht)
  have hx : ProjectiveSpecialLinearGroup.toPGL A • (t : OnePoint ℝ) = ((x+t : ℝ) : OnePoint ℝ) := by
    simpa only [add_comm t x,A] using translationPSL_at x t
  have hy' : ProjectiveSpecialLinearGroup.toPGL A • ((y-x : ℝ) : OnePoint ℝ) =
      (y : OnePoint ℝ) := by
    simpa only [A,sub_add_cancel] using translationPSL_at x (y-x)
  refine ⟨y-x,?_,p,hp',?_⟩
  · apply MulAction.injective (ProjectiveSpecialLinearGroup.toPGL A)
    dsimp only
    rw [hy',← hy,← hx]
    simp only [C,map_mul,map_inv,mul_smul,inv_smul_smul]
  · change p • (H (x+t) : OnePoint ℝ) = (H (x+(y-x)) : OnePoint ℝ)
    rw [show x+(y-x) = y by ring]
    exact he

end LowDimensionalTopology.Geometry.GeodesicRigidity.ArcReturn
