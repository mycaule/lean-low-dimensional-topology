module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.December2026.LocalAnalyticCover
public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter03.ProjectiveLineAgreement

@[expose] public section
noncomputable section

open Set
open scoped MatrixGroups

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.December2026

theorem AnalyticGraphCover.neg {α : Type*} {p f : α → ℝ} (h : AnalyticGraphCover p f) :
    AnalyticGraphCover p (fun a ↦ -f a) :=
  h.trans (.analytic f (fun x ↦ -x) analyticOnNhd_id.neg)

theorem AnalyticGraphCover.add {α : Type*} {p f g : α → ℝ}
    (hf : AnalyticGraphCover p f) (hg : AnalyticGraphCover p g) :
    AnalyticGraphCover p (fun a ↦ f a + g a) :=
  (hf.sub hg.neg).congr fun _ ↦ sub_neg_eq_add _ _

theorem AnalyticGraphCover.const_mul {α : Type*} {p f : α → ℝ}
    (h : AnalyticGraphCover p f) (c : ℝ) : AnalyticGraphCover p (fun a ↦ c * f a) :=
  h.trans (.analytic f (fun x ↦ c * x) (analyticOnNhd_const.mul analyticOnNhd_id))

theorem AnalyticGraphCover.add_const {α : Type*} {p f : α → ℝ}
    (h : AnalyticGraphCover p f) (c : ℝ) : AnalyticGraphCover p (fun a ↦ f a + c) :=
  h.add (.const p c)

theorem AnalyticGraphCover.of_countable_exception {α : Type*} {p f : α → ℝ} {E : Set α}
    (hE : E.Countable)
    (hcover : AnalyticGraphCover (fun a : {x // x ∉ E} ↦ p a) (fun a ↦ f a)) :
    AnalyticGraphCover p f := by
  classical
  obtain ⟨C, hC, hcov⟩ := hcover
  let : Countable C := hC.to_subtype
  let : Countable E := hE.to_subtype
  let U (i : C ⊕ E) := Sum.elim (fun b : C ↦ b.1.domain) (fun _ : E ↦ univ) i
  let r (i : C ⊕ E) := Sum.elim (fun b : C ↦ b.1.map) (fun a : E ↦ fun _ : ℝ ↦ f a) i
  apply AnalyticGraphCover.of_family U r
  · intro i
    cases i with
    | inl b => exact isOpen_Ioo
    | inr a => exact isOpen_univ
  · intro i
    cases i with
    | inl b => exact b.1.analytic
    | inr a => exact analyticOnNhd_const
  · intro a
    by_cases ha : a ∈ E
    · exact ⟨Sum.inr ⟨a, ha⟩, mem_univ _, rfl⟩
    · obtain ⟨b, hb, hmem, he⟩ := hcov ⟨a, ha⟩
      exact ⟨Sum.inl ⟨b, hb⟩, hmem, he⟩

theorem AnalyticGraphCover.of_projective {α ι : Type*} [Countable ι] {p f : α → ℝ}
    (M : ι → PGL(2, ℝ))
    (hM : ∀ a, ∃ i, M i • (p a : OnePoint ℝ) = (f a : OnePoint ℝ)) :
    AnalyticGraphCover p f := by
  classical
  choose g hg using fun i ↦ Matrix.ProjGenLinGroup.mk_surjective (M i)
  let U (i : ι) := {x : ℝ | g i 1 0 * x + g i 1 1 ≠ 0}
  let r (i : ι) (x : ℝ) := (g i 0 0 * x + g i 0 1) / (g i 1 0 * x + g i 1 1)
  apply AnalyticGraphCover.of_family U r
  · intro i
    exact isOpen_ne.preimage ((continuous_const.mul continuous_id).add continuous_const)
  · intro i x hx
    exact ((analyticAt_const.mul analyticAt_id).add analyticAt_const).div
      ((analyticAt_const.mul analyticAt_id).add analyticAt_const) hx
  · intro a
    obtain ⟨i, hi⟩ := hM a
    rw [← hg i, OnePoint.pglMk_smul, OnePoint.smul_some_eq_ite] at hi
    have hn : g i 1 0 * p a + g i 1 1 ≠ 0 := by
      intro hn
      rw [ite_eq_left hn] at hi
      exact OnePoint.infty_ne_coe _ hi
    exact ⟨i, hn, OnePoint.coe_injective (by simpa only [ite_eq_right hn] using hi)⟩

end LowDimensionalTopology.Geometry.GeodesicRigidity.December2026
