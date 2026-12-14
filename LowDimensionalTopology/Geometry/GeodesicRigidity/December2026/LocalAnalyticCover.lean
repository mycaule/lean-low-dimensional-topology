module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter04.AnalyticZeroLines
public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter04.CountableBranches
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.December2026

/-- A branch on a rational interval; rational intervals make all refinements countable. -/
structure AnalyticPiece where
  left : ℚ
  right : ℚ
  map : ℝ → ℝ
  analytic : AnalyticOnNhd ℝ map (Ioo (left : ℝ) right)

def AnalyticPiece.domain (b : AnalyticPiece) : Set ℝ := Ioo (b.left : ℝ) b.right

/-- Countably many analytic graphs cover the pairs `(p a, f a)`. -/
def AnalyticGraphCover {α : Type*} (p f : α → ℝ) : Prop :=
  ∃ C : Set AnalyticPiece, C.Countable ∧
    ∀ a, ∃ b ∈ C, p a ∈ b.domain ∧ b.map (p a) = f a

theorem rational_interval_at {U : Set ℝ} (hU : IsOpen U) {x : ℝ} (hx : x ∈ U) :
    ∃ a b : ℚ, x ∈ Ioo (a : ℝ) b ∧ Ioo (a : ℝ) b ⊆ U := by
  obtain ⟨l, u, hxl, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds hx)
  obtain ⟨a, hla, hax⟩ := exists_rat_btwn hxl.1
  obtain ⟨b, hxb, hbu⟩ := exists_rat_btwn hxl.2
  exact ⟨a, b, ⟨hax, hxb⟩, fun _ ht ↦ hsub ⟨hla.trans ht.1, ht.2.trans hbu⟩⟩

theorem AnalyticGraphCover.of_family {α ι : Type*} [Countable ι] {p f : α → ℝ}
    (U : ι → Set ℝ) (r : ι → ℝ → ℝ) (hU : ∀ i, IsOpen (U i))
    (hr : ∀ i, AnalyticOnNhd ℝ (r i) (U i))
    (hcover : ∀ a, ∃ i, p a ∈ U i ∧ r i (p a) = f a) : AnalyticGraphCover p f := by
  classical
  let branch (k : ι × ℚ × ℚ) : AnalyticPiece :=
    if h : Ioo (k.2.1 : ℝ) k.2.2 ⊆ U k.1 then
      ⟨k.2.1, k.2.2, r k.1, (hr k.1).mono h⟩
    else ⟨0, 1, fun _ ↦ 0, analyticOnNhd_const⟩
  refine ⟨range branch, countable_range _, fun a ↦ ?_⟩
  obtain ⟨i, hi, he⟩ := hcover a
  obtain ⟨l, u, hmem, hsub⟩ := rational_interval_at (hU i) hi
  refine ⟨branch (i, l, u), mem_range_self _, ?_⟩
  simpa only [branch, dite_eq_left hsub, AnalyticPiece.domain] using And.intro hmem he

theorem AnalyticGraphCover.reindex {α β : Type*} {p f : α → ℝ}
    (h : AnalyticGraphCover p f) (g : β → α) : AnalyticGraphCover (p ∘ g) (f ∘ g) := by
  obtain ⟨C, hC, hcov⟩ := h
  exact ⟨C, hC, fun b ↦ hcov (g b)⟩

theorem AnalyticGraphCover.congr {α : Type*} {p f g : α → ℝ}
    (h : AnalyticGraphCover p f) (he : ∀ a, f a = g a) : AnalyticGraphCover p g := by
  obtain ⟨C, hC, hcov⟩ := h
  exact ⟨C, hC, fun a ↦ by simpa only [he a] using hcov a⟩

theorem AnalyticGraphCover.analytic {α : Type*} (p : α → ℝ) (f : ℝ → ℝ)
    (hf : AnalyticOnNhd ℝ f univ) : AnalyticGraphCover p (f ∘ p) := by
  exact .of_family (ι := Unit) (fun _ ↦ univ) (fun _ ↦ f)
    (fun _ ↦ isOpen_univ) (fun _ ↦ hf) (fun _ ↦ ⟨(), mem_univ _, rfl⟩)

theorem AnalyticGraphCover.id {α : Type*} (p : α → ℝ) : AnalyticGraphCover p p :=
  .analytic p (fun x ↦ x) analyticOnNhd_id

theorem AnalyticGraphCover.const {α : Type*} (p : α → ℝ) (c : ℝ) :
    AnalyticGraphCover p (fun _ ↦ c) := .analytic p (fun _ ↦ c) analyticOnNhd_const

theorem AnalyticGraphCover.sub {α : Type*} {p f g : α → ℝ}
    (hf : AnalyticGraphCover p f) (hg : AnalyticGraphCover p g) :
    AnalyticGraphCover p (fun a ↦ f a - g a) := by
  obtain ⟨C, hC, hCf⟩ := hf
  obtain ⟨D, hD, hDg⟩ := hg
  let : Countable C := hC.to_subtype
  let : Countable D := hD.to_subtype
  apply AnalyticGraphCover.of_family (ι := C × D)
    (fun b ↦ b.1.1.domain ∩ b.2.1.domain) (fun b x ↦ b.1.1.map x - b.2.1.map x)
  · intro b
    exact isOpen_Ioo.inter isOpen_Ioo
  · intro b x hx
    exact (b.1.1.analytic x hx.1).sub (b.2.1.analytic x hx.2)
  · intro a
    obtain ⟨b, hb, hpb, hbf⟩ := hCf a
    obtain ⟨c, hc, hpc, hcg⟩ := hDg a
    exact ⟨(⟨b, hb⟩, ⟨c, hc⟩), ⟨hpb, hpc⟩, by rw [hbf, hcg]⟩

theorem AnalyticGraphCover.trans {α : Type*} {p f g : α → ℝ}
    (hf : AnalyticGraphCover p f) (hg : AnalyticGraphCover f g) : AnalyticGraphCover p g := by
  obtain ⟨C, hC, hCf⟩ := hf
  obtain ⟨D, hD, hDg⟩ := hg
  let : Countable C := hC.to_subtype
  let : Countable D := hD.to_subtype
  let U (b : C × D) := {x | x ∈ b.1.1.domain ∧ b.1.1.map x ∈ b.2.1.domain}
  apply AnalyticGraphCover.of_family U (fun b x ↦ b.2.1.map (b.1.1.map x))
  · intro b
    exact b.1.1.analytic.continuousOn.isOpen_inter_preimage isOpen_Ioo isOpen_Ioo
  · intro b x hx
    exact (b.2.1.analytic _ hx.2).comp (b.1.1.analytic x hx.1)
  · intro a
    obtain ⟨b, hb, hpb, hbf⟩ := hCf a
    obtain ⟨c, hc, hpc, hcg⟩ := hDg a
    exact ⟨(⟨b, hb⟩, ⟨c, hc⟩), ⟨hpb, by rwa [hbf]⟩, by simpa only [hbf] using hcg⟩

theorem analytic_eqOn_of_uncountable {I : Set ℝ} {f g : ℝ → ℝ}
    (hf : AnalyticOnNhd ℝ f I) (hg : AnalyticOnNhd ℝ g I) (hI : IsPreconnected I)
    (hheavy : ¬ {x ∈ I | f x = g x}.Countable) : EqOn f g I := by
  intro x hx
  by_contra hn
  apply hheavy
  simpa only [Pi.sub_apply, sub_eq_zero] using AnalyticZeroLines.countable_zeros_of_analyticOnNhd
    (hf.sub hg) hI ⟨x, hx, sub_ne_zero.mpr hn⟩

end LowDimensionalTopology.Geometry.GeodesicRigidity.December2026
