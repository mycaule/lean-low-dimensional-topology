/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import LowDimensionalTopology.Geometry.Teichmuller.ActualRegularQuadraticArc
public import Mathlib.Data.Finset.Sort

/-! Finite covers by actual regular sides admit a common original-parameter
refinement. Every resulting side retains its actual increasing path clock. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Topology

namespace LowDimensionalTopology.Geometry.Teichmuller

/-- A finite cover of an original closed parameter interval by actual
regular quadratic sides. Overlap is allowed until the common refinement. -/
def HasFiniteActualRegularQuadraticCover {a b : UpperHalfPlane}
    (φ : ℂ → ℂ) (γ : Path a b) (s t : unitInterval) : Prop :=
  ∃ F : Finset (unitInterval × unitInterval),
    (∀ p ∈ F, s ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ t ∧
      HasActualRegularQuadraticArc φ γ p.1 p.2) ∧
    ∀ u ∈ Icc s t, ∃ p ∈ F, u ∈ Icc p.1 p.2

 theorem HasActualRegularQuadraticArc.finiteCover
    {a b : UpperHalfPlane} {φ : ℂ → ℂ} {γ : Path a b}
    {s t : unitInterval} (hst : s < t)
    (h : HasActualRegularQuadraticArc φ γ s t) :
    HasFiniteActualRegularQuadraticCover φ γ s t := by
  classical
  refine ⟨{(s, t)}, ?_, ?_⟩
  · intro p hp
    obtain rfl := Finset.mem_singleton.mp hp
    exact ⟨le_rfl, hst, le_rfl, h⟩
  · intro u hu
    exact ⟨(s, t), Finset.mem_singleton_self _, hu⟩

 theorem HasFiniteActualRegularQuadraticCover.trans
    {a b : UpperHalfPlane} {φ : ℂ → ℂ} {γ : Path a b}
    {s u t : unitInterval}
    (h : HasFiniteActualRegularQuadraticCover φ γ s u)
    (k : HasFiniteActualRegularQuadraticCover φ γ u t)
    (hsu : s ≤ u) (hut : u ≤ t) :
    HasFiniteActualRegularQuadraticCover φ γ s t := by
  classical
  obtain ⟨F, hF, hcF⟩ := h
  obtain ⟨G, hG, hcG⟩ := k
  refine ⟨F ∪ G, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · obtain ⟨hl, hlt, hr, hside⟩ := hF p hp
      exact ⟨hl, hlt, hr.trans hut, hside⟩
    · obtain ⟨hl, hlt, hr, hside⟩ := hG p hp
      exact ⟨hsu.trans hl, hlt, hr, hside⟩
  · intro x hx
    by_cases hxu : x ≤ u
    · obtain ⟨p, hp, hx⟩ := hcF x ⟨hx.1, hxu⟩
      exact ⟨p, Finset.mem_union_left _ hp, hx⟩
    · obtain ⟨p, hp, hx⟩ := hcG x ⟨(not_le.mp hxu).le, hx.2⟩
      exact ⟨p, Finset.mem_union_right _ hp, hx⟩

 theorem HasFiniteActualRegularQuadraticCover.map_subpath
    {a b : UpperHalfPlane} {φ : ℂ → ℂ} {γ : Path a b}
    {s t : unitInterval} (hst : s < t) {u v : unitInterval}
    (h : HasFiniteActualRegularQuadraticCover φ (γ.subpath s t) u v) :
    HasFiniteActualRegularQuadraticCover φ γ
      (Icc.convexComb s t u) (Icc.convexComb s t v) := by
  classical
  obtain ⟨F, hF, hcF⟩ := h
  let A := Icc.convexComb s t
  have hA : StrictMono A := by
    intro x y hxy
    change (Icc.convexComb s t x : ℝ) < (Icc.convexComb s t y : ℝ)
    simp only [Icc.coe_convexComb]
    nlinarith [mul_pos (sub_pos.mpr (show (s : ℝ) < t from hst))
      (sub_pos.mpr (show (x : ℝ) < y from hxy))]
  refine ⟨F.image (fun p => (A p.1, A p.2)), ?_, ?_⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hl, hlt, hr, hside⟩ := hF q hq
    exact ⟨hA.monotone hl, hA hlt, hA.monotone hr, hside.map_subpath hst⟩
  · intro x hx
    have hAI : x ∈ Icc (A 0) (A 1) :=
      ⟨(hA.monotone bot_le).trans hx.1, hx.2.trans (hA.monotone le_top)⟩
    obtain ⟨y, _, hy⟩ := intermediate_value_Icc (show (0 : unitInterval) ≤ 1 from zero_le_one)
      (Icc.continuous_convexComb s t).continuousOn hAI
    have hyuv : y ∈ Icc u v := by
      constructor
      · apply hA.le_iff_le.mp
        change A u ≤ Icc.convexComb s t y
        rw [hy]
        exact hx.1
      · apply hA.le_iff_le.mp
        change Icc.convexComb s t y ≤ A v
        rw [hy]
        exact hx.2
    obtain ⟨p, hp, hyp⟩ := hcF y hyuv
    refine ⟨(A p.1, A p.2), Finset.mem_image.mpr ⟨p, hp, rfl⟩, ?_⟩
    rw [← hy]
    exact ⟨hA.monotone hyp.1, hA.monotone hyp.2⟩

/-- An increasing finite chain of actual regular sides covers its full
closed original parameter interval. -/
theorem hasFiniteActualRegularQuadraticCover_of_subdivision
    {a b : UpperHalfPlane} {φ : ℂ → ℂ} {γ : Path a b}
    (n : ℕ) (τ : Fin (n + 2) → unitInterval) (hτ : StrictMono τ)
    (hside : ∀ i : Fin (n + 1),
      HasActualRegularQuadraticArc φ γ (τ i.castSucc) (τ i.succ)) :
    HasFiniteActualRegularQuadraticCover φ γ (τ 0) (τ (Fin.last (n + 1))) := by
  classical
  let F := Finset.univ.image (fun i : Fin (n + 1) => (τ i.castSucc, τ i.succ))
  refine ⟨F, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨hτ.monotone (Fin.zero_le _), hτ Fin.castSucc_lt_succ,
      hτ.monotone (Fin.le_last _), hside i⟩
  · have hprefix (j : Fin (n + 2)) :
        ∀ u ∈ Icc (τ 0) (τ j), ∃ i : Fin (n + 1), u ∈ Icc (τ i.castSucc) (τ i.succ) := by
      refine Fin.induction (motive := fun j => ∀ u ∈ Icc (τ 0) (τ j),
        ∃ i : Fin (n + 1), u ∈ Icc (τ i.castSucc) (τ i.succ)) ?_ ?_ j
      · intro u hu
        have hu0 : u = τ 0 := le_antisymm hu.2 hu.1
        refine ⟨0, ?_⟩
        rw [hu0]
        exact ⟨le_rfl, hτ.monotone (Fin.zero_le _)⟩
      · intro i ih u hu
        by_cases hui : u ≤ τ i.castSucc
        · exact ih u ⟨hu.1, hui⟩
        · exact ⟨i, (not_le.mp hui).le, hu.2⟩
    intro u hu
    obtain ⟨i, hi⟩ := hprefix (Fin.last (n + 1)) u hu
    exact ⟨(τ i.castSucc, τ i.succ), Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, hi⟩

/-- Finite covers on adjacent original intervals concatenate without any
change of the original path or any choice of new side clocks. -/
theorem hasFiniteActualRegularQuadraticCover_of_finite_covers
    {a b : UpperHalfPlane} {φ : ℂ → ℂ} {γ : Path a b}
    (n : ℕ) (τ : Fin (n + 2) → unitInterval) (hτ : StrictMono τ)
    (hside : ∀ i : Fin (n + 1),
      HasFiniteActualRegularQuadraticCover φ γ (τ i.castSucc) (τ i.succ)) :
    HasFiniteActualRegularQuadraticCover φ γ (τ 0) (τ (Fin.last (n + 1))) := by
  have hprefix (j : Fin (n + 1)) :
      HasFiniteActualRegularQuadraticCover φ γ (τ 0) (τ j.succ) := by
    refine Fin.induction (motive := fun j =>
      HasFiniteActualRegularQuadraticCover φ γ (τ 0) (τ j.succ)) ?_ ?_ j
    · exact hside 0
    · intro i ih
      exact ih.trans (hside i.succ)
        (hτ.monotone (Fin.zero_le _)) (hτ.monotone (Fin.castSucc_le_succ (i := i.succ)))
  exact hprefix (Fin.last n)

/-- A finite cover is refined at its actual endpoints. An adjacent interval
cannot contain another endpoint, so it lies in one of the original sides. -/
theorem HasFiniteActualRegularQuadraticCover.subdivision
    {a b : UpperHalfPlane} {φ : ℂ → ℂ} {γ : Path a b}
    {s t : unitInterval} (hst : s < t)
    (h : HasFiniteActualRegularQuadraticCover φ γ s t) :
    ∃ (n : ℕ) (τ : Fin (n + 2) → unitInterval),
      τ 0 = s ∧ τ (Fin.last (n + 1)) = t ∧ StrictMono τ ∧
      ∀ i : Fin (n + 1), HasActualRegularQuadraticArc φ γ (τ i.castSucc) (τ i.succ) := by
  classical
  obtain ⟨F, hF, hcF⟩ := h
  let cuts : Finset unitInterval := insert s (insert t
    ((F.image Prod.fst) ∪ (F.image Prod.snd)))
  have hs : s ∈ cuts := by simp only [cuts, Finset.mem_insert, true_or]
  have ht : t ∈ cuts := by simp only [cuts, Finset.mem_insert, true_or, or_true]
  have hcard : 2 ≤ cuts.card := Finset.one_lt_card.mpr ⟨s, hs, t, ht, hst.ne⟩
  let n := cuts.card - 2
  have hn : cuts.card = n + 2 := by dsimp only [n]; omega
  let e : Fin (n + 2) ↪o unitInterval := cuts.orderEmbOfFin hn
  have herange : Set.range e = (cuts : Set unitInterval) := Finset.range_orderEmbOfFin cuts hn
  have hcst (x : unitInterval) (hx : x ∈ cuts) : x ∈ Icc s t := by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨le_rfl, hst.le⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨hst.le, le_rfl⟩
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      have hp' := hF p hp
      exact ⟨hp'.1, hp'.2.1.le.trans hp'.2.2.1⟩
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      have hp' := hF p hp
      exact ⟨hp'.1.trans hp'.2.1.le, hp'.2.2.1⟩
  have hemem (i : Fin (n + 2)) : e i ∈ cuts := by
    change e i ∈ (cuts : Set unitInterval)
    rw [← herange]
    exact mem_range_self i
  have hmemrange (x : unitInterval) (hx : x ∈ cuts) : x ∈ Set.range e := by
    rw [herange]
    exact hx
  have he0 : e 0 = s := by
    obtain ⟨j, hj⟩ := hmemrange s hs
    exact le_antisymm ((e.monotone (Fin.zero_le j)).trans_eq hj) (hcst _ (hemem _)).1
  have he1 : e (Fin.last (n + 1)) = t := by
    obtain ⟨j, hj⟩ := hmemrange t ht
    exact le_antisymm (hcst _ (hemem _)).2 (hj ▸ e.monotone (Fin.le_last j))
  refine ⟨n, e, he0, he1, e.strictMono, ?_⟩
  intro i
  let m : unitInterval := Icc.convexComb (e i.castSucc) (e i.succ) ⟨1 / 2, by norm_num⟩
  have hmleft : e i.castSucc < m := by
    change (e i.castSucc : ℝ) < (m : ℝ)
    dsimp only [m]
    rw [Icc.coe_convexComb]
    have := e.strictMono (Fin.castSucc_lt_succ (i := i))
    change (e i.castSucc : ℝ) < (e i.succ : ℝ) at this
    norm_num
    linarith
  have hmright : m < e i.succ := by
    change (m : ℝ) < (e i.succ : ℝ)
    dsimp only [m]
    rw [Icc.coe_convexComb]
    have := e.strictMono (Fin.castSucc_lt_succ (i := i))
    change (e i.castSucc : ℝ) < (e i.succ : ℝ) at this
    norm_num
    linarith
  have hmst : m ∈ Icc s t :=
    ⟨(hcst _ (hemem _)).1.trans hmleft.le,
      hmright.le.trans (hcst _ (hemem _)).2⟩
  obtain ⟨p, hp, hmp⟩ := hcF m hmst
  have hpl : p.1 ∈ cuts := by
    apply Finset.mem_insert_of_mem
    apply Finset.mem_insert_of_mem
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
  have hpr : p.2 ∈ cuts := by
    apply Finset.mem_insert_of_mem
    apply Finset.mem_insert_of_mem
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
  have hleft : p.1 ≤ e i.castSucc := by
    by_contra hnot
    obtain ⟨j, hj⟩ := hmemrange p.1 hpl
    have hjl : i.castSucc < j := e.lt_iff_lt.mp (by rw [hj]; exact not_le.mp hnot)
    have hjr : j < i.succ := e.lt_iff_lt.mp (by rw [hj]; exact hmp.1.trans_lt hmright)
    have hjl' : i.val < j.val := hjl
    have hjr' : j.val < i.val + 1 := hjr
    omega
  have hright : e i.succ ≤ p.2 := by
    by_contra hnot
    obtain ⟨j, hj⟩ := hmemrange p.2 hpr
    have hjl : i.castSucc < j := e.lt_iff_lt.mp (by rw [hj]; exact hmleft.trans_le hmp.2)
    have hjr : j < i.succ := e.lt_iff_lt.mp (by rw [hj]; exact not_le.mp hnot)
    have hjl' : i.val < j.val := hjl
    have hjr' : j.val < i.val + 1 := hjr
    omega
  exact (hF p hp).2.2.2.restrict hleft (e.strictMono (Fin.castSucc_lt_succ (i := i))) hright

end LowDimensionalTopology.Geometry.Teichmuller
