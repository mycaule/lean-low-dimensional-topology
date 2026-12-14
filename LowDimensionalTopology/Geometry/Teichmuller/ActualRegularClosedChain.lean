/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticActualJoinNoCusp
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticLocalPolygonSubdivision

/-! Literal finite regular sides of an original embedded closed path form
one genuine cyclic corner loop. The original increasing clocks prove the
half-open cyclic simplicity convention, including the closing endpoint. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Topology

namespace LowDimensionalTopology.Geometry.Teichmuller
open LiZhongQC

/-- The closed images of a finite increasing parameter chain cover its full
closed interval. -/
theorem original_interval_subdivision_cover
    (n : ℕ) (τ : Fin (n + 2) → unitInterval) (hτ : Monotone τ)
    {u : unitInterval} (hu : u ∈ Icc (τ 0) (τ (Fin.last (n + 1)))) :
    ∃ i : Fin (n + 1), u ∈ Icc (τ i.castSucc) (τ i.succ) := by
  have hprefix (j : Fin (n + 2)) :
      u ∈ Icc (τ 0) (τ j) → ∃ i : Fin (n + 1), u ∈ Icc (τ i.castSucc) (τ i.succ) := by
    refine Fin.induction (motive := fun j => u ∈ Icc (τ 0) (τ j) →
      ∃ i : Fin (n + 1), u ∈ Icc (τ i.castSucc) (τ i.succ)) ?_ ?_ j
    · intro hu
      have hu0 : u = τ 0 := le_antisymm hu.2 hu.1
      refine ⟨0, ?_⟩
      rw [hu0]
      exact ⟨le_rfl, hτ (Fin.zero_le _)⟩
    · intro i ih hu
      by_cases hui : u ≤ τ i.castSucc
      · exact ih ⟨hu.1, hui⟩
      · exact ⟨i, (not_le.mp hui).le, hu.2⟩
  exact hprefix (Fin.last (n + 1)) hu

/-- A continuous increasing actual side clock has precisely its actual
closed original parameter interval as its image. -/
theorem actual_clock_range
    (σ : unitInterval → unitInterval) (hσ : Continuous σ) (hm : Monotone σ) :
    Set.range σ = Icc (σ 0) (σ 1) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨u, rfl⟩
    exact ⟨hm bot_le, hm le_top⟩
  · intro u hu
    obtain ⟨v, _, hv⟩ := intermediate_value_Icc
      (show (0 : unitInterval) ≤ 1 from zero_le_one) hσ.continuousOn hu
    exact ⟨v, hv⟩

/-- A finite regular chain of an original embedded closed path has all
cyclic corner-loop properties except the separately supplied no-cusp field. -/
theorem actual_regular_closed_chain_geometry
    {a : UpperHalfPlane} {φ : ℂ → ℂ} (γ : Path a a)
    (hγ : InjOn γ (Ico (0 : unitInterval) 1))
    (n : ℕ) (τ : Fin (n + 2) → unitInterval)
    (hτ0 : τ 0 = 0) (hτ1 : τ (Fin.last (n + 1)) = 1) (hτ : StrictMono τ)
    (c : Fin (n + 1) → ℝ → ℂ) (σ : Fin (n + 1) → unitInterval → unitInterval)
    (hside : ∀ i, IsRegularQuadraticArc φ (c i) ∧ Continuous (σ i) ∧ StrictMono (σ i) ∧
      σ i 0 = τ i.castSucc ∧ σ i 1 = τ i.succ ∧
      ∀ u : unitInterval, c i (u : ℝ) = (γ (σ i u) : ℂ)) :
    (∀ j, c j 1 = c (j + 1) 0) ∧
    (∀ i j : Fin (n + 1), ∀ s ∈ Ico (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1,
      c i s = c j t → i = j ∧ s = t) ∧
    (⋃ j, c j '' Icc 0 1) = (fun u : unitInterval => (γ u : ℂ)) '' univ := by
  have hstart (i : Fin (n + 1)) : c i 0 = (γ (τ i.castSucc) : ℂ) := by
    simpa [(hside i).2.2.2.1] using (hside i).2.2.2.2.2 0
  have hend (i : Fin (n + 1)) : c i 1 = (γ (τ i.succ) : ℂ) := by
    simpa [(hside i).2.2.2.2.1] using (hside i).2.2.2.2.2 1
  have hmem (i : Fin (n + 1)) (s : unitInterval) :
      σ i s ∈ Icc (τ i.castSucc) (τ i.succ) := by
    rw [← (hside i).2.2.2.1, ← (hside i).2.2.2.2.1]
    exact ⟨(hside i).2.2.1.monotone bot_le, (hside i).2.2.1.monotone le_top⟩
  have hmemIco (i : Fin (n + 1)) (s : unitInterval) (hs : s < 1) :
      σ i s ∈ Ico (0 : unitInterval) 1 := by
    refine ⟨bot_le, ?_⟩
    have hh : σ i s < τ i.succ :=
      ((hside i).2.2.1 hs).trans_eq (hside i).2.2.2.2.1
    exact hh.trans_le (by rw [← hτ1]; exact hτ.monotone (Fin.le_last _))
  refine ⟨?_, ?_, ?_⟩
  · intro j
    rw [hend, hstart]
    by_cases hj : j = Fin.last n
    · subst j
      simp only [Fin.last_add_one]
      have hlast : (Fin.last n).succ = Fin.last (n + 1) := by apply Fin.ext; rfl
      rw [hlast, hτ1]
      change (γ 1 : ℂ) = (γ (τ 0) : ℂ)
      rw [hτ0, γ.source, γ.target]
    · have hjlt : j < Fin.last n := lt_of_le_of_ne (Fin.le_last j) hj
      have he : (j + 1).castSucc = j.succ := by
        apply Fin.ext
        simpa only [Fin.val_castSucc, Fin.val_succ] using Fin.val_add_one_of_lt hjlt
      rw [he]
  · intro i j s hs t ht heq
    let u : unitInterval := ⟨s, hs.1, hs.2.le⟩
    let v : unitInterval := ⟨t, ht.1, ht.2.le⟩
    have hepath : γ (σ i u) = γ (σ j v) := UpperHalfPlane.coe_injective
      (((hside i).2.2.2.2.2 u).symm.trans (heq.trans ((hside j).2.2.2.2.2 v)))
    have hσeq := hγ (hmemIco i u hs.2) (hmemIco j v ht.2) hepath
    have hij : i = j := by
      apply le_antisymm
      · by_contra hnot
        have hji : j < i := not_le.mp hnot
        have hidx : j.succ ≤ i.castSucc := by change j.val + 1 ≤ i.val; omega
        have hlow := (hτ.monotone hidx).trans (hmem i u).1
        have hupp : σ j v < τ j.succ :=
          ((hside j).2.2.1 (show v < 1 from ht.2)).trans_eq (hside j).2.2.2.2.1
        exact not_lt_of_ge hlow (hσeq ▸ hupp)
      · by_contra hnot
        have hij : i < j := not_le.mp hnot
        have hidx : i.succ ≤ j.castSucc := by change i.val + 1 ≤ j.val; omega
        have hlow := (hτ.monotone hidx).trans (hmem j v).1
        have hupp : σ i u < τ i.succ :=
          ((hside i).2.2.1 (show u < 1 from hs.2)).trans_eq (hside i).2.2.2.2.1
        exact not_lt_of_ge hlow (hσeq ▸ hupp)
    subst j
    exact ⟨rfl, congrArg (fun u : unitInterval => (u : ℝ)) ((hside i).2.2.1.injective hσeq)⟩
  · ext z
    constructor
    · intro hz
      obtain ⟨j, hj⟩ := mem_iUnion.mp hz
      obtain ⟨t, ht, he⟩ := hj
      exact ⟨σ j ⟨t, ht⟩, mem_univ _, ((hside j).2.2.2.2.2 ⟨t, ht⟩).symm.trans he⟩
    · rintro ⟨u, _, rfl⟩
      obtain ⟨i, hi⟩ := original_interval_subdivision_cover n τ hτ.monotone
        (u := u) (by rw [hτ0, hτ1]; exact ⟨bot_le, le_top⟩)
      have hσrange := actual_clock_range (σ i) (hside i).2.1 (hside i).2.2.1.monotone
      rw [(hside i).2.2.2.1, (hside i).2.2.2.2.1] at hσrange
      obtain ⟨v, hv⟩ := hσrange.symm ▸ hi
      exact mem_iUnion.mpr ⟨i, ⟨(v : ℝ), v.property, by
        simpa only [hv] using (hside i).2.2.2.2.2 v⟩⟩

end LowDimensionalTopology.Geometry.Teichmuller
