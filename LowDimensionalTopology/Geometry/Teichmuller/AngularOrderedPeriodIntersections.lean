/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.AngularDeformedAxisClock
public import LowDimensionalTopology.Geometry.Teichmuller.AngularNativeAdjacentPeriods
public import LowDimensionalTopology.Geometry.Hyperbolic.Geodesic.EquivariantAxisUniqueness

/-! Every actual cuff crossed in one original period meets the genuine target
axis once, in the same order, including the exact repeated endpoint clock. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Surfaces.NativeOnCutCrossingPeriodData
open Hyperbolic Fuchsian Mobius Teichmuller.AngularTwist
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ
variable {X : Type} [TopologicalSpace X] {p : ℍ → X} {Γ : Subgroup Deck}
    {Z : Set X} {b : LiZhongQC.Loop X} {T : ℝ} {n : ℕ}

/-- The actual new full-period axis crosses all actual image cuffs in the
original order, with the same real source clock at the repeated endpoint. -/
theorem exists_ordered_deformed_axis_intersections [ChartedSpace ℂ X]
    (d : NativeOnCutCrossingPeriodData p Γ Z b T n) (hn : 0 < n)
    (hp : LiZhongQC.IsUniformization Γ p) (s : ℝ) (hs : 0 < s)
    (t : ℝ) (F : ℍ ≃ₜ ℍ) (hF : IsAngularPlaneLift p s hs t F)
    (E : Deck) (hequiv : ∀ z : ℍ, F (d.deck • z) = E • F z)
    (hD : realSLMobius d.deck ≠ 1) (htD : 4 < (Matrix.trace d.deck.val) ^ 2)
    (htE : 4 < (Matrix.trace E.val) ^ 2) :
    ∃ δ : ℝ → ℍ, IsHGeodesicParam δ ∧
      (∀ u, δ (u + hTranslationLength (hSLIsometry E)) = E • δ u) ∧
      ∃ (r : Fin (n + 1) → ℝ) (w : Fin (n + 1) → ℝ),
        Monotone r ∧ r 0 = 0 ∧ r (Fin.last n) = hTranslationLength (hSLIsometry E) ∧
        (∀ j, F (stripClock (d.normalizer j) (w j)) = δ (r j)) ∧ w (Fin.last n) = w 0 := by
  have hE := realSLMobius_ne_one_of_trace_sq_gt_four E htE
  have haxis := (equivariant_hGeodesic_axis_and_period d.deck hD htD d.geodesic T d.equivariance).1
  obtain ⟨δ, hδ, hδperiod, w₀, hδzero⟩ := exists_deformed_axis_clock_at_cuff d.deck E
    hD htD hE htE F hequiv d.clock haxis (d.normalizer 0) d.central_crossing (d.clock_trace_ne hn 0)
  let ell := hTranslationLength (hSLIsometry E)
  have hell : 0 < ell := hHyperbolic_translationLength_pos E hE htE
  have hδlast : δ ell = E • δ 0 := by simpa only [zero_add] using hδperiod 0
  let δ₀ : ℝ → ℍ := F.symm ∘ δ
  have hδ₀ : Continuous δ₀ := F.symm.continuous.comp hδ.1.continuous
  have hzero : δ₀ 0 ∈ range (stripClock (d.normalizer 0)) := by
    change F.symm (δ 0) ∈ _
    rw [hδzero, F.symm_apply_apply]
    exact mem_range_self w₀
  have hlast : δ₀ ell ∈ range (stripClock (d.normalizer (Fin.last n))) := by
    have he : F.symm (δ ell) = d.deck • stripClock (d.normalizer 0) w₀ := by
      apply F.injective
      rw [F.apply_symm_apply, hequiv, hδlast, hδzero]
    change F.symm (δ ell) ∈ _
    rw [he, d.normalizer_last]
    exact smul_mem_stripClock _ _ (mem_range_self w₀)
  have hcross (j : Fin (n + 1)) : d.clock (d.cuts j) ∈ range (stripClock (d.normalizer j)) := d.crossing j
  have hsourceLast : d.clock T ∈ range (stripClock (d.normalizer (Fin.last n))) := by
    simpa only [d.cuts_last] using hcross (Fin.last n)
  have hits (j : Fin (n + 1)) : ∃ u ∈ Icc 0 ell, δ u ∈ F '' range (stripClock (d.normalizer j)) := by
    by_cases hj0 : j = 0
    · subst j
      exact ⟨0, ⟨le_rfl, hell.le⟩, δ₀ 0, hzero, F.apply_symm_apply _⟩
    by_cases hjlast : j = Fin.last n
    · subst j
      exact ⟨ell, ⟨hell.le, le_rfl⟩, δ₀ ell, hlast, F.apply_symm_apply _⟩
    have hjpos : (0 : Fin (n + 1)) < j := lt_of_le_of_ne (Fin.zero_le _) (Ne.symm hj0)
    have hjlt : j < Fin.last n := lt_of_le_of_ne (Fin.le_last _) hjlast
    have hjcuts0 := d.cuts.strictMono hjpos
    have hjcutsT := d.cuts.strictMono hjlt
    rw [d.cuts_zero] at hjcuts0
    rw [d.cuts_last] at hjcutsT
    obtain ⟨u, hu, hju⟩ := continuous_path_crosses_intermediate_stripClock d.geodesic
      (d.normalizer 0) (d.normalizer j) (d.normalizer (Fin.last n)) hjcuts0 hjcutsT
      d.central_crossing (hcross j) hsourceLast (d.clock_trace_ne hn j)
      (d.normalizer_ranges_disjoint 0 j (Ne.symm hj0))
      (d.normalizer_ranges_disjoint (Fin.last n) j (Ne.symm hjlast))
      δ₀ hell.le hδ₀.continuousOn hzero hlast
    exact ⟨u, hu, δ₀ u, hju, F.apply_symm_apply _⟩
  choose r hr hhit using hits
  have htargetDisjoint (j k : Fin (n + 1)) (hjk : j ≠ k) :
      Disjoint (F '' range (stripClock (d.normalizer j))) (F '' range (stripClock (d.normalizer k))) :=
    disjoint_image_of_injective F.injective (d.normalizer_ranges_disjoint j k hjk)
  have htargetLine (j : Fin (n + 1)) : IsHalfPlaneHLine (F '' range (stripClock (d.normalizer j))) :=
    hF.stripClock_image _ (LiZhongQC.s30a_p_smul hp (d.normalizer_mem j))
  have unique_hit (j : Fin (n + 1)) {u v : ℝ}
      (hu : δ u ∈ F '' range (stripClock (d.normalizer j)))
      (hv : δ v ∈ F '' range (stripClock (d.normalizer j))) : u = v := by
    by_contra hne
    have he : range δ = F '' range (stripClock (d.normalizer j)) :=
      isHLine_eq_of_two_points hδ.2 (htargetLine j) (hδ.1.injective.ne hne)
        (mem_range_self u) (mem_range_self v) hu hv
    obtain ⟨k, hjk⟩ : ∃ k : Fin (n + 1), j ≠ k := by
      by_cases hj0 : j = 0
      · refine ⟨Fin.last n, ?_⟩
        intro h
        have hv := congrArg Fin.val (hj0.symm.trans h)
        simp only [Fin.val_zero, Fin.val_last] at hv
        omega
      · exact ⟨0, hj0⟩
    exact disjoint_left.mp (htargetDisjoint j k hjk) (he.subset (mem_range_self (r k))) (hhit k)
  have hrzero : r 0 = 0 := unique_hit 0 (hhit 0) ⟨δ₀ 0, hzero, F.apply_symm_apply _⟩
  have hrlast : r (Fin.last n) = ell := unique_hit _ (hhit _) ⟨δ₀ ell, hlast, F.apply_symm_apply _⟩
  have hrmono : Monotone r := by
    intro j k hjk
    by_cases heq : j = k
    · subst k
      exact le_rfl
    have hjk' : j < k := lt_of_le_of_ne hjk heq
    by_cases hj0 : j = 0
    · rw [hj0, hrzero]
      exact (hr k).1
    have hjpos : (0 : Fin (n + 1)) < j := lt_of_le_of_ne (Fin.zero_le _) (Ne.symm hj0)
    have hjcuts0 := d.cuts.strictMono hjpos
    rw [d.cuts_zero] at hjcuts0
    have hkpoint : δ₀ (r k) ∈ range (stripClock (d.normalizer k)) := by
      obtain ⟨z, hz, he⟩ := hhit k
      change F.symm (δ (r k)) ∈ _
      rw [← he, F.symm_apply_apply]
      exact hz
    obtain ⟨u, hu, hju⟩ := continuous_path_crosses_intermediate_stripClock d.geodesic
      (d.normalizer 0) (d.normalizer j) (d.normalizer k) hjcuts0 (d.cuts.strictMono hjk')
      d.central_crossing (hcross j) (hcross k) (d.clock_trace_ne hn j)
      (d.normalizer_ranges_disjoint 0 j (Ne.symm hj0))
      (d.normalizer_ranges_disjoint k j (Ne.symm heq))
      δ₀ (hr k).1 hδ₀.continuousOn hzero hkpoint
    have he : u = r j := unique_hit j ⟨δ₀ u, hju, F.apply_symm_apply _⟩ (hhit j)
    exact he ▸ hu.2
  have hex (j : Fin (n + 1)) : ∃ w, F (stripClock (d.normalizer j) w) = δ (r j) := by
    obtain ⟨z, ⟨w, hw⟩, hFz⟩ := hhit j
    exact ⟨w, (congrArg F hw).trans hFz⟩
  choose w hw using hex
  have hwperiod : w (Fin.last n) = w 0 := by
    have hzeroClock := hw 0
    rw [hrzero] at hzeroClock
    have he : F (stripClock (d.normalizer (Fin.last n)) (w (Fin.last n))) =
        F (stripClock (d.normalizer (Fin.last n)) (w 0)) := by
      rw [hw, hrlast, hδlast, ← hzeroClock, d.normalizer_last]
      change E • F (stripClock (d.normalizer 0) (w 0)) =
        F ((d.deck * d.normalizer 0) • imaginaryAxisParam (w 0))
      rw [mul_smul, hequiv]
      rfl
    exact (stripClock_isHGeodesicParam _).1.injective (F.injective he)
  exact ⟨δ, hδ, hδperiod, r, w, hrmono, hrzero, hrlast, hw, hwperiod⟩

end LowDimensionalTopology.Geometry.Surfaces.NativeOnCutCrossingPeriodData
