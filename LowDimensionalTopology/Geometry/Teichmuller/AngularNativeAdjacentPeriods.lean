/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.AngularCuffStripAvoidance
public import LowDimensionalTopology.Geometry.Hyperbolic.Metric.CommonOrthogonals

/-! The actual previous and next cut lifts around the first crossing, with
their original full-period brackets and genuinely empty crossing gaps. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

/-- The complete clock of a multiplied frame is the literal image clock. -/
theorem stripClock_mul_range (D A : Deck) :
    range (stripClock (D * A)) = (D • · : ℍ → ℍ) '' range (stripClock A) := by
  ext z
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨stripClock A r, mem_range_self _, (mul_smul D A _).symm⟩
  · rintro ⟨z, ⟨r, rfl⟩, rfl⟩
    exact smul_mem_stripClock D A (mem_range_self r)

/-- A common isometry preserves disjoint complete clock images. -/
theorem disjoint_mul_stripClocks (D A B : Deck)
    (h : Disjoint (range (stripClock A)) (range (stripClock B))) :
    Disjoint (range (stripClock (D * A))) (range (stripClock (D * B))) := by
  have he (A : Deck) : range (stripClock (D * A)) = (D • · : ℍ → ℍ) '' range (stripClock A) := by
    ext z
    constructor
    · rintro ⟨r, rfl⟩
      exact ⟨stripClock A r, mem_range_self _, (mul_smul D A _).symm⟩
    · rintro ⟨z, ⟨r, rfl⟩, rfl⟩
      exact smul_mem_stripClock D A (mem_range_self r)
  rw [he, he]
  exact disjoint_image_of_injective (MulAction.injective D) h

theorem stripLine_mul (D A : Deck) :
    (HalfPlaneLine.vertical 0).realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ (D * A)) =
      ((HalfPlaneLine.vertical 0).realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ A)).realGLMap
        (Matrix.SpecialLinearGroup.mapGL ℝ D) := by
  apply HalfPlaneLine.carrier_injective
  simp only [HalfPlaneLine.realGLMap_carrier, image_image]
  congr 1
  funext z
  change (D * A) • z = D • (A • z)
  exact mul_smul _ _ _

theorem hDisjoint_mul_stripLines (D A B : Deck)
    (h : ((HalfPlaneLine.vertical 0).realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ A)).HDisjoint
      ((HalfPlaneLine.vertical 0).realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ B))) :
    ((HalfPlaneLine.vertical 0).realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ (D * A))).HDisjoint
      ((HalfPlaneLine.vertical 0).realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ (D * B))) := by
  rw [stripLine_mul, stripLine_mul]
  apply HalfPlaneLine.hDisjoint_realGL_image _ _ _ _ (Matrix.SpecialLinearGroup.mapGL ℝ D)
    ?_ (HalfPlaneLine.realGLMap_carrier _ _).symm (HalfPlaneLine.realGLMap_carrier _ _).symm h
  change 0 < D.val.det
  rw [D.property]
  norm_num

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
namespace LowDimensionalTopology.Geometry.Surfaces.NativeOnCutCrossingPeriodData
open Hyperbolic Teichmuller.AngularTwist
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ
variable {X : Type} [TopologicalSpace X] {p : ℍ → X} {Γ : Subgroup Deck}
    {Z : Set X} {b : LiZhongQC.Loop X} {T : ℝ} {n : ℕ}

/-- The last crossing in the preceding actual period. -/
def previousFrame (d : NativeOnCutCrossingPeriodData p Γ Z b T n) : Deck :=
  d.deck⁻¹ * d.normalizerExtension (n - 1)

/-- The first crossing after the central crossing. -/
def nextFrame (d : NativeOnCutCrossingPeriodData p Γ Z b T n) : Deck := d.normalizerExtension 1

def previousTime (d : NativeOnCutCrossingPeriodData p Γ Z b T n) : ℝ := d.cutExtension (n - 1) - T

def nextTime (d : NativeOnCutCrossingPeriodData p Γ Z b T n) : ℝ := d.cutExtension 1

theorem normalizer_ranges_disjoint (d : NativeOnCutCrossingPeriodData p Γ Z b T n)
    (j k : Fin (n + 1)) (hjk : j ≠ k) :
    Disjoint (range (stripClock (d.normalizer j))) (range (stripClock (d.normalizer k))) := by
  rw [show range (stripClock (d.normalizer j)) = _ from translated_imaginaryAxisParam_range _,
    show range (stripClock (d.normalizer k)) = _ from translated_imaginaryAxisParam_range _]
  exact (d.pairwise_disjoint hjk).2.2

theorem previousFrame_mem (d : NativeOnCutCrossingPeriodData p Γ Z b T n) : d.previousFrame ∈ Γ := by
  rw [previousFrame, d.normalizerExtension_le (n - 1) (by omega)]
  exact Γ.mul_mem (Γ.inv_mem d.deck_mem) (d.normalizer_mem _)

theorem nextFrame_mem (d : NativeOnCutCrossingPeriodData p Γ Z b T n) (hn : 2 ≤ n) : d.nextFrame ∈ Γ := by
  rw [nextFrame, d.normalizerExtension_le 1 (by omega)]
  exact d.normalizer_mem _

/-- With at least two crossings, both neighbours lie strictly inside the
preceding and following original full periods. -/
theorem neighbor_bounds (d : NativeOnCutCrossingPeriodData p Γ Z b T n) (hn : 2 ≤ n) :
    d.previousTime ∈ Ioo (-T) 0 ∧ d.nextTime ∈ Ioo 0 T := by
  let j : Fin (n + 1) := ⟨n - 1, by omega⟩
  let k : Fin (n + 1) := ⟨1, by omega⟩
  have hj0 := d.cuts.strictMono (show (0 : Fin (n + 1)) < j by change 0 < n - 1; omega)
  have hjn := d.cuts.strictMono (show j < Fin.last n by change n - 1 < n; omega)
  have hk0 := d.cuts.strictMono (show (0 : Fin (n + 1)) < k by change 0 < 1; omega)
  have hkn := d.cuts.strictMono (show k < Fin.last n by change 1 < n; omega)
  rw [d.cuts_zero] at hj0 hk0
  rw [d.cuts_last] at hjn hkn
  unfold previousTime nextTime
  rw [d.cutExtension_le (n - 1) (by omega), d.cutExtension_le 1 (by omega)]
  change (d.cuts j - T ∈ Ioo (-T) 0) ∧ d.cuts k ∈ Ioo 0 T
  constructor <;> constructor <;> linarith

theorem central_crossing (d : NativeOnCutCrossingPeriodData p Γ Z b T n) :
    d.clock 0 ∈ range (stripClock (d.normalizer 0)) := by
  change d.clock 0 ∈ range (fun r : ℝ => d.normalizer 0 • imaginaryAxisParam r)
  simpa only [d.cuts_zero] using d.crossing 0

theorem previous_crossing (d : NativeOnCutCrossingPeriodData p Γ Z b T n) :
    d.clock d.previousTime ∈ range (stripClock d.previousFrame) := by
  have he : d.clock d.previousTime = d.deck⁻¹ • d.clock (d.cutExtension (n - 1)) := by
    have hh := d.equivariance d.previousTime
    rw [show d.previousTime + T = d.cutExtension (n - 1) by simp [previousTime]] at hh
    rw [hh, inv_smul_smul]
  rw [he]
  apply smul_mem_stripClock
  rw [d.cutExtension_le (n - 1) (by omega), d.normalizerExtension_le (n - 1) (by omega)]
  exact d.crossing _

theorem next_crossing (d : NativeOnCutCrossingPeriodData p Γ Z b T n) (hn : 2 ≤ n) :
    d.clock d.nextTime ∈ range (stripClock d.nextFrame) := by
  unfold nextTime nextFrame
  rw [d.cutExtension_le 1 (by omega), d.normalizerExtension_le 1 (by omega)]
  exact d.crossing _

theorem previous_gap [ChartedSpace ℂ X] (d : NativeOnCutCrossingPeriodData p Γ Z b T n)
    (hn : 2 ≤ n) (hp : LiZhongQC.IsUniformization Γ p) :
    ∀ r ∈ Ioo d.previousTime 0, p (d.clock r) ∉ Z := by
  intro r hr hZ
  let j : Fin n := ⟨n - 1, by omega⟩
  have hlast : j.succ = Fin.last n := Fin.ext (by dsimp [j]; omega)
  have hlo : d.cuts j.castSucc < r + T := by
    have h := hr.1
    unfold previousTime at h
    rw [d.cutExtension_le (n - 1) (by omega)] at h
    change d.cuts j.castSucc - T < r at h
    linarith
  have hhi : r + T < d.cuts j.succ := by rw [hlast, d.cuts_last]; linarith [hr.2]
  apply d.gap j (r + T) ⟨hlo, hhi⟩
  rw [d.equivariance, LiZhongQC.s30a_p_smul hp d.deck_mem]
  exact hZ

theorem next_gap (d : NativeOnCutCrossingPeriodData p Γ Z b T n) (hn : 2 ≤ n) :
    ∀ r ∈ Ioo 0 d.nextTime, p (d.clock r) ∉ Z := by
  intro r hr
  apply d.gap (⟨0, by omega⟩ : Fin n) r
  constructor
  · simpa only [Fin.castSucc_mk, Fin.mk_zero, d.cuts_zero] using hr.1
  · have he : (⟨0, by omega⟩ : Fin n).succ = (⟨1, by omega⟩ : Fin (n + 1)) := Fin.ext rfl
    rw [he]
    simpa only [nextTime, d.cutExtension_le 1 (by omega)] using hr.2

/-- The four endpoint barriers needed to locate the actual new axis. -/
theorem neighbor_disjoint (d : NativeOnCutCrossingPeriodData p Γ Z b T n) (hn : 2 ≤ n) :
    Disjoint (range (stripClock (d.deck⁻¹ * d.normalizer 0))) (range (stripClock d.previousFrame)) ∧
    Disjoint (range (stripClock (d.normalizer 0))) (range (stripClock d.previousFrame)) ∧
    Disjoint (range (stripClock (d.normalizer 0))) (range (stripClock d.nextFrame)) ∧
    Disjoint (range (stripClock (d.deck * d.normalizer 0))) (range (stripClock d.nextFrame)) := by
  let j : Fin (n + 1) := ⟨n - 1, by omega⟩
  let k : Fin (n + 1) := ⟨1, by omega⟩
  have hj0 : (0 : Fin (n + 1)) ≠ j := by intro he; have := congrArg Fin.val he; dsimp [j] at this; omega
  have hjn : Fin.last n ≠ j := by intro he; have := congrArg Fin.val he; dsimp [j] at this; omega
  have hk0 : (0 : Fin (n + 1)) ≠ k := by intro he; have := congrArg Fin.val he; dsimp [k] at this; omega
  have hkn : Fin.last n ≠ k := by intro he; have := congrArg Fin.val he; dsimp [k] at this; omega
  have hprev : d.previousFrame = d.deck⁻¹ * d.normalizer j := by
    rw [previousFrame, d.normalizerExtension_le (n - 1) (by omega)]
  have hnext : d.nextFrame = d.normalizer k := by rw [nextFrame, d.normalizerExtension_le 1 (by omega)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hprev]
    exact disjoint_mul_stripClocks _ _ _ (d.normalizer_ranges_disjoint 0 j hj0)
  · have hh := disjoint_mul_stripClocks d.deck⁻¹ _ _ (d.normalizer_ranges_disjoint (Fin.last n) j hjn)
    rw [d.normalizer_last] at hh
    have he : d.deck⁻¹ * (d.deck * d.normalizer 0) = d.normalizer 0 := by group
    rw [he, ← hprev] at hh
    exact hh
  · rw [hnext]
    exact d.normalizer_ranges_disjoint 0 k hk0
  · rw [hnext, ← d.normalizer_last]
    exact d.normalizer_ranges_disjoint (Fin.last n) k hkn

/-- The previous and next lifts are genuinely ultraparallel to the central one. -/
theorem neighbor_central_hDisjoint (d : NativeOnCutCrossingPeriodData p Γ Z b T n) (hn : 2 ≤ n) :
    ((HalfPlaneLine.vertical 0).realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ (d.normalizer 0))).HDisjoint
      ((HalfPlaneLine.vertical 0).realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ d.previousFrame)) ∧
    ((HalfPlaneLine.vertical 0).realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ (d.normalizer 0))).HDisjoint
      ((HalfPlaneLine.vertical 0).realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ d.nextFrame)) := by
  let j : Fin (n + 1) := ⟨n - 1, by omega⟩
  let k : Fin (n + 1) := ⟨1, by omega⟩
  have hjn : Fin.last n ≠ j := by intro he; have := congrArg Fin.val he; dsimp [j] at this; omega
  have hk0 : (0 : Fin (n + 1)) ≠ k := by intro he; have := congrArg Fin.val he; dsimp [k] at this; omega
  constructor
  · have hh := hDisjoint_mul_stripLines d.deck⁻¹ _ _ (d.pairwise_disjoint hjn)
    rw [d.normalizer_last] at hh
    have he : d.deck⁻¹ * (d.deck * d.normalizer 0) = d.normalizer 0 := by group
    rw [he] at hh
    have hprev : d.previousFrame = d.deck⁻¹ * d.normalizer j := by
      rw [previousFrame, d.normalizerExtension_le (n - 1) (by omega)]
    rw [← hprev] at hh
    exact hh
  · unfold nextFrame
    rw [d.normalizerExtension_le 1 (by omega)]
    exact d.pairwise_disjoint hk0

theorem previous_trace [ChartedSpace ℂ X] (d : NativeOnCutCrossingPeriodData p Γ Z b T n)
    (hp : LiZhongQC.IsUniformization Γ p) : p '' range (stripClock d.previousFrame) = Z := by
  rw [previousFrame, stripClock_mul_range, image_image]
  change (fun z : ℍ => p (d.deck⁻¹ • z)) '' range (stripClock (d.normalizerExtension (n - 1))) = Z
  simp only [LiZhongQC.s30a_p_smul hp (Γ.inv_mem d.deck_mem)]
  rw [d.normalizerExtension_le (n - 1) (by omega)]
  exact d.trace _

theorem next_trace (d : NativeOnCutCrossingPeriodData p Γ Z b T n) (hn : 2 ≤ n) :
    p '' range (stripClock d.nextFrame) = Z := by
  rw [nextFrame, d.normalizerExtension_le 1 (by omega)]
  exact d.trace _

theorem neighbor_clock_ne (d : NativeOnCutCrossingPeriodData p Γ Z b T n) (hn : 2 ≤ n) :
    range d.clock ≠ range (stripClock (d.normalizer 0)) ∧
    range d.clock ≠ range (stripClock d.previousFrame) ∧
    range d.clock ≠ range (stripClock d.nextFrame) := by
  have hd := d.neighbor_disjoint hn
  refine ⟨?_, ?_, ?_⟩
  · intro he
    exact disjoint_left.mp hd.2.2.1 (he.subset (mem_range_self d.nextTime)) (d.next_crossing hn)
  · intro he
    exact disjoint_left.mp hd.2.1 d.central_crossing (he.subset (mem_range_self 0))
  · intro he
    exact disjoint_left.mp hd.2.2.1 d.central_crossing (he.subset (mem_range_self 0))

end LowDimensionalTopology.Geometry.Surfaces.NativeOnCutCrossingPeriodData
