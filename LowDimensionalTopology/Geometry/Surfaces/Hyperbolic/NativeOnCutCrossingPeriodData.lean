/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.NativeCrossingPeriodData
public import Mathlib.Order.Fin.Basic

/-! Moving the actual period origin to its first crossing and retaining the final repeated lift. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

/-- One actual full period starts on the cut and ends on its deck translate.
Every strict gap is disjoint from the cut, including the final cyclic gap. -/
structure NativeOnCutCrossingPeriodData
    {X : Type} [TopologicalSpace X] (p : ℍ → X)
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ))
    (Z : Set X) (b : LiZhongQC.Loop X) (T : ℝ) (n : ℕ) where
  deck : Matrix.SpecialLinearGroup (Fin 2) ℝ
  deck_mem : deck ∈ Γ
  covers : LiZhongQC.Covers p deck b
  period_pos : 0 < T
  clock : ℝ → ℍ
  geodesic : IsHGeodesicParam clock
  equivariance : ∀ t : ℝ, clock (t + T) = deck • clock t
  cuts : Fin (n + 1) ↪o ℝ
  cuts_zero : cuts 0 = 0
  cuts_last : cuts (Fin.last n) = T
  normalizer : Fin (n + 1) → Matrix.SpecialLinearGroup (Fin 2) ℝ
  normalizer_mem : ∀ i, normalizer i ∈ Γ
  normalizer_last : normalizer (Fin.last n) = deck * normalizer 0
  crossing : ∀ i, clock (cuts i) ∈ range (fun r : ℝ => normalizer i • imaginaryAxisParam r)
  trace : ∀ i, p '' range (fun r : ℝ => normalizer i • imaginaryAxisParam r) = Z
  gap : ∀ i : Fin n, ∀ t ∈ Ioo (cuts i.castSucc) (cuts i.succ), p (clock t) ∉ Z
  pairwise_disjoint : Pairwise (fun i j =>
    ((HalfPlaneLine.vertical 0).realGLMap
      (Matrix.SpecialLinearGroup.mapGL ℝ (normalizer i))).HDisjoint
    ((HalfPlaneLine.vertical 0).realGLMap
      (Matrix.SpecialLinearGroup.mapGL ℝ (normalizer j))))

namespace NativeCrossingPeriodData

variable {X : Type} [TopologicalSpace X] {p : ℍ → X}
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    {Z : Set X} {b : LiZhongQC.Loop X} {T : ℝ} {n : ℕ}

/-- The original crossing clocks translated to the first crossing, followed
by the repeated endpoint at the full original period. -/
def onCutTimes (d : NativeCrossingPeriodData p Γ Z b T n) (hn : 0 < n) :
    Fin (n + 1) → ℝ :=
  Fin.lastCases T (fun i => d.times i - d.times ⟨0, hn⟩)

@[simp] theorem onCutTimes_castSucc (d : NativeCrossingPeriodData p Γ Z b T n)
    (hn : 0 < n) (i : Fin n) :
    d.onCutTimes hn i.castSucc = d.times i - d.times ⟨0, hn⟩ := by simp [onCutTimes]

@[simp] theorem onCutTimes_last (d : NativeCrossingPeriodData p Γ Z b T n) (hn : 0 < n) :
    d.onCutTimes hn (Fin.last n) = T := by simp [onCutTimes]

/-- The closing frame is the actual deck translate of the first frame. -/
def onCutNormalizer (d : NativeCrossingPeriodData p Γ Z b T n) (hn : 0 < n) :
    Fin (n + 1) → Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  Fin.lastCases (d.deck * d.normalizer ⟨0, hn⟩) d.normalizer

@[simp] theorem onCutNormalizer_castSucc (d : NativeCrossingPeriodData p Γ Z b T n)
    (hn : 0 < n) (i : Fin n) : d.onCutNormalizer hn i.castSucc = d.normalizer i := by
  simp [onCutNormalizer]

@[simp] theorem onCutNormalizer_last (d : NativeCrossingPeriodData p Γ Z b T n) (hn : 0 < n) :
    d.onCutNormalizer hn (Fin.last n) = d.deck * d.normalizer ⟨0, hn⟩ := by
  simp [onCutNormalizer]

theorem onCutTimes_strictMono (d : NativeCrossingPeriodData p Γ Z b T n) (hn : 0 < n) :
    StrictMono (d.onCutTimes hn) := by
  intro i j
  refine Fin.lastCases ?_ (fun i => ?_) i
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · intro hij
      exact (lt_irrefl _ hij).elim
    · intro hij
      exact (not_lt_of_ge (Fin.le_last _) hij).elim
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · intro _
      rw [onCutTimes_castSucc, onCutTimes_last]
      linarith [(d.bounds i).2, (d.bounds ⟨0, hn⟩).1]
    · intro hij
      rw [onCutTimes_castSucc, onCutTimes_castSucc]
      exact sub_lt_sub_right (d.times.strictMono (Fin.castSucc_lt_castSucc_iff.mp hij)) _

theorem onCut_gap (d : NativeCrossingPeriodData p Γ Z b T n) (hn : 0 < n)
    (hdeck : ∀ z : ℍ, p (d.deck • z) = p z) (i : Fin n) (t : ℝ)
    (ht : t ∈ Ioo (d.onCutTimes hn i.castSucc) (d.onCutTimes hn i.succ)) :
    p (d.clock (t + d.times ⟨0, hn⟩)) ∉ Z := by
  intro hZ
  let c : ℝ := d.times ⟨0, hn⟩
  have hcpos : 0 < c := (d.bounds _).1
  have hcT : c < T := (d.bounds _).2
  have htlow : d.times i < t + c := by
    have h := ht.1
    rw [onCutTimes_castSucc] at h
    change d.times i - c < t at h
    linarith
  by_cases hi : i.val + 1 < n
  · let j : Fin n := ⟨i.val + 1, hi⟩
    have hij : i.succ = j.castSucc := Fin.ext rfl
    have hthi : t + c < d.times j := by
      have h := ht.2
      rw [hij, onCutTimes_castSucc] at h
      change t < d.times j - c at h
      linarith
    obtain ⟨k, hk⟩ := (d.exhaustive (t + c)
      ⟨(d.bounds i).1.le.trans htlow.le, hthi.le.trans (d.bounds j).2.le⟩).mp hZ
    have hik : i < k := d.times.strictMono.lt_iff_lt.mp (by rw [hk]; exact htlow)
    have hkj : k < j := d.times.strictMono.lt_iff_lt.mp (by rw [hk]; exact hthi)
    have hival : i.val < k.val := hik
    have hkval : k.val < i.val + 1 := hkj
    omega
  · have hin : i.val + 1 = n := by omega
    have hij : i.succ = Fin.last n := Fin.ext hin
    have htT : t < T := by simpa only [hij, onCutTimes_last] using ht.2
    by_cases hwT : t + c ≤ T
    · obtain ⟨k, hk⟩ := (d.exhaustive (t + c)
        ⟨(d.bounds i).1.le.trans htlow.le, hwT⟩).mp hZ
      have hik : i < k := d.times.strictMono.lt_iff_lt.mp (by rw [hk]; exact htlow)
      have hival : i.val < k.val := hik
      omega
    · have hwpos : 0 < t + c - T := by linarith
      have hwc : t + c - T < c := by linarith
      have hperiod : p (d.clock (t + c)) = p (d.clock (t + c - T)) := by
        calc
          p (d.clock (t + c)) = p (d.clock ((t + c - T) + T)) := by congr 2; ring
          _ = p (d.clock (t + c - T)) := by rw [d.equivariance, hdeck]
      rw [hperiod] at hZ
      obtain ⟨k, hk⟩ := (d.exhaustive (t + c - T) ⟨hwpos.le, hwc.le.trans hcT.le⟩).mp hZ
      have hk0 : d.times ⟨0, hn⟩ ≤ d.times k := d.times.monotone (by exact Nat.zero_le _)
      rw [hk] at hk0
      change c ≤ t + c - T at hk0
      linarith

/-- Moving the actual period origin to its first crossing produces the full
on-cut clock, its repeated final frame, and every genuine open crossing gap. -/
def toOnCut (d : NativeCrossingPeriodData p Γ Z b T n) (hn : 0 < n)
    (hdeck : ∀ z : ℍ, p (d.deck • z) = p z) :
    NativeOnCutCrossingPeriodData p Γ Z b T n := by
  let z : Fin n := ⟨0, hn⟩
  let c : ℝ := d.times z
  let γ : ℝ → ℍ := fun t => d.clock (t + c)
  have hγrange : range γ = range d.clock := by
    ext w
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t + c, rfl⟩
    · rintro ⟨t, rfl⟩
      refine ⟨t - c, ?_⟩
      dsimp only [γ]
      rw [sub_add_cancel]
  have hγ : IsHGeodesicParam γ :=
    ⟨d.geodesic.1.comp (isometry_add_right c), hγrange.symm ▸ d.geodesic.2⟩
  have hlastLine :
      (HalfPlaneLine.vertical 0).realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ (d.deck * d.normalizer z)) =
      ((HalfPlaneLine.vertical 0).realGLMap
        (Matrix.SpecialLinearGroup.mapGL ℝ (d.normalizer z))).realGLMap
        (Matrix.SpecialLinearGroup.mapGL ℝ d.deck) := by
    apply HalfPlaneLine.carrier_injective
    simp only [HalfPlaneLine.realGLMap_carrier, image_image]
    congr 1
    funext w
    change (d.deck * d.normalizer z) • w = d.deck • (d.normalizer z • w)
    exact mul_smul _ _ _
  refine
    { deck := d.deck
      deck_mem := d.deck_mem
      covers := d.covers
      period_pos := d.period_pos
      clock := γ
      geodesic := hγ
      equivariance := ?_
      cuts := OrderEmbedding.ofStrictMono (d.onCutTimes hn) (d.onCutTimes_strictMono hn)
      cuts_zero := ?_
      cuts_last := d.onCutTimes_last hn
      normalizer := d.onCutNormalizer hn
      normalizer_mem := ?_
      normalizer_last := ?_
      crossing := ?_
      trace := ?_
      gap := fun i t ht => onCut_gap d hn hdeck i t ht
      pairwise_disjoint := ?_ }
  · intro t
    change d.clock ((t + T) + c) = d.deck • d.clock (t + c)
    rw [show (t + T) + c = (t + c) + T by ring, d.equivariance]
  · change d.onCutTimes hn 0 = 0
    have hz : z.castSucc = (0 : Fin (n + 1)) := rfl
    rw [← hz, onCutTimes_castSucc, sub_self]
  · intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa only [onCutNormalizer_last] using Γ.mul_mem d.deck_mem (d.normalizer_mem z)
    · simpa only [onCutNormalizer_castSucc] using d.normalizer_mem i
  · have hz : z.castSucc = (0 : Fin (n + 1)) := rfl
    rw [← hz, onCutNormalizer_castSucc, onCutNormalizer_last]
  · intro i
    change γ (d.onCutTimes hn i) ∈ range (fun r => d.onCutNormalizer hn i • imaginaryAxisParam r)
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [onCutTimes_last, onCutNormalizer_last]
      change d.clock (T + c) ∈ range (fun r => (d.deck * d.normalizer z) • imaginaryAxisParam r)
      rw [add_comm T c, d.equivariance]
      obtain ⟨r, hr⟩ := d.crossing z
      refine ⟨r, ?_⟩
      change (d.deck * d.normalizer z) • imaginaryAxisParam r = d.deck • d.clock c
      rw [mul_smul]
      exact congrArg (fun w : ℍ => d.deck • w) hr
    · rw [onCutTimes_castSucc, onCutNormalizer_castSucc]
      change d.clock ((d.times i - c) + c) ∈ _
      rw [sub_add_cancel]
      exact d.crossing i
  · intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [onCutNormalizer_last]
      have hrange : range (fun r : ℝ => (d.deck * d.normalizer z) • imaginaryAxisParam r) =
          (fun w : ℍ => d.deck • w) '' range (fun r : ℝ => d.normalizer z • imaginaryAxisParam r) := by
        rw [← range_comp]
        congr 1
        funext r
        exact mul_smul _ _ _
      rw [hrange, ← image_comp]
      simpa only [Function.comp_def, hdeck] using d.trace z
    · simpa only [onCutNormalizer_castSucc] using d.trace i
  · intro i j
    refine Fin.lastCases ?_ (fun i => ?_) i
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · intro hij
        exact (hij rfl).elim
      · intro _
        rw [onCutNormalizer_last, onCutNormalizer_castSucc, hlastLine]
        have h := d.closing_disjoint j z
        exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · intro _
        rw [onCutNormalizer_castSucc, onCutNormalizer_last, hlastLine]
        exact d.closing_disjoint i z
      · intro hij
        rw [onCutNormalizer_castSucc, onCutNormalizer_castSucc]
        exact d.pairwise_disjoint (fun h => hij (congrArg Fin.castSucc h))

end NativeCrossingPeriodData
end LowDimensionalTopology.Geometry.Surfaces
