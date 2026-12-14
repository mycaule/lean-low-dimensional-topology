/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalAxisJordanClosure
public import LowDimensionalTopology.External.TauCeti.Topology.Path.Extend.Ioo
public import LowDimensionalTopology.External.TauCeti.Order.Interval.Set.Injective
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! An actual injective line in the open unit disc with its two specified
ideal limits is compactified as a genuine injective crosscut. Its whole
interior parametrization is retained, including a strictly increasing
explicit clock from the open unit interval onto the full real line. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric
open scoped unitInterval

namespace LowDimensionalTopology.Geometry.Teichmuller

/-- The increasing full real clock of the compactified actual line. -/
def canonicalCrosscutClock (t : ℝ) : ℝ := Real.tan (Real.pi * t - Real.pi / 2)

theorem canonicalCrosscutClock_angle_mem {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    Real.pi * t - Real.pi / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  constructor <;> nlinarith [Real.pi_pos, ht.1, ht.2]

theorem canonicalCrosscutClock_continuousOn : ContinuousOn canonicalCrosscutClock (Ioo 0 1) :=
  Real.continuousOn_tan_Ioo.comp (by fun_prop) (fun _ ht => canonicalCrosscutClock_angle_mem ht)

theorem canonicalCrosscutClock_strictMonoOn : StrictMonoOn canonicalCrosscutClock (Ioo 0 1) := by
  intro x hx y hy hxy
  exact Real.strictMonoOn_tan (canonicalCrosscutClock_angle_mem hx)
    (canonicalCrosscutClock_angle_mem hy) (by nlinarith [Real.pi_pos])

theorem canonicalCrosscutClock_tendsto_zero :
    Tendsto canonicalCrosscutClock (𝓝[>] 0) atBot := by
  apply Real.tendsto_tan_neg_pi_div_two.comp
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hh := (by fun_prop : Continuous fun t : ℝ => Real.pi * t - Real.pi / 2).tendsto 0
    simpa only [mul_zero, zero_sub] using hh.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    change -(Real.pi / 2) < Real.pi * t - Real.pi / 2
    have ht' : 0 < t := ht
    nlinarith [Real.pi_pos]

theorem canonicalCrosscutClock_tendsto_one :
    Tendsto canonicalCrosscutClock (𝓝[<] 1) atTop := by
  apply Real.tendsto_tan_pi_div_two.comp
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hh := (by fun_prop : Continuous fun t : ℝ => Real.pi * t - Real.pi / 2).tendsto 1
    have he : Real.pi * 1 - Real.pi / 2 = Real.pi / 2 := by ring
    rw [he] at hh
    exact hh.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    change Real.pi * t - Real.pi / 2 < Real.pi / 2
    have ht' : t < 1 := ht
    nlinarith [Real.pi_pos]

/-- Every real parameter is attained once by the interior clock. -/
theorem canonicalCrosscutClock_surjective (r : ℝ) :
    ∃ t ∈ Ioo (0 : ℝ) 1, canonicalCrosscutClock t = r := by
  let t := Real.arctan r / Real.pi + 1 / 2
  have ht : t ∈ Ioo (0 : ℝ) 1 := by
    constructor
    · dsimp only [t]
      have hh := Real.neg_pi_div_two_lt_arctan r
      have hp := Real.pi_pos
      have hd : -(1 / 2 : ℝ) < Real.arctan r / Real.pi := by
        apply (lt_div_iff₀ hp).mpr
        linarith
      linarith
    · dsimp only [t]
      have hh := Real.arctan_lt_pi_div_two r
      have hp := Real.pi_pos
      have hd : Real.arctan r / Real.pi < (1 / 2 : ℝ) := by
        apply (div_lt_iff₀ hp).mpr
        linarith
      linarith
  refine ⟨t, ht, ?_⟩
  unfold canonicalCrosscutClock
  have he : Real.pi * t - Real.pi / 2 = Real.arctan r := by
    dsimp only [t]
    field_simp
    ring
  rw [he, Real.tan_arctan]

/-- Compactify the whole actual line as an injective disk crosscut. Its
interior is exactly the whole line image, not merely a subarc. -/
theorem exists_canonical_crosscut_of_line
    (G : ℝ → ℂ) (hc : Continuous G) (hi : Function.Injective G)
    (hball : ∀ r, G r ∈ ball (0 : ℂ) 1)
    (hbot : Tendsto G atBot (𝓝 (-1))) (htop : Tendsto G atTop (𝓝 1)) :
    ∃ α : Path (-1 : ℂ) 1,
      Function.Injective α ∧
      (∀ t : I, t ∈ Ioo (0 : I) 1 → α t = G (canonicalCrosscutClock t)) ∧
      α '' Ioo (0 : I) 1 = range G := by
  let g : ℝ → ℂ := G ∘ canonicalCrosscutClock
  have hgc : ContinuousOn g (Ioo 0 1) := hc.comp_continuousOn canonicalCrosscutClock_continuousOn
  have hgm : Tendsto g (𝓝[>] 0) (𝓝 (-1)) := hbot.comp canonicalCrosscutClock_tendsto_zero
  have hgp : Tendsto g (𝓝[<] 1) (𝓝 1) := htop.comp canonicalCrosscutClock_tendsto_one
  let α := Path.ofContinuousOnIoo (by norm_num : (0 : ℝ) < 1) hgc hgm hgp
  have hparam (t : I) (ht : t ∈ Ioo (0 : I) 1) : α t = G (canonicalCrosscutClock t) := by
    rw [Path.ofContinuousOnIoo_apply_of_mem_Ioo _ _ _ _ ht]
    simp only [AffineMap.lineMap_apply_ring, mul_zero, mul_one, zero_add, g, Function.comp_apply]
  have hmem (t : I) (ht : t ∈ Ioo (0 : I) 1) : α t ∈ ball (0 : ℂ) 1 := by
    rw [hparam t ht]
    exact hball _
  have hinj : InjOn α (Ioo (0 : I) 1) := by
    intro t ht s hs he
    rw [hparam t ht, hparam s hs] at he
    apply Subtype.ext
    exact canonicalCrosscutClock_strictMonoOn.injOn
      (by simpa using ht) (by simpa using hs) (hi he)
  have hai : Function.Injective α := by
    intro t s he
    have hh := TauCeti.eq_or_eq_endpoints_of_notMem_of_forall_mem_Ioo
      (γ := (α : I → ℂ)) (S := ball (0 : ℂ) 1)
      (by simp) (by simp) hmem hinj
      (show t ∈ Icc (0 : I) 1 from ⟨unitInterval.nonneg t, unitInterval.le_one t⟩)
      (show s ∈ Icc (0 : I) 1 from ⟨unitInterval.nonneg s, unitInterval.le_one s⟩) he
    rcases hh with hh | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hh
    · have hh' := he
      norm_num at hh'
    · have hh' := he
      norm_num at hh'
  refine ⟨α, hai, hparam, ?_⟩
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨canonicalCrosscutClock t, (hparam t ht).symm⟩
  · rintro ⟨r, rfl⟩
    obtain ⟨t, ht, hr⟩ := canonicalCrosscutClock_surjective r
    let tt : I := ⟨t, ht.1.le, ht.2.le⟩
    have htt : tt ∈ Ioo (0 : I) 1 := ⟨ht.1, ht.2⟩
    refine ⟨tt, htt, ?_⟩
    rw [hparam _ htt]
    exact congrArg G hr

end LowDimensionalTopology.Geometry.Teichmuller
