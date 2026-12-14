/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import LowDimensionalTopology.External.TauCeti.Topology.Circle.Loop
public import LowDimensionalTopology.External.TauCeti.Topology.JordanCurve.Interval
public import Mathlib.Topology.SeparatedMap
public import Mathlib.Topology.Subpath
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-! A repeated value of a locally injective interval path contains an
actual simple subloop. The two cuts are chosen from the original parameter
interval by minimizing the positive return time. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Metric Topology
open scoped unitInterval

namespace LowDimensionalTopology.Geometry.Auxiliary.Topology

/-- Compact local injectivity gives a uniform scale on which equal values
of the original interval map have equal parameters. -/
theorem locallyInjective_interval_uniform_injective
    {Y : Type*} [TopologicalSpace Y] {f : I → Y} (hf : IsLocallyInjective f) :
    ∃ r : ℝ, 0 < r ∧ ∀ s t : I, dist s t < r → f s = f t → s = t := by
  choose U hU hx hinj using hf
  have hcover : (univ : Set I) ⊆ ⋃ x, U x := fun x _ => mem_iUnion.mpr ⟨x, hx x⟩
  obtain ⟨r, hr, hsmall⟩ := lebesgue_number_lemma_of_metric
    (isCompact_univ : IsCompact (univ : Set I)) hU hcover
  refine ⟨r, hr, ?_⟩
  intro s t hst heq
  obtain ⟨x, hball⟩ := hsmall s (mem_univ _)
  exact hinj x (hball (mem_ball_self hr))
    (hball (by simpa only [mem_ball, dist_comm] using hst)) heq

/-- A repeated pair of actual times contains a genuine simple subloop
within that same original closed parameter interval. -/
theorem exists_simple_subinterval_loop_within_of_locallyInjective
    {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {f : I → Y} (hc : Continuous f) (hloc : IsLocallyInjective f)
    (s₀ t₀ : I) (hst₀ : s₀ < t₀) (hclose : f s₀ = f t₀) :
    ∃ s t : I, s₀ ≤ s ∧ s < t ∧ t ≤ t₀ ∧ f s = f t ∧ InjOn f (Ico s t) := by
  obtain ⟨r, hr, hsmall⟩ := locallyInjective_interval_uniform_injective hloc
  have hsep {s t : I} (hst : s < t) (heq : f s = f t) :
      r ≤ (t : ℝ) - s := by
    by_contra hh
    have hlt : (t : ℝ) - s < r := lt_of_not_ge hh
    have hd : dist s t < r := by
      rw [dist_comm, Subtype.dist_eq, Real.dist_eq,
        abs_of_pos (sub_pos.mpr (show (s : ℝ) < t from hst))]
      exact hlt
    exact hst.ne (hsmall s t hd heq)
  let K : Set (I × I) := {p | s₀ ≤ p.1 ∧ p.2 ≤ t₀ ∧
    r ≤ (p.2 : ℝ) - p.1 ∧ f p.1 = f p.2}
  have hKclosed : IsClosed K :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_snd continuous_const).inter
        ((isClosed_le continuous_const
          ((continuous_subtype_val.comp continuous_snd).sub
            (continuous_subtype_val.comp continuous_fst))).inter
          (isClosed_eq (hc.comp continuous_fst) (hc.comp continuous_snd))))
  have hKne : K.Nonempty :=
    ⟨(s₀, t₀), le_rfl, le_rfl, hsep hst₀ hclose, hclose⟩
  obtain ⟨p, hpK, hpmin⟩ := hKclosed.isCompact.exists_isMinOn hKne
    (((continuous_subtype_val.comp continuous_snd).sub
      (continuous_subtype_val.comp continuous_fst)).continuousOn)
  have hst : p.1 < p.2 := by
    change (p.1 : ℝ) < p.2
    have hgap : 0 < (p.2 : ℝ) - p.1 := hr.trans_le hpK.2.2.1
    linarith
  refine ⟨p.1, p.2, hpK.1, hst, hpK.2.1, hpK.2.2.2, ?_⟩
  intro u hu v hv huv
  by_contra hneuv
  rcases lt_or_gt_of_ne hneuv with huvlt | hvult
  · have hmin := hpmin (show (u, v) ∈ K from
      ⟨hpK.1.trans hu.1, hv.2.le.trans hpK.2.1, hsep huvlt huv, huv⟩)
    have hu0 : (p.1 : ℝ) ≤ u := hu.1
    have hv1 : (v : ℝ) < p.2 := hv.2
    change (p.2 : ℝ) - p.1 ≤ (v : ℝ) - u at hmin
    linarith
  · have hmin := hpmin (show (v, u) ∈ K from
      ⟨hpK.1.trans hv.1, hu.2.le.trans hpK.2.1, hsep hvult huv.symm, huv.symm⟩)
    have hv0 : (p.1 : ℝ) ≤ v := hv.1
    have hu1 : (u : ℝ) < p.2 := hu.2
    change (p.2 : ℝ) - p.1 ≤ (u : ℝ) - v at hmin
    linarith

/-- A noninjective continuous, locally injective interval map has a genuine
simple subloop between two of its actual original times. -/
theorem exists_simple_subinterval_loop_of_locallyInjective
    {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {f : I → Y} (hc : Continuous f) (hloc : IsLocallyInjective f)
    (hne : ¬ Function.Injective f) :
    ∃ s t : I, s < t ∧ f s = f t ∧ InjOn f (Ico s t) := by
  obtain ⟨s, t, heq, hst⟩ := Function.not_injective_iff.mp hne
  have hex : ∃ s t : I, s < t ∧ f s = f t := by
    rcases lt_or_gt_of_ne hst with hs | ht
    · exact ⟨s, t, hs, heq⟩
    · exact ⟨t, s, ht, heq.symm⟩
  obtain ⟨s₀, t₀, hst₀, hclose⟩ := hex
  obtain ⟨s, t, _, hst, _, heq, hinj⟩ :=
    exists_simple_subinterval_loop_within_of_locallyInjective hc hloc s₀ t₀ hst₀ hclose
  exact ⟨s, t, hst, heq, hinj⟩

/-- A loop which is injective on the half-open unit interval descends to
an actual injective circle map, with its original once-around clock. -/
theorem path_toCircle_injective_of_injOn_Ico
    {Y : Type*} [TopologicalSpace Y] {y : Y} (γ : Path y y)
    (hγ : InjOn γ (Ico (0 : I) 1)) : Function.Injective γ.toCircle := by
  intro z w heq
  obtain ⟨s, rfl⟩ := TauCeti.unitToCircle_surjective z
  obtain ⟨t, rfl⟩ := TauCeti.unitToCircle_surjective w
  simp only [Path.toCircle_unitToCircle] at heq
  by_cases hs : s = 1
  · subst s
    by_cases ht : t = 1
    · subst t
      rfl
    · have ht0 : t = 0 := hγ
        ⟨bot_le, lt_of_le_of_ne le_top ht⟩ ⟨le_rfl, zero_lt_one⟩
        (heq.symm.trans (γ.target.trans γ.source.symm))
      simp [ht0]
  · by_cases ht : t = 1
    · subst t
      have hs0 : s = 0 := hγ
        ⟨bot_le, lt_of_le_of_ne le_top hs⟩ ⟨le_rfl, zero_lt_one⟩
        (heq.trans (γ.target.trans γ.source.symm))
      simp [hs0]
    · exact congrArg TauCeti.unitToCircle (hγ
        ⟨bot_le, lt_of_le_of_ne le_top hs⟩ ⟨bot_le, lt_of_le_of_ne le_top ht⟩ heq)

/-- The actual closed subinterval of a simple subloop is a Jordan curve. -/
theorem actual_simple_subinterval_loop_isJordanCurve
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] {a b : Y}
    (γ : Path a b) (s t : I) (hst : s < t) (hclose : γ s = γ t)
    (hinj : InjOn γ (Ico s t)) : TauCeti.IsJordanCurve (γ '' Icc s t) := by
  have hi : InjOn γ.extend (Ico (s : ℝ) (t : ℝ)) := by
    intro u hu v hv heq
    have huI : u ∈ Icc (0 : ℝ) 1 :=
      ⟨s.property.1.trans hu.1, hu.2.le.trans t.property.2⟩
    have hvI : v ∈ Icc (0 : ℝ) 1 :=
      ⟨s.property.1.trans hv.1, hv.2.le.trans t.property.2⟩
    rw [γ.extend_apply huI, γ.extend_apply hvI] at heq
    exact congrArg Subtype.val (hinj hu hv heq)
  have hclosed : γ.extend (s : ℝ) = γ.extend (t : ℝ) := by
    simpa only [γ.extend_apply s.property, γ.extend_apply t.property] using hclose
  have hj := TauCeti.isJordanCurve_image_Icc hst γ.continuous_extend.continuousOn
    hclosed hi
  have heq : γ.extend '' Icc (s : ℝ) (t : ℝ) = γ '' Icc s t := by
    ext z
    constructor
    · rintro ⟨u, hu, rfl⟩
      have huI : u ∈ Icc (0 : ℝ) 1 :=
        ⟨s.property.1.trans hu.1, hu.2.trans t.property.2⟩
      exact ⟨⟨u, huI⟩, hu, (γ.extend_apply huI).symm⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨(u : ℝ), hu, γ.extend_apply u.property⟩
  rwa [heq] at hj

end LowDimensionalTopology.Geometry.Auxiliary.Topology
