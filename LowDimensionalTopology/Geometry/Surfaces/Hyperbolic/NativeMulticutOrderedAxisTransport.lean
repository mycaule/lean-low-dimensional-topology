module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.NativeMulticutCrossingPeriodData
public import LowDimensionalTopology.Geometry.Teichmuller.AngularDeformedAxisClock

/-! A genuine conjugate hyperbolic axis crosses the transported complete
cuff lifts in the same labelled order, with its own full positive period. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces.NativeMulticutCrossingPeriodData
open Hyperbolic Teichmuller.AngularTwist
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

variable {ι : Type*} {X : Type} [TopologicalSpace X] {p : ℍ → X}
    {Γ : Subgroup Deck} {Z : ι → Set X} {reference : ι → Deck}
    {b : LiZhongQC.Loop X} {T : ℝ} {n : ℕ}

theorem normalizer_ranges_disjoint
    (d : NativeMulticutCrossingPeriodData p Γ Z reference b T n)
    (i j : Fin (n + 1)) (hij : i ≠ j) :
    Disjoint (range (stripClock (d.normalizer i))) (range (stripClock (d.normalizer j))) := by
  rw [show range (stripClock (d.normalizer i)) = _ from translated_imaginaryAxisParam_range _,
    show range (stripClock (d.normalizer j)) = _ from translated_imaginaryAxisParam_range _]
  exact (d.pairwise_disjoint hij).2.2

theorem clock_range_ne_normalizer
    (d : NativeMulticutCrossingPeriodData p Γ Z reference b T n) (hn : 0 < n)
    (i : Fin (n + 1)) : range d.clock ≠ range (stripClock (d.normalizer i)) := by
  have h0n : (0 : Fin (n + 1)) ≠ Fin.last n := by
    intro he
    have hv := congrArg Fin.val he
    simp only [Fin.val_zero, Fin.val_last] at hv
    omega
  intro he
  by_cases hi : i = 0
  · subst i
    exact disjoint_left.mp (d.normalizer_ranges_disjoint 0 (Fin.last n) h0n)
      (he ▸ mem_range_self (d.cuts (Fin.last n))) (d.crossing _)
  · exact disjoint_left.mp (d.normalizer_ranges_disjoint i 0 hi)
      (he ▸ mem_range_self (d.cuts 0)) (d.crossing 0)

theorem exists_ordered_conjugate_axis_crossings
    (d : NativeMulticutCrossingPeriodData p Γ Z reference b T n) (hn : 0 < n)
    (hD : realSLMobius d.deck ≠ 1) (htD : 4 < (Matrix.trace d.deck.val) ^ 2)
    (E : Deck) (hE : realSLMobius E ≠ 1) (htE : 4 < (Matrix.trace E.val) ^ 2)
    (F : ℍ ≃ₜ ℍ) (hDE : ∀ z : ℍ, F (d.deck • z) = E • F z)
    (A : Fin (n + 1) → Deck)
    (hA : ∀ i, F '' range (stripClock (d.normalizer i)) = range (stripClock (A i))) :
    ∃ (δ : ℝ → ℍ), IsHGeodesicParam δ ∧
      (∀ t, δ (t + hTranslationLength (hSLIsometry E)) = E • δ t) ∧
      ∃ τ : Fin (n + 1) ↪o ℝ,
        τ 0 = 0 ∧ τ (Fin.last n) = hTranslationLength (hSLIsometry E) ∧
          ∀ i, δ (τ i) ∈ range (stripClock (A i)) := by
  have haxis := (equivariant_hGeodesic_axis_and_period d.deck hD htD
    d.geodesic T d.equivariance).1
  have hzero : d.clock 0 ∈ range (stripClock (d.normalizer 0)) := by
    rw [← d.cuts_zero]
    exact d.crossing 0
  obtain ⟨δ, hδ, hδperiod, w, hw⟩ := exists_deformed_axis_clock_at_cuff d.deck E hD htD hE htE
    F hDE d.clock haxis (d.normalizer 0) hzero (d.clock_range_ne_normalizer hn 0)
  let ell := hTranslationLength (hSLIsometry E)
  have hell : 0 < ell := hHyperbolic_translationLength_pos E hE htE
  have hδzero : F.symm (δ 0) ∈ range (stripClock (d.normalizer 0)) := by
    rw [hw, F.symm_apply_apply]
    exact mem_range_self w
  have hδell : δ ell = E • δ 0 := by simpa only [zero_add] using hδperiod 0
  have hbackell : F.symm (δ ell) = d.deck • F.symm (δ 0) := by
    apply F.injective
    rw [F.apply_symm_apply, hDE, F.apply_symm_apply, ← hδell]
  have hδlast : F.symm (δ ell) ∈ range (stripClock (d.normalizer (Fin.last n))) := by
    rw [hbackell, d.normalizer_last]
    obtain ⟨r, hr⟩ := hδzero
    exact ⟨r, by change (d.deck * d.normalizer 0) • imaginaryAxisParam r = _
                 rw [mul_smul]; exact congrArg (d.deck • ·) hr⟩
  have hforward (i : Fin (n + 1)) {t : ℝ}
      (ht : F.symm (δ t) ∈ range (stripClock (d.normalizer i))) :
      δ t ∈ range (stripClock (A i)) := by
    rw [← hA i]
    exact ⟨F.symm (δ t), ht, F.apply_symm_apply _⟩
  have hback (i : Fin (n + 1)) {t : ℝ}
      (ht : δ t ∈ range (stripClock (A i))) :
      F.symm (δ t) ∈ range (stripClock (d.normalizer i)) := by
    rw [← hA i] at ht
    obtain ⟨z, hz, he⟩ := ht
    simpa only [← he, F.symm_apply_apply] using hz
  have hdis (i j : Fin (n + 1)) (hij : i ≠ j) :
      Disjoint (range (stripClock (A i))) (range (stripClock (A j))) := by
    rw [← hA i, ← hA j]
    apply disjoint_left.mpr
    rintro z ⟨u, hu, rfl⟩ ⟨v, hv, hve⟩
    exact disjoint_left.mp (d.normalizer_ranges_disjoint i j hij) hu (F.injective hve ▸ hv)
  have h0n : (0 : Fin (n + 1)) ≠ Fin.last n := by
    intro he
    have hv := congrArg Fin.val he
    simp only [Fin.val_zero, Fin.val_last] at hv
    omega
  have hδne (i : Fin (n + 1)) : range δ ≠ range (stripClock (A i)) := by
    intro he
    by_cases hi : i = 0
    · subst i
      exact disjoint_left.mp (hdis 0 (Fin.last n) h0n)
        (he ▸ mem_range_self ell) (hforward _ hδlast)
    · exact disjoint_left.mp (hdis i 0 hi)
        (he ▸ mem_range_self 0) (hforward _ hδzero)
  have honce (i : Fin (n + 1)) {s t : ℝ}
      (hs : δ s ∈ range (stripClock (A i))) (ht : δ t ∈ range (stripClock (A i))) : s = t := by
    by_contra hst
    exact hδne i (isHLine_eq_of_two_points hδ.2 (stripClock_isHGeodesicParam (A i)).2
      (hδ.1.injective.ne hst) (mem_range_self s) (mem_range_self t) hs ht)
  have hexists (i : Fin (n + 1)) :
      ∃ t ∈ Icc (0 : ℝ) ell, δ t ∈ range (stripClock (A i)) := by
    by_cases hi : i = 0
    · subst i
      exact ⟨0, ⟨le_rfl, hell.le⟩, hforward _ hδzero⟩
    by_cases hilast : i = Fin.last n
    · subst i
      exact ⟨ell, ⟨hell.le, le_rfl⟩, hforward _ hδlast⟩
    have h0i : (0 : Fin (n + 1)) < i := lt_of_le_of_ne (Fin.zero_le i) (Ne.symm hi)
    have hin : i < Fin.last n := lt_of_le_of_ne (Fin.le_last i) hilast
    have hti : 0 < d.cuts i := by simpa only [d.cuts_zero] using d.cuts.strictMono h0i
    have hit : d.cuts i < T := by simpa only [d.cuts_last] using d.cuts.strictMono hin
    have hlastcross : d.clock T ∈ range (stripClock (d.normalizer (Fin.last n))) := by
      obtain ⟨r, hr⟩ := d.crossing (Fin.last n)
      refine ⟨r, ?_⟩
      change d.normalizer (Fin.last n) • imaginaryAxisParam r = d.clock T
      simpa only [d.cuts_last] using hr
    obtain ⟨t, ht, hcut⟩ := continuous_path_crosses_intermediate_stripClock d.geodesic
      (d.normalizer 0) (d.normalizer i) (d.normalizer (Fin.last n)) hti hit
      hzero (d.crossing i) hlastcross
      (d.clock_range_ne_normalizer hn i)
      (d.normalizer_ranges_disjoint 0 i (Ne.symm hi))
      (d.normalizer_ranges_disjoint (Fin.last n) i (Ne.symm hilast))
      (F.symm ∘ δ) hell.le (F.symm.continuous.comp hδ.1.continuous).continuousOn hδzero hδlast
    exact ⟨t, ht, hforward i hcut⟩
  choose τ hτbound hτcross using hexists
  have hτzero : τ 0 = 0 := honce 0 (hτcross 0) (hforward _ hδzero)
  have hτlast : τ (Fin.last n) = ell := honce _ (hτcross _) (hforward _ hδlast)
  have hτne {i j : Fin (n + 1)} (hij : i ≠ j) : τ i ≠ τ j := by
    intro he
    exact disjoint_left.mp (hdis i j hij) (he ▸ hτcross i) (hτcross j)
  have hmono : StrictMono τ := by
    intro i j hij
    have hle : τ i ≤ τ j := by
      by_cases hi : i = 0
      · subst i
        rw [hτzero]
        exact (hτbound j).1
      have h0i : (0 : Fin (n + 1)) < i := lt_of_le_of_ne (Fin.zero_le i) (Ne.symm hi)
      have hti : 0 < d.cuts i := by simpa only [d.cuts_zero] using d.cuts.strictMono h0i
      obtain ⟨u, hu, hcut⟩ := continuous_path_crosses_intermediate_stripClock d.geodesic
        (d.normalizer 0) (d.normalizer i) (d.normalizer j) hti (d.cuts.strictMono hij)
        hzero (d.crossing i) (d.crossing j) (d.clock_range_ne_normalizer hn i)
        (d.normalizer_ranges_disjoint 0 i (Ne.symm hi))
        (d.normalizer_ranges_disjoint j i (ne_of_gt hij))
        (F.symm ∘ δ) (hτbound j).1
        (F.symm.continuous.comp hδ.1.continuous).continuousOn hδzero (hback j (hτcross j))
      have he := honce i (hforward i hcut) (hτcross i)
      exact he ▸ hu.2
    exact lt_of_le_of_ne hle (hτne hij.ne)
  exact ⟨δ, hδ, hδperiod, OrderEmbedding.ofStrictMono τ hmono, hτzero, hτlast, hτcross⟩

end LowDimensionalTopology.Geometry.Surfaces.NativeMulticutCrossingPeriodData
