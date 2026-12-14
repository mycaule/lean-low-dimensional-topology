/-
Copyright (c) 2026 Wu Xiaobin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from Li-Zhong-QC-formalization, commit
1c0d5473c020b66ed5106331a38a61536760b9b2,
LiZhongQC/Lemmas/StdGenLink2.lean, s83sg_core. The original Jordan separation
argument uses the native ideal boundary and extended Cayley homeomorphism here.
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalAxisJordanClosure
public import LowDimensionalTopology.Geometry.Fuchsian.FundamentalDomain.Side.HyperbolicSideNecessity

/-!
# Endpoint separation for normalized crossing lines

Two actual lines meeting only at their common crossing have separated ideal
endpoints. The first line is normalized from zero to infinity. Local crossing
is expressed by the two connected pieces of an actual open neighborhood.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Complex Set Metric Filter Topology
open scoped Real UpperHalfPlane OnePoint

namespace LowDimensionalTopology.Geometry.Teichmuller.CanonicalAxisSeparation
open Hyperbolic LiZhongQC

private theorem tendsto_cayley {ι : Type*} {l : Filter ι}
    {f : ι → UpperHalfPlane} {p : OnePoint ℂ}
    (h : Tendsto (fun t => ((f t : ℂ) : OnePoint ℂ)) l (𝓝 p)) :
    Tendsto (fun t => ((((f t : ℂ) - I) / ((f t : ℂ) + I) : ℂ) : OnePoint ℂ)) l
      (𝓝 (extendedCayley p)) := by
  have hh := (extendedCayley.continuous.tendsto p).comp h
  refine hh.congr fun t => ?_
  exact extendedCayley_coe _ (cayley_denom_ne_zero (f t))

private theorem tendsto_complex_of_coe {ι : Type*} {l : Filter ι}
    {f : ι → ℂ} {w : ℂ}
    (h : Tendsto (fun t => ((f t : ℂ) : OnePoint ℂ)) l (𝓝 ((w : ℂ) : OnePoint ℂ))) :
    Tendsto f l (𝓝 w) :=
  OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff.mpr h

/-- Every connected ideal-boundary set joining the second line's endpoints
contains an endpoint of the normalized first line. -/
theorem normalized_endpoints_separate {a b : ℝ → UpperHalfPlane} (ha : Continuous a) (hb : Continuous b)
    (hai : Function.Injective a)
    (hap : Tendsto (fun t => ((a t : ℂ) : OnePoint ℂ)) atTop (𝓝 ∞))
    (ham : Tendsto (fun t => ((a t : ℂ) : OnePoint ℂ)) atBot (𝓝 ((0 : ℂ) : OnePoint ℂ)))
    {ηp ηm : OnePoint ℂ} (hbp : Tendsto (fun t => ((b t : ℂ) : OnePoint ℂ)) atTop (𝓝 ηp))
    (hbm : Tendsto (fun t => ((b t : ℂ) : OnePoint ℂ)) atBot (𝓝 ηm))
    (hmeet : ∀ s t, a s = b t → s = 0 ∧ t = 0)
    (hcross : ∃ N Wp Wm : Set UpperHalfPlane, IsOpen N ∧ a 0 ∈ N ∧ IsOpen Wp ∧ IsOpen Wm ∧
      IsConnected Wp ∧ IsConnected Wm ∧ Disjoint Wp Wm ∧ N \ range a = Wp ∪ Wm ∧
      (∃ ε > 0, ∀ s, 0 < s → s < ε → b s ∈ Wp) ∧ (∃ ε > 0, ∀ s, -ε < s → s < 0 → b s ∈ Wm)) :
    ∀ C : Set (OnePoint ℂ), C ⊆ halfPlaneIdealBoundary → IsConnected C → ηp ∈ C → ηm ∈ C →
      ∞ ∈ C ∨ ((0 : ℂ) : OnePoint ℂ) ∈ C := by
  intro C hCsub hCconn hηpC hηmC
  by_contra hno
  push Not at hno
  obtain ⟨hnoI, hno0⟩ := hno
  set g : UpperHalfPlane → ℂ := fun z => ((z : ℂ) - I) / ((z : ℂ) + I) with hg
  set gr : ℝ → ℂ := fun x => ((x : ℂ) - I) / ((x : ℂ) + I) with hgr
  have hrne : ∀ x : ℝ, (x : ℂ) + I ≠ 0 := by
    intro x h0
    have := congrArg Complex.im h0
    simp at this
  have hgrc : Continuous gr :=
    Continuous.div (by fun_prop) (by fun_prop) hrne
  have hgc : Continuous g := continuous_cayley
  -- Step A: limits of `g ∘ a`
  have hGp : Tendsto (fun t => g (a t)) atTop (𝓝 1) := by
    have := tendsto_cayley hap
    rw [extendedCayley_infty] at this
    exact tendsto_complex_of_coe this
  have hGm : Tendsto (fun t => g (a t)) atBot (𝓝 (-1)) := by
    have := tendsto_cayley ham
    have e : extendedCayley ((0 : ℂ) : OnePoint ℂ) = ((-1 : ℂ) : OnePoint ℂ) := by
      rw [extendedCayley_coe _ (by simp)]
      congr 1
      simp [cayleyFormula]
    rw [e] at this
    exact tendsto_complex_of_coe this
  -- Step B: the sign of `C`
  have hemb : Topology.IsEmbedding (fun x : ℝ => ((x : ℂ) : OnePoint ℂ)) :=
    OnePoint.isOpenEmbedding_coe.isEmbedding.comp Complex.isometry_ofReal.isEmbedding
  set C₀ : Set ℝ := (fun x : ℝ => ((x : ℂ) : OnePoint ℂ)) ⁻¹' C with hC₀
  have hCimg : C = (fun x : ℝ => ((x : ℂ) : OnePoint ℂ)) '' C₀ := by
    ext p
    constructor
    · intro hp
      rcases hCsub hp with hinf | ⟨z, hz, rfl⟩
      · rw [hinf] at hp
        exact absurd hp hnoI
      · refine ⟨z.re, ?_, ?_⟩
        · show (((z.re : ℝ) : ℂ) : OnePoint ℂ) ∈ C
          have : ((z.re : ℝ) : ℂ) = z := Complex.ext (by simp) (by simpa using hz.symm)
          rw [this]
          exact hp
        · have : ((z.re : ℝ) : ℂ) = z := Complex.ext (by simp) (by simpa using hz.symm)
          show (((z.re : ℝ) : ℂ) : OnePoint ℂ) = (z : OnePoint ℂ)
          rw [this]
    · rintro ⟨x, hx, rfl⟩
      exact hx
  have hC₀pre : IsPreconnected C₀ := by
    have := hCconn.isPreconnected
    rw [hCimg] at this
    exact hemb.isPreconnected_image.1 this
  have hC₀sub : C₀ ⊆ Iio 0 ∪ Ioi 0 := by
    intro x hx
    rcases lt_trichotomy x 0 with h | h | h
    · exact Or.inl h
    · exfalso
      apply hno0
      have : (((x : ℝ) : ℂ) : OnePoint ℂ) ∈ C := hx
      rwa [h, Complex.ofReal_zero] at this
    · exact Or.inr h
  obtain ⟨ε, hε, hsign⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ x ∈ C₀, ε * (gr x).im < 0 := by
    have hdj : Disjoint (Iio (0 : ℝ)) (Ioi (0 : ℝ)) :=
      Set.disjoint_left.2 fun x hx hx' => lt_asymm (show x < 0 from hx) (show 0 < x from hx')
    rcases IsPreconnected.subset_or_subset (isOpen_Iio : IsOpen (Iio (0 : ℝ))) isOpen_Ioi hdj hC₀sub
      hC₀pre with h | h
    · refine ⟨-1, Or.inr rfl, fun x hx => ?_⟩
      have hx' : x < 0 := h hx
      change -1 * (cayleyFormula (x : ℂ)).im < 0
      rw [Fuchsian.cayley_real_im x]
      have : 0 < x ^ 2 + 1 := by positivity
      have h2 : (-1 : ℝ) * (-2 * x / (x ^ 2 + 1)) = 2 * x / (x ^ 2 + 1) := by ring
      rw [h2]
      exact div_neg_of_neg_of_pos (by linarith) this
    · refine ⟨1, Or.inl rfl, fun x hx => ?_⟩
      have hx' : 0 < x := h hx
      change 1 * (cayleyFormula (x : ℂ)).im < 0
      rw [Fuchsian.cayley_real_im x]
      have : 0 < x ^ 2 + 1 := by positivity
      rw [one_mul]
      exact div_neg_of_neg_of_pos (by linarith) this
  -- Step C: the Jordan curve
  obtain ⟨J, hJ, hJa, hJlt, hJcirc, _hJle⟩ := exists_jordan_closure a ha hai hGp hGm hε
  obtain ⟨A, B, hAo, hBo, hAc, hBc, hAB, hAJ, hBJ, huniv, -, -⟩ := jordan_curve_theorem_complex_bounded hJ
  obtain ⟨hfA, hfB⟩ := frontier_pieces_eq_of_jordan_curve_theorem_complex hJ hAo hBo hAc hBc hAB hAJ hBJ huniv
  have hcomp : ∀ w, w ∉ J → w ∈ A ∨ w ∈ B := by
    intro w hw
    have : w ∈ A ∪ B ∪ J := by rw [huniv]; trivial
    rcases this with (h | h) | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h hw
  -- Step D: the crossing data
  obtain ⟨N, Wp, Wm, hNo, hx0N, _hWpo, _hWmo, hWpc, hWmc, _hWdisj, hNeq, ⟨εp, hεp, hbWp⟩,
    ⟨εm, hεm, hbWm⟩⟩ := hcross
  have hnotJ : ∀ z : UpperHalfPlane, z ∉ range a → g z ∉ J := by
    intro z hz hzJ
    obtain ⟨s, hs⟩ := hJlt _ hzJ (cayley_mem_disc z)
    exact hz ⟨s, (cayley_injective hs).symm⟩
  have hrangeJ : ∀ n : UpperHalfPlane, n ∈ range a → g n ∈ J := by
    rintro n ⟨s, rfl⟩
    exact hJa s
  have hN'o : IsOpen (g '' N) := cayley_isOpenMap _ hNo
  have hx0 : g (a 0) ∈ J := hJa 0
  have hWp'J : ∀ w ∈ g '' Wp, w ∉ J := by
    rintro _ ⟨z, hz, rfl⟩
    have : z ∈ N \ range a := by rw [hNeq]; exact Or.inl hz
    exact hnotJ z this.2
  have hWm'J : ∀ w ∈ g '' Wm, w ∉ J := by
    rintro _ ⟨z, hz, rfl⟩
    have : z ∈ N \ range a := by rw [hNeq]; exact Or.inr hz
    exact hnotJ z this.2
  have hWp'c : IsPreconnected (g '' Wp) := hWpc.isPreconnected.image g hgc.continuousOn
  have hWm'c : IsPreconnected (g '' Wm) := hWmc.isPreconnected.image g hgc.continuousOn
  have hsub_or : ∀ S : Set ℂ, IsPreconnected S → (∀ w ∈ S, w ∉ J) → S ⊆ A ∨ S ⊆ B := by
    intro S hS hSJ
    exact hS.subset_or_subset hAo hBo hAB fun w hw => by
      rcases hcomp w (hSJ w hw) with h | h
      · exact Or.inl h
      · exact Or.inr h
  have hN'sub : ∀ w ∈ g '' N, w ∈ J ∨ w ∈ g '' Wp ∨ w ∈ g '' Wm := by
    rintro _ ⟨n, hn, rfl⟩
    by_cases hr : n ∈ range a
    · exact Or.inl (hrangeJ n hr)
    · have : n ∈ N \ range a := ⟨hn, hr⟩
      rw [hNeq] at this
      rcases this with h | h
      · exact Or.inr (Or.inl ⟨n, h, rfl⟩)
      · exact Or.inr (Or.inr ⟨n, h, rfl⟩)
  have hfrontA : g (a 0) ∈ closure A := by
    have : g (a 0) ∈ frontier A := by rw [hfA]; exact hx0
    exact frontier_subset_closure this
  have hfrontB : g (a 0) ∈ closure B := by
    have : g (a 0) ∈ frontier B := by rw [hfB]; exact hx0
    exact frontier_subset_closure this
  have key1 : ∀ X Y : Set ℂ, Disjoint X Y → Disjoint Y J → g (a 0) ∈ closure Y →
      g '' Wp ⊆ X → g '' Wm ⊆ X → False := by
    intro X Y hXY hYJ hcl h1 h2
    obtain ⟨w, hwN, hwY⟩ := mem_closure_iff.1 hcl (g '' N) hN'o ⟨a 0, hx0N, rfl⟩
    rcases hN'sub w hwN with h | h | h
    · exact (Set.disjoint_left.1 hYJ) hwY h
    · exact Set.disjoint_left.1 hXY (h1 h) hwY
    · exact Set.disjoint_left.1 hXY (h2 h) hwY
  obtain ⟨X, Y, hXo, hYo, hXY, hXJ, hYJ, hu, hpX, hmY⟩ : ∃ X Y : Set ℂ, IsOpen X ∧ IsOpen Y ∧
      Disjoint X Y ∧ Disjoint X J ∧ Disjoint Y J ∧ (∀ w, w ∉ J → w ∈ X ∨ w ∈ Y) ∧
      g '' Wp ⊆ X ∧ g '' Wm ⊆ Y := by
    rcases hsub_or _ hWp'c hWp'J with hpA | hpB <;> rcases hsub_or _ hWm'c hWm'J with hmA | hmB
    · exact (key1 A B hAB hBJ hfrontB hpA hmA).elim
    · exact ⟨A, B, hAo, hBo, hAB, hAJ, hBJ, hcomp, hpA, hmB⟩
    · exact ⟨B, A, hBo, hAo, hAB.symm, hBJ, hAJ, fun w hw => (hcomp w hw).symm, hpB, hmA⟩
    · exact (key1 B A hAB.symm hAJ hfrontA hpB hmB).elim
  have hsub_or' : ∀ S : Set ℂ, IsPreconnected S → (∀ w ∈ S, w ∉ J) → S ⊆ X ∨ S ⊆ Y := by
    intro S hS hSJ
    exact hS.subset_or_subset hXo hYo hXY fun w hw => hu w (hSJ w hw)
  -- Step E: the rays of `b`
  have hbJ : ∀ s : ℝ, s ≠ 0 → g (b s) ∉ J := by
    intro s hs
    refine hnotJ (b s) ?_
    rintro ⟨r, hr⟩
    exact hs (hmeet r s hr).2
  have hgbc : Continuous fun s => g (b s) := hgc.comp hb
  have hRp : (fun s => g (b s)) '' Ioi (0 : ℝ) ⊆ X := by
    rcases hsub_or' _ (isPreconnected_Ioi.image _ hgbc.continuousOn)
      (by rintro _ ⟨s, hs, rfl⟩; exact hbJ s (ne_of_gt hs)) with h | h
    · exact h
    · exfalso
      have h1 : g (b (εp / 2)) ∈ g '' Wp := ⟨b (εp / 2), hbWp _ (by linarith) (by linarith), rfl⟩
      have h2 : g (b (εp / 2)) ∈ (fun s => g (b s)) '' Ioi (0 : ℝ) := ⟨εp / 2, by simpa using hεp, rfl⟩
      exact Set.disjoint_left.1 hXY (hpX h1) (h h2)
  have hRm : (fun s => g (b s)) '' Iio (0 : ℝ) ⊆ Y := by
    rcases hsub_or' _ (isPreconnected_Iio.image _ hgbc.continuousOn)
      (by rintro _ ⟨s, hs, rfl⟩; exact hbJ s (ne_of_lt hs)) with h | h
    · exfalso
      have h1 : g (b (-(εm / 2))) ∈ g '' Wm :=
        ⟨b (-(εm / 2)), hbWm _ (by linarith) (by linarith), rfl⟩
      have h2 : g (b (-(εm / 2))) ∈ (fun s => g (b s)) '' Iio (0 : ℝ) :=
        ⟨-(εm / 2), by simp only [mem_Iio]; linarith, rfl⟩
      exact Set.disjoint_left.1 hXY (h h2) (hmY h1)
    · exact h
  -- Step F: the endpoints
  obtain ⟨xp, hxpC, hxp⟩ : ∃ x ∈ C₀, ((x : ℂ) : OnePoint ℂ) = ηp := by
    have := hηpC
    rw [hCimg] at this
    exact this
  obtain ⟨xm, hxmC, hxm⟩ : ∃ x ∈ C₀, ((x : ℂ) : OnePoint ℂ) = ηm := by
    have := hηmC
    rw [hCimg] at this
    exact this
  have hlimp : Tendsto (fun t => g (b t)) atTop (𝓝 (gr xp)) := by
    have := tendsto_cayley hbp
    rw [← hxp, extendedCayley_coe _ (hrne xp)] at this
    exact tendsto_complex_of_coe this
  have hlimm : Tendsto (fun t => g (b t)) atBot (𝓝 (gr xm)) := by
    have := tendsto_cayley hbm
    rw [← hxm, extendedCayley_coe _ (hrne xm)] at this
    exact tendsto_complex_of_coe this
  have hclp : gr xp ∈ closure ((fun s => g (b s)) '' Ioi (0 : ℝ)) :=
    mem_closure_of_tendsto hlimp (eventually_atTop.2 ⟨1, fun t ht => ⟨t, by simp only [mem_Ioi]; linarith, rfl⟩⟩)
  have hclm : gr xm ∈ closure ((fun s => g (b s)) '' Iio (0 : ℝ)) :=
    mem_closure_of_tendsto hlimm (eventually_atBot.2 ⟨-1, fun t ht => ⟨t, by simp only [mem_Iio]; linarith, rfl⟩⟩)
  have hnotJgr : ∀ x ∈ C₀, gr x ∉ J := by
    intro x hx hJx
    have h1 := hJcirc _ hJx (Fuchsian.cayley_real_norm x)
    have h2 := hsign x hx
    linarith
  have hwpX : gr xp ∈ X := by
    rcases hu _ (hnotJgr xp hxpC) with h | h
    · exact h
    · exfalso
      obtain ⟨w, hwY, hwR⟩ := mem_closure_iff.1 hclp Y hYo h
      exact Set.disjoint_left.1 hXY (hRp hwR) hwY
  have hwmY : gr xm ∈ Y := by
    rcases hu _ (hnotJgr xm hxmC) with h | h
    · exfalso
      obtain ⟨w, hwX, hwR⟩ := mem_closure_iff.1 hclm X hXo h
      exact Set.disjoint_left.1 hXY hwX (hRm hwR)
    · exact h
  -- Step G: `C` is connected and misses `J`
  have hC'c : IsPreconnected (gr '' C₀) := hC₀pre.image gr hgrc.continuousOn
  rcases hsub_or' _ hC'c (by rintro _ ⟨x, hx, rfl⟩; exact hnotJgr x hx) with h | h
  · exact Set.disjoint_left.1 hXY (h ⟨xm, hxmC, rfl⟩) hwmY
  · exact Set.disjoint_left.1 hXY hwpX (h ⟨xp, hxpC, rfl⟩)

end LowDimensionalTopology.Geometry.Teichmuller.CanonicalAxisSeparation
