/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.SignedCanonicalChordEndpointSign
public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalChordRaySheet
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalCanonicalNativeSheetWinding
public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.CanonicalPositiveRadialFan

/-! The literal positive original canonical polygon forces the positive
ordered endpoint sign. The actual midpoint chords keep their opposite
endpoint-monodromy words, the local fan keeps its original angular order,
and the same labelled ideal endpoint is recovered from an actual future
point on the right after a boundary-fixed straightening. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric
open scoped UpperHalfPlane OnePoint

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation Surfaces.HandleChord Hyperbolic Mobius TauCeti
open Auxiliary.Analysis CanonicalAxisSeparation

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X} {g : ℕ}

set_option backward.isDefEq.respectTransparency false in
/-- An actual orientation-compatible original cut has positive endpoint
sign for its unchanged ordered generators in every actual signed identity model. -/
theorem signedCanonicalModel_sign_eq_one_of_originalOrientedCut
    (hg : 1 < g) {p : X}
    (D : OriginalOrientedCanonicalCut R g (lt_trans Nat.zero_lt_one hg) p)
    (P : SignedCanonicalFuchsianModel hg D.polygon (MarkedRiemannSurface.refl R)) :
    P.sign = 1 := by
  let i := finalHandle hg
  have hmark : (MarkedRiemannSurface.refl R).marking.toHomeomorph = Homeomorph.refl X :=
    SmoothSurfaceEquiv.refl_toHomeomorph R.toRiemannSurface
  have heP : (MarkedRiemannSurface.refl R).marking.toHomeomorph.symm.trans D.polygon = D.polygon := by
    rw [hmark]
    rfl
  obtain ⟨a, b, ha0, hb0, hpa, hpb, ha, hb⟩ := P.exists_last_chord_lifts
  have h0 : a 0 = b 0 := ha0.trans hb0.symm
  have hpaD : ∀ t, P.model.halfPlaneCover (a t) =
      D.polygon.symm (periodicLoop (aChord i) t) := by
    intro t
    have hh := hpa t
    rw [heP] at hh
    exact hh
  have hpbD : ∀ t, P.model.halfPlaneCover (b t) =
      D.polygon.symm (periodicLoop (bChord i) t) := by
    intro t
    have hh := hpb t
    rw [heP] at hh
    exact hh
  obtain ⟨r, Φ, hfix, _hrpair, _hrbound, hanchor, hrange, hclock, hmeet, _hbpF, _hbmF⟩ :=
    P.last_chord_lifts_straightening a b h0 hpa hpb ha hb
  let Ψ := canonicalDiscIsotopyToHalfPlane Φ hfix
  let F := Ψ.finalHomeomorph
  have hmeet0 : ∀ s t, a s = b t → s = 0 ∧ t = 0 :=
    fun s t h => hmeet s t (congrArg F h)
  have hFaxis (t : ℝ) : (F (a t)).re = 0 := by
    have hh : F (a t) ∈ range (F ∘ a) := ⟨t, rfl⟩
    rwa [hrange] at hh
  obtain ⟨e, _het, heinverse, hα0, he0, hαe, hαp, hαm, hβp, _hβm⟩ :=
    exists_chord_chart_germs_with_inverse i
  let eX := D.polygon.toOpenPartialHomeomorph.trans e
  let α : ℝ → X := fun t => D.polygon.symm (periodicLoop (aChord i) t)
  have hα0X : α 0 ∈ eX.source := by
    change α 0 ∈ (univ : Set X) ∧ D.polygon (α 0) ∈ e.source
    exact ⟨mem_univ _, by simpa only [α, D.polygon.apply_symm_apply] using hα0⟩
  have he0X : eX (α 0) = 0 := by
    change e (D.polygon (D.polygon.symm (periodicLoop (aChord i) 0))) = 0
    rwa [D.polygon.apply_symm_apply]
  have hαper : Function.Periodic α 1 := by
    intro t
    dsimp only [α]
    rw [periodicLoop_periodic (aChord i)]
  have hαeX (t : ℝ) : α t ∈ eX.source ↔ ∃ n : ℤ, |t - n| < 1 / 2 := by
    change (α t ∈ (univ : Set X) ∧ D.polygon (α t) ∈ e.source) ↔ _
    simpa only [mem_univ, true_and, α, D.polygon.apply_symm_apply] using hαe t
  let θ₀ := chordAngle g (4 * (i.val : ℝ) + 1 / 2)
  let θ₁ := chordAngle g (4 * (i.val : ℝ) + 3 / 2)
  let θ₂ := chordAngle g (4 * (i.val : ℝ) + 5 / 2)
  have hαpX (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1 / 2) :
      eX (α t) = ((t / (1 / 2) : ℝ) : ℂ) * Complex.exp (θ₀ * Complex.I) := by
    change e (D.polygon (D.polygon.symm (periodicLoop (aChord i) t))) = _
    rw [D.polygon.apply_symm_apply]
    exact hαp t ht0 ht1
  have hαmX (t : ℝ) (ht0 : -(1 / 2) < t) (ht1 : t < 0) :
      eX (α t) = ((-t / (1 / 2) : ℝ) : ℂ) * Complex.exp (θ₂ * Complex.I) := by
    change e (D.polygon (D.polygon.symm (periodicLoop (aChord i) t))) = _
    rw [D.polygon.apply_symm_apply]
    exact hαm t ht0 ht1
  obtain ⟨q, _haq, hq, ρ, hρ, hρ1, hball, hE0, hrays, haxis⟩ :=
    exists_covering_chord_ray_sheet P.model.halfPlaneCover_covering a.continuous hpaD hαper
      eX (1 / 2) θ₀ θ₂ hα0X he0X (by norm_num) hαeX hαpX hαmX
  let E := q.trans eX
  let f : ℂ → ℂ := fun z => (F (E.symm z) : ℂ)
  have h0target : (0 : ℂ) ∈ E.target := hball (mem_ball_self hρ)
  have hfw : HasPositiveLocalWindingAt f 0 := by
    have hh := originalCanonicalCut_native_sheet_isotopy_positiveLocalWinding R D P.model e
      heinverse q (fun u _ => hq u) Ψ h0target
    simpa only [f, F, E, eX, AmbientIsotopy.finalHomeomorph_apply] using hh
  have hfc : ContinuousOn f E.target ∧ InjOn f E.target := by
    have hh := native_sheet_isotopy_continuous_inj E Ψ
    simpa only [f, F, AmbientIsotopy.finalHomeomorph_apply] using hh
  have hf0 : f 0 = (UpperHalfPlane.I : ℂ) := by
    change (F (E.symm 0) : ℂ) = _
    rw [hE0, hanchor]
  have haxes : ∀ z ∈ ball (0 : ℂ) ρ, (f z - f 0).re = 0 →
      (∃ s : ℝ, 0 ≤ s ∧ z = (s : ℂ) * Complex.exp (θ₀ * Complex.I)) ∨
      (∃ s : ℝ, 0 ≤ s ∧ z = (s : ℂ) * Complex.exp (θ₂ * Complex.I)) := by
    intro z hz he
    have hreal : (F (E.symm z)).re = 0 := by
      change (f z).re = 0
      simpa only [Complex.sub_re, hf0, UpperHalfPlane.I_re, UpperHalfPlane.coe_re, sub_zero] using he
    have hm : F (E.symm z) ∈ range (F ∘ a) := by rw [hrange]; exact hreal
    obtain ⟨s, hs⟩ := hm
    have hmem : E.symm z ∈ range a := ⟨s, F.injective hs⟩
    rcases (haxis z hz).mp hmem with ⟨s, hs0, _hsρ, he⟩ | ⟨s, hs0, _hsρ, he⟩
    · exact Or.inl ⟨s, hs0, he⟩
    · exact Or.inr ⟨s, hs0, he⟩
  have hdown (s : ℝ) (hs : 0 < s) (hsρ : s < ρ) :
      (f ((s : ℂ) * Complex.exp (θ₀ * Complex.I)) - f 0).re = 0 ∧
      (f ((s : ℂ) * Complex.exp (θ₀ * Complex.I)) - f 0).im < 0 := by
    have he := (hrays s hs hsρ).1
    constructor
    · change (F (E.symm _)).re - (F (E.symm 0)).re = 0
      rw [he, hE0, hFaxis, hFaxis]
      ring
    · change (F (E.symm _)).im - (F (E.symm 0)).im < 0
      rw [he, hE0]
      exact sub_neg.mpr (hclock (by nlinarith : (0 : ℝ) < (1 / 2) * s))
  have hup (s : ℝ) (hs : 0 < s) (hsρ : s < ρ) :
      (f ((s : ℂ) * Complex.exp (θ₂ * Complex.I)) - f 0).re = 0 ∧
      0 < (f ((s : ℂ) * Complex.exp (θ₂ * Complex.I)) - f 0).im := by
    have he := (hrays s hs hsρ).2
    constructor
    · change (F (E.symm _)).re - (F (E.symm 0)).re = 0
      rw [he, hE0, hFaxis, hFaxis]
      ring
    · change 0 < (F (E.symm _)).im - (F (E.symm 0)).im
      rw [he, hE0]
      exact sub_pos.mpr (hclock (by nlinarith : -((1 / 2 : ℝ) * s) < 0))
  obtain ⟨h01, h12, h23, h3⟩ := chord_angles_ordered i
  obtain ⟨rF, hrF, hright⟩ := positiveLocalWinding_radial_fan_angles hfw E.open_target h0target
    hfc.1 hfc.2 θ₀ θ₁ θ₂ h01 h12 (h23.trans h3) ρ hρ haxes hdown hup
  have haE : a 0 ∈ E.source := by rw [← hE0]; exact E.map_target h0target
  have hbE : b 0 ∈ E.source := by rw [← h0]; exact haE
  obtain ⟨δ, hδ, hbδ⟩ : ∃ δ > 0, ∀ t : ℝ, |t| < δ → b t ∈ E.source := by
    have hh := b.continuous.continuousAt.preimage_mem_nhds (E.open_source.mem_nhds hbE)
    obtain ⟨δ, hδ, hh⟩ := Metric.eventually_nhds_iff.mp hh
    exact ⟨δ, hδ, fun t ht => hh (by simpa [Real.dist_eq] using ht)⟩
  let s := min rF (min 1 δ) / 2
  have hs : 0 < s := half_pos (lt_min hrF (lt_min zero_lt_one hδ))
  have hsr : s < rF := (half_lt_self (lt_min hrF (lt_min zero_lt_one hδ))).trans_le (min_le_left _ _)
  have hs1 : s < 1 := (half_lt_self (lt_min hrF (lt_min zero_lt_one hδ))).trans_le
    ((min_le_right _ _).trans (min_le_left _ _))
  have hsδ : s < δ := (half_lt_self (lt_min hrF (lt_min zero_lt_one hδ))).trans_le
    ((min_le_right _ _).trans (min_le_right _ _))
  let t := (1 / 2 : ℝ) * s
  have ht : 0 < t := by dsimp only [t]; positivity
  have htε : t < 1 / 2 := by dsimp only [t]; nlinarith
  have htb : b t ∈ E.source := hbδ t (by rw [abs_of_pos ht]; dsimp only [t]; linarith)
  have hEb : E (b t) = (s : ℂ) * Complex.exp (θ₁ * Complex.I) := by
    change e (D.polygon (q (b t))) = _
    rw [hq, hpbD, D.polygon.apply_symm_apply, hβp t ht htε]
    congr 2
    dsimp only [t]
    field_simp
  have hEbInv : E.symm ((s : ℂ) * Complex.exp (θ₁ * Complex.I)) = b t := by
    rw [← hEb, E.left_inv htb]
  have hp : (F (b t)).re > 0 := by
    have hh := hright s hs hsr
    change 0 < (F (E.symm ((s : ℂ) * Complex.exp (θ₁ * Complex.I))) : ℂ).re - (f 0).re at hh
    rw [hEbInv, hf0] at hh
    simpa only [UpperHalfPlane.coe_re, UpperHalfPlane.I_re, sub_zero] using hh
  obtain ⟨_r, _hp, _hr, _hap, _ham, hbp, _hbm⟩ := P.last_chord_lifts_ideal_endpoints a b ha hb
  exact P.sign_eq_one_of_straightened_future_point a b Φ hfix hrange hmeet0 hbp ht hp

end LowDimensionalTopology.Geometry.Teichmuller
