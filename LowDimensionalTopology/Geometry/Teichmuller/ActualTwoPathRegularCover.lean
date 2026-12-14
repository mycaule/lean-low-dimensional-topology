/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import LowDimensionalTopology.Geometry.Teichmuller.ActualRegularQuadraticArcCover

/-! Literal concatenation of two actual regular side covers and simplicity
of a genuine two-arc closed loop. The joining time is the unchanged half
of the original concatenated path. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Topology

namespace LowDimensionalTopology.Geometry.Teichmuller

/-- An increasing actual path clock transports a regular side. -/
theorem HasActualRegularQuadraticArc.map_clock
    {a b c d : UpperHalfPlane} {φ : ℂ → ℂ} {γ : Path a b} {δ : Path c d}
    (ι : unitInterval → unitInterval) (hι : Continuous ι) (hm : StrictMono ι)
    (hpoint : ∀ u : unitInterval, γ u = δ (ι u)) {s t : unitInterval}
    (h : HasActualRegularQuadraticArc φ γ s t) :
    HasActualRegularQuadraticArc φ δ (ι s) (ι t) := by
  obtain ⟨f, σ, hf, hσ, hσm, hσ0, hσ1, hp⟩ := h
  refine ⟨f, ι ∘ σ, hf, hι.comp hσ, hm.comp hσm,
    congrArg ι hσ0, congrArg ι hσ1, ?_⟩
  intro u
  exact (hp u).trans (congrArg UpperHalfPlane.coe (hpoint (σ u)))

/-- The actual increasing clock transports a full finite side cover. -/
theorem HasFiniteActualRegularQuadraticCover.map_clock
    {a b c d : UpperHalfPlane} {φ : ℂ → ℂ} {γ : Path a b} {δ : Path c d}
    (ι : unitInterval → unitInterval) (hι : Continuous ι) (hm : StrictMono ι)
    (hpoint : ∀ u : unitInterval, γ u = δ (ι u)) {s t : unitInterval} (hst : s ≤ t)
    (h : HasFiniteActualRegularQuadraticCover φ γ s t) :
    HasFiniteActualRegularQuadraticCover φ δ (ι s) (ι t) := by
  classical
  obtain ⟨F, hF, hcover⟩ := h
  refine ⟨F.image (fun p => (ι p.1, ι p.2)), ?_, ?_⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hl, hlt, hr, hside⟩ := hF q hq
    exact ⟨hm.monotone hl, hm hlt, hm.monotone hr, hside.map_clock ι hι hm hpoint⟩
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := intermediate_value_Icc hst hι.continuousOn hx
    obtain ⟨p, hp, hyp⟩ := hcover y hy
    refine ⟨(ι p.1, ι p.2), Finset.mem_image.mpr ⟨p, hp, rfl⟩, ?_⟩
    rw [← hxy]
    exact ⟨hm.monotone hyp.1, hm.monotone hyp.2⟩

/-- Two actual finite covers give a finite regular cover of their literal
concatenation, with its original half-time retained. -/
theorem twoPath_finite_actual_regular_cover
    {a b c : UpperHalfPlane} {φ : ℂ → ℂ} (A : Path a b) (B : Path b c)
    (hA : HasFiniteActualRegularQuadraticCover φ A 0 1)
    (hB : HasFiniteActualRegularQuadraticCover φ B 0 1) :
    HasFiniteActualRegularQuadraticCover φ (A.trans B) 0 1 := by
  let h : unitInterval := ⟨1 / 2, by norm_num⟩
  let ιL := Icc.convexComb 0 h
  let ιR := Icc.convexComb h 1
  have hLmono : StrictMono ιL := by
    intro u v huv
    change (Icc.convexComb 0 h u : ℝ) < (Icc.convexComb 0 h v : ℝ)
    simp only [Icc.coe_convexComb]
    change (1 - (u : ℝ)) * 0 + (u : ℝ) * (1 / 2) <
      (1 - (v : ℝ)) * 0 + (v : ℝ) * (1 / 2)
    linarith only [show (u : ℝ) < v from huv]
  have hRmono : StrictMono ιR := by
    intro u v huv
    change (Icc.convexComb h 1 u : ℝ) < (Icc.convexComb h 1 v : ℝ)
    simp only [Icc.coe_convexComb]
    change (1 - (u : ℝ)) * (1 / 2) + (u : ℝ) * 1 <
      (1 - (v : ℝ)) * (1 / 2) + (v : ℝ) * 1
    linarith only [show (u : ℝ) < v from huv]
  have hpL (u : unitInterval) : A u = (A.trans B) (ιL u) := by
    have hι : (ιL u : ℝ) = (u : ℝ) / 2 := by
      dsimp only [ιL]
      rw [Icc.coe_convexComb]
      change (1 - (u : ℝ)) * 0 + (u : ℝ) * (1 / 2) = _
      ring
    have hh := Path.extend_trans_of_le_half A B
      (t := (ιL u : ℝ)) (by rw [hι]; linarith [u.property.2])
    have htime : 2 * (ιL u : ℝ) = u := by rw [hι]; ring
    rw [htime, A.extend_apply u.property] at hh
    rw [Path.extend_apply _ (ιL u).property] at hh
    exact hh.symm
  have hpR (u : unitInterval) : B u = (A.trans B) (ιR u) := by
    have hι : (ιR u : ℝ) = ((u : ℝ) + 1) / 2 := by
      dsimp only [ιR]
      rw [Icc.coe_convexComb]
      change (1 - (u : ℝ)) * (1 / 2) + (u : ℝ) * 1 = _
      ring
    have hh := Path.extend_trans_of_half_le A B
      (t := (ιR u : ℝ)) (by rw [hι]; linarith [u.property.1])
    have htime : 2 * (ιR u : ℝ) - 1 = u := by rw [hι]; ring
    rw [htime, B.extend_apply u.property] at hh
    rw [Path.extend_apply _ (ιR u).property] at hh
    exact hh.symm
  have hleft := hA.map_clock ιL (Icc.continuous_convexComb 0 h) hLmono hpL zero_le_one
  have hright := hB.map_clock ιR (Icc.continuous_convexComb h 1) hRmono hpR zero_le_one
  simp only [ιL, ιR, Icc.convexComb_zero, Icc.convexComb_one] at hleft hright
  exact hleft.trans hright h.property.1 h.property.2

/-- Two embedded arcs meeting only at their two endpoints form an actual
closed path injective on its half-open once-around parameter interval. -/
theorem twoPath_trans_injOn_Ico
    {a b : UpperHalfPlane} (A : Path a b) (B : Path b a)
    (hAi : Function.Injective A) (hBi : Function.Injective B)
    (hinter : range A ∩ range B = {a, b}) :
    InjOn (A.trans B) (Ico (0 : unitInterval) 1) := by
  have hcross (u v : unitInterval) (hv0 : 0 < (v : ℝ)) (hv1 : (v : ℝ) < 1) : A u ≠ B v := by
    intro he
    have hx : A u ∈ range A ∩ range B := ⟨⟨u, rfl⟩, ⟨v, he.symm⟩⟩
    rw [hinter] at hx
    rcases hx with ha | hb
    · have hpar : v = 1 := hBi ((he.symm.trans ha).trans B.target.symm)
      have hh := congrArg (fun u : unitInterval => (u : ℝ)) hpar
      exact hv1.ne (by simpa using hh)
    · have hpar : v = 0 := hBi ((he.symm.trans hb).trans B.source.symm)
      have hh := congrArg (fun u : unitInterval => (u : ℝ)) hpar
      exact hv0.ne' (by simpa using hh)
  have hL (u : unitInterval) (hu : (u : ℝ) ≤ 1 / 2) :
      ∃ v : unitInterval, (v : ℝ) = 2 * u ∧ (A.trans B) u = A v := by
    let v : unitInterval := ⟨2 * u, by constructor <;> linarith [u.property.1]⟩
    refine ⟨v, rfl, ?_⟩
    have hh := Path.extend_trans_of_le_half A B (t := (u : ℝ)) hu
    rw [Path.extend_apply _ u.property, A.extend_apply v.property] at hh
    exact hh
  have hR (u : unitInterval) (hu : 1 / 2 ≤ (u : ℝ)) :
      ∃ v : unitInterval, (v : ℝ) = 2 * u - 1 ∧ (A.trans B) u = B v := by
    let v : unitInterval := ⟨2 * u - 1, by constructor <;> linarith [u.property.2]⟩
    refine ⟨v, rfl, ?_⟩
    have hh := Path.extend_trans_of_half_le A B (t := (u : ℝ)) hu
    rw [Path.extend_apply _ u.property, B.extend_apply v.property] at hh
    exact hh
  intro u hu v hv heq
  by_cases huH : (u : ℝ) ≤ 1 / 2
  · obtain ⟨x, hx, hux⟩ := hL u huH
    by_cases hvH : (v : ℝ) ≤ 1 / 2
    · obtain ⟨y, hy, hvy⟩ := hL v hvH
      have hh := congrArg (fun u : unitInterval => (u : ℝ))
        (hAi (hux.symm.trans (heq.trans hvy)))
      apply Subtype.ext
      linarith only [hx, hy, hh]
    · obtain ⟨y, hy, hvy⟩ := hR v (not_le.mp hvH).le
      exact (hcross x y (by linarith [not_le.mp hvH]) (by
        have hv1 : (v : ℝ) < 1 := hv.2
        linarith) (hux.symm.trans (heq.trans hvy))).elim
  · obtain ⟨x, hx, hux⟩ := hR u (not_le.mp huH).le
    by_cases hvH : (v : ℝ) ≤ 1 / 2
    · obtain ⟨y, hy, hvy⟩ := hL v hvH
      exact (hcross y x (by linarith [not_le.mp huH]) (by
        have hu1 : (u : ℝ) < 1 := hu.2
        linarith) (hvy.symm.trans (heq.symm.trans hux))).elim
    · obtain ⟨y, hy, hvy⟩ := hR v (not_le.mp hvH).le
      have hh := congrArg (fun u : unitInterval => (u : ℝ))
        (hBi (hux.symm.trans (heq.trans hvy)))
      apply Subtype.ext
      linarith only [hx, hy, hh]

end LowDimensionalTopology.Geometry.Teichmuller
