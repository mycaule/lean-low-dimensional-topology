module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeHorizontalRegularJoin
public import LowDimensionalTopology.Geometry.Teichmuller.NativeSmoothArcGluing

/-!
# Two actual natural-coordinate paths with their own positive travel times

The two given paths retain their endpoints and traces. Their actual signed
natural-coordinate displacements determine the positive travel times. A
single explicit change of the standard concatenation clock assigns those
times, and the regular joining theorem applies to the two inverse-coordinate
extensions. No minimum property or finite-family construction is used.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller

private theorem two_arc_change_clock {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ σ : unitInterval → unitInterval,
      Continuous σ ∧ σ 0 = 0 ∧ σ 1 = 1 ∧ StrictMono σ ∧
      ∀ u : unitInterval, (σ u : ℝ) =
        if (u : ℝ) ≤ θ then (u : ℝ) / (2 * θ)
        else 1 / 2 + ((u : ℝ) - θ) / (2 * (1 - θ)) := by
  classical
  have hL : 0 < 2 * θ := mul_pos zero_lt_two hθ
  have hR : 0 < 2 * (1 - θ) := mul_pos zero_lt_two (sub_pos.mpr hθ1)
  let f : ℝ → ℝ := fun u =>
    if u ≤ θ then u / (2 * θ) else 1 / 2 + (u - θ) / (2 * (1 - θ))
  have hf : Continuous f := by
    apply Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
    intro u hu
    change u = θ at hu
    subst u
    field_simp [hθ.ne']
    ring
  have hfm : StrictMono f := by
    have hleft : StrictMono (fun u : ℝ => u / (2 * θ)) :=
      fun _ _ h => (div_lt_div_iff_of_pos_right hL).mpr h
    have hright : StrictMono (fun u : ℝ => 1 / 2 + (u - θ) / (2 * (1 - θ))) := by
      intro u v huv
      have hdiv := (div_lt_div_iff_of_pos_right hR).mpr (sub_lt_sub_right huv θ)
      linarith only [hdiv]
    exact hleft.ite' hright (p := fun u : ℝ => u ≤ θ)
      (fun _ _ h hy => h.le.trans hy) (by
        intro u v hu hv _
        have hu' : u / (2 * θ) ≤ 1 / 2 := (div_le_iff₀ hL).mpr (by linarith)
        have hv' : 0 < (v - θ) / (2 * (1 - θ)) :=
          div_pos (sub_pos.mpr (lt_of_not_ge hv)) hR
        linarith only [hu', hv'])
  have hf0 : f 0 = 0 := by simp only [f, ite_eq_left hθ.le, zero_div]
  have hf1 : f 1 = 1 := by
    rw [show f 1 = 1 / 2 + (1 - θ) / (2 * (1 - θ)) by
      simp only [f, ite_eq_right (not_le_of_gt hθ1)]]
    field_simp [(sub_pos.mpr hθ1).ne']
    ring
  let σ : unitInterval → unitInterval := fun u => ⟨f u,
    ⟨hf0 ▸ hfm.monotone u.property.1, hf1 ▸ hfm.monotone u.property.2⟩⟩
  refine ⟨σ, (hf.comp continuous_subtype_val).subtype_mk _,
    Subtype.ext hf0, Subtype.ext hf1, ?_, fun _ => rfl⟩
  intro u v huv
  exact hfm huv

/-- Two adjacent actual natural-coordinate arcs can be timed by the absolute
values of their own real displacements. The resulting path has precisely
their union as trace, is embedded, and is smooth with nonzero velocity at
their common regular point. The individual affine coordinate laws are
inputs; the common law and smoothness at the join are conclusions. -/
theorem native_horizontal_two_arc_path
    {ψ : ℂ → ℂ} {a b c : UpperHalfPlane}
    (A : Path a b) (B : Path b c)
    (eL eR : OpenPartialHomeomorph ℂ ℂ)
    (hsrcL : ∀ u : unitInterval, (A u : ℂ) ∈ eL.source)
    (hsrcR : ∀ u : unitInterval, (B u : ℂ) ∈ eR.source)
    (haL : AnalyticOnNhd ℂ (eL : ℂ → ℂ) eL.source)
    (haR : AnalyticOnNhd ℂ (eR : ℂ → ℂ) eR.source)
    (hdL : ∀ z ∈ eL.source, deriv (eL : ℂ → ℂ) z ^ 2 = ψ z)
    (hdR : ∀ z ∈ eR.source, deriv (eR : ℂ → ℂ) z ^ 2 = ψ z)
    (hreg : ψ (b : ℂ) ≠ 0)
    (dL dR : ℝ) (hneL : dL ≠ 0) (hneR : dR ≠ 0)
    (hclockL : ∀ u : unitInterval,
      eL (A u : ℂ) = eL (b : ℂ) + (dL : ℂ) * (((u : ℝ) - 1 : ℝ) : ℂ))
    (hclockR : ∀ u : unitInterval,
      eR (B u : ℂ) = eR (b : ℂ) + (dR : ℂ) * ((u : ℝ) : ℂ))
    (hinter : Set.range A ∩ Set.range B ⊆ {b}) :
    let θ : ℝ := |dL| / (|dL| + |dR|)
    ∃ δ : Path a c,
      Function.Injective δ ∧ Set.range δ = Set.range A ∪ Set.range B ∧
      δ.extend θ = b ∧
      ContDiffAt ℝ ∞ (fun t => (δ.extend t : ℂ)) θ ∧
      deriv (fun t => (δ.extend t : ℂ)) θ ≠ 0 := by
  classical
  let lL : ℝ := |dL|
  let lR : ℝ := |dR|
  let L : ℝ := lL + lR
  let θ : ℝ := lL / L
  have hlL : 0 < lL := abs_pos.mpr hneL
  have hlR : 0 < lR := abs_pos.mpr hneR
  have hL : 0 < L := add_pos hlL hlR
  have hθ : 0 < θ := div_pos hlL hL
  have hθ1 : θ < 1 := (div_lt_one hL).mpr (by dsimp only [L]; linarith only [hlR])
  have hθR : 0 < 1 - θ := sub_pos.mpr hθ1
  obtain ⟨σ, hσ, hσ0, hσ1, hσm, hσform⟩ := two_arc_change_clock hθ hθ1
  have hAi : Function.Injective A := by
    intro u v huv
    have he := congrArg (fun z : UpperHalfPlane => eL (z : ℂ)) huv
    rw [hclockL u, hclockL v] at he
    have ht := Complex.ofReal_injective
      (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hneL) (add_left_cancel he))
    apply Subtype.ext
    linarith only [ht]
  have hBi : Function.Injective B := by
    intro u v huv
    have he := congrArg (fun z : UpperHalfPlane => eR (z : ℂ)) huv
    rw [hclockR u, hclockR v] at he
    exact Subtype.ext (Complex.ofReal_injective
      (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hneR) (add_left_cancel he)))
  let δ : Path a c := (A.trans B).reparam σ hσ hσ0 hσ1
  have hδi : Function.Injective δ :=
    (native_path_trans_injective_of_intersection A B hAi hBi hinter).comp hσm.injective
  have hδrange : Set.range δ = Set.range A ∪ Set.range B :=
    (Path.range_reparam (A.trans B) hσ hσ0 hσ1).trans (Path.trans_range A B)
  have hleft (u : unitInterval) (hu : (u : ℝ) ≤ θ) :
      δ u = A.extend ((u : ℝ) / θ) := by
    have hσu : (σ u : ℝ) = (u : ℝ) / (2 * θ) := by
      rw [hσform, ite_eq_left hu]
    change (A.trans B) (σ u) = _
    rw [← Path.extend_apply (A.trans B) (σ u).property,
      Path.extend_trans_of_le_half A B
        (by rw [hσu]; exact (div_le_iff₀ (mul_pos zero_lt_two hθ)).mpr (by linarith)), hσu]
    congr 1
    field_simp [hθ.ne']
  have hright (u : unitInterval) (hu : θ ≤ (u : ℝ)) :
      δ u = B.extend (((u : ℝ) - θ) / (1 - θ)) := by
    have hσu : (σ u : ℝ) = 1 / 2 + ((u : ℝ) - θ) / (2 * (1 - θ)) := by
      rw [hσform]
      split_ifs with hu'
      · have he : (u : ℝ) = θ := le_antisymm hu' hu
        rw [he]
        field_simp [hθ.ne']
        ring
      · rfl
    change (A.trans B) (σ u) = _
    rw [← Path.extend_apply (A.trans B) (σ u).property,
      Path.extend_trans_of_half_le A B
        (by
          rw [hσu]
          have hn : 0 ≤ ((u : ℝ) - θ) / (2 * (1 - θ)) :=
            div_nonneg (sub_nonneg.mpr hu) (mul_pos zero_lt_two hθR).le
          linarith only [hn]), hσu]
    congr 1
    field_simp [hθR.ne']
    ring
  have hzL : (b : ℂ) ∈ eL.source := by simpa only [A.target] using hsrcL 1
  have hzR : (b : ℂ) ∈ eR.source := by simpa only [B.source] using hsrcR 0
  let fL : ℝ → ℂ := fun u => eL (b : ℂ) + ((dL / lL : ℝ) : ℂ) * (u : ℂ)
  let fR : ℝ → ℂ := fun u => eR (b : ℂ) + ((dR / lR : ℝ) : ℂ) * (u : ℂ)
  let α : ℝ → ℂ := fun u => eL.symm (fL u)
  let β : ℝ → ℂ := fun u => eR.symm (fR u)
  let κ : ℝ → ℂ := fun u => if u ≤ 0 then α u else β u
  let G : ℝ → ℝ := fun t => L * t - lL
  have hfL0 : fL 0 = eL (b : ℂ) := by simp only [fL, Complex.ofReal_zero, mul_zero, add_zero]
  have hfR0 : fR 0 = eR (b : ℂ) := by simp only [fR, Complex.ofReal_zero, mul_zero, add_zero]
  have hfLc : Continuous fL := by fun_prop
  have hfRc : Continuous fR := by fun_prop
  have hfLT : Tendsto fL (𝓝 0) (𝓝 (eL (b : ℂ))) :=
    hfL0 ▸ hfLc.continuousAt.tendsto
  have hfRT : Tendsto fR (𝓝 0) (𝓝 (eR (b : ℂ))) :=
    hfR0 ▸ hfRc.continuousAt.tendsto
  have hαc : ContinuousAt α 0 := by
    have hs : ContinuousAt (eL.symm : ℂ → ℂ) (fL 0) := by
      rw [hfL0]
      exact eL.continuousAt_symm (eL.map_source hzL)
    exact hs.comp hfLc.continuousAt
  have hβc : ContinuousAt β 0 := by
    have hs : ContinuousAt (eR.symm : ℂ → ℂ) (fR 0) := by
      rw [hfR0]
      exact eR.continuousAt_symm (eR.map_source hzR)
    exact hs.comp hfRc.continuousAt
  have hα0 : α 0 = (b : ℂ) := by
    change eL.symm (fL 0) = _
    rw [hfL0, eL.left_inv hzL]
  have hβ0 : β 0 = (b : ℂ) := by
    change eR.symm (fR 0) = _
    rw [hfR0, eR.left_inv hzR]
  have hαclock : ∀ᶠ u : ℝ in 𝓝 0, eL (α u) = fL u := by
    filter_upwards [hfLT.eventually (eL.open_target.mem_nhds (eL.map_source hzL))] with u hu
    exact eL.right_inv hu
  have hβclock : ∀ᶠ u : ℝ in 𝓝 0, eR (β u) = fR u := by
    filter_upwards [hfRT.eventually (eR.open_target.mem_nhds (eR.map_source hzR))] with u hu
    exact eR.right_inv hu
  have hmatch (u : unitInterval) : (δ u : ℂ) = κ (G u) := by
    by_cases hu : (u : ℝ) ≤ θ
    · have huG : G u ≤ 0 := by
        dsimp only [G]
        have := (le_div_iff₀ hL).mp hu
        linarith only [this]
      rw [hleft u hu]
      change (A.extend ((u : ℝ) / θ) : ℂ) =
        (if G u ≤ 0 then α (G u) else β (G u))
      rw [ite_eq_left huG]
      let v : unitInterval := ⟨(u : ℝ) / θ,
        ⟨div_nonneg u.property.1 hθ.le, (div_le_one hθ).mpr hu⟩⟩
      rw [A.extend_apply v.property]
      have he : eL (A v : ℂ) = fL (G u) := by
        rw [hclockL v]
        apply congrArg (fun z : ℂ => eL (b : ℂ) + z)
        change (dL : ℂ) * (((u : ℝ) / θ - 1 : ℝ) : ℂ) =
          ((dL / lL : ℝ) : ℂ) * ((L * (u : ℝ) - lL : ℝ) : ℂ)
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
        apply congrArg Complex.ofReal
        dsimp only [θ]
        field_simp [hL.ne', hlL.ne']
      change (A v : ℂ) = eL.symm (fL (G u))
      rw [← he, eL.left_inv (hsrcL v)]
    · have hu' : θ < (u : ℝ) := lt_of_not_ge hu
      have huG : ¬G u ≤ 0 := by
        dsimp only [G]
        have := (div_lt_iff₀ hL).mp hu'
        linarith only [this]
      rw [hright u hu'.le]
      change (B.extend (((u : ℝ) - θ) / (1 - θ)) : ℂ) =
        (if G u ≤ 0 then α (G u) else β (G u))
      rw [ite_eq_right huG]
      let v : unitInterval := ⟨((u : ℝ) - θ) / (1 - θ),
        ⟨div_nonneg (sub_nonneg.mpr hu'.le) hθR.le,
          (div_le_one hθR).mpr (sub_le_sub_right u.property.2 θ)⟩⟩
      rw [B.extend_apply v.property]
      have he : eR (B v : ℂ) = fR (G u) := by
        rw [hclockR v]
        apply congrArg (fun z : ℂ => eR (b : ℂ) + z)
        change (dR : ℂ) * ((((u : ℝ) - θ) / (1 - θ) : ℝ) : ℂ) =
          ((dR / lR : ℝ) : ℂ) * ((L * (u : ℝ) - lL : ℝ) : ℂ)
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
        apply congrArg Complex.ofReal
        dsimp only [θ, L]
        field_simp [hθR.ne', hlR.ne', (add_pos hlL hlR).ne']
        ring
      change (B v : ℂ) = eR.symm (fR (G u))
      rw [← he, eR.left_inv (hsrcR v)]
  let r : ℝ := min lL lR
  have hr : 0 < r := lt_min hlL hlR
  have hκi : InjOn κ (Ioo (-r) r) := by
    intro u hu v hv huv
    have htime (w : ℝ) (hw : w ∈ Ioo (-r) r) :
        (w + lL) / L ∈ Icc (0 : ℝ) 1 := by
      constructor
      · apply div_nonneg _ hL.le
        have := min_le_left lL lR
        have hwlo : -min lL lR < w := hw.1
        linarith only [hwlo, this]
      · apply (div_le_one hL).mpr
        have := min_le_right lL lR
        have hwhi : w < min lL lR := hw.2
        dsimp only [L]
        linarith only [hwhi, this]
    let tu : unitInterval := ⟨(u + lL) / L, htime u hu⟩
    let tv : unitInterval := ⟨(v + lL) / L, htime v hv⟩
    have hGu : G tu = u := by dsimp only [G, tu]; field_simp [hL.ne']; ring
    have hGv : G tv = v := by dsimp only [G, tv]; field_simp [hL.ne']; ring
    have he : δ tu = δ tv := by
      apply UpperHalfPlane.coe_injective
      rw [hmatch tu, hmatch tv, hGu, hGv]
      exact huv
    have ht := congrArg (fun t : unitInterval => (t : ℝ)) (hδi he)
    change (u + lL) / L = (v + lL) / L at ht
    exact add_right_cancel ((div_left_inj₀ hL.ne').mp ht)
  obtain ⟨_, _, _, hκsm, hκder, _⟩ :=
    horizontal_natural_arcs_regular_join eL eR hzL hzR haL haR hdL hdR hreg
      dL dR hneL hneR α β hαc hβc hα0 hβ0 hαclock hβclock r hr hκi
  have hGθ : G θ = 0 := by dsimp only [G, θ]; field_simp [hL.ne']; ring
  have hδlocal : (fun t => (δ.extend t : ℂ)) =ᶠ[𝓝 θ] κ ∘ G := by
    filter_upwards [Ioo_mem_nhds hθ hθ1] with t ht
    change (δ.extend t : ℂ) = κ (G t)
    rw [δ.extend_apply ⟨ht.1.le, ht.2.le⟩]
    exact hmatch ⟨t, ⟨ht.1.le, ht.2.le⟩⟩
  have hκsm' : ContDiffAt ℝ ∞ κ (G θ) := by rw [hGθ]; exact hκsm
  have hGsm : ContDiff ℝ ∞ G := by fun_prop
  have hδsm : ContDiffAt ℝ ∞ (fun t => (δ.extend t : ℂ)) θ :=
    (hκsm'.comp θ hGsm.contDiffAt).congr_of_eventuallyEq hδlocal
  have hGder : HasDerivAt G L θ := by
    simpa only [G, id_eq, mul_one] using ((hasDerivAt_id θ).const_mul L).sub_const lL
  have hκder' : HasDerivAt κ (deriv κ 0) (G θ) := by
    rw [hGθ]
    exact (hκsm.differentiableAt (by simp)).hasDerivAt
  have hδder : HasDerivAt (fun t => (δ.extend t : ℂ)) (L • deriv κ 0) θ :=
    (hκder'.scomp θ hGder).congr_of_eventuallyEq hδlocal
  refine ⟨δ, hδi, hδrange, ?_, hδsm, ?_⟩
  · apply UpperHalfPlane.coe_injective
    have he := hδlocal.self_of_nhds
    change (δ.extend θ : ℂ) = κ (G θ) at he
    rw [he, hGθ]
    change (if (0 : ℝ) ≤ 0 then α 0 else β 0) = (b : ℂ)
    rw [ite_eq_left le_rfl, hα0]
  · rw [hδder.deriv]
    exact smul_ne_zero hL.ne' hκder

end LowDimensionalTopology.Geometry.Teichmuller
