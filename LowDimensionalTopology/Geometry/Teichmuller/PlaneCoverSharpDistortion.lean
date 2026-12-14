module

public import LowDimensionalTopology.External.LiZhongQC.Lemmas.LowGenusQC

/-!
# The original QC constant through actual analytic plane covers

The lift and the linear descent use the given covering maps and their
original complex charts. Each coordinate change is conformal, so both
directions preserve the supplied constant `K`.

The local proofs adapt Wu Xiaobin's `h23l_lift_isKQC` and `s24q_tq_qc`
(`Ch06/S23_QCOnSurfaces.lean` and `Lemmas/LowGenusQC.lean`), retaining the
constant discarded by the latter's existential statement. Source:
Li-Zhong-QC-formalization, commit
`1c0d5473c020b66ed5106331a38a61536760b9b2` (Apache-2.0).
See `THIRD_PARTY_NOTICES.md`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter Topology
open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.GenusOne

open LiZhongQC

universe u v
variable {X : Type u} {Y : Type v}
    [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    {p₀ : ℂ → X} {p₁ : ℂ → Y}

/-- The actual plane lift has precisely the supplied original surface QC bound. -/
theorem planeCover_lift_isKQC
    (hc₀ : IsCoveringMap p₀) (hd₀ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) p₀)
    (hc₁ : IsCoveringMap p₁) (hd₁ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) p₁)
    (f : X ≃ₜ Y) {K : ℝ} (hf : IsKQCRS f K)
    (F : ℂ ≃ₜ ℂ) (hF : ∀ z, p₁ (F z) = f (p₀ z)) : IsKQC F univ K := by
  classical
  apply s23_lg isOpen_univ hf.1 F.injective.injOn
  intro z₀ _
  let x := p₀ z₀
  let y := f x
  obtain ⟨e₀, he₀, hpe₀⟩ := hc₀.isLocalHomeomorph z₀
  obtain ⟨e₁, he₁, hpe₁⟩ := hc₁.isLocalHomeomorph (F z₀)
  let U : Set ℂ := e₀.source ∩ p₀ ⁻¹' (chartAt ℂ x).source ∩
    (fun z => f (p₀ z)) ⁻¹' (chartAt ℂ y).source
  let V : Set ℂ := e₁.source ∩ p₁ ⁻¹' (chartAt ℂ y).source
  let ψ₀ : ℂ → ℂ := fun z => chartAt ℂ x (p₀ z)
  let ψ₁ : ℂ → ℂ := fun z => chartAt ℂ y (p₁ z)
  have hU : IsOpen U :=
    (e₀.open_source.inter ((chartAt ℂ x).open_source.preimage hc₀.continuous)).inter
      ((chartAt ℂ y).open_source.preimage (f.continuous.comp hc₀.continuous))
  have hV : IsOpen V :=
    e₁.open_source.inter ((chartAt ℂ y).open_source.preimage hc₁.continuous)
  have hzU : z₀ ∈ U := ⟨⟨he₀, mem_chart_source ℂ x⟩, mem_chart_source ℂ y⟩
  have hFV : F z₀ ∈ V := ⟨he₁, by
    change p₁ (F z₀) ∈ (chartAt ℂ y).source
    rw [hF]
    exact mem_chart_source ℂ y⟩
  have hψ₀d : DifferentiableOn ℂ ψ₀ U := fun z hz =>
    (s22tc_d_chart (hd₀ z) x hz.1.2).differentiableWithinAt
  have hψ₁d : DifferentiableOn ℂ ψ₁ V := fun z hz =>
    (s22tc_d_chart (hd₁ z) y hz.2).differentiableWithinAt
  have hψ₀i : InjOn ψ₀ U := by
    intro a ha b hb hab
    have hpab := (chartAt ℂ x).injOn ha.1.2 hb.1.2 hab
    rw [hpe₀] at hpab
    exact e₀.injOn ha.1.1 hb.1.1 hpab
  have hψ₁i : InjOn ψ₁ V := by
    intro a ha b hb hab
    have hpab := (chartAt ℂ y).injOn ha.2 hb.2 hab
    rw [hpe₁] at hpab
    exact e₁.injOn ha.1 hb.1 hpab
  have hψ₀ : IsKQC ψ₀ U 1 := isKQC_one_of_conformal hU ⟨hψ₀d, hψ₀i, rfl⟩
  have hψ₁ : IsKQC ψ₁ V 1 := isKQC_one_of_conformal hV ⟨hψ₁d, hψ₁i, rfl⟩
  let W := U ∩ F ⁻¹' V
  have hW : IsOpen W := hU.inter (hV.preimage F.continuous)
  have hmaps : ψ₀ '' W ⊆ localMapDomain f x := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨(chartAt ℂ x).map_source hz.1.1.2, ?_⟩
    change f ((chartAt ℂ x).symm (chartAt ℂ x (p₀ z))) ∈ (chartAt ℂ (f x)).source
    rw [(chartAt ℂ x).left_inv hz.1.1.2]
    exact hz.1.2
  have hkey (z : ℂ) (hz : z ∈ W) : ψ₁ (F z) = localMapExpr f x (ψ₀ z) := by
    change chartAt ℂ y (p₁ (F z)) =
      chartAt ℂ (f x) (f ((chartAt ℂ x).symm (chartAt ℂ x (p₀ z))))
    rw [hF, (chartAt ℂ x).left_inv hz.1.1.2]
  have h1 := ac_t_isKQC_restrict hψ₀ hW inter_subset_left
  have h2 := thm7_1_comp h1 (hf.2 x) hmaps
  have h3 := thm7_1_comp h2 (thm7_2_inv hψ₁) (by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨F z, hz.2, hkey z hz⟩)
  rw [one_mul, mul_one] at h3
  refine ⟨W, hW, ⟨hzU, hFV⟩, subset_univ _, ad_isKQC_congr h3 ?_⟩
  intro z hz
  simp only [Function.comp_apply]
  rw [← hkey z hz]
  exact (hψ₁.2.2.1.2.1.leftInvOn_invFunOn hz.2).symm

/-- The actual linear descent retains its given plane QC constant. -/
theorem planeCover_isKQCRS_of_linear_lift
    (hc₀ : IsCoveringMap p₀) (hd₀ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) p₀)
    (hs₀ : Function.Surjective p₀)
    (hc₁ : IsCoveringMap p₁) (hd₁ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) p₁)
    {A : ℂ →ₗ[ℝ] ℂ} {K : ℝ} (hK : IsKQC A univ K)
    {q : X ≃ₜ Y} (hq : ∀ z, q (p₀ z) = p₁ (A z)) : IsKQCRS q K := by
  classical
  have hAc : Continuous A := LinearMap.continuous_of_finiteDimensional A
  refine ⟨hK.2.1, fun x => ?_⟩
  refine s23_lg (s23_localMapDomain_isOpen q.continuous x) hK.2.1
    (s23_c1_injOn_localMapExpr q.injective x) ?_
  intro z hz
  have hz1 : z ∈ (chartAt ℂ x).target := hz.1
  have hz2 : q ((chartAt ℂ x).symm z) ∈ (chartAt ℂ (q x)).source := hz.2
  obtain ⟨w, hw⟩ := hs₀ ((chartAt ℂ x).symm z)
  obtain ⟨e₀, he₀, hpe₀⟩ := hc₀.isLocalHomeomorph w
  obtain ⟨e₁, he₁, hpe₁⟩ := hc₁.isLocalHomeomorph (A w)
  let y := q x
  let W : Set ℂ := e₀.source ∩ p₀ ⁻¹' (chartAt ℂ x).source ∩
    (fun w' => p₁ (A w')) ⁻¹' (chartAt ℂ y).source ∩ A ⁻¹' e₁.source
  let V₁ : Set ℂ := e₁.source ∩ p₁ ⁻¹' (chartAt ℂ y).source
  have hWo : IsOpen W :=
    ((e₀.open_source.inter (hc₀.continuous.isOpen_preimage _ (chartAt ℂ x).open_source)).inter
      ((hc₁.continuous.comp hAc).isOpen_preimage _ (chartAt ℂ y).open_source)).inter
      (hAc.isOpen_preimage _ e₁.open_source)
  have hV₁o : IsOpen V₁ := e₁.open_source.inter
    (hc₁.continuous.isOpen_preimage _ (chartAt ℂ y).open_source)
  have hpw : p₀ w = (chartAt ℂ x).symm z := hw
  have hqw : q (p₀ w) = p₁ (A w) := hq w
  have hwW : w ∈ W := ⟨⟨⟨he₀, by
      rw [Set.mem_preimage, hpw]; exact (chartAt ℂ x).map_target hz1⟩, by
      rw [Set.mem_preimage, ← hqw, hpw]; exact hz2⟩, he₁⟩
  let ψ₀ : ℂ → ℂ := fun w' => chartAt ℂ x (p₀ w')
  let ψ₁ : ℂ → ℂ := fun v => chartAt ℂ y (p₁ v)
  have hψ₀d : DifferentiableOn ℂ ψ₀ W := fun w' hw' =>
    (s22tc_d_chart (hd₀ w') x hw'.1.1.2).differentiableWithinAt
  have hψ₀i : InjOn ψ₀ W := by
    intro a ha b hb hab
    have h1 : p₀ a = p₀ b := (chartAt ℂ x).injOn ha.1.1.2 hb.1.1.2 hab
    rw [hpe₀] at h1
    exact e₀.injOn ha.1.1.1 hb.1.1.1 h1
  have hψ₁d : DifferentiableOn ℂ ψ₁ V₁ := fun v hv =>
    (s22tc_d_chart (hd₁ v) y hv.2).differentiableWithinAt
  have hψ₁i : InjOn ψ₁ V₁ := by
    intro a ha b hb hab
    have h1 : p₁ a = p₁ b := (chartAt ℂ y).injOn ha.2 hb.2 hab
    rw [hpe₁] at h1
    exact e₁.injOn ha.1 hb.1 h1
  have h0 : IsKQC ψ₀ W 1 := isKQC_one_of_conformal hWo ⟨hψ₀d, hψ₀i, rfl⟩
  have h1 : IsKQC ψ₁ V₁ 1 := isKQC_one_of_conformal hV₁o ⟨hψ₁d, hψ₁i, rfl⟩
  have hAW : IsKQC (fun v => A v) W K := ac_t_isKQC_restrict hK hWo (subset_univ _)
  have hsubA : (fun v => A v) '' W ⊆ V₁ := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨ha.2, ha.1.2⟩
  have h2 : IsKQC (ψ₁ ∘ fun v => A v) W (K * 1) := thm7_1_comp hAW h1 hsubA
  have h3 : IsKQC (Function.invFunOn ψ₀ W) (ψ₀ '' W) 1 := thm7_2_inv h0
  have hsubI : Function.invFunOn ψ₀ W '' (ψ₀ '' W) ⊆ W := by
    rintro _ ⟨u, hu, rfl⟩
    exact Function.invFunOn_mem hu
  have h4 := thm7_1_comp h3 h2 hsubI
  rw [one_mul, mul_one] at h4
  have hUo : IsOpen (ψ₀ '' W) := isOpen_image_of_isKQC h0
  have hψ₀w : ψ₀ w = z := by
    simp only [ψ₀]; rw [hpw]; exact (chartAt ℂ x).right_inv hz1
  have hUD : ψ₀ '' W ⊆ localMapDomain q x := by
    rintro _ ⟨w', hw', rfl⟩
    refine ⟨(chartAt ℂ x).map_source hw'.1.1.2, ?_⟩
    change q ((chartAt ℂ x).symm (chartAt ℂ x (p₀ w'))) ∈ (chartAt ℂ (q x)).source
    rw [(chartAt ℂ x).left_inv hw'.1.1.2, hq]
    exact hw'.1.2
  refine ⟨ψ₀ '' W, hUo, ⟨w, hwW, hψ₀w⟩, hUD, ad_isKQC_congr h4 ?_⟩
  rintro _ ⟨w', hw', rfl⟩
  have e1 : Function.invFunOn ψ₀ W (ψ₀ w') = w' := hψ₀i.leftInvOn_invFunOn hw'
  simp only [Function.comp_apply, e1]
  change chartAt ℂ (q x) (q ((chartAt ℂ x).symm (chartAt ℂ x (p₀ w')))) = ψ₁ (A w')
  rw [(chartAt ℂ x).left_inv hw'.1.1.2, hq]

end LowDimensionalTopology.Geometry.Teichmuller.GenusOne
