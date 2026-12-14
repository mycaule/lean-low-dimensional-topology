/-
Adapted from wr_invFun_eq and wr_ns2_inv_cont in Part C (credited to 下属5)
of TakhtajanTeo/Ch1/WRegFoundation.lean, xiaodaonaoyangyang-prog/takhtajan_teo_wp,
commit 8f343944cb72613d5e5b76e23e6717ee06079637 (Apache-2.0).
The finite family uses its proved joint continuity and the existing LiZhongQC
b34_b_inv_tendsto theorem directly. No spatial-derivative regularity is used.
-/
module

public import LowDimensionalTopology.External.TakhtajanTeo.Ch1.FiniteHarmonicSolutionEnergy
public import LowDimensionalTopology.External.LiZhongQC.Ch10.S34_BersFiberSpace
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section
noncomputable section
set_option autoImplicit false

open Complex Set Filter Metric Topology
open scoped ComplexConjugate BigOperators

namespace TakhtajanTeo
open LiZhongQC

private theorem finite_family_locallyUniform_of_continuousAt {d : ℕ}
    (W : ((Fin d → ℂ) × (Fin d → ℂ)) → ℂ → ℂ)
    {Q₀ : (Fin d → ℂ) × (Fin d → ℂ)}
    (hc : ∀ z : ℂ, ContinuousAt
      (fun q : ((Fin d → ℂ) × (Fin d → ℂ)) × ℂ => W q.1 q.2) (Q₀, z))
    {Qs : ℕ → (Fin d → ℂ) × (Fin d → ℂ)} (hlim : Tendsto Qs atTop (𝓝 Q₀)) :
    TendstoLocallyUniformly (fun n => W (Qs n)) (W Q₀) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_tendsto]
  intro z
  have hleft : Tendsto (fun q : ℕ × ℂ => W Q₀ q.2) (atTop ×ˢ 𝓝 z) (𝓝 (W Q₀ z)) :=
    (hc z).tendsto.comp (tendsto_const_nhds.prodMk_nhds tendsto_snd)
  have hright : Tendsto (fun q : ℕ × ℂ => W (Qs q.1) q.2)
      (atTop ×ˢ 𝓝 z) (𝓝 (W Q₀ z)) :=
    (hc z).tendsto.comp ((hlim.comp tendsto_fst).prodMk_nhds tendsto_snd)
  exact (hleft.prodMk_nhds hright).mono_right (nhds_le_uniformity _)

private theorem finite_solution_locallyUniform {d : ℕ}
    (a φ : Fin d → ℂ → ℂ) (ha : ∀ i, IsHarmonicU (a i) (φ i))
    (C : Fin d → ℝ) (hC0 : ∀ i, 0 ≤ C i)
    (hC : ∀ i u, u ∈ upperHalf → ‖a i u‖ ≤ C i)
    {Q₀ : (Fin d → ℂ) × (Fin d → ℂ)}
    (hQ₀ : Q₀ ∈ ball 0 (1 / ((∑ i, C i) + 1)))
    {Qs : ℕ → (Fin d → ℂ) × (Fin d → ℂ)} (hlim : Tendsto Qs atTop (𝓝 Q₀)) :
    TendstoLocallyUniformly
      (fun n => normalizedSolution (finiteHarmonicComplexCoefficient a (Qs n)))
      (normalizedSolution (finiteHarmonicComplexCoefficient a Q₀)) atTop := by
  have hc := finiteHarmonicComplexCoefficient_solution_continuousOn a φ ha C hC0 hC
  refine finite_family_locallyUniform_of_continuousAt
    (fun Q => normalizedSolution (finiteHarmonicComplexCoefficient a Q)) (fun z => ?_) hlim
  exact (hc (Q₀, z) ⟨hQ₀, mem_univ z⟩).continuousAt
    ((isOpen_ball.prod isOpen_univ).mem_nhds ⟨hQ₀, mem_univ z⟩)

private theorem finite_solution_invFun_eq {f : ℂ → ℂ} {e : ℂ ≃ₜ ℂ}
    (he : ⇑e = f) (y : ℂ) : Function.invFun f y = e.symm y := by
  subst he
  apply e.injective
  rw [Homeomorph.apply_symm_apply]
  exact Function.invFun_eq (e.surjective y)

/-- The inverse of the same actual normalized finite family is jointly
continuous in its full parameter and target point on the explicit ball. -/
theorem finiteHarmonicComplexCoefficient_solution_inverse_continuousOn {d : ℕ}
    (a φ : Fin d → ℂ → ℂ) (ha : ∀ i, IsHarmonicU (a i) (φ i))
    (C : Fin d → ℝ) (hC0 : ∀ i, 0 ≤ C i)
    (hC : ∀ i u, u ∈ upperHalf → ‖a i u‖ ≤ C i) :
    ContinuousOn
      (fun q : ((Fin d → ℂ) × (Fin d → ℂ)) × ℂ =>
        Function.invFun (normalizedSolution (finiteHarmonicComplexCoefficient a q.1)) q.2)
      (ball 0 (1 / ((∑ i, C i) + 1)) ×ˢ univ) := by
  let U : Set ((Fin d → ℂ) × (Fin d → ℂ)) := ball 0 (1 / ((∑ i, C i) + 1))
  let W := fun Q => normalizedSolution (finiteHarmonicComplexCoefficient a Q)
  obtain ⟨-, -, hQC⟩ := finiteHarmonicComplexCoefficient_solution_uniformQC a φ ha C hC0 hC
  have he : ∀ Q ∈ U, ∃ e : ℂ ≃ₜ ℂ, ⇑e = W Q := by
    intro Q hQ
    exact t1_homeomorph (hQC Q (ball_subset_closedBall hQ)).2.1
      (hQC Q (ball_subset_closedBall hQ)).2.2.1
  rintro ⟨Q₀, z₀⟩ ⟨hQ₀, -⟩
  show Tendsto _ (𝓝[U ×ˢ univ] (Q₀, z₀)) _
  rw [Filter.tendsto_iff_seq_tendsto]
  intro x hx
  have hx' := tendsto_nhdsWithin_iff.mp hx
  have h1 : Tendsto (fun n => (x n).1) atTop (𝓝 Q₀) :=
    (continuous_fst.tendsto _).comp hx'.1
  have h2 : Tendsto (fun n => (x n).2) atTop (𝓝 z₀) :=
    (continuous_snd.tendsto _).comp hx'.1
  have hL := finite_solution_locallyUniform a φ ha C hC0 hC hQ₀ h1
  obtain ⟨N, hN⟩ := eventually_atTop.1 hx'.2
  choose E hE using fun n => he (x (n + N)).1 (hN (n + N) (by omega)).1
  obtain ⟨e₀, he₀⟩ := he Q₀ hQ₀
  have hconv : ∀ S : Set ℂ, IsCompact S →
      TendstoUniformlyOn (fun n => (E n : ℂ → ℂ)) (e₀ : ℂ → ℂ) atTop S := by
    intro S hS
    have h := tendstoLocallyUniformly_iff_forall_isCompact.1 hL S hS
    rw [Metric.tendstoUniformlyOn_iff] at h ⊢
    intro ε hε
    filter_upwards [(tendsto_add_atTop_nat N).eventually (h ε hε)] with n hn
    intro z hz
    rw [he₀, hE n]
    exact hn z hz
  have htarget : Tendsto (fun n => (x (n + N)).2) atTop (𝓝 (e₀ (e₀.symm z₀))) := by
    simpa only [Homeomorph.apply_symm_apply] using
      ((tendsto_add_atTop_iff_nat N).2 h2)
  have hlim := b34_b_inv_tendsto
    (F := fun n => (E n : ℂ → ℂ)) (f := (e₀ : ℂ → ℂ))
    (fun n => (E n).isOpenMap) (fun n => (E n).continuous)
    (fun n => (E n).injective) e₀.continuous e₀.injective hconv
    (w := fun n => (E n).symm (x (n + N)).2) htarget
    (fun n => (E n).apply_symm_apply (x (n + N)).2)
  show Tendsto (fun n => Function.invFun (W (x n).1) (x n).2) atTop
    (𝓝 (Function.invFun (W Q₀) z₀))
  rw [finite_solution_invFun_eq he₀, ← tendsto_add_atTop_iff_nat N]
  refine hlim.congr fun n => ?_
  exact (finite_solution_invFun_eq (hE n) _).symm

/-- On a smaller compact parameter ball, the reflected image of a compact
upper-half-plane set has a uniform positive distance from the complement of
the lower image. In particular it stays separated from the entire upper image. -/
theorem finiteHarmonicComplexCoefficient_uniform_pole_separation {d : ℕ}
    (a φ : Fin d → ℂ → ℂ) (ha : ∀ i, IsHarmonicU (a i) (φ i))
    (C : Fin d → ℝ) (hC0 : ∀ i, 0 ≤ C i)
    (hC : ∀ i u, u ∈ upperHalf → ‖a i u‖ ≤ C i)
    {F : Set ℂ} (hF : IsCompact F) (hFU : F ⊆ upperHalf)
    {ρ : ℝ} (hρ : ρ < 1 / ((∑ i, C i) + 1)) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ Q ∈ closedBall (0 : (Fin d → ℂ) × (Fin d → ℂ)) ρ, ∀ s ∈ F,
        let W := normalizedSolution (finiteHarmonicComplexCoefficient a Q)
        δ ≤ infDist (W (conj s)) (W '' {u : ℂ | u.im < 0})ᶜ := by
  let U : Set ((Fin d → ℂ) × (Fin d → ℂ)) := ball 0 (1 / ((∑ i, C i) + 1))
  let P : Set ((Fin d → ℂ) × (Fin d → ℂ)) := closedBall 0 ρ
  let W := fun Q => normalizedSolution (finiteHarmonicComplexCoefficient a Q)
  let V := fun q : ((Fin d → ℂ) × (Fin d → ℂ)) × ℂ => Function.invFun (W q.1) q.2
  let G := (U ×ˢ (univ : Set ℂ)) ∩ (fun q => (V q).im) ⁻¹' Iio 0
  let T := fun q : ((Fin d → ℂ) × (Fin d → ℂ)) × ℂ => (q.1, W q.1 (conj q.2))
  have hPU : P ⊆ U := closedBall_subset_ball hρ
  have hc := finiteHarmonicComplexCoefficient_solution_continuousOn a φ ha C hC0 hC
  have hv := finiteHarmonicComplexCoefficient_solution_inverse_continuousOn a φ ha C hC0 hC
  have hvIm : ContinuousOn
      (fun q : ((Fin d → ℂ) × (Fin d → ℂ)) × ℂ => (V q).im) (U ×ˢ univ) :=
    Complex.continuous_im.comp_continuousOn hv
  have hGo : IsOpen G := hvIm.isOpen_inter_preimage (isOpen_ball.prod isOpen_univ) isOpen_Iio
  obtain ⟨-, -, hQC⟩ := finiteHarmonicComplexCoefficient_solution_uniformQC a φ ha C hC0 hC
  have he : ∀ Q ∈ P, ∃ e : ℂ ≃ₜ ℂ, ⇑e = W Q := by
    intro Q hQ
    exact t1_homeomorph (hQC Q (closedBall_subset_closedBall hρ.le hQ)).2.1
      (hQC Q (closedBall_subset_closedBall hρ.le hQ)).2.2.1
  have hT : ContinuousOn T (P ×ˢ F) := by
    apply continuousOn_fst.prodMk
    apply hc.comp (continuous_fst.prodMk (Complex.continuous_conj.comp continuous_snd)).continuousOn
    intro q hq
    exact ⟨hPU hq.1, mem_univ _⟩
  have hcompact : IsCompact (T '' (P ×ˢ F)) :=
    ((isCompact_closedBall _ _).prod hF).image_of_continuousOn hT
  have hsub : T '' (P ×ˢ F) ⊆ G := by
    rintro _ ⟨⟨Q, s⟩, ⟨hQ, hs⟩, rfl⟩
    refine ⟨⟨hPU hQ, mem_univ _⟩, ?_⟩
    obtain ⟨e, he⟩ := he Q hQ
    change (Function.invFun (W Q) (W Q (conj s))).im < 0
    rw [finite_solution_invFun_eq he, ← he, Homeomorph.symm_apply_apply, Complex.conj_im]
    exact neg_neg_of_pos (hFU hs)
  obtain ⟨δ, hδ, hδG⟩ := hcompact.exists_thickening_subset_open hGo hsub
  refine ⟨δ, hδ, ?_⟩
  intro Q hQ s hs
  obtain ⟨e, he⟩ := he Q hQ
  have hball : ball (W Q (conj s)) δ ⊆ W Q '' {u : ℂ | u.im < 0} := by
    intro y hy
    have hnear : (Q, y) ∈ thickening δ (T '' (P ×ˢ F)) := by
      apply mem_thickening_iff.2
      refine ⟨T (Q, s), mem_image_of_mem T ⟨hQ, hs⟩, ?_⟩
      simpa only [T, Prod.dist_eq, dist_self, max_eq_right (dist_nonneg)] using (mem_ball.1 hy)
    have hinv : (Function.invFun (W Q) y).im < 0 := (hδG hnear).2
    refine ⟨Function.invFun (W Q) y, hinv, ?_⟩
    rw [finite_solution_invFun_eq he, ← he, Homeomorph.apply_symm_apply]
  have hne : (W Q '' {u : ℂ | u.im < 0})ᶜ.Nonempty := by
    refine ⟨W Q 0, ?_⟩
    rintro ⟨u, hu, heu⟩
    have hu0 : u = 0 := e.injective (by simpa only [he] using heu)
    change u.im < 0 at hu
    rw [hu0] at hu
    exact lt_irrefl (0 : ℝ) hu
  apply (le_infDist hne).2
  intro y hy
  by_contra hnot
  exact hy (hball (by rw [mem_ball, dist_comm]; exact lt_of_not_ge hnot))

end TakhtajanTeo
