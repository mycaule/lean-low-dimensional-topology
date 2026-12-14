module

public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticPolygonCornerSector
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticCornerTimes
public import LowDimensionalTopology.Statements.Teichmuller.QuadraticGeodesicPolygonInputs

/-!
# Strict-sector points on the actual non-pausing corner trace

The supplied polygon corner is followed by the original path in either
orientation. Its compact side tails and simple boundary identify nearby
non-vertex values with nearby endpoint parameters. The existing native
clock supplies those values without any derivative condition on the path.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology

namespace LowDimensionalTopology.Geometry.Teichmuller
open LiZhongQC LowDimensionalTopology.Unproved.Teichmuller

/-- A corner smaller than `θ ≤ π` gives arbitrarily nearby nonzero values
of the original path in the strict sector of the supplied coordinate.
The two selected times follow the incoming and outgoing polygon sides;
either time ordering is retained explicitly. -/
theorem followsActualPolygonCorner_sector_points
    {a b : UpperHalfPlane} (δ : Path a b) (hclock : NativeQuadraticPathClock δ)
    {l v : ℝ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    {φ : ℂ → ℂ} {n : ℕ} [NeZero n] (P : PhiPolygon φ n) (j : Fin n)
    (hcorner : FollowsActualPolygonCorner δ l v c r P j)
    {ξ : ℂ → ℂ} {d : ℂ}
    (hξ : HasDerivAt ξ d (c + (r : ℂ) * P.vert j))
    (hξ0 : ξ (c + (r : ℂ) * P.vert j) = 0) (hd : d ≠ 0)
    {θ : ℝ} (hθ : θ ≤ Real.pi) (hangle : P.angle j < θ) :
    ∃ u ∈ Ioo (0 : ℝ) 1,
      (δ.extend u : ℂ) = c + (r : ℂ) * P.vert j ∧
      ∀ ρ : ℝ, 0 < ρ → ∃ s t : ℝ,
        s ∈ Icc (0 : ℝ) 1 ∧ t ∈ Icc (0 : ℝ) 1 ∧
        ((s < u ∧ u < t) ∨ (t < u ∧ u < s)) ∧
        s ∈ Ioo (u - ρ) (u + ρ) ∧ t ∈ Ioo (u - ρ) (u + ρ) ∧
        ξ (δ.extend s : ℂ) ≠ 0 ∧ ξ (δ.extend t : ℂ) ≠ 0 ∧
        Real.cos θ * ‖ξ (δ.extend s : ℂ) / ξ (δ.extend t : ℂ)‖ <
          (ξ (δ.extend s : ℂ) / ξ (δ.extend t : ℂ)).re := by
  classical
  let A : ℂ → ℂ := fun z => c + (r : ℂ) * z
  let f : ℝ → ℂ := fun t => (δ.extend t : ℂ)
  let Gprev : ℝ → ℂ := fun t => A (P.side (j - 1) t)
  let Gnext : ℝ → ℂ := fun t => A (P.side j t)
  let z₀ : ℂ := A (P.vert j)
  have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hAi : Function.Injective A := by
    intro x y hxy
    exact mul_left_cancel₀ hrne (add_left_cancel hxy)
  have hAc : Continuous A := by fun_prop
  have hfc : Continuous f := UpperHalfPlane.continuous_coe.comp δ.continuous_extend
  have hGprevc : ContinuousOn Gprev (Icc (0 : ℝ) 1) :=
    hAc.comp_continuousOn (P.side_straight (j - 1)).2.continuousOn
  have hGnextc : ContinuousOn Gnext (Icc (0 : ℝ) 1) :=
    hAc.comp_continuousOn (P.side_straight j).2.continuousOn
  have hGnext0 : Gnext 0 = z₀ := congrArg A (P.side_start j)
  have hprevEnd : P.side (j - 1) 1 = P.vert j := by
    simpa only [sub_add_cancel] using P.side_end (j - 1)
  have hGprev1 : Gprev 1 = z₀ := congrArg A hprevEnd
  obtain ⟨s₀, u, t₀, ε₀, η₀, hs₀, _hls, hsu, hut, _htv, ht₁,
    _hε₀, hε₁, hη₀, hη₁, hfu, himages⟩ := hcorner
  have hu0 : 0 < u := hs₀.trans_lt hsu
  have hu1 : u < 1 := hut.trans_le ht₁
  have hfu' : f u = z₀ := hfu
  have himages' :
      (f '' Icc s₀ u = Gprev '' Icc (1 - ε₀) 1 ∧
        f '' Icc u t₀ = Gnext '' Icc 0 η₀) ∨
      (f '' Icc s₀ u = Gnext '' Icc 0 η₀ ∧
        f '' Icc u t₀ = Gprev '' Icc (1 - ε₀) 1) := by
    simpa only [Set.image_image, Function.comp_def] using himages
  have hGnextunique : ∀ t ∈ Ioc (0 : ℝ) η₀, Gnext t ≠ Gnext 0 := by
    intro t ht heq
    have ht0 := (P.simple j j t ⟨ht.1.le, ht.2.trans_lt hη₁⟩
      0 ⟨le_rfl, zero_lt_one⟩ (hAi heq)).2
    exact ht.1.ne' ht0
  have hGprevunique : ∀ t ∈ Ico (1 - ε₀) 1, Gprev t ≠ Gprev 1 := by
    intro t ht heq
    have ht0 := (P.simple (j - 1) j t
      ⟨(sub_pos.mpr hε₁).le.trans ht.1, ht.2⟩ 0 ⟨le_rfl, zero_lt_one⟩
      ((hAi heq).trans (hprevEnd.trans (P.side_start j).symm))).2
    exact ((sub_pos.mpr hε₁).trans_le ht.1).ne' ht0
  have hGnextcover : Gnext '' Icc (0 : ℝ) η₀ ⊆ Set.range f := by
    intro z hz
    rcases himages' with ⟨_, hright⟩ | ⟨hleft, _⟩
    · rw [← hright] at hz
      obtain ⟨t, _, ht⟩ := hz
      exact ⟨t, ht⟩
    · rw [← hleft] at hz
      obtain ⟨t, _, ht⟩ := hz
      exact ⟨t, ht⟩
  have hno : NativePathHasNoPause δ := hclock.resolve_left (by
    intro hconst
    have hfconst (t : ℝ) : f t = f u := by
      exact congrArg UpperHalfPlane.coe
        ((hconst (Set.projIcc 0 1 zero_le_one t)).trans
          (hconst (Set.projIcc 0 1 zero_le_one u)).symm)
    have hmid : η₀ / 2 ∈ Ioc (0 : ℝ) η₀ := ⟨half_pos hη₀, by linarith⟩
    obtain ⟨t, ht⟩ := hGnextcover (mem_image_of_mem Gnext (Ioc_subset_Icc_self hmid))
    exact hGnextunique (η₀ / 2) hmid
      (ht.symm.trans ((hfconst t).trans (hfu'.trans hGnext0.symm))))
  let H : ℂ → ℂ := fun z => ξ (A z)
  have hHd : HasDerivAt H (d * (r : ℂ)) (P.vert j) := by
    simpa only [H, A, Function.comp_def, id_eq, mul_one] using
      hξ.comp (P.vert j) (((hasDerivAt_id (P.vert j)).const_mul (r : ℂ)).const_add c)
  obtain ⟨ε, hε, _hεbound, hsector⟩ := phiPolygon_corner_values_in_sector P j
    hHd hξ0 (mul_ne_zero hd hrne) hθ hangle
  have hLlim : Tendsto f (𝓝[<] u) (𝓝 z₀) := by
    simpa only [hfu'] using
      (hfc.continuousAt (x := u)).tendsto.mono_left nhdsWithin_le_nhds
  have hRlim : Tendsto f (𝓝[>] u) (𝓝 z₀) := by
    simpa only [hfu'] using
      (hfc.continuousAt (x := u)).tendsto.mono_left nhdsWithin_le_nhds
  have hLne : ∃ᶠ t in 𝓝[<] u, f t ≠ z₀ :=
    (hno.frequently_left_ne hu0 hu1.le).mono fun t ht he =>
      ht (UpperHalfPlane.coe_injective (he.trans hfu'.symm))
  have hRne : ∃ᶠ t in 𝓝[>] u, f t ≠ z₀ :=
    (hno.frequently_right_ne hu0.le hu1).mono fun t ht he =>
      ht (UpperHalfPlane.coe_injective (he.trans hfu'.symm))
  have hGprevtail {L : Filter ℝ} (hlim : Tendsto f L (𝓝 z₀))
      (hmem : ∀ᶠ t in L, f t ∈ Gprev '' Icc (1 - ε₀) 1) :
      ∀ᶠ t in L, f t ≠ z₀ → ∃ p ∈ Ioo (1 - ε) 1, f t = Gprev p := by
    have hg : ContinuousOn Gprev (Icc (1 - ε₀) 1) :=
      hGprevc.mono (Icc_subset_Icc (sub_pos.mpr hε₁).le le_rfl)
    simpa only [hGprev1] using eventually_mem_terminal_side_tail
      (by simpa only [hGprev1] using hlim) hg hGprevunique hmem hε
  have hGnexttail {L : Filter ℝ} (hlim : Tendsto f L (𝓝 z₀))
      (hmem : ∀ᶠ t in L, f t ∈ Gnext '' Icc 0 η₀) :
      ∀ᶠ t in L, f t ≠ z₀ → ∃ p ∈ Ioo (0 : ℝ) ε, f t = Gnext p := by
    have hg : ContinuousOn Gnext (Icc (0 : ℝ) η₀) :=
      hGnextc.mono (Icc_subset_Icc le_rfl hη₁.le)
    simpa only [hGnext0, zero_add] using eventually_mem_initial_side_tail
      (by simpa only [hGnext0] using hlim) hg hGnextunique hmem hε
  refine ⟨u, ⟨hu0, hu1⟩, hfu, ?_⟩
  intro ρ hρ
  have hLpick (Q : ℝ → Prop) (hQ : ∀ᶠ t in 𝓝[<] u, f t ≠ z₀ → Q t) :
      ∃ t ∈ Icc (0 : ℝ) 1, t < u ∧ t ∈ Ioo (u - ρ) (u + ρ) ∧ Q t := by
    have hI : ∀ᶠ t in 𝓝[<] u, t ∈ Ioo (max 0 (u - ρ)) u :=
      Ioo_mem_nhdsLT (max_lt hu0 (sub_lt_self u hρ))
    obtain ⟨t, hne, hqt, ht⟩ := (hLne.and_eventually (hQ.and hI)).exists
    have ht0 : 0 < t := (le_max_left 0 (u - ρ)).trans_lt ht.1
    have htρ : u - ρ < t := (le_max_right 0 (u - ρ)).trans_lt ht.1
    exact ⟨t, ⟨ht0.le, (ht.2.trans hu1).le⟩, ht.2,
      ⟨htρ, ht.2.trans (lt_add_of_pos_right u hρ)⟩, hqt hne⟩
  have hRpick (Q : ℝ → Prop) (hQ : ∀ᶠ t in 𝓝[>] u, f t ≠ z₀ → Q t) :
      ∃ t ∈ Icc (0 : ℝ) 1, u < t ∧ t ∈ Ioo (u - ρ) (u + ρ) ∧ Q t := by
    have hI : ∀ᶠ t in 𝓝[>] u, t ∈ Ioo u (min 1 (u + ρ)) :=
      Ioo_mem_nhdsGT (lt_min hu1 (lt_add_of_pos_right u hρ))
    obtain ⟨t, hne, hqt, ht⟩ := (hRne.and_eventually (hQ.and hI)).exists
    have ht1 : t < 1 := ht.2.trans_le (min_le_left 1 (u + ρ))
    have htρ : t < u + ρ := ht.2.trans_le (min_le_right 1 (u + ρ))
    exact ⟨t, ⟨(hu0.trans ht.1).le, ht1.le⟩, ht.1,
      ⟨(sub_lt_self u hρ).trans ht.1, htρ⟩, hqt hne⟩
  have hLmem (G : ℝ → ℂ) (J : Set ℝ) (he : f '' Icc s₀ u = G '' J) :
      ∀ᶠ t in 𝓝[<] u, f t ∈ G '' J := by
    filter_upwards [Icc_mem_nhdsLT hsu] with t ht
    rw [← he]
    exact mem_image_of_mem f ht
  have hRmem (G : ℝ → ℂ) (J : Set ℝ) (he : f '' Icc u t₀ = G '' J) :
      ∀ᶠ t in 𝓝[>] u, f t ∈ G '' J := by
    filter_upwards [Icc_mem_nhdsGT hut] with t ht
    rw [← he]
    exact mem_image_of_mem f ht
  rcases himages' with ⟨hin, hout⟩ | ⟨hout, hin⟩
  · obtain ⟨s, hs, hsu', hsρ, p, hp, hsp⟩ :=
      hLpick _ (hGprevtail hLlim (hLmem _ _ hin))
    obtain ⟨t, ht, hut', htρ, q, hq, htq⟩ :=
      hRpick _ (hGnexttail hRlim (hRmem _ _ hout))
    obtain ⟨hqne, hpne, hsec⟩ := hsector p hp q hq
    refine ⟨s, t, hs, ht, Or.inl ⟨hsu', hut'⟩, hsρ, htρ, ?_, ?_, ?_⟩
    · change ξ (f s) ≠ 0
      rw [hsp]
      exact hpne
    · change ξ (f t) ≠ 0
      rw [htq]
      exact hqne
    · change Real.cos θ * ‖ξ (f s) / ξ (f t)‖ < (ξ (f s) / ξ (f t)).re
      rw [hsp, htq]
      exact hsec
  · obtain ⟨s, hs, hus', hsρ, p, hp, hsp⟩ :=
      hRpick _ (hGprevtail hRlim (hRmem _ _ hin))
    obtain ⟨t, ht, htu', htρ, q, hq, htq⟩ :=
      hLpick _ (hGnexttail hLlim (hLmem _ _ hout))
    obtain ⟨hqne, hpne, hsec⟩ := hsector p hp q hq
    refine ⟨s, t, hs, ht, Or.inr ⟨htu', hus'⟩, hsρ, htρ, ?_, ?_, ?_⟩
    · change ξ (f s) ≠ 0
      rw [hsp]
      exact hpne
    · change ξ (f t) ≠ 0
      rw [htq]
      exact hqne
    · change Real.cos θ * ‖ξ (f s) / ξ (f t)‖ < (ξ (f s) / ξ (f t)).re
      rw [hsp, htq]
      exact hsec

end LowDimensionalTopology.Geometry.Teichmuller
