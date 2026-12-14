/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import LowDimensionalTopology.Geometry.Teichmuller.RegularCornerLoopPhiPolygon
public import LowDimensionalTopology.Geometry.Teichmuller.CompactUpperHalfPlaneDisc
public import LowDimensionalTopology.External.PaperLib.Topology.SurfaceMappingClass.GeodesicBigon
public import LowDimensionalTopology.External.PaperLib.Topology.JordanCurve.Enclosure

/-! A genuine regular quadratic corner loop in the actual upper half-plane
produces the original affine `PhiPolygon` data. The affine disc, Jordan
inside, positive orientation and full side trace are all constructed.

The Jordan-hull facts used here are the project-vendored declarations from
`google-deepmind/formal-papers`, original sources
`PaperLib/Topology/SurfaceMappingClass/GeodesicBigon.lean` and
`PaperLib/Topology/JordanCurve/Enclosure.lean`, with their Tau Ceti sources
and notices retained in those vendored modules. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Complex Metric
open scoped Topology

namespace LowDimensionalTopology.Geometry.Teichmuller
open LiZhongQC

/-- Pull a true regular quadratic side back by its actual affine ambient
coordinates. The quadratic coefficient transforms by the same r² factor. -/
theorem regularQuadraticArc_affine_pullback
    {ψ : ℂ → ℂ} {c : ℝ → ℂ} (hc : IsRegularQuadraticArc ψ c)
    (a : ℂ) {r : ℝ} (hr : r ≠ 0) :
    IsRegularQuadraticArc (fun w : ℂ => (r : ℂ) ^ 2 * ψ (a + (r : ℂ) * w))
      (fun t : ℝ => (c t - a) / (r : ℂ)) := by
  have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  let f : ℝ → ℂ := fun t => (c t - a) / (r : ℂ)
  have hcancel (t : ℝ) : a + (r : ℂ) * f t = c t := by dsimp only [f]; field_simp; ring
  have hderiv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      derivWithin f (Icc 0 1) t = derivWithin c (Icc 0 1) t / (r : ℂ) := by
    have hd := ((hc.1.differentiableOn (by simp) t ht).hasDerivWithinAt.sub_const a).div_const (r : ℂ)
    exact hd.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
  refine ⟨(hc.1.sub contDiffOn_const).div_const (r : ℂ), ?_, ?_, ?_⟩
  · intro s hs t ht he
    apply hc.2.1 hs ht
    exact sub_left_injective ((div_left_inj₀ hrne).mp he)
  · intro t ht
    rw [hderiv t ht]
    exact div_ne_zero (hc.2.2.1 t ht) hrne
  · obtain ⟨θ, hθ⟩ := hc.2.2.2
    refine ⟨θ, ?_⟩
    intro t ht
    obtain ⟨hcd, hcn, hψn, hphase⟩ := hθ t ht
    have hfd := (hcd.hasDerivAt.sub_const a).div_const (r : ℂ)
    have hdf : deriv f t = deriv c t / (r : ℂ) := hfd.deriv
    have hproduct : (r : ℂ) ^ 2 * ψ (a + (r : ℂ) * f t) * deriv f t ^ 2 =
        ψ (c t) * deriv c t ^ 2 := by rw [hcancel, hdf]; field_simp
    refine ⟨hfd.differentiableAt, ?_, ?_, ?_⟩
    · rw [hdf]
      exact div_ne_zero hcn hrne
    · exact hproduct ▸ hψn
    · change Complex.arg ((r : ℂ) ^ 2 * ψ (a + (r : ℂ) * f t) * deriv f t ^ 2 *
        Complex.exp (-(θ : ℂ) * Complex.I)) = 0
      rwa [hproduct]

/-- The exact one-sided derivative law under ambient affine normalization. -/
theorem affine_pullback_derivWithin
    {ψ : ℂ → ℂ} {c : ℝ → ℂ} (hc : IsRegularQuadraticArc ψ c)
    (a : ℂ) (r : ℝ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    derivWithin (fun t : ℝ => (c t - a) / (r : ℂ)) (Icc 0 1) t =
      derivWithin c (Icc 0 1) t / (r : ℂ) := by
  have hd := ((hc.1.differentiableOn (by simp) t ht).hasDerivWithinAt.sub_const a).div_const (r : ℂ)
  exact hd.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)

/-- Ambient affine normalization preserves every actual corner-loop field. -/
theorem cornerLoop_affine_pullback
    {ψ : ℂ → ℂ} {n : ℕ} [NeZero n] {c : Fin n → ℝ → ℂ}
    (hc : b2_IsCornerLoop c) (hreg : ∀ j, IsRegularQuadraticArc ψ (c j))
    (a : ℂ) {r : ℝ} (hr : r ≠ 0) :
    b2_IsCornerLoop (fun j t => (c j t - a) / (r : ℂ)) := by
  have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hreg' (j : Fin n) := regularQuadraticArc_affine_pullback (hreg j) a hr
  refine ⟨fun j => (hreg' j).1.of_le (by simp), fun j => (hreg' j).2.2.1, ?_, ?_, ?_⟩
  · intro j
    change (c j 1 - a) / (r : ℂ) = (c (j + 1) 0 - a) / (r : ℂ)
    rw [hc.2.2.1 j]
  · intro i j s hs t ht he
    exact hc.2.2.2.1 i j s hs t ht
      (sub_left_injective ((div_left_inj₀ hrne).mp he))
  · intro j
    rw [affine_pullback_derivWithin (hreg j) a r 0 ⟨le_rfl, zero_le_one⟩,
      affine_pullback_derivWithin (hreg (j - 1)) a r 1 ⟨zero_le_one, le_rfl⟩,
      div_div_div_cancel_right₀ hrne]
    exact hc.2.2.2.2 j

/-- Full original affine polygon extraction from a genuine actual regular
corner loop in the upper half-plane, with no orientation or disc premise. -/
theorem exists_affine_phiPolygon_of_upperHalf_cornerLoop
    {ψ : ℂ → ℂ} {n : ℕ} [NeZero n] {c : Fin n → ℝ → ℂ}
    (hc : b2_IsCornerLoop c) (hreg : ∀ j, IsRegularQuadraticArc ψ (c j))
    (hJ : TauCeti.IsJordanCurve (⋃ j, c j '' Icc 0 1))
    (hH : (⋃ j, c j '' Icc 0 1) ⊆ upperHalf) :
    ∃ a : ℂ, ∃ r : ℝ, 0 < r ∧ MapsTo (fun w : ℂ => a + (r : ℂ) * w) unitDisc upperHalf ∧
      ∃ P : PhiPolygon (fun w : ℂ => (r : ℂ) ^ 2 * ψ (a + (r : ℂ) * w)) n,
        (fun w : ℂ => a + (r : ℂ) * w) '' frontier P.dom = ⋃ j, c j '' Icc 0 1 ∧
        ((∀ j t, a + (r : ℂ) * P.side j t = c j t) ∨
          (∀ j t, a + (r : ℂ) * P.side j t = reverseCornerLoop c j t)) := by
  let C := ⋃ j, c j '' Icc 0 1
  have himage : UpperHalfPlane.coe '' (UpperHalfPlane.coe ⁻¹' C) = C := by
    apply Set.Subset.antisymm
    · rintro z ⟨w, hw, rfl⟩
      exact hw
    · intro z hz
      exact ⟨⟨z, hH hz⟩, hz, rfl⟩
  have hK : IsCompact (TauCeti.filledHull C) := hJ.isCompact_filledHull
  have hKH : TauCeti.filledHull C ⊆ upperHalf := by
    have hh := TopologicalSpace.filledHull_subset_upperHalfPlane
      (J := UpperHalfPlane.coe ⁻¹' C) (by rwa [himage])
    rw [himage] at hh
    intro z hz
    obtain ⟨w, _, rfl⟩ := hh hz
    exact w.im_pos
  obtain ⟨a, r, hr, hmap, hcover⟩ := compact_upperHalf_affine_disc hK hKH
  have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  let A : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ (r : ℂ) hrne).trans (Homeomorph.addLeft a)
  have hA (z : ℂ) : A z = a + (r : ℂ) * z := rfl
  have hE (z : ℂ) : A.symm z = (z - a) / (r : ℂ) := by
    apply A.injective
    rw [A.apply_symm_apply, hA]
    field_simp
    ring
  let d : Fin n → ℝ → ℂ := fun j t => A.symm (c j t)
  have hdc : b2_IsCornerLoop d := by
    simpa only [d, hE] using cornerLoop_affine_pullback hc hreg a hr.ne'
  have hdreg (j : Fin n) : IsRegularQuadraticArc
      (fun w : ℂ => (r : ℂ) ^ 2 * ψ (a + (r : ℂ) * w)) (d j) := by
    simpa only [d, hE] using regularQuadraticArc_affine_pullback (hreg j) a hr.ne'
  have hdtrace : (⋃ j, d j '' Icc 0 1) = A.symm '' C := by
    dsimp only [d, C]
    rw [Set.image_iUnion]
    congr 1
    funext j
    rw [Set.image_image]
  have hdJ : TauCeti.IsJordanCurve (⋃ j, d j '' Icc 0 1) := by
    rw [hdtrace]
    exact hJ.image_homeomorph A.symm
  have hdHull : TauCeti.filledHull (⋃ j, d j '' Icc 0 1) ⊆ unitDisc := by
    rw [hdtrace, ← TauCeti.image_filledHull_homeomorph]
    rintro z ⟨w, hw, rfl⟩
    obtain ⟨v, hv, he⟩ := hcover hw
    have hAv : A v = w := he
    rwa [← hAv, A.symm_apply_apply]
  obtain ⟨P, _, hP⟩ := exists_phiPolygon_of_regular_cornerLoop hdc hdreg hdJ hdHull
  refine ⟨a, r, hr, hmap, P, ?_, ?_⟩
  · have hfront : frontier P.dom = ⋃ j, d j '' Icc 0 1 := by
      rw [P.frontier_eq]
      rcases hP with hP | hP
      · rw [hP]
      · rw [hP, reverseCornerLoop_trace hdreg]
    rw [hfront, hdtrace, Set.image_image]
    change (fun w => a + (r : ℂ) * (A.symm w)) '' C = C
    have hh : (fun w => a + (r : ℂ) * (A.symm w)) = id := by
      funext w
      exact A.apply_symm_apply w
    rw [hh, Set.image_id]
  · rcases hP with hp | hp
    · left
      intro j t
      rw [hp]
      exact A.apply_symm_apply (c j t)
    · right
      intro j t
      rw [hp]
      open scoped Fin.CommRing in
      change a + (r : ℂ) * A.symm (c (-j - 1) (1 - t)) = c (-j - 1) (1 - t)
      exact A.apply_symm_apply _

end LowDimensionalTopology.Geometry.Teichmuller
