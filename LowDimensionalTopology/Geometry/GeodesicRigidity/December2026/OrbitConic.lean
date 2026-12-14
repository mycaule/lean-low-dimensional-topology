module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.December2026.OrbitBoundary
public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter07.ProjectiveDiscIsometry

/-! # The ideal limit of a projected orbit is on the target conic -/

@[expose] public section
noncomputable section

open Function Set Filter Metric Matrix
open scoped Topology UpperHalfPlane MatrixGroups

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.December2026

open Hyperbolic Surfaces

abbrev Frame := GL (Fin 3) ℝ

def discForm (v : Fin 3 → ℝ) : ℝ := v 2 ^ 2 - v 0 ^ 2 - v 1 ^ 2

theorem discForm_smul (t : ℝ) (v : Fin 3 → ℝ) : discForm (t • v) = t ^ 2 * discForm v := by
  simp only [discForm, Pi.smul_apply, smul_eq_mul]
  ring

theorem discForm_lift (z : ℂ) : discForm (complexAffineLift z) = 1 - ‖z‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  change (1 : ℝ) ^ 2 - z.re ^ 2 - z.im ^ 2 = _
  ring

theorem discForm_positive (z : ℂ) : 0 < discForm (complexAffineLift z) ↔ z ∈ ball 0 1 := by
  rw [discForm_lift, mem_ball_zero_iff]
  constructor <;> intro h <;> nlinarith [norm_nonneg z]

theorem discForm_image (A : Frame) (z : ℂ) :
    0 < discForm (A.val.mulVec (complexAffineLift z)) ↔
      projectiveAffineDenominator A.val z ≠ 0 ∧ projectiveAffineImage A.val z ∈ ball 0 1 := by
  by_cases hd : projectiveAffineDenominator A.val z = 0
  · have he : A.val.mulVec (complexAffineLift z) 2 = 0 := hd
    simp only [discForm, he, hd, ne_eq, not_true_eq_false, false_and, iff_false, not_lt]
    nlinarith [sq_nonneg (A.val.mulVec (complexAffineLift z) 0),
      sq_nonneg (A.val.mulVec (complexAffineLift z) 1)]
  rw [mulVec_complexAffineLift _ _ hd, discForm_smul, mul_pos_iff_of_pos_left (sq_pos_of_ne_zero hd),
    discForm_positive, and_iff_right hd]

private theorem continuous_rows (A : Frame) (i : Fin 3) :
    Continuous fun z => A.val.mulVec (complexAffineLift z) i := by
  have h : Continuous complexAffineLift := by
    apply continuous_pi
    intro j
    fin_cases j
    · exact Complex.continuous_re
    · exact Complex.continuous_im
    · exact continuous_const
  exact (continuous_apply i).comp (A.val.mulVecLin.continuous_of_finiteDimensional.comp h)

private theorem continuous_projection (A : Frame) {ξ : ℂ}
    (hd : projectiveAffineDenominator A.val ξ ≠ 0) :
    ContinuousAt (projectiveAffineImage A.val) ξ := by
  let v := fun z => A.val.mulVec (complexAffineLift z)
  have hc (i : Fin 3) : ContinuousAt (fun x => v x i) ξ := (continuous_rows A i).continuousAt
  change ContinuousAt (fun z => (⟨v z 0 / v z 2, v z 1 / v z 2⟩ : ℂ)) ξ
  simp only [Complex.mk_eq_add_mul_I]
  exact (Complex.continuous_ofReal.continuousAt.comp ((hc 0).div (hc 2) hd)).add
    ((Complex.continuous_ofReal.continuousAt.comp ((hc 1).div (hc 2) hd)).mul continuousAt_const)

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private theorem fiber_isolated (T : ClosedHyperbolicSurface Y) (q : Y) {y : ℂ} (hy : y ∈ ball 0 1) :
    ∀ᶠ u in 𝓝 y, u ∈ kleinFiber T q → u = y := by
  rw [← range_halfPlaneKleinCoordinate] at hy
  obtain ⟨w, rfl⟩ := hy
  let π := T.model.halfPlaneCover
  have hl := T.model.halfPlaneCover_covering.isLocalHomeomorph
  obtain ⟨U, ho, hw, hi⟩ := hl.isLocallyInjective w
  have h : ∀ᶠ v in 𝓝 w, π v = q → v = w := by
    by_cases he : π w = q
    · exact (ho.eventually_mem hw).mono fun _ hv hq => hi hv hw (hq.trans he.symm)
    let : T2Space Y := T.t2Space
    exact (hl.continuous.continuousAt.eventually_ne he).mono fun _ hv hq => (hv hq).elim
  obtain ⟨V, hV, hop, hwV⟩ := _root_.eventually_nhds_iff.mp h
  have he := isOpenEmbedding_halfPlaneKleinCoordinate
  filter_upwards [(he.isOpenMap V hop).mem_nhds (mem_image_of_mem _ hwV)]
    with u hu hm
  obtain ⟨v, hv, rfl⟩ := hu
  obtain ⟨v', hv', heq⟩ := hm
  obtain rfl := he.injective heq
  exact congrArg halfPlaneKleinCoordinate (hV _ hv hv')

theorem orbit_conic (S : ClosedHyperbolicSurface X) (T : ClosedHyperbolicSurface Y)
    (p : X) (q : Y) (A : Frame)
    (h : ∀ z ∈ kleinFiber S p, projectiveAffineDenominator A.val z ≠ 0 ∧
      projectiveAffineImage A.val z ∈ kleinFiber T q)
    (ξ : ℂ) (hξ : ‖ξ‖ = 1) : discForm (A.val.mulVec (complexAffineLift ξ)) = 0 := by
  have hx := circle_in_orbit_closure S p hξ
  have hc : Continuous (fun z => discForm (A.val.mulVec (complexAffineLift z))) :=
    (((continuous_rows A 2).pow 2).sub ((continuous_rows A 0).pow 2)).sub ((continuous_rows A 1).pow 2)
  have hge : 0 ≤ discForm (A.val.mulVec (complexAffineLift ξ)) := by
    refine le_on_closure ?_ continuousOn_const hc.continuousOn hx
    intro z hz
    obtain ⟨hd, w, _, hw⟩ := h z hz
    exact ((discForm_image A z).mpr ⟨hd, hw ▸ mem_ball_zero_iff.mpr (klein_norm_lt w)⟩).le
  refine le_antisymm (le_of_not_gt fun hpos => ?_) hge
  obtain ⟨hd, hy⟩ := (discForm_image A ξ).mp hpos
  have hv := (continuous_projection A hd).eventually (fiber_isolated T q hy)
  obtain ⟨z, hz, he⟩ := ((mem_closure_iff_frequently.mp hx).and_eventually hv).exists
  have heq := projectiveAffineImage_injOn A (h z hz).1 hd (he (h z hz).2)
  obtain ⟨u, _, hu⟩ := hz
  exact (klein_norm_lt u).ne ((congrArg norm (hu.trans heq)).trans hξ)

end LowDimensionalTopology.Geometry.GeodesicRigidity.December2026
