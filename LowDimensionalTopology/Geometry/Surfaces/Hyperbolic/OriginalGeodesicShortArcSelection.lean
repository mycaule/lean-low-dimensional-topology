/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicShortArcData

/-! Selecting the two actual original geodesic subarcs in the short-arc argument. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane unitInterval

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic ShortArcClock

variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X} {M : HyperbolicSurfaceModel R}

/-- The finite clock argument produces actual embedded geodesic subarcs on
the same original surface, with their original full lengths and intersections. -/
theorem OriginalClosedGeodesic.exists_short_arc_pair
    (α γ : OriginalClosedGeodesic M)
    (hα : Function.Injective (α.periodic.lift : AddCircle (1 : ℝ) → X))
    (hγ : Function.Injective (γ.periodic.lift : AddCircle (1 : ℝ) → X))
    (hne : range α.curve ≠ range γ.curve) (K : ℕ) (hK : 0 < K)
    (hN : 2 * K < (range α.curve ∩ range γ.curve).ncard) :
    Nonempty (OriginalGeodesicShortArcPair α γ K) := by
  classical
  let Nc := (range α.curve ∩ range γ.curve).ncard
  let m := Nc ⌈/⌉ K
  obtain ⟨ha, hmN, hNm⟩ := first_block_size hK hN
  obtain ⟨a, u, hainj, humono, hcl, hexhaust⟩ :=
    α.exists_ordered_intersection_clocks γ hα hγ hne
  obtain ⟨L, η, κ, hη, hηrange, hLtrace, hκ, hκmono, hproj, hperiod⟩ := α.exists_full_line_clock
  obtain ⟨G, θ, κγ, hθ, hθrange, hGtrace, hGClock, hGClockmono, hprojγ, hperiodγ⟩ := γ.exists_full_line_clock
  let ℓ := α.length.toReal
  have hℓ : 0 < ℓ := α.length_toReal_pos
  let A : Fin Nc → ℝ := fun i => (κ (a i) - κ 0) / ℓ
  have hAinj : Function.Injective A := by
    intro i j hij
    have he : κ (a i) - κ 0 = κ (a j) - κ 0 := (div_left_inj₀ hℓ.ne').mp hij
    exact hainj (hκmono.injective (by linarith))
  have hAbound (i : Fin Nc) : 0 ≤ A i ∧ A i ≤ 1 := by
    have hlo := hκmono.monotone (hcl i).1.1
    have hhi := hκmono (hcl i).1.2
    have hp := hperiod 0
    simp only [zero_add] at hp
    refine ⟨div_nonneg (sub_nonneg.mpr hlo) hℓ.le, ?_⟩
    apply (div_le_one hℓ).mpr
    change κ (a i) - κ 0 ≤ ℓ
    linarith
  obtain ⟨i, j, him, hjm, hAij, hgap, hadj⟩ := exists_short_pair_in_first_block hK hN A hAinj hAbound
  have hκij : κ (a i) < κ (a j) := by
    have he := (div_lt_div_iff_of_pos_right hℓ).mp hAij
    exact sub_lt_sub_iff_right (κ 0) |>.mp he
  have haij : a i < a j := hκmono.lt_iff_lt.mp hκij
  have hij : i ≠ j := fun he => haij.ne (congrArg a he)
  have huij : u i ≠ u j := humono.injective.ne hij
  let U := originalAxisClockLift η hη.continuous κ (a i) (a j)
  let V := originalAxisClockLift θ hθ.continuous κγ (u i) (u j)
  let P := α.axisClockPath η hη.continuous κ hproj (a i) (a j)
  let Q₀ := γ.axisClockPath θ hθ.continuous κγ hprojγ (u i) (u j)
  let Q : Path (α.curve (a i)) (α.curve (a j)) := Q₀.cast (hcl i).2.2 (hcl j).2.2
  have hPpoint (t : I) : ∃ r ∈ uIcc (a i) (a j), P t = α.curve r :=
    α.axisClockPath_point η hη.continuous κ hκ hκmono hproj _ _ t
  have hQpoint (t : I) : ∃ r ∈ uIcc (u i) (u j), Q t = γ.curve r :=
    γ.axisClockPath_point θ hθ.continuous κγ hGClock hGClockmono hprojγ _ _ t
  have hQcross (t : I) (ht : Q t ∈ range α.curve) :
      ∃ k : Fin Nc, k.val < m ∧ Q t = α.curve (a k) := by
    obtain ⟨r, hr, hqr⟩ := hQpoint t
    have hrhalf := mem_halfOpen_of_mem_uIcc (hcl i).2.1 (hcl j).2.1 hr
    obtain ⟨k, hk⟩ := hexhaust r hrhalf (hqr ▸ ht)
    have hku : u k ∈ uIcc (u i) (u j) := hk ▸ hr
    have hkm : k.val < m := by
      rcases le_total i j with hij' | hji'
      · rw [uIcc_of_le (humono.monotone hij')] at hku
        have hkj : k ≤ j := humono.le_iff_le.mp hku.2
        exact lt_of_le_of_lt hkj hjm
      · rw [uIcc_of_ge (humono.monotone hji')] at hku
        have hki : k ≤ i := humono.le_iff_le.mp hku.2
        exact lt_of_le_of_lt hki him
    refine ⟨k, hkm, hqr.trans ?_⟩
    exact (congrArg γ.curve hk.symm).trans (hcl k).2.2.symm
  have hsep : ∀ t ∈ Ioo (0 : I) 1, P t ∉ range Q := by
    intro t ht hbad
    obtain ⟨r, hr, hpr⟩ := α.axisClockPath_interior_point η hη κ hκ hκmono hproj haij ht
    obtain ⟨s, hs⟩ := hbad
    have hta : Q s ∈ range α.curve := ⟨r, hpr.symm.trans hs.symm⟩
    obtain ⟨k, hkm, hsk⟩ := hQcross s hta
    have hkr : r = a k := α.injOn_halfOpen_clock hα
      (mem_halfOpen_of_mem_uIcc (hcl i).1 (hcl j).1 (by rw [uIcc_of_le haij.le]; exact Ioo_subset_Icc_self hr))
      (hcl k).1 (hpr.symm.trans (hs.symm.trans hsk))
    apply hadj k hkm
    constructor
    · apply (div_lt_div_iff_of_pos_right hℓ).mpr
      exact sub_lt_sub_right (hκmono (hkr ▸ hr.1)) _
    · apply (div_lt_div_iff_of_pos_right hℓ).mpr
      exact sub_lt_sub_right (hκmono (hkr ▸ hr.2)) _
  let points : Fin m → X := fun k => α.curve (a ⟨k.val, k.isLt.trans_le hmN⟩)
  have hsubset : range Q ∩ range α.curve ⊆ range points := by
    rintro x ⟨⟨t, rfl⟩, hta⟩
    obtain ⟨k, hkm, hk⟩ := hQcross t hta
    exact ⟨⟨k.val, hkm⟩, hk.symm⟩
  have hfinite : (range Q ∩ range α.curve).Finite := (finite_range points).subset hsubset
  have hcount : (range Q ∩ range α.curve).ncard ≤ m := by
    apply (ncard_le_ncard hsubset (finite_range points)).trans
    have hp := Set.ncard_image_le (f := points) (s := univ) (finite_univ : (univ : Set (Fin m)).Finite)
    simpa only [image_univ, ncard_univ, Nat.card_fin] using hp
  have hPdist : dist (U 0) (U 1) ≤ 2 * (K : ℝ) * α.length.toReal / (Nc : ℝ) := by
    rw [originalAxisClockLift_dist η hη κ, abs_of_pos (sub_pos.mpr hκij)]
    have he : ℓ * (A j - A i) = κ (a j) - κ (a i) := by
      dsimp only [A]
      field_simp [hℓ.ne']
      ring
    calc
      _ = ℓ * (A j - A i) := he.symm
      _ ≤ ℓ * (2 * (K : ℝ) / (Nc : ℝ)) := mul_le_mul_of_nonneg_left hgap hℓ.le
      _ = _ := by dsimp only [ℓ]; ring
  have hQdist : dist (V 0) (V 1) ≤ γ.length.toReal := by
    rw [originalAxisClockLift_dist θ hθ κγ]
    have hi0 := hGClockmono.monotone (hcl i).2.1.1
    have hi1 := hGClockmono.monotone (hcl i).2.1.2.le
    have hj0 := hGClockmono.monotone (hcl j).2.1.1
    have hj1 := hGClockmono.monotone (hcl j).2.1.2.le
    have hp := hperiodγ 0
    simp only [zero_add] at hp
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨{
    x := α.curve (a i)
    y := α.curve (a j)
    P := P
    Q := Q
    endpoints_ne := ?_
    P_injective := ?_
    Q_injective := ?_
    separated := hsep
    L := L
    N := G
    U := U
    V := V
    U_lift := fun _ => rfl
    V_lift := fun _ => rfl
    U_line := ?_
    V_line := ?_
    L_trace := hLtrace.symm
    N_trace := hGtrace.symm
    P_trace := ?_
    Q_trace := ?_
    U_dist_le := hPdist
    V_dist_le := hQdist
    crossings_finite := hfinite
    crossings_le := hcount }⟩
  · intro he
    exact haij.ne (α.injOn_halfOpen_clock hα (hcl i).1 (hcl j).1 he)
  · exact α.axisClockPath_injective hα η hη κ hκ hκmono hproj (hcl i).1 (hcl j).1 haij.ne
  · exact γ.axisClockPath_injective hγ θ hθ κγ hGClock hGClockmono hprojγ (hcl i).2.1 (hcl j).2.1 huij
  · intro t
    rw [← hηrange]
    exact mem_range_self _
  · intro t
    rw [← hθrange]
    exact mem_range_self _
  · rintro x ⟨t, rfl⟩
    obtain ⟨r, _, hr⟩ := hPpoint t
    exact ⟨r, hr.symm⟩
  · rintro x ⟨t, rfl⟩
    obtain ⟨r, _, hr⟩ := hQpoint t
    exact ⟨r, hr.symm⟩

end LowDimensionalTopology.Geometry.Surfaces
