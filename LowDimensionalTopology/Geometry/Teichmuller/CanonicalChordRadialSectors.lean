module

public import LowDimensionalTopology.Geometry.Polygon.Topology.Jordan.JordanCornerSectors

/-!
# Complementary sectors for the four chord directions

The existing radial-sector partition supplies the two connected complementary
pieces. Openness follows from the actual direction map on the punctured plane.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Metric Topology

namespace LowDimensionalTopology.Geometry.Teichmuller.CanonicalAxisSeparation
open Polygon Euclidean

theorem radial_norm (s θ : ℝ) (hs : 0 ≤ s) :
    ‖(s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = s := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs]

private theorem radialSector_open (a b ρ : ℝ) : IsOpen (cornerOpenRadialSector a b ρ) := by
  have hexp : IsOpenMap (Circle.exp : ℝ → Circle) := by
    have hquot : IsOpenMap (fun t : ℝ => (t : AddCircle (2 * Real.pi))) :=
      QuotientAddGroup.isOpenMap_coe
    exact AddCircle.homeomorphCircle'.isOpenMap.comp hquot
  have heq : cornerOpenRadialSector a b ρ =
      Subtype.val '' ({z : {z : ℂ // z ≠ 0} | ‖z.val‖ < ρ} ∩
        finiteSectorDirection ⁻¹' (Circle.exp '' Ioo a b)) := by
    ext z
    constructor
    · rintro ⟨⟨r, t⟩, ⟨hr, ht⟩, rfl⟩
      let w : {z : ℂ // z ≠ 0} := ⟨(r : ℂ) * (Circle.exp t : ℂ),
        mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.1.ne') (Circle.exp t).coe_ne_zero⟩
      refine ⟨w, ⟨?_, ?_⟩, rfl⟩
      · change ‖(r : ℂ) * (Circle.exp t : ℂ)‖ < ρ
        simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hr.1, Circle.norm_coe, mul_one] using hr.2
      · change finiteSectorDirection w ∈ Circle.exp '' Ioo a b
        rw [finiteSectorDirection_radial r hr.1 (Circle.exp t)]
        exact ⟨t, ht, rfl⟩
    · rintro ⟨w, ⟨hwρ, t, ht, htw⟩, rfl⟩
      refine ⟨(‖w.val‖, t), ⟨⟨norm_pos_iff.mpr w.property, hwρ⟩, ht⟩, ?_⟩
      change (‖w.val‖ : ℂ) * (Circle.exp t : ℂ) = w.val
      rw [htw]
      exact finiteSectorDirection_reconstruct w
  rw [heq]
  exact (isOpen_ne_fun continuous_id continuous_const).isOpenMap_subtype_val _
    ((isOpen_lt continuous_subtype_val.norm continuous_const).inter
      ((hexp _ isOpen_Ioo).preimage finiteSectorDirection_continuous))

private theorem radialSector_connected (a b ρ : ℝ) (hab : a < b) (hρ : 0 < ρ) :
    IsConnected (cornerOpenRadialSector a b ρ) := by
  refine ⟨?_, cornerOpenRadialSector_preconnected a b ρ⟩
  refine ⟨((ρ / 2 : ℝ) : ℂ) * (Circle.exp ((a + b) / 2) : ℂ),
    (ρ / 2, (a + b) / 2), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, rfl⟩

/-- Four actual alternating radial directions give two open connected sectors,
with the two other radial germs lying in different pieces. -/
theorem radial_sectors_split (θ0 θ1 θ2 θ3 ρ : ℝ)
    (h01 : θ0 < θ1) (h12 : θ1 < θ2) (h23 : θ2 < θ3)
    (h3 : θ3 < θ0 + 2 * Real.pi) (hρ : 0 < ρ) :
    ∃ Sp Sm : Set ℂ, IsOpen Sp ∧ IsOpen Sm ∧ IsConnected Sp ∧ IsConnected Sm ∧
      Disjoint Sp Sm ∧
      ball (0 : ℂ) ρ \
        ({z : ℂ | ∃ s : ℝ, 0 ≤ s ∧ s < ρ ∧
          z = (s : ℂ) * Complex.exp ((θ0 : ℂ) * Complex.I)} ∪
        {z : ℂ | ∃ s : ℝ, 0 ≤ s ∧ s < ρ ∧
          z = (s : ℂ) * Complex.exp ((θ2 : ℂ) * Complex.I)}) = Sp ∪ Sm ∧
      (∀ s : ℝ, 0 < s → s < ρ →
        (s : ℂ) * Complex.exp ((θ1 : ℂ) * Complex.I) ∈ Sp) ∧
      (∀ s : ℝ, 0 < s → s < ρ →
        (s : ℂ) * Complex.exp ((θ3 : ℂ) * Complex.I) ∈ Sm) := by
  have h02 := h01.trans h12
  have h20 := h23.trans h3
  refine ⟨cornerOpenRadialSector θ0 θ2 ρ,
    cornerOpenRadialSector θ2 (θ0 + 2 * Real.pi) ρ,
    radialSector_open _ _ _, radialSector_open _ _ _,
    radialSector_connected _ _ _ h02 hρ, radialSector_connected _ _ _ h20 hρ,
    ?_, ?_, ?_, ?_⟩
  · apply disjoint_left.mpr
    rintro z ⟨⟨r, t⟩, ⟨hr, ht⟩, rfl⟩ ⟨⟨s, u⟩, ⟨hs, hu⟩, he⟩
    have hsr : s = r := by
      have hn := congrArg norm he
      simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hs.1, abs_of_pos hr.1, Circle.norm_coe, mul_one] using hn
    subst s
    have hdir : Circle.exp u = Circle.exp t :=
      Circle.coe_injective (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.1.ne') he)
    exact disjoint_left.mp (circle_exp_two_arcs_partition θ0 θ2 h02 h20).2
      ⟨t, ht, rfl⟩ ⟨u, hu, hdir⟩
  · rw [cornerOpenRadialSector_two_partition θ0 θ2 ρ h02 h20]
    ext z
    constructor
    · rintro ⟨hz, hnot⟩
      refine ⟨hz, ?_⟩
      rintro (⟨s, hs, he⟩ | ⟨s, hs, he⟩)
      · have hsρ : s < ρ := by
          have hn := mem_ball_zero_iff.mp hz
          rw [he] at hn
          simpa only [Circle.coe_exp, radial_norm s θ0 hs] using hn
        exact hnot (Or.inl ⟨s, hs, hsρ, he⟩)
      · have hsρ : s < ρ := by
          have hn := mem_ball_zero_iff.mp hz
          rw [he] at hn
          simpa only [Circle.coe_exp, radial_norm s θ2 hs] using hn
        exact hnot (Or.inr ⟨s, hs, hsρ, he⟩)
    · rintro ⟨hz, hnot⟩
      refine ⟨hz, ?_⟩
      rintro (⟨s, hs, _hsρ, he⟩ | ⟨s, hs, _hsρ, he⟩)
      · exact hnot (Or.inl ⟨s, hs, he⟩)
      · exact hnot (Or.inr ⟨s, hs, he⟩)
  · intro s hs hsρ
    exact ⟨(s, θ1), ⟨⟨hs, hsρ⟩, ⟨h01, h12⟩⟩, rfl⟩
  · intro s hs hsρ
    exact ⟨(s, θ3), ⟨⟨hs, hsρ⟩, ⟨h23, h3⟩⟩, rfl⟩

end LowDimensionalTopology.Geometry.Teichmuller.CanonicalAxisSeparation
