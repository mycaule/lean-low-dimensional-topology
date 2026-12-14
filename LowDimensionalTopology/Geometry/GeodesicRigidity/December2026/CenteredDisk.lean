module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter11.GeometricLocalTrace
public import LowDimensionalTopology.Geometry.GeodesicRigidity.December2026.ArcToDisk

/-! # Applying the disk theorem to the centred additive trace -/

@[expose] public section
noncomputable section

open Function Set Filter Metric Matrix
open scoped Topology UpperHalfPlane MatrixGroups OnePoint

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.December2026

open Hyperbolic Surfaces ArcReturn Assembly AnalyticZeroLines Envelope Collapse

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem disk_of_centered_arc_cover (S : ClosedHyperbolicSurface X) (T : ClosedHyperbolicSurface Y)
    (f : X ≃ Y) (hfull : ∀ L : HalfPlaneLine, ∃ M, f '' projectedCarrier S.model.halfPlaneCover L =
      projectedCarrier T.model.halfPlaneCover M) {L : HalfPlaneLine} {O : Set ℍ}
    (A : GeometricAdditionTrace S.model T.model f L O)
    {r : ℝ} (hr : 0 < r) (hsub : Ioo (-r) r ⊆ ball (0 : ℝ) A.radius)
    (P : ℕ → PGL(2, ℝ)) (hc : ∀ t : Ioo (-r) r, ∃ n,
      P n • (t.val : OnePoint ℝ) = (A.chart.coord (A.lift t.val) : OnePoint ℝ)) :
    ∃ (A : Matrix3) (U : Set ℂ), IsOpen U ∧ U.Nonempty ∧ U ⊆ ball 0 1 ∧
      ∀ z, halfPlaneKleinCoordinate z ∈ U → ProjectiveCoverAgreementAt S T f A z := by
  let J := (fun s : ℝ => s-A.origin) ⁻¹' Ioo (-r) r
  have ho : IsOpen J := isOpen_Ioo.preimage (continuous_id.sub continuous_const)
  have hn : J.Nonempty := ⟨A.origin, by simpa [J] using (show (0 : ℝ) ∈ Ioo (-r) r from ⟨neg_lt_zero.mpr hr,hr⟩)⟩
  let w (t : J) := A.lift (t.val-A.origin)
  have back (s : ℝ) : A.origin+(s-A.origin) = s := by ring
  have arg (s : J) : s.val-A.origin ∈ ball (0 : ℝ) A.radius := hsub s.property
  have hfin (s : ℝ) (hs : s ∈ J) : A.frame (base (param s)) ∈ finiteOver (ball 0 1) := by
    simpa only [back] using A.source_finite (s-A.origin) (hsub hs)
  have htrace (s : J) : nativePoint (A.frame (base (param s.val))) ∈ L.carrier ∧
      w s ∈ A.imageLine.carrier ∧ T.model.halfPlaneCover (w s) =
        f (S.model.halfPlaneCover (nativePoint (A.frame (base (param s.val))))) := by
    have he : basePoint A.frame A.origin (s.val-A.origin) = nativePoint (A.frame (base (param s.val))) := by
      change nativePoint (A.frame ![A.origin+(s.val-A.origin),1,0]) = _
      rw [back]; rfl
    exact ⟨he ▸ (A.source_mem _ (arg s)).1,(A.projected _ (arg s)).1,he ▸ (A.projected _ (arg s)).2⟩
  let shift := ProjectiveSpecialLinearGroup.toPGL (translationPSL (-A.origin))
  let raw (n : ℕ) := P n * shift
  have hcover : CountableProjectiveBranches (Subtype.val : J → ℝ) (A.chart.coord ∘ w) := by
    refine ⟨range raw,countable_range _,?_⟩
    intro s
    obtain ⟨n,hn⟩ := hc ⟨s.val-A.origin,s.property⟩
    refine ⟨raw n,mem_range_self n,?_⟩
    change (P n * shift) • (s.val : OnePoint ℝ) = _
    rw [mul_smul,show shift • (s.val : OnePoint ℝ) = ((s.val-A.origin : ℝ) : OnePoint ℝ) from
      by simpa only [shift,sub_eq_add_neg] using translationPSL_at (-A.origin) s.val]
    exact hn
  let u (s : J) := nativePoint (A.frame (base (param s.val)))
  have hcol (s : J) : ∃ k : ℝ, k ≠ 0 ∧ A.frame (base (param s.val)) = k • pointColumn (u s) :=
    ⟨_, (hfin s s.property).1, finite_column (D := ball 0 1) Subset.rfl (hfin s s.property)⟩
  obtain ⟨W, hW, hw₀, hw⟩ := frame_arc_open_patch A.frame ho hn u L (fun i => (htrace i).1) hcol
  let c := (exists_nativeLineChart L).some
  have hr' := frame_read_kernel A.frame ho hn u c (fun i => (htrace i).1) hcol
  exact projectivity_on_disk S T f hfull c A.chart (frameRead A.frame) hr' A.image_eq
    u w Subtype.val (fun i => frame_read_at A.frame (hcol i)) htrace hW hw₀ hw hcover

end LowDimensionalTopology.Geometry.GeodesicRigidity.December2026
