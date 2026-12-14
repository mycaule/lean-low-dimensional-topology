module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter11.GeometricLocalTrace
public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter14.AdaptedArcCover

/-! # Returning from the centered trace to the original geodesic arc -/

@[expose] public section
noncomputable section

open Function Set Filter Metric Matrix
open scoped UpperHalfPlane MatrixGroups OnePoint

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.Assembly

open Hyperbolic Surfaces ArcReturn

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem isometry_of_centered_arc_cover (S : ClosedHyperbolicSurface X) (T : ClosedHyperbolicSurface Y)
    (f : X ≃ Y) (hfull : ∀ L : HalfPlaneLine, ∃ M, f '' projectedCarrier S.model.halfPlaneCover L =
      projectedCarrier T.model.halfPlaneCover M) {L : HalfPlaneLine} {O : Set ℍ}
    (A : GeometricAdditionTrace S.model T.model f L O)
    {r : ℝ} (hr : 0 < r) (hsub : Ioo (-r) r ⊆ ball (0 : ℝ) A.radius)
    (P : ℕ → PGL(2, ℝ)) (hc : ∀ t : Ioo (-r) r, ∃ n,
      P n • (t.val : OnePoint ℝ) = (A.chart.coord (A.lift t.val) : OnePoint ℝ)) :
    IsHomeomorph (f : X → Y) ∧ ∃ p : ℍ ≃ᵢ ℍ,
      (∀ z, T.model.halfPlaneCover (p z) = f (S.model.halfPlaneCover z)) ∧
      ∀ x y, T.model.distance (f x) (f y) = S.model.distance x y := by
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
  exact adapted_arc_cover_to_isometry S T f hfull A.frame ho hn (D := ball 0 1) Subset.rfl
    hfin L A.imageLine A.chart w htrace hcover

end LowDimensionalTopology.Geometry.GeodesicRigidity.Assembly
