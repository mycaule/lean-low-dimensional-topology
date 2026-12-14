module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.December2026.CenteredDisk
public import LowDimensionalTopology.Geometry.GeodesicRigidity.December2026.DiskGlobalDeck
public import LowDimensionalTopology.Geometry.GeodesicRigidity.December2026.OrbitDescent

/-! # From the covered arc to global isometry via the ideal conic -/

@[expose] public section
noncomputable section

open Function Set Filter Metric Matrix
open scoped Topology UpperHalfPlane MatrixGroups

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.December2026

open Hyperbolic Surfaces ArcReturn

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem distance_of_centered_arc_cover (S : ClosedHyperbolicSurface X) (T : ClosedHyperbolicSurface Y)
    (f : X ≃ Y) (hfull : ∀ L : HalfPlaneLine, ∃ M, f '' projectedCarrier S.model.halfPlaneCover L =
      projectedCarrier T.model.halfPlaneCover M) {L : HalfPlaneLine} {O : Set ℍ}
    (A : GeometricAdditionTrace S.model T.model f L O)
    {r : ℝ} (hr : 0 < r) (hsub : Ioo (-r) r ⊆ ball (0 : ℝ) A.radius)
    (P : ℕ → PGL(2, ℝ)) (hc : ∀ t : Ioo (-r) r, ∃ n,
      P n • (t.val : OnePoint ℝ) = (A.chart.coord (A.lift t.val) : OnePoint ℝ)) :
    ∀ x y, T.model.distance (f x) (f y) = S.model.distance x y := by
  obtain ⟨B, U, hU, hUn, hUd, hlocal⟩ := disk_of_centered_arc_cover S T f hfull A hr hsub P hc
  have hdeck := deck_inclusion S T f B hU hUn hUd hlocal hfull
  exact distance_of_deck_inclusion S T f B hU hUn hUd hlocal hfull hdeck

end LowDimensionalTopology.Geometry.GeodesicRigidity.December2026
