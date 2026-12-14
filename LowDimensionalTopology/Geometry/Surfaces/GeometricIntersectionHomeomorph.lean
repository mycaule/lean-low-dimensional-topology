/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import LowDimensionalTopology.Geometry.Surfaces.GeometricIntersectionNumber
public import LowDimensionalTopology.Geometry.Surfaces.EssentialSimpleClassHomeomorph

/-! Exact invariance of original geometric intersection under actual homeomorphisms. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Classical

namespace LowDimensionalTopology.Geometry.Surfaces

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- An actual homeomorphism preserves the full extended intersection count
of the two given actual circle representatives. -/
theorem intersection_encard_mapHomeomorph (e : X ≃ₜ Y) (c d : EssentialSimpleCircle X) :
    (range (c.mapHomeomorph e).val ∩ range (d.mapHomeomorph e).val).encard =
      (range c.val ∩ range d.val).encard := by
  change (range (e ∘ c.val) ∩ range (e ∘ d.val)).encard = _
  rw [range_comp, range_comp, ← image_inter e.injective, e.injective.encard_image]

/-- The actual sets of representative intersection counts agree exactly. -/
theorem geometricIntersectionCounts_homeomorph (e : X ≃ₜ Y)
    (a b : EssentialSimpleFreeClass X) :
    geometricIntersectionCounts (essentialSimpleFreeClassEquiv e a)
      (essentialSimpleFreeClassEquiv e b) = geometricIntersectionCounts a b := by
  let E := essentialSimpleFreeClassEquiv e
  ext n
  constructor
  · rintro ⟨c, d, hc, hd, hcount⟩
    refine ⟨c.mapHomeomorph e.symm, d.mapHomeomorph e.symm, ?_, ?_, ?_⟩
    · change E.symm c.freeClass = a
      rw [hc, E.symm_apply_apply]
    · change E.symm d.freeClass = b
      rw [hd, E.symm_apply_apply]
    · exact (intersection_encard_mapHomeomorph e.symm c d).trans hcount
  · rintro ⟨c, d, hc, hd, hcount⟩
    exact ⟨c.mapHomeomorph e, d.mapHomeomorph e, congrArg E hc, congrArg E hd,
      (intersection_encard_mapHomeomorph e c d).trans hcount⟩

/-- The extended geometric intersection number is independent of marking. -/
theorem geometricIntersectionNumberENat_homeomorph (e : X ≃ₜ Y)
    (a b : EssentialSimpleFreeClass X) :
    geometricIntersectionNumberENat (essentialSimpleFreeClassEquiv e a)
      (essentialSimpleFreeClassEquiv e b) = geometricIntersectionNumberENat a b := by
  rw [geometricIntersectionNumberENat, geometricIntersectionNumberENat,
    geometricIntersectionCounts_homeomorph]

/-- The finite original geometric intersection number is unchanged by a
homeomorphism, including independently supplied genus and geometry proofs. -/
theorem geometricIntersectionNumber_homeomorph
    (R : ClosedRiemannSurface X) (S : ClosedRiemannSurface Y)
    {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g) (hS : S.HasGenus g)
    (hGeomR : Unproved.Surfaces.ClosedCurveIntersectionGeometry R hg hR)
    (hGeomS : Unproved.Surfaces.ClosedCurveIntersectionGeometry S hg hS)
    (e : X ≃ₜ Y) (a b : EssentialSimpleFreeClass X) :
    geometricIntersectionNumber S hg hS hGeomS (essentialSimpleFreeClassEquiv e a)
      (essentialSimpleFreeClassEquiv e b) = geometricIntersectionNumber R hg hR hGeomR a b := by
  apply ENat.natCast_inj.mp
  rw [natCast_geometricIntersectionNumber, natCast_geometricIntersectionNumber,
    geometricIntersectionNumberENat_homeomorph]

/-- A fixed finite filling family remains filling after an actual marking change. -/
theorem finite_intersection_filling_homeomorph
    (R : ClosedRiemannSurface X) (S : ClosedRiemannSurface Y)
    {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g) (hS : S.HasGenus g)
    (hGeomR : Unproved.Surfaces.ClosedCurveIntersectionGeometry R hg hR)
    (hGeomS : Unproved.Surfaces.ClosedCurveIntersectionGeometry S hg hS)
    (e : X ≃ₜ Y) (F : Finset (EssentialSimpleFreeClass X))
    (hfill : ∀ a, ∃ b ∈ F, 0 < geometricIntersectionNumber R hg hR hGeomR a b) :
    ∀ a, ∃ b ∈ F.image (essentialSimpleFreeClassEquiv e),
      0 < geometricIntersectionNumber S hg hS hGeomS a b := by
  classical
  let E := essentialSimpleFreeClassEquiv e
  intro a
  obtain ⟨b, hb, hpos⟩ := hfill (E.symm a)
  refine ⟨E b, Finset.mem_image.mpr ⟨b, hb, rfl⟩, ?_⟩
  have hnum := geometricIntersectionNumber_homeomorph R S hg hR hS hGeomR hGeomS e (E.symm a) b
  change geometricIntersectionNumber S hg hS hGeomS (E (E.symm a)) (E b) = _ at hnum
  rw [E.apply_symm_apply] at hnum
  rwa [hnum]

end LowDimensionalTopology.Geometry.Surfaces
