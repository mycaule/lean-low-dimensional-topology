module

public import LowDimensionalTopology.Geometry.GeodesicRigidityWP.FiniteType

/-!
# The labelled Teichmüller quotient

The marking relation is an equivalence before any choice of complex
parameters or WP metric. In particular the set of points in the finite-type
formulation can be constructed directly from the reference surface.
-/

@[expose] public section
noncomputable section

namespace LowDimensionalTopology.Geometry.GeodesicRigidityWP.Surface

open Surfaces

variable {g n : ℕ} {S : Surface g n} {A B C : S.Marking}

theorem Compatible.labels {h : A.carrier ≃ₜ B.carrier} (e : S.Compatible A B h)
    (i : Fin n) : h (A.markingMap (S.labels i)) = B.markingMap (S.labels i) := by
  obtain ⟨H, hH, _⟩ := e
  exact (H.apply_zero (S.labels i)).symm.trans (hH 0 i)

theorem maps_interior {h : A.carrier ≃ₜ B.carrier}
    (e : ∀ i, h (A.markingMap (S.labels i)) = B.markingMap (S.labels i)) {x : A.carrier}
    (hx : x ∈ S.interior A) : h x ∈ S.interior B := by
  rintro ⟨i, hi⟩
  exact hx ⟨i, h.injective ((e i).trans hi)⟩

theorem equivalent_refl (A : S.Marking) : S.Equivalent A A := by
  refine ⟨Homeomorph.refl _, RiemannAnalyticMap.id _, ContinuousMap.Homotopy.refl A.markingMap,
    fun _ _ => rfl, ?_⟩
  rintro _ x hx ⟨i, hi⟩
  exact hx ⟨i, A.marking.toHomeomorph.injective hi⟩

theorem equivalent_symm (e : S.Equivalent A B) : S.Equivalent B A := by
  obtain ⟨h, ha, he⟩ := e
  have hi (i : Fin n) : h.symm (B.markingMap (S.labels i)) = A.markingMap (S.labels i) := by
    rw [← he.labels i, h.symm_apply_apply]
  obtain ⟨H, hH, hI⟩ := he
  have hc : (ContinuousMap.ofClass h.symm).comp ((ContinuousMap.ofClass h).comp A.markingMap) =
      A.markingMap := by ext x; exact h.symm_apply_apply _
  let K := (ContinuousMap.Homotopy.refl (ContinuousMap.ofClass h.symm)).comp H.symm
  refine ⟨h.symm, riemannAnalyticMap_homeomorph_symm h ha, K.cast rfl hc, ?_, ?_⟩
  · intro t i
    exact (congrArg h.symm (hH _ i)).trans (hi i)
  · intro t x hx
    exact maps_interior (A := B) (B := A) hi (hI _ x hx)

theorem equivalent_trans (e : S.Equivalent A B) (f : S.Equivalent B C) :
    S.Equivalent A C := by
  obtain ⟨h, ha, H, hH, hI⟩ := e
  obtain ⟨k, ka, hk⟩ := f
  have hlabels := hk.labels
  obtain ⟨K, hK, kI⟩ := hk
  let L := (ContinuousMap.Homotopy.refl (ContinuousMap.ofClass k)).comp H
  refine ⟨h.trans k, ka.comp ha, L.trans K, ?_, ?_⟩
  · intro t i
    erw [ContinuousMap.Homotopy.trans_apply L K]
    split
    · exact (congrArg k (hH _ i)).trans (hlabels i)
    · exact hK _ i
  · intro t x hx
    erw [ContinuousMap.Homotopy.trans_apply L K]
    split
    · exact maps_interior (A := B) (B := C) hlabels (hI _ x hx)
    · exact kI _ x hx

/-- The marked-surface setoid for any number of labelled punctures. -/
def markingSetoid (S : Surface g n) : Setoid S.Marking where
  r := S.Equivalent
  iseqv := ⟨equivalent_refl, equivalent_symm, equivalent_trans⟩

/-- The quotient with no metric or complex atlas assumed. -/
def pointsQuotient (S : Surface g n) : S.Points (Quotient S.markingSetoid) where
  project := Quotient.mk _
  onto := Quotient.mk_surjective
  eq_iff _ _ := Quotient.eq

/-- Every marked presentation in the statement of rigidity has precisely
the points of the actual labelled Teichmüller quotient. -/
def Points.equiv {T : Type*} (P : S.Points T) : Quotient S.markingSetoid ≃ T := by
  let f : Quotient S.markingSetoid → T := Quotient.lift P.project (fun A B => (P.eq_iff A B).mpr)
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b
    obtain ⟨A, rfl⟩ := S.pointsQuotient.onto a
    obtain ⟨B, rfl⟩ := S.pointsQuotient.onto b
    exact fun h => (S.pointsQuotient.eq_iff A B).mpr ((P.eq_iff A B).mp h)
  · intro t
    obtain ⟨A, rfl⟩ := P.onto t
    exact ⟨S.pointsQuotient.project A, rfl⟩

end LowDimensionalTopology.Geometry.GeodesicRigidityWP.Surface
