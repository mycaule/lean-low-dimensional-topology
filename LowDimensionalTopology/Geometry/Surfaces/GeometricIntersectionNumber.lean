module

public import LowDimensionalTopology.Geometry.Surfaces.GeometricIntersectionCounts
public import LowDimensionalTopology.Geometry.Surfaces.ClosedCurveIntersectionGeometry
public import LowDimensionalTopology.Geometry.Surfaces.EssentialSimpleFreeClasses
public import LowDimensionalTopology.Geometry.Surfaces.Topology.Genus.Closed
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Card

/-!
# Geometric intersection number

The finite representative theorem bounds the extended infimum. Its natural
value is independent of all choices of representatives.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Surfaces

variable {X : Type} [TopologicalSpace X]

variable (R : ClosedRiemannSurface X) {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g)

include R hg hgenus in
/-- Finite actual representatives bound the extended minimum strictly below infinity. -/
theorem geometricIntersectionNumberENat_lt_top (a b : EssentialSimpleFreeClass X) :
    geometricIntersectionNumberENat a b < ⊤ := by
  obtain ⟨c, d, hc, hd, hfinite⟩ := (closedCurveIntersectionGeometry R hg hgenus).1 a b
  exact (geometricIntersectionNumberENat_le a b c d hc hd).trans_lt hfinite.encard_lt_top

include R hg hgenus in
/-- The original finite-pair geometry excludes an infinite intersection minimum. -/
theorem geometricIntersectionNumberENat_ne_top (a b : EssentialSimpleFreeClass X) :
    geometricIntersectionNumberENat a b ≠ ⊤ :=
  (geometricIntersectionNumberENat_lt_top R hg hgenus a b).ne

/-- The actual geometric intersection minimum, converted only after finiteness is proved. -/
def geometricIntersectionNumber (a b : EssentialSimpleFreeClass X) : ℕ :=
  ENat.lift (geometricIntersectionNumberENat a b)
    (geometricIntersectionNumberENat_lt_top R hg hgenus a b)

/-- The natural-valued number is precisely the original extended infimum. -/
theorem natCast_geometricIntersectionNumber (a b : EssentialSimpleFreeClass X) :
    (geometricIntersectionNumber R hg hgenus a b : ℕ∞) =
      geometricIntersectionNumberENat a b := by
  exact ENat.natCast_lift _ _

/-- Geometric intersection is symmetric on the same original free classes. -/
theorem geometricIntersectionNumber_symm (a b : EssentialSimpleFreeClass X) :
    geometricIntersectionNumber R hg hgenus a b =
      geometricIntersectionNumber R hg hgenus b a := by
  apply ENat.natCast_inj.mp
  calc
    (geometricIntersectionNumber R hg hgenus a b : ℕ∞) =
        geometricIntersectionNumberENat a b :=
      natCast_geometricIntersectionNumber R hg hgenus a b
    _ = geometricIntersectionNumberENat b a := geometricIntersectionNumberENat_symm a b
    _ = (geometricIntersectionNumber R hg hgenus b a : ℕ∞) :=
      (natCast_geometricIntersectionNumber R hg hgenus b a).symm

/-- Disjoint actual same-class representatives give the geometric zero diagonal. -/
theorem geometricIntersectionNumber_self (a : EssentialSimpleFreeClass X) :
    geometricIntersectionNumber R hg hgenus a a = 0 := by
  obtain ⟨c, d, hc, hd, hdisjoint⟩ := (closedCurveIntersectionGeometry R hg hgenus).2.1 a
  have hzero : geometricIntersectionNumberENat a a = 0 := by
    apply le_antisymm
    · calc
        geometricIntersectionNumberENat a a ≤ (range c.val ∩ range d.val).encard :=
          geometricIntersectionNumberENat_le a a c d hc hd
        _ = 0 := by
          rw [Set.disjoint_iff_inter_eq_empty.mp hdisjoint, Set.encard_empty]
    · exact bot_le
  exact ENat.natCast_inj.mp
    ((natCast_geometricIntersectionNumber R hg hgenus a a).trans hzero)

/-- Every finitely intersecting actual pair bounds the natural geometric minimum. -/
theorem geometricIntersectionNumber_le (a b : EssentialSimpleFreeClass X)
    (c d : EssentialSimpleCircle X) (hc : c.freeClass = a) (hd : d.freeClass = b)
    (hfinite : (range c.val ∩ range d.val).Finite) :
    geometricIntersectionNumber R hg hgenus a b ≤ (range c.val ∩ range d.val).ncard := by
  apply ENat.natCast_le_natCast.mp
  calc
    (geometricIntersectionNumber R hg hgenus a b : ℕ∞) =
        geometricIntersectionNumberENat a b :=
      natCast_geometricIntersectionNumber R hg hgenus a b
    _ ≤ (range c.val ∩ range d.val).encard := geometricIntersectionNumberENat_le a b c d hc hd
    _ = ((range c.val ∩ range d.val).ncard : ℕ∞) := hfinite.cast_ncard_eq.symm

/-- The finite natural minimum is attained in the exact original class fibers. -/
theorem exists_geometricIntersectionNumber_minimizers (a b : EssentialSimpleFreeClass X) :
    ∃ c d : EssentialSimpleCircle X,
      c.freeClass = a ∧ d.freeClass = b ∧
        (range c.val ∩ range d.val).Finite ∧
          (range c.val ∩ range d.val).ncard = geometricIntersectionNumber R hg hgenus a b := by
  obtain ⟨c, d, hc, hd, hcount⟩ := exists_geometricIntersectionNumberENat_representatives a b
  have hfinite : (range c.val ∩ range d.val).Finite :=
    Set.encard_lt_top_iff.mp
      (lt_of_eq_of_lt hcount (geometricIntersectionNumberENat_lt_top R hg hgenus a b))
  refine ⟨c, d, hc, hd, hfinite, ?_⟩
  apply ENat.natCast_inj.mp
  exact hfinite.cast_ncard_eq.trans
    (hcount.trans (natCast_geometricIntersectionNumber R hg hgenus a b).symm)

/-- The original unavoidable dual meets the actual minimizing representatives positively. -/
theorem exists_geometricIntersectionNumber_pos (a : EssentialSimpleFreeClass X) :
    ∃ b : EssentialSimpleFreeClass X, 0 < geometricIntersectionNumber R hg hgenus a b := by
  obtain ⟨b, hb⟩ := (closedCurveIntersectionGeometry R hg hgenus).2.2 a
  obtain ⟨c, d, hc, hd, hfinite, hminimum⟩ :=
    exists_geometricIntersectionNumber_minimizers R hg hgenus a b
  refine ⟨b, ?_⟩
  rw [← hminimum]
  exact (Set.ncard_pos hfinite).mpr (hb c d hc hd)

end LowDimensionalTopology.Geometry.Surfaces
