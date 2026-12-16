module

public import LowDimensionalTopology.Geometry.Surfaces.EssentialSimpleFreeClasses
public import LowDimensionalTopology.Geometry.Surfaces.Topology.Genus.Closed
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Card

/-! # Extended intersection counts of free homotopy classes -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Surfaces

variable {X : Type} [TopologicalSpace X]

/-- All actual intersection-point counts in the two exact original class fibers. -/
def geometricIntersectionCounts (a b : EssentialSimpleFreeClass X) : Set ℕ∞ :=
  {n | ∃ c d : EssentialSimpleCircle X,
    c.freeClass = a ∧ d.freeClass = b ∧
      (range c.val ∩ range d.val).encard = n}

/-- The extended infimum retains infinite intersections without a natural fallback. -/
def geometricIntersectionNumberENat (a b : EssentialSimpleFreeClass X) : ℕ∞ :=
  sInf (geometricIntersectionCounts a b)

/-- Both class fibers contain actual representatives of the original quotient. -/
theorem geometricIntersectionCounts_nonempty (a b : EssentialSimpleFreeClass X) :
    (geometricIntersectionCounts a b).Nonempty := by
  obtain ⟨c, rfl⟩ := Quotient.exists_rep a
  obtain ⟨d, rfl⟩ := Quotient.exists_rep b
  exact ⟨(range c.val ∩ range d.val).encard, c, d, rfl, rfl, rfl⟩

/-- The extended infimum is bounded by every actual representative intersection. -/
theorem geometricIntersectionNumberENat_le (a b : EssentialSimpleFreeClass X)
    (c d : EssentialSimpleCircle X) (hc : c.freeClass = a) (hd : d.freeClass = b) :
    geometricIntersectionNumberENat a b ≤ (range c.val ∩ range d.val).encard := by
  change sInf (geometricIntersectionCounts a b) ≤ _
  exact sInf_le ⟨c, d, hc, hd, rfl⟩

/-- Every lower bound on the actual class fibers bounds their extended infimum. -/
theorem le_geometricIntersectionNumberENat (a b : EssentialSimpleFreeClass X) (n : ℕ∞)
    (h : ∀ c d : EssentialSimpleCircle X,
      c.freeClass = a → d.freeClass = b → n ≤ (range c.val ∩ range d.val).encard) :
    n ≤ geometricIntersectionNumberENat a b := by
  change n ≤ sInf (geometricIntersectionCounts a b)
  apply le_sInf
  rintro m ⟨c, d, hc, hd, rfl⟩
  exact h c d hc hd

/-- Swapping the actual representative circles leaves the extended count unchanged. -/
theorem geometricIntersectionNumberENat_symm (a b : EssentialSimpleFreeClass X) :
    geometricIntersectionNumberENat a b = geometricIntersectionNumberENat b a := by
  apply le_antisymm
  · apply le_geometricIntersectionNumberENat
    intro c d hc hd
    simpa only [Set.inter_comm] using geometricIntersectionNumberENat_le a b d c hd hc
  · apply le_geometricIntersectionNumberENat
    intro c d hc hd
    simpa only [Set.inter_comm] using geometricIntersectionNumberENat_le b a d c hd hc

/-- The extended minimum is realized by actual representatives, including when infinite. -/
theorem exists_geometricIntersectionNumberENat_representatives
    (a b : EssentialSimpleFreeClass X) :
    ∃ c d : EssentialSimpleCircle X,
      c.freeClass = a ∧ d.freeClass = b ∧
        (range c.val ∩ range d.val).encard = geometricIntersectionNumberENat a b := by
  change geometricIntersectionNumberENat a b ∈ geometricIntersectionCounts a b
  exact csInf_mem (geometricIntersectionCounts_nonempty a b)

end LowDimensionalTopology.Geometry.Surfaces
