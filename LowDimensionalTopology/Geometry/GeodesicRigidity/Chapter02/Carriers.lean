module

public import LowDimensionalTopology.Geometry.Hyperbolic.Models.HalfPlane.IsometryClassification
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Data.Set.Countable

@[expose] public section

open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.GeodesicRigidity

open Hyperbolic

def projectedCarrier {X : Type*} (π : ℍ → X) (L : HalfPlaneLine) : Set X :=
  π '' L.carrier

theorem exists_projectedCarrier_param {X : Type*} (π : ℍ → X) (L : HalfPlaneLine) :
    ∃ γ : ℝ → ℍ, Isometry γ ∧ range γ = L.carrier ∧ range (π ∘ γ) = projectedCarrier π L := by
  obtain ⟨γ, hγ, hrange⟩ := L.exists_isometric_param
  exact ⟨γ, hγ, hrange, (Set.range_comp π γ).trans (congrArg (Set.image π) hrange)⟩

theorem halfPlaneLine_carrier_not_countable (L : HalfPlaneLine) : ¬ L.carrier.Countable := by
  intro h
  obtain ⟨γ, hγ, hrange⟩ := L.exists_isometric_param
  have hreal := h.preimage hγ.injective
  rw [← hrange, Set.preimage_range] at hreal
  exact Set.not_countable_univ hreal

section OrbitProjection

variable {X Γ : Type*} [Group Γ] [MulAction Γ ℍ] {π : ℍ → X}
variable (hπ : ∀ z w : ℍ, π z = π w ↔ ∃ g : Γ, g • z = w)
include hπ

theorem projectionFiber_countable [Countable Γ] (p : X) : (π ⁻¹' {p}).Countable := by
  rcases (π ⁻¹' {p}).eq_empty_or_nonempty with he | ⟨a, ha⟩
  · rw [he]
    exact Set.countable_empty
  · refine (Set.countable_range (fun g : Γ => g • a)).mono ?_
    intro b hb
    change π a = p at ha
    change π b = p at hb
    exact (hπ a b).mp (ha.trans hb.symm)

theorem parameterFiber_countable [Countable Γ] {γ : ℝ → ℍ} (hγ : Isometry γ) (p : X) :
    {t : ℝ | π (γ t) = p}.Countable :=
  (projectionFiber_countable hπ p).preimage hγ.injective

theorem projectedCarrier_not_countable [Countable Γ] (L : HalfPlaneLine) :
    ¬ (projectedCarrier π L).Countable := by
  intro h
  have hu : (⋃ p ∈ projectedCarrier π L, π ⁻¹' ({p} : Set X)).Countable :=
    h.biUnion fun p _ => projectionFiber_countable hπ p
  apply halfPlaneLine_carrier_not_countable L
  apply hu.mono
  intro z hz
  exact mem_iUnion.mpr ⟨π z, mem_iUnion.mpr ⟨mem_image_of_mem π hz, rfl⟩⟩

theorem lift_inter_preimage_projectedCarrier (L M : HalfPlaneLine) :
    L.carrier ∩ π ⁻¹' projectedCarrier π M =
      ⋃ g : Γ, L.carrier ∩ ((g • · : ℍ → ℍ) '' M.carrier) := by
  ext z
  constructor
  · rintro ⟨hz, w, hw, hproj⟩
    obtain ⟨g, hg⟩ := (hπ w z).mp hproj
    exact mem_iUnion.mpr ⟨g, hz, w, hw, hg⟩
  · intro hz
    obtain ⟨g, hzL, w, hw, hg⟩ := mem_iUnion.mp hz
    exact ⟨hzL, w, hw, (hπ w z).mpr ⟨g, hg⟩⟩

variable (hiso : ∀ g : Γ, Isometry (fun z : ℍ => g • z))
include hiso

private theorem lift_inter_countable_of_no_translate [Countable Γ] (L M : HalfPlaneLine)
    (hne : ∀ g : Γ, (g • · : ℍ → ℍ) '' M.carrier ≠ L.carrier) :
    (L.carrier ∩ π ⁻¹' projectedCarrier π M).Countable := by
  rw [lift_inter_preimage_projectedCarrier hπ L M]
  apply Set.countable_iUnion
  intro g
  obtain ⟨N, hN⟩ := Hyperbolic.Isometry.halfPlane_image_hLine (hiso g) M
  rw [hN]
  apply Set.Subsingleton.countable
  apply HalfPlaneLine.inter_subsingleton
  intro h
  exact hne g (hN.trans (congrArg HalfPlaneLine.carrier h.symm))

theorem projectedCarrier_eq_iff_exists_translate [Countable Γ] (L M : HalfPlaneLine) :
    projectedCarrier π L = projectedCarrier π M ↔
      ∃ g : Γ, (g • · : ℍ → ℍ) '' M.carrier = L.carrier := by
  constructor
  · intro he
    by_contra h
    have hc := lift_inter_countable_of_no_translate hπ hiso L M (fun g hg => h ⟨g, hg⟩)
    apply halfPlaneLine_carrier_not_countable L
    apply hc.mono
    intro z hz
    refine ⟨hz, ?_⟩
    change π z ∈ projectedCarrier π M
    rw [← he]
    exact mem_image_of_mem π hz
  · rintro ⟨g, hg⟩
    change π '' L.carrier = π '' M.carrier
    rw [← hg, Set.image_image]
    exact Set.image_congr fun z _ => ((hπ z (g • z)).mpr ⟨g, rfl⟩).symm

theorem projectedCarrier_inter_countable_of_ne [Countable Γ] (L M : HalfPlaneLine)
    (hne : projectedCarrier π L ≠ projectedCarrier π M) :
    (projectedCarrier π L ∩ projectedCarrier π M).Countable := by
  have hno (g : Γ) : (g • · : ℍ → ℍ) '' M.carrier ≠ L.carrier :=
    fun hg => hne ((projectedCarrier_eq_iff_exists_translate hπ hiso L M).mpr ⟨g, hg⟩)
  change (π '' L.carrier ∩ projectedCarrier π M).Countable
  rw [← Set.image_inter_preimage]
  exact (lift_inter_countable_of_no_translate hπ hiso L M hno).image π

end OrbitProjection

theorem projectedCarrier_image_eq_iff {X Y : Type*} {π : ℍ → X} {f : X → Y}
    (hf : Function.Injective f) (L M : HalfPlaneLine) :
    f '' projectedCarrier π L = f '' projectedCarrier π M ↔
      projectedCarrier π L = projectedCarrier π M :=
  hf.image_injective.eq_iff

end LowDimensionalTopology.Geometry.GeodesicRigidity
