/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.GeneralMulticurve

/-! A continuous injective map with a continuous homotopy left inverse
preserves actual essential simple circles and reflects their free classes. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Surfaces
variable {S Y : Type} [TopologicalSpace S] [TopologicalSpace Y]

/-- Preserve the literal composed circle under a homotopy split injection. -/
def EssentialSimpleCircle.mapHomotopyEmbedding (j : C(S, Y)) (r : C(Y, S))
    (hret : (r.comp j).Homotopic (ContinuousMap.id S)) (hj : Function.Injective j)
    (c : EssentialSimpleCircle S) : EssentialSimpleCircle Y :=
  ⟨j.comp c.val, hj.comp c.property.1, by
    intro hn
    apply c.property.2
    have hh : (r.comp (j.comp c.val)).Homotopic c.val := by
      simpa only [ContinuousMap.comp_assoc, ContinuousMap.id_comp] using
        hret.comp (ContinuousMap.Homotopic.refl c.val)
    obtain ⟨y, hy⟩ := hn.comp_right r
    exact ⟨y, hh.symm.trans hy⟩⟩

theorem EssentialSimpleCircle.mapHomotopyEmbedding_injective (j : C(S, Y)) (r : C(Y, S))
    (hret : (r.comp j).Homotopic (ContinuousMap.id S)) (hj : Function.Injective j) :
    Function.Injective (EssentialSimpleCircle.mapHomotopyEmbedding j r hret hj) := by
  intro c d he
  apply Subtype.ext
  ext z
  exact hj (congrArg (fun e : EssentialSimpleCircle Y => e.val z) he)

theorem EssentialSimpleCircle.mapHomotopyEmbedding_freeClass_eq_iff
    (j : C(S, Y)) (r : C(Y, S))
    (hret : (r.comp j).Homotopic (ContinuousMap.id S)) (hj : Function.Injective j)
    (c d : EssentialSimpleCircle S) :
    (c.mapHomotopyEmbedding j r hret hj).freeClass =
      (d.mapHomotopyEmbedding j r hret hj).freeClass ↔ c.freeClass = d.freeClass := by
  have hc : (r.comp (j.comp c.val)).Homotopic c.val := by
    simpa only [ContinuousMap.comp_assoc, ContinuousMap.id_comp] using
      hret.comp (ContinuousMap.Homotopic.refl c.val)
  have hd : (r.comp (j.comp d.val)).Homotopic d.val := by
    simpa only [ContinuousMap.comp_assoc, ContinuousMap.id_comp] using
      hret.comp (ContinuousMap.Homotopic.refl d.val)
  constructor
  · intro h
    apply (EssentialSimpleCircle.freeClass_eq_iff c d).mpr
    rcases (EssentialSimpleCircle.freeClass_eq_iff _ _).mp h with h | h
    · exact Or.inl (hc.symm.trans (((ContinuousMap.Homotopic.refl r).comp h).trans hd))
    · right
      have hh := (ContinuousMap.Homotopic.refl r).comp h
      have hdd := hd.comp (ContinuousMap.Homotopic.refl circleReversal)
      have hdd' : (r.comp ((d.mapHomotopyEmbedding j r hret hj).val.comp circleReversal)).Homotopic
          (d.val.comp circleReversal) := by
        change (r.comp ((j.comp d.val).comp circleReversal)).Homotopic (d.val.comp circleReversal)
        simpa only [ContinuousMap.comp_assoc] using hdd
      exact hc.symm.trans (hh.trans hdd')
  · intro h
    apply (EssentialSimpleCircle.freeClass_eq_iff _ _).mpr
    rcases (EssentialSimpleCircle.freeClass_eq_iff c d).mp h with h | h
    · exact Or.inl ((ContinuousMap.Homotopic.refl j).comp h)
    · right
      simpa only [mapHomotopyEmbedding, ContinuousMap.comp_assoc] using
        (ContinuousMap.Homotopic.refl j).comp h

/-- The same given nonparallel disjoint family remains a multicurve. -/
theorem IsMulticurve.mapHomotopyEmbedding (j : C(S, Y)) (r : C(Y, S))
    (hret : (r.comp j).Homotopic (ContinuousMap.id S)) (hj : Function.Injective j)
    {F : Set (EssentialSimpleCircle S)} (hF : IsMulticurve F) :
    IsMulticurve ((EssentialSimpleCircle.mapHomotopyEmbedding j r hret hj) '' F) := by
  constructor
  · rintro _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ hne
    apply disjoint_left.mpr
    rintro y ⟨z, hz⟩ ⟨w, hw⟩
    have he : c.val z = d.val w := hj (hz.trans hw.symm)
    exact disjoint_left.mp (hF.1 hc hd (fun h => hne (congrArg _ h)))
      (mem_range_self z) ⟨w, he.symm⟩
  · rintro _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ hclass
    exact congrArg _ (hF.2 hc hd ((c.mapHomotopyEmbedding_freeClass_eq_iff j r hret hj d).mp hclass))

end LowDimensionalTopology.Geometry.Surfaces
