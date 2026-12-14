/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors

Uses the Baer theorem of The PaperLib contributors from
https://github.com/google-deepmind/formal-papers, commit
e40841e338ca701766205118b02a9f4339ceef94 (Apache 2.0), through its
project-local adaptation. The original marked-surface applications are new.
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.PaperLibBaerSurfaceModel
public import LowDimensionalTopology.External.PaperLib.Topology.SurfaceMappingClass.BaerIsotopy
public import LowDimensionalTopology.Geometry.Teichmuller.Space
public import LowDimensionalTopology.Statements.Teichmuller.OriginalFNTwistPhaseAnalytic

/-!
# Ambient isotopies of the original marked closed surfaces

For the existing genuine genus witness, PaperLib's Baer theorem turns a
homotopy between actual homeomorphisms into an ambient isotopy with the
same endpoint comparison. The original smooth markings and analytic target
maps remain the endpoints; the intermediate maps are homeomorphisms. No
smooth isotopy or prescribed-map smoothing statement is inferred.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces

/-- Every original self-homeomorphism homotopic to the identity is the
endpoint of an actual ambient isotopy on the same original closed surface. -/
theorem original_exists_ambientIsotopy_of_homotopic_id
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    (f : X ≃ₜ X)
    (hf : ContinuousMap.Homotopic (ContinuousMap.ofClass f) (ContinuousMap.id X)) :
    ∃ Φ : TauCeti.AmbientIsotopy X, Φ.finalHomeomorph = f := by
  let e := originalHomeomorphPaperLibHyperbolicSurface R hg hgenus
  let f' := (e.symm.trans f).trans e
  have hf' : ContinuousMap.Homotopic (ContinuousMap.ofClass f')
      (ContinuousMap.id (TauCeti.UpperHalfPlane.HyperbolicSurface hg)) := by
    have H := (ContinuousMap.Homotopic.refl (ContinuousMap.ofClass e)).comp
      (hf.comp (ContinuousMap.Homotopic.refl (ContinuousMap.ofClass e.symm)))
    convert H using 1 <;> ext x <;> simp [f']
  have hmk : Homeomorph.MappingClassGroup.mk f' = 1 := by
    apply TauCeti.UpperHalfPlane.injective_toOutFundamentalGroup_hyperbolicSurface hg
    rw [Homeomorph.MappingClassGroup.toOutFundamentalGroup_mk, map_one]
    exact Homeomorph.toOutFundamentalGroupHom_eq_one_of_homotopic_id' hf'
  obtain ⟨Φ, hΦ⟩ := Homeomorph.MappingClassGroup.mk_eq_one_iff.mp hmk
  refine ⟨Φ.transport e.symm, ?_⟩
  rw [TauCeti.AmbientIsotopy.finalHomeomorph_transport, hΦ]
  ext x
  simp [f']

/-- On the original closed surface of genus at least two, the ordinary
homotopy identity subgroup is precisely the ambient-isotopy identity subgroup. -/
theorem original_homotopic_id_iff_ambientIsotopy
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g) (f : X ≃ₜ X) :
    ContinuousMap.Homotopic (ContinuousMap.ofClass f) (ContinuousMap.id X) ↔
      ∃ Φ : TauCeti.AmbientIsotopy X, Φ.finalHomeomorph = f := by
  constructor
  · exact original_exists_ambientIsotopy_of_homotopic_id R hg hgenus f
  · intro hf
    exact (Homeomorph.homotopic_id_of_mem_isotopyIdentitySubgroup
      (Homeomorph.mem_isotopyIdentitySubgroup_iff.mpr hf)).symm

/-- Homotopic original homeomorphisms into an arbitrary actual target
are related by an ambient isotopy of that target. Its endpoint is exactly
`k ∘ h⁻¹`, so it carries the entire original map `h` onto `k`. -/
theorem original_homotopic_iff_target_ambientIsotopy
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (R : ClosedRiemannSurface X) {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    (h k : X ≃ₜ Y) :
    ContinuousMap.Homotopic (ContinuousMap.ofClass h) (ContinuousMap.ofClass k) ↔
      ∃ Φ : TauCeti.AmbientIsotopy Y, Φ.finalHomeomorph = h.symm.trans k := by
  constructor
  · intro H
    have H' : ContinuousMap.Homotopic (ContinuousMap.ofClass (k.trans h.symm))
        (ContinuousMap.id X) := by
      have H' := (ContinuousMap.Homotopic.refl (ContinuousMap.ofClass h.symm)).comp H.symm
      convert H' using 1 <;> ext x <;> simp
    obtain ⟨Φ, hΦ⟩ := original_exists_ambientIsotopy_of_homotopic_id R hg hgenus
      (k.trans h.symm) H'
    refine ⟨Φ.transport h, ?_⟩
    rw [TauCeti.AmbientIsotopy.finalHomeomorph_transport, hΦ]
    ext y
    simp
  · rintro ⟨Φ, hΦ⟩
    have H := Homeomorph.homotopic_id_of_mem_isotopyIdentitySubgroup
      (Homeomorph.mem_isotopyIdentitySubgroup_iff.mpr ⟨Φ, hΦ⟩)
    have H' := H.comp (ContinuousMap.Homotopic.refl (ContinuousMap.ofClass h))
    convert H' using 1 <;> ext x <;> simp

/-- The original Teichmüller equivalence uses the same analytic target
homeomorphism if its marking compatibility is expressed by an ambient
isotopy of actual maps. The resulting quotient relation is unchanged. -/
theorem MarkedRiemannSurface.equivalent_iff_target_ambientIsotopy
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    (M N : MarkedRiemannSurface.{0, 0} R) :
    M.Equivalent N ↔
      ∃ k : M.carrier ≃ₜ N.carrier,
        RiemannAnalyticMap M.surface.toRiemannAtlas N.surface.toRiemannAtlas k ∧
          ∃ Φ : TauCeti.AmbientIsotopy N.carrier,
            ∀ x : X, Φ.finalHomeomorph (k (M.markingMap x)) = N.markingMap x := by
  constructor
  · rintro ⟨k, hk, H⟩
    obtain ⟨Φ, hΦ⟩ :=
      (original_homotopic_iff_target_ambientIsotopy R hg hgenus
        (M.marking.toHomeomorph.trans k) N.marking.toHomeomorph).mp H
    refine ⟨k, hk, Φ, ?_⟩
    intro x
    rw [hΦ]
    simp [MarkedRiemannSurface.markingMap]
  · rintro ⟨k, hk, Φ, hΦ⟩
    refine ⟨k, hk, ?_⟩
    apply (original_homotopic_iff_target_ambientIsotopy R hg hgenus
      (M.marking.toHomeomorph.trans k) N.marking.toHomeomorph).mpr
    refine ⟨Φ, ?_⟩
    ext y
    obtain ⟨x, rfl⟩ := (M.marking.toHomeomorph.trans k).surjective y
    simpa [MarkedRiemannSurface.markingMap] using hΦ x

namespace OriginalFNMarkedTransport

/-- A given full original FN transport is realized by an actual ambient
isotopy of the marked target, starting with the original marking. The
same endpoint carries every ordered original pants component onto the
specified target component; the intrinsic-copy maps are those of `t`. -/
theorem exists_marking_ambientIsotopy
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    {D₀ : OriginalFNRealization M inc} {m : MarkedRiemannSurface.{0, 0} R}
    {N : HyperbolicSurfaceModel m.surface.toRiemannSurface}
    {D : OriginalFNRealization N inc} (t : OriginalFNMarkedTransport D₀ m D) :
    ∃ Φ : TauCeti.AmbientIsotopy m.carrier,
      (∀ x : X, Φ.finalHomeomorph (m.markingMap x) = t.map x) ∧
        (∀ a, Φ.finalHomeomorph '' (m.markingMap '' (D₀.component a).val) =
          (D.component a).val) ∧
        ∀ a (x : ↥(closure (D₀.pants a).kernel)),
          (D.pants a).projection (t.closureMap a x).val =
            Φ.finalHomeomorph (m.markingMap ((D₀.pants a).projection x.val)) := by
  obtain ⟨Φ, hΦ⟩ :=
    (original_homotopic_iff_target_ambientIsotopy R hg hgenus
      m.marking.toHomeomorph t.map).mp t.marking_homotopy.symm
  have hpoint (x : X) : Φ.finalHomeomorph (m.markingMap x) = t.map x := by
    rw [hΦ]
    simp [MarkedRiemannSurface.markingMap]
  refine ⟨Φ, hpoint, ?_, ?_⟩
  · intro a
    rw [← Set.image_comp]
    have heq : (Φ.finalHomeomorph ∘ m.markingMap) = t.map := funext hpoint
    rw [heq]
    exact t.component_image a
  · intro a x
    rw [hpoint]
    exact t.closure_projection a x

end OriginalFNMarkedTransport

end LowDimensionalTopology.Geometry.Teichmuller
