/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNFamilyPhaseCoordinates
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalNativeReflectionMarkedLength

/-! Actual compatible mirror realizations descend to the original
marked-family phase law. This assembly uses exactly the original
representative/choice invariance premises, the same given-J native class
square and the independently proved marked cuff-length law. The geometric
mirror-realization producer remains an explicit input of this helper. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation GeneralQC
variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    {e : X ≃ₜ PolygonQuotient g}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (hA : ∀ m, Nonempty (NormalizedCanonicalFuchsianModel (R := R) hg e m))
    (D₀ : OriginalFNRealization M inc)

/-- Evaluate the prescribed family at the actual class of any given
compatible realization, using exactly the original representative and
choice independence premises. No preferred target model is required. -/
theorem originalFNFamilyPhase_coordinates_of_marked_transport
    (A : OriginalFNGeometricFamily hA D₀)
    (hrep : ∀ m n : MarkedRiemannSurface.{0,0} R, MarkedRiemannSurface.Equivalent m n →
      ∀ j, (A m).1.phase j = (A n).1.phase j)
    (hchoices : ∀ (m : MarkedRiemannSurface.{0,0} R)
      (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
      (D : OriginalFNRealization N inc) (_t : OriginalFNMarkedTransport D₀ m D),
      ∀ j, (A m).1.phase j = D.phase j)
    (m : MarkedRiemannSurface.{0,0} R)
    (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
    (D : OriginalFNRealization N inc) (t : OriginalFNMarkedTransport D₀ m D)
    (j : Fin (3 * g - 3)) :
    originalFNFamilyPhase hA D₀ A
      ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m), ⟨TeichmullerSpace.mk m, rfl⟩⟩ j =
        D.phase j :=
  (originalFNFamilyPhase_coordinates hA D₀ A hrep m j).trans (hchoices m N D t j)

/-- Pure marked-family descent of an actual mirror-realization producer.
The producer must supply an actual compatible target, its equality with the
same given-J native reflected class, and its proved doubled-phase law. This
conditional assembly does not supply that geometric producer itself. -/
theorem originalFNMarkedReflectionPhaseGeometry_of_marked_mirror_realizations
    (J : X ≃ₜ X)
    (hJ : @LiZhongQC.IsAnticonformalInvolution X inferInstance
      R.toRiemannAtlas.toChartedSpace J)
    (hJcuffs : ∀ j, J '' range (D₀.cuff j).curve = range (D₀.cuff j).curve)
    (_hJpants : ∀ a, J '' (D₀.component a).val = (D₀.component a).val)
    (hmirror : ∀ (m : MarkedRiemannSurface.{0,0} R)
      (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
      (D : OriginalFNRealization N inc) (_t : OriginalFNMarkedTransport D₀ m D),
      ∃ (n : MarkedRiemannSurface.{0,0} R)
        (P : HyperbolicSurfaceModel n.surface.toRiemannSurface)
        (E : OriginalFNRealization P inc) (_u : OriginalFNMarkedTransport D₀ n E),
        TeichmullerSpace.mk n = originalNativeTeichmullerReflection R hg hgenus J hJ
          (TeichmullerSpace.mk m) ∧
        ∀ j, E.phase j ^ 2 = (D.phase j ^ 2)⁻¹) :
    ∀ A : OriginalFNGeometricFamily hA D₀,
      (∀ m n : MarkedRiemannSurface.{0,0} R, MarkedRiemannSurface.Equivalent m n →
        ∀ j, (A m).1.phase j = (A n).1.phase j) →
      (∀ (m : MarkedRiemannSurface.{0,0} R)
        (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
        (D : OriginalFNRealization N inc) (_transport : OriginalFNMarkedTransport D₀ m D),
        ∀ j, (A m).1.phase j = D.phase j) →
      let rN := originalNativeTeichmullerReflection R hg hgenus J hJ
      ∀ (q : TeichmullerSpace.{0,0} R) (j : Fin (3 * g - 3)),
        markedGeodesicLength R (Nat.succ_le_of_lt hg) hgenus (D₀.cuff j).toLoop (rN q) =
          markedGeodesicLength R (Nat.succ_le_of_lt hg) hgenus (D₀.cuff j).toLoop q ∧
        (originalFNFamilyPhase hA D₀ A
          ⟨finiteFrickeCoordinates hA (rN q), ⟨rN q, rfl⟩⟩ j) ^ 2 =
          ((originalFNFamilyPhase hA D₀ A
            ⟨finiteFrickeCoordinates hA q, ⟨q, rfl⟩⟩ j) ^ 2)⁻¹ := by
  apply (originalFNMarkedReflectionPhaseGeometry_iff_phase R hg hgenus
    hA D₀ J hJ hJcuffs).mpr
  intro A hrep hchoices q
  refine Quotient.inductionOn q ?_
  intro m j
  change (originalFNFamilyPhase hA D₀ A
    ⟨finiteFrickeCoordinates hA (originalNativeTeichmullerReflection R hg hgenus J hJ
      (TeichmullerSpace.mk m)), ⟨originalNativeTeichmullerReflection R hg hgenus J hJ
        (TeichmullerSpace.mk m), rfl⟩⟩ j) ^ 2 =
    ((originalFNFamilyPhase hA D₀ A
      ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
        ⟨TeichmullerSpace.mk m, rfl⟩⟩ j) ^ 2)⁻¹
  obtain ⟨n, P, E, u, hn, hphase⟩ :=
    hmirror m (chosenCanonicalModel hA m).model (A m).1 (A m).2
  rw [← hn, originalFNFamilyPhase_coordinates_of_marked_transport R hg hA D₀
    A hrep hchoices n P E u, originalFNFamilyPhase_coordinates hA D₀ A hrep m]
  exact hphase j

end LowDimensionalTopology.Geometry.Teichmuller
