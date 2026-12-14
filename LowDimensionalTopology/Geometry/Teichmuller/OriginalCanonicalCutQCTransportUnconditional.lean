module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalCanonicalCutQCPositiveTransport
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalCanonicalCutQCTransport

/-!
# Canonical families under quasiconformal markings

The proved positivity theorem supplies the geometric premise of the existing
same-cut construction. The actual polygon and ordered side classes are
transported by the given quasiconformal homeomorphism.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LowDimensionalTopology.Geometry.Surfaces.OriginalOrientedCanonicalCut

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {R : ClosedRiemannSurface X} {g : ℕ} {hg : 1 < g} {p : X}
  (D : OriginalOrientedCanonicalCut R g (lt_trans Nat.zero_lt_one hg) p)

/-- The same oriented cut transported by an actual quasiconformal map. -/
def mapQuasiconformal (S : ClosedRiemannSurface Y) (f : X ≃ₜ Y)
    (hf : letI := R.toRiemannAtlas.toChartedSpace
      letI := S.toRiemannAtlas.toChartedSpace
      LiZhongQC.IsQCRS f) :
    OriginalOrientedCanonicalCut S g (lt_trans Nat.zero_lt_one hg) (f p) :=
  D.mapQC (hg := hg) (originalCanonicalCutQCPositiveTransport R hg p D) S f hf

/-- Every transported ordered side class is induced by the same map. -/
theorem mapQuasiconformal_family (S : ClosedRiemannSurface Y) (f : X ≃ₜ Y)
    (hf : letI := R.toRiemannAtlas.toChartedSpace
      letI := S.toRiemannAtlas.toChartedSpace
      LiZhongQC.IsQCRS f) (i : Fin g × Fin 2) :
    (D.mapQuasiconformal (hg := hg) S f hf).family i =
      FundamentalGroup.map (⟨f, f.continuous⟩ : C(X, Y)) p (D.family i) :=
  D.mapQC_family (hg := hg) (originalCanonicalCutQCPositiveTransport R hg p D) S f hf i

end LowDimensionalTopology.Geometry.Surfaces.OriginalOrientedCanonicalCut

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces

/-- A quasiconformal marking sends the prescribed ordered canonical family
to a canonical family on the target original surface. -/
theorem originalCanonicalFamily_of_isQCRS
    {g : ℕ} (hg : 1 < g) (B : OriginalGeneratorMarkedSurface g)
    (D : OriginalOrientedCanonicalCut B.surface g
      (lt_trans Nat.zero_lt_one hg) B.point)
    (hD : D.family = B.classes)
    {Y : Type} [TopologicalSpace Y] (S : ClosedRiemannSurface Y)
    (f : B.carrier ≃ₜ Y)
    (hf : letI := B.surface.toRiemannAtlas.toChartedSpace
      letI := S.toRiemannAtlas.toChartedSpace
      LiZhongQC.IsQCRS f) :
    IsOriginalCanonicalFamily S g (f B.point)
      (fun i : Fin g × Fin 2 =>
        FundamentalGroup.map (⟨f, f.continuous⟩ : C(B.carrier, Y))
          B.point (B.classes i)) :=
  originalCanonicalFamily_of_qcCutPositiveTransport hg B D hD
    (originalCanonicalCutQCPositiveTransport B.surface hg B.point D) S f hf

/-- Compact positive smooth markings transport the prescribed canonical
family, using their existing quasiconformal bound. -/
theorem originalCanonicalFamilyMarkingTransport
    {g : ℕ} (hg : 1 < g) (B : OriginalGeneratorMarkedSurface g)
    (D : OriginalOrientedCanonicalCut B.surface g
      (lt_trans Nat.zero_lt_one hg) B.point)
    (hD : D.family = B.classes) :
    Unproved.Teichmuller.OriginalCanonicalFamilyMarkingTransport hg B :=
  originalCanonicalFamilyMarkingTransport_of_qcCutPositiveTransport hg B D hD
    (originalCanonicalCutQCPositiveTransport B.surface hg B.point D)

end LowDimensionalTopology.Geometry.Teichmuller
