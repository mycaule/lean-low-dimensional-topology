module

public import LowDimensionalTopology.Geometry.Quasiconformal.SmoothCompactBeltramiRegularity
public import LowDimensionalTopology.Geometry.Teichmuller.CompactModuliRepresentatives

/-!
# The full original metric quotient equivalences

The proved Beltrami regularity theorem supplies the analytic input to the
existing strong and weak metric quotient equivalences. Their forward maps
are the original corresponding-metric class maps. Representation of an
arbitrary prescribed compact target uses the proved positive smooth
markability theorem internally.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces

variable {X : Type} [TopologicalSpace X]

/-- The native Teichmüller space is equivalent to the full strong quotient
of the original smooth metrics, by its original corresponding-metric map. -/
def TeichmullerSpace.equivRawMetricStrongQuotient (R : ClosedRiemannSurface X) :
    TeichmullerSpace.{0, 0} R ≃ RawMetricStrongQuotient R :=
  TeichmullerSpace.equivRawMetricStrongQuotient_of_regularity R
    Quasiconformal.smoothCompactBeltramiRegularity

/-- The forward function is the original corresponding-metric class map. -/
@[simp]
theorem TeichmullerSpace.equivRawMetricStrongQuotient_apply (R : ClosedRiemannSurface X)
    (p : TeichmullerSpace.{0, 0} R) :
    TeichmullerSpace.equivRawMetricStrongQuotient R p =
      TeichmullerSpace.toRawMetricStrongQuotient p := rfl

/-- The native moduli space is equivalent to the full weak quotient of
the original smooth metrics, by its original corresponding-metric map. -/
def ModuliSpace.equivRawMetricQuotient (R : ClosedRiemannSurface X) :
    ModuliSpace.{0, 0} R ≃ RawMetricQuotient R :=
  ModuliSpace.equivRawMetricQuotient_of_regularity R
    Quasiconformal.smoothCompactBeltramiRegularity

/-- The forward function is the original corresponding-metric class map. -/
@[simp]
theorem ModuliSpace.equivRawMetricQuotient_apply (R : ClosedRiemannSurface X)
    (p : ModuliSpace.{0, 0} R) :
    ModuliSpace.equivRawMetricQuotient R p = ModuliSpace.toRawMetricQuotient p := rfl

/-- The two full metric quotients retain their original forward maps, and
every prescribed compact target of the same genus is represented by that
target itself by the proved positive smooth markability theorem.
Equality of its native moduli class with any other representative is
exactly the existence of a biholomorphic target map. -/
theorem compact_rawMetric_quotient_realization_of_markability
    (R : ClosedRiemannSurface X)
    {Y : Type} [TopologicalSpace Y] (S : ClosedRiemannSurface Y) (g : ℕ)
    (hR : R.HasGenus g) (hS : S.HasGenus g) :
    (∀ p : TeichmullerSpace.{0, 0} R,
      TeichmullerSpace.equivRawMetricStrongQuotient R p =
        TeichmullerSpace.toRawMetricStrongQuotient p) ∧
    (∀ p : ModuliSpace.{0, 0} R,
      ModuliSpace.equivRawMetricQuotient R p = ModuliSpace.toRawMetricQuotient p) ∧
    ∃ (F : SmoothSurfaceEquiv R.toRiemannSurface S.toRiemannSurface)
      (hF : PreservesComplexOrientation R.toRiemannAtlas S.toRiemannAtlas F.toHomeomorph),
      let M : MarkedRiemannSurface.{0, 0} R :=
        { carrier := Y
          topology := inferInstance
          surface := S
          marking := F
          orientation_preserving := hF }
      ∀ N : MarkedRiemannSurface.{0, 0} R,
        N.surface.HasGenus g ∧
          (ModuliSpace.mk M = ModuliSpace.mk N ↔
            ∃ h : Y ≃ₜ N.carrier,
              RiemannAnalyticMap S.toRiemannAtlas N.surface.toRiemannAtlas h) :=
  ⟨fun _ => rfl, fun _ => rfl,
    compact_sameGenus_moduli_representative_of_markability R S g hR hS⟩

end LowDimensionalTopology.Geometry.Teichmuller
