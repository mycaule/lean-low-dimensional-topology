module

public import LowDimensionalTopology.Geometry.Teichmuller.RawMetricIsothermalRealization
public import LowDimensionalTopology.Geometry.Teichmuller.RealizedBeltrami

/-!
# The original metric coefficient as an actual Beltrami tensor

Use the actual isothermal marking and the existing continuous tensor model.
Every valid original chart reads the literal coefficient of the same raw
metric, so its coordinate law is a proved output. For an originally closed
reference, the same marked target supplies its existing uniform Banach
coefficient and compactness gives the strict uniform bound. No coefficient
space or metric quotient is replaced or classified here.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped ComplexConjugate

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces
universe u
variable {X : Type u} [TopologicalSpace X]

/-- The existing tensor of the actual positive smooth isothermal marking.
No compactness is needed to construct this continuous tensor. -/
def rawMetricIsothermalBeltramiTensor (R : RiemannSurface X)
    (g : SmoothSurfaceMetric R) : BeltramiDifferential R.toRiemannAtlas :=
  (rawMetricIsothermalMarking R g).beltrami
    (rawMetricIsothermalMarking_preservesComplexOrientation R g)

/-- Every valid original chart reads the literal Gram coefficient of the
same original raw metric, not merely of a selected family of charts. -/
theorem rawMetricIsothermalBeltramiTensor_coeff (R : RiemannSurface X)
    (g : SmoothSurfaceMetric R) (e : OriginalComplexChart R) (x : X)
    (hx : x ∈ e.val.source) :
    (rawMetricIsothermalBeltramiTensor R g).coeff e
      ⟨e.val x, e.val.map_source hx⟩ = metricBeltramiInOriginalChart g e x hx := by
  change (rawMetricIsothermalMarking R g).rawBeltramiCoefficient e (e.val x) = _
  exact (rawMetricIsothermalMarking_metricBeltrami R g e x hx).symm

/-- The same equality at every actual point of the original chart target. -/
theorem rawMetricIsothermalBeltramiTensor_coeff_target (R : RiemannSurface X)
    (g : SmoothSurfaceMetric R) (e : OriginalComplexChart R) (z : e.val.target) :
    (rawMetricIsothermalBeltramiTensor R g).coeff e z =
      metricBeltramiInOriginalChart g e (e.val.symm z.val) (e.val.map_target z.property) := by
  have h := rawMetricIsothermalBeltramiTensor_coeff R g e
    (e.val.symm z.val) (e.val.map_target z.property)
  simpa only [e.val.right_inv z.property] using h

/-- The literal original metric coefficients obey the actual (-1,1) law
on every original chart overlap. -/
theorem rawMetricIsothermalBeltrami_source_change (R : RiemannSurface X)
    (g : SmoothSurfaceMetric R) (e f : OriginalComplexChart R) (x : X)
    (hxe : x ∈ e.val.source) (hxf : x ∈ f.val.source) :
    metricBeltramiInOriginalChart g e x hxe =
      metricBeltramiInOriginalChart g f x hxf *
        conj (deriv (e.val.symm.trans f.val) (e.val x)) /
          deriv (e.val.symm.trans f.val) (e.val x) := by
  have h := (rawMetricIsothermalBeltramiTensor R g).compatible e f x hxe hxf
  rw [rawMetricIsothermalBeltramiTensor_coeff R g e x hxe,
    rawMetricIsothermalBeltramiTensor_coeff R g f x hxf] at h
  exact h

/-- Closing the actual target does not change its marking tensor. -/
theorem rawMetricMarkedRiemannSurface_beltramiTensor (R : ClosedRiemannSurface X)
    (g : SmoothSurfaceMetric R.toRiemannSurface) :
    (rawMetricMarkedRiemannSurface R g).beltramiTensor =
      rawMetricIsothermalBeltramiTensor R.toRiemannSurface g := rfl

/-- The existing Banach coefficient of the same actual marked target.
Its carrier and norm are exactly the original continuous tensor Banach model. -/
def rawMetricIsothermalBeltramiCoefficient (R : ClosedRiemannSurface X)
    (g : SmoothSurfaceMetric R.toRiemannSurface) :
    BeltramiDifferential.BanachSpace R.toRiemannAtlas :=
  (rawMetricMarkedRiemannSurface R g).beltramiCoefficient

/-- Compact Banach packaging changes none of the original tensor coefficients. -/
theorem rawMetricIsothermalBeltramiCoefficient_toTensor (R : ClosedRiemannSurface X)
    (g : SmoothSurfaceMetric R.toRiemannSurface) :
    BeltramiDifferential.toTensor (rawMetricIsothermalBeltramiCoefficient R g) =
      rawMetricIsothermalBeltramiTensor R.toRiemannSurface g := by
  let := R.compactSpace
  change BeltramiDifferential.toTensor
      (BeltramiDifferential.ofTensor (rawMetricMarkedRiemannSurface R g).beltramiTensor) = _
  rw [BeltramiDifferential.toTensor_ofTensor, rawMetricMarkedRiemannSurface_beltramiTensor]

/-- Every actual original chart evaluates the Banach coefficient to the same
literal original metric formula at every valid original point. -/
theorem rawMetricIsothermalBeltramiCoefficient_apply (R : ClosedRiemannSurface X)
    (g : SmoothSurfaceMetric R.toRiemannSurface)
    (e : OriginalComplexChart R.toRiemannSurface) (x : X) (hx : x ∈ e.val.source) :
    (rawMetricIsothermalBeltramiCoefficient R g).val
      ⟨e, ⟨e.val x, e.val.map_source hx⟩⟩ = metricBeltramiInOriginalChart g e x hx := by
  change (BeltramiDifferential.toTensor (rawMetricIsothermalBeltramiCoefficient R g)).coeff
    e ⟨e.val x, e.val.map_source hx⟩ = _
  rw [rawMetricIsothermalBeltramiCoefficient_toTensor]
  exact rawMetricIsothermalBeltramiTensor_coeff R.toRiemannSurface g e x hx

/-- Original compactness and the actual positive marking give one uniform
strict subunit bound; it is not supplied as an extra premise. -/
theorem rawMetricIsothermalBeltramiCoefficient_norm_lt_one (R : ClosedRiemannSurface X)
    (g : SmoothSurfaceMetric R.toRiemannSurface) :
    ‖rawMetricIsothermalBeltramiCoefficient R g‖ < 1 :=
  (rawMetricMarkedRiemannSurface R g).beltramiCoefficient_norm_lt_one

end LowDimensionalTopology.Geometry.Teichmuller
