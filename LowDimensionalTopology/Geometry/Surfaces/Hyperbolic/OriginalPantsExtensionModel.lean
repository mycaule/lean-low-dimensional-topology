module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.PantsNielsenExtension
import all LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.PantsNielsenExtension

/-! The actual hyperbolic model of the same chosen-lift Nielsen extension.
Its group is the exact original lift stabilizer and its cover is the original
whole-disc quotient projection, without a supplied model or normalization. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius Fuchsian

variable {X : Type*} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R) (P : Set X) (z : M.discCover ⁻¹' P)

/-- The original quotient surface has its literal exact-stabilizer model
and quotient atlas; there is no independent uniformization choice. -/
def pantsNielsenExtensionModel :
    HyperbolicSurfaceModel (pantsNielsenExtensionRiemannSurface M P z) where
  group := pantsNielsenStabilizer M P z
  invariant := fun g w hw => M.invariant ⟨g.val, g.property.1⟩ w hw
  discontinuous := restrictMobiusDomain_discontinuous
    (unitDiscMobiusInvariantDomain M.group M.invariant)
    (pantsNielsenStabilizer M P z)
    (mobiusSetStabilizer_le M.group (pantsNielsenLiftCarrier M P z)) M.discontinuous
  no_elliptic := fun g hg hne => M.no_elliptic g hg.1 hne
  homeomorph := Homeomorph.refl _
  analytic := by
    unfold pantsNielsenExtensionRiemannSurface
    exact RiemannAnalyticMap.id _

@[simp]
theorem pantsNielsenExtensionModel_group :
    (pantsNielsenExtensionModel M P z).group = pantsNielsenStabilizer M P z := rfl

/-- The genuine half-plane cover is exactly the prescribed original Cayley
projection into the quotient by the exact original component stabilizer. -/
theorem pantsNielsenExtensionModel_halfPlaneCover (w : ℍ) :
    (pantsNielsenExtensionModel M P z).halfPlaneCover w =
      mobiusDomainProjection (pantsNielsenExtensionDomain M P z)
        (discFiniteHomeomorph.symm (halfPlaneToDisc w)) := rfl

@[simp]
theorem pantsNielsenExtensionModel_discCover (w : extendedUnitDisc) :
    (pantsNielsenExtensionModel M P z).discCover w =
      mobiusDomainProjection (pantsNielsenExtensionDomain M P z) w := rfl

/-- The original kernel identification uses this same actual model's cover. -/
theorem pantsNielsenExtensionModel_kernel_projection
    (hP : IsHyperbolicPairOfPants M P)
    (w : connectedComponentIn (M.discCover ⁻¹' P) z.val) :
    ((pantsNielsenKernelHomeomorph M P z hP)
      ⟨M.discCover w.val, connectedComponentIn_subset (M.discCover ⁻¹' P) z.val w.property⟩).val =
      (pantsNielsenExtensionModel M P z).discCover w.val :=
  pantsNielsenKernelHomeomorph_projection M P z hP w

end LowDimensionalTopology.Geometry.Surfaces
