module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsExtensionProjection
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.PantsNielsenExtension
import all LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.PantsNielsenExtension

/-!
# The actual open connected region is its selected-lift kernel

The existing selected-lift construction only needs openness and path
connectedness for this identification. Its actual original projection is
retained pointwise; no pants, compactness or boundary data is needed here.
-/

public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius Fuchsian DiscreteGroups.Action

variable {X : Type*} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R) (P : Set X) (s : M.discCover ⁻¹' P)

def openLiftOriginalImageHomeomorph (hconn : IsPathConnected P) :
    P ≃ₜ (⟨pantsNielsenLiftCarrier M P s, pantsNielsenLiftCarrier_subset M P s,
      pantsNielsenLiftCarrier_stable M P s⟩ :
      MobiusStableSubset (unitDiscMobiusInvariantDomain M.group M.invariant)).quotientImage :=
  (M.homeomorph.image P).trans
    (Homeomorph.setCongr (pantsNielsenLiftCarrier_quotientImage M P s hconn).symm)

/-- Openness of the actual kernel only requires openness of the original region. -/
theorem isOpen_openLiftKernel (hP : IsOpen P) : IsOpen (pantsNielsenKernel M P s) :=
  (stabilizerStableSubset (unitDiscMobiusInvariantDomain M.group M.invariant)
    (pantsNielsenLiftCarrier M P s) (pantsNielsenLiftCarrier_subset M P s)).quotientImage_isOpen
      (lift_open M P s hP)

/-- The original open connected region is the same exact-stabilizer kernel,
using the actual quotient homeomorphisms from the existing construction. -/
def openLiftKernelHomeomorph (hP : IsOpen P) (hconn : IsPathConnected P) :
    P ≃ₜ pantsNielsenKernel M P s :=
  (openLiftOriginalImageHomeomorph M P s hconn).trans
    (((originalLift M P s).openQuotientHomeomorph (originalLift_open M P s hP)).symm.trans
      ((liftOrbitHomeomorph M P s).trans
        ((stabilizerStableSubset (unitDiscMobiusInvariantDomain M.group M.invariant)
          (pantsNielsenLiftCarrier M P s) (pantsNielsenLiftCarrier_subset M P s)).openQuotientHomeomorph
            (extensionLift_open M P s hP))))

/-- The same original point and the same lifted point define the identification. -/
theorem openLiftKernelHomeomorph_projection (hP : IsOpen P) (hconn : IsPathConnected P)
    (u : connectedComponentIn (M.discCover ⁻¹' P) s.val) :
    ((openLiftKernelHomeomorph M P s hP hconn)
      ⟨M.discCover u.val, connectedComponentIn_subset (M.discCover ⁻¹' P) s.val u.property⟩).val =
        (pantsNielsenExtensionModel M P s).discCover u.val := by
  let S₀ := originalLift M P s
  let S₁ := stabilizerStableSubset (unitDiscMobiusInvariantDomain M.group M.invariant)
    (pantsNielsenLiftCarrier M P s) (pantsNielsenLiftCarrier_subset M P s)
  let v : pantsNielsenLiftCarrier M P s := ⟨u.val.val, ⟨u.val, u.property, rfl⟩⟩
  let p : P := ⟨M.discCover u.val,
    connectedComponentIn_subset (M.discCover ⁻¹' P) s.val u.property⟩
  let q₀ := S₀.openQuotientHomeomorph (originalLift_open M P s hP)
  let q₁ := S₁.openQuotientHomeomorph (extensionLift_open M P s hP)
  have hOld : openLiftOriginalImageHomeomorph M P s hconn p = q₀ (Quotient.mk _ v) := by
    apply Subtype.ext
    exact M.homeomorph.apply_symm_apply _
  have hcancel : q₀.symm (openLiftOriginalImageHomeomorph M P s hconn p) = Quotient.mk _ v :=
    q₀.symm_apply_eq.mpr hOld
  let F : S₀.Quotient → PantsNielsenExtension M P s :=
    fun t => (q₁ (liftOrbitHomeomorph M P s t)).val
  have hFirst : ((openLiftKernelHomeomorph M P s hP hconn) p).val = F (Quotient.mk _ v) :=
    congrArg F hcancel
  exact hFirst.trans (congrArg Subtype.val (S₁.openQuotientHomeomorph_apply_mk
    (extensionLift_open M P s hP) v))

/-- Projection back into the unchanged ambient surface is the original inclusion. -/
theorem openLiftKernelHomeomorph_original_projection (hP : IsOpen P)
    (hconn : IsPathConnected P) (p : P) :
    pantsNielsenExtensionProjection M P s (openLiftKernelHomeomorph M P s hP hconn p).val = p.val := by
  have hp : p.val ∈ M.discCover '' connectedComponentIn (M.discCover ⁻¹' P) s.val := by
    rw [discCover_component_image M P hconn s]
    exact p.property
  obtain ⟨u, hu, hup⟩ := hp
  have he : (⟨M.discCover u, connectedComponentIn_subset (M.discCover ⁻¹' P) s.val hu⟩ : P) = p := Subtype.ext hup
  rw [← he, openLiftKernelHomeomorph_projection M P s hP hconn ⟨u, hu⟩,
    pantsNielsenExtensionProjection_discCover]

end LowDimensionalTopology.Geometry.Surfaces
