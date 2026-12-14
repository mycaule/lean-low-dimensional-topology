module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsKernelCompactness
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.PantsNielsenExtension
import all LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.PantsNielsenExtension
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsNielsenRecognition
public import LowDimensionalTopology.Geometry.Fuchsian.Nielsen.GeodesicFrontier
public import Mathlib.GroupTheory.Finiteness

/-! The actual kernel in its unchanged exact-stabilizer extension is itself a
hyperbolic pair of pants in the original definition. In particular its intrinsic
frontier carries actual simple, full-period original geodesics. No signature,
boundary count, or prescribed normalization is supplied. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius Fuchsian

variable {X : Type*} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R) (P : Set X) (z : M.discCover ⁻¹' P)

/-- Finite generation belongs to the exact original chosen-lift stabilizer. -/
theorem pantsNielsenStabilizer_finitelyGenerated (hP : IsHyperbolicPairOfPants M P) :
    (pantsNielsenStabilizer M P z).FG := by
  exact (Group.fg_iff_subgroup_fg _).mp
    (Group.fg_of_surjective (f := (pantsNielsenStabilizerFreeGroupEquiv M P hP z).toMonoidHom)
      (pantsNielsenStabilizerFreeGroupEquiv M P hP z).surjective)

/-- The literal same kernel is the projected core of its own actual group. -/
theorem pantsOriginalKernel_eq_openCore (hP : IsHyperbolicPairOfPants M P) :
    pantsNielsenKernel M P z =
      threeBoundaryOpenCore (originalHyperbolicDiscGroup (pantsNielsenExtensionModel M P z))
        (pantsNielsenStabilizer_nonElementary M P z hP) :=
  pantsOriginalKernel_eq_projected_nielsenCore M P z hP

/-- Intrinsic frontier components have actual simple geodesics of this same
extension. The original ambient projection is not asserted to separate copies. -/
theorem pantsOriginalKernel_geodesicFrontier (hP : IsHyperbolicPairOfPants M P) :
    ∀ x ∈ frontier (pantsNielsenKernel M P z),
      ∃ q : OriginalClosedGeodesic (pantsNielsenExtensionModel M P z),
        Function.Injective
          (q.periodic.lift : AddCircle (1 : ℝ) → PantsNielsenExtension M P z) ∧
        range q.curve = connectedComponentIn (frontier (pantsNielsenKernel M P z)) x := by
  rw [pantsOriginalKernel_eq_openCore M P z hP]
  exact finitelyGenerated_openCore_geodesicFrontier
    (originalHyperbolicDiscGroup (pantsNielsenExtensionModel M P z))
    (pantsNielsenExtensionModel M P z).no_elliptic
    (pantsNielsenStabilizer_nonElementary M P z hP)
    (pantsNielsenStabilizer_finitelyGenerated M P z hP)

/-- The chosen original kernel, with its intrinsic boundary copies retained,
satisfies the complete original hyperbolic pair-of-pants definition. -/
theorem pantsOriginalKernel_isHyperbolicPairOfPants (hP : IsHyperbolicPairOfPants M P) :
    IsHyperbolicPairOfPants (pantsNielsenExtensionModel M P z) (pantsNielsenKernel M P z) := by
  refine ⟨isOpen_pantsNielsenKernel M P z hP, pantsOriginalKernel_closure_isCompact M P z hP,
    ?_, pantsOriginalKernel_geodesicFrontier M P z hP⟩
  exact ⟨(pantsNielsenKernelHomeomorph M P z hP).symm.trans hP.2.2.1.some⟩

end LowDimensionalTopology.Geometry.Surfaces
