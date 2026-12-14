/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMatchedPantsAnalyticPieces
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.AnalyticIdentity

/-! The projection square of an actual analytic comparison extends from
the original closed kernel to the entire intrinsic pants extension. The
same maps and projections are retained by analytic continuation. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic

/-- Analytic continuation retains the same global map, the same pants
comparison and the same intrinsic projections on the whole extension. -/
theorem OriginalFNIntrinsicPants.analytic_comparison_projection_of_kernel
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {S : RiemannSurface Y}
    {M : HyperbolicSurfaceModel R} {N : HyperbolicSurfaceModel S}
    {C : Set X} {C' : Set Y}
    {cuffM : Fin 3 → OriginalClosedGeodesic M} {cuffN : Fin 3 → OriginalClosedGeodesic N}
    (D : OriginalFNIntrinsicPants M C cuffM) (E : OriginalFNIntrinsicPants N C' cuffN)
    (G : X → Y) (F : D.Extension → E.Extension)
    (hG : RiemannAnalyticMap R.toRiemannAtlas S.toRiemannAtlas G)
    (hF : RiemannAnalyticMap D.riemannSurface.toRiemannAtlas E.riemannSurface.toRiemannAtlas F)
    (hsquare : ∀ x ∈ D.kernel, G (D.projection x) = E.projection (F x)) :
    ∀ x, G (D.projection x) = E.projection (F x) := by
  let := D.riemannSurface.connectedSpace
  let := S.t2Space
  have hne : D.kernel.Nonempty := by
    let p : C := ⟨M.discCover D.seed.val, D.seed.property⟩
    let x := pantsNielsenKernelHomeomorph M C D.seed D.pants p
    exact ⟨x.val, x.property⟩
  have he := (hG.comp D.projection_analytic).eq_of_eqOn_open
    (E.projection_analytic.comp hF)
    (isOpen_pantsNielsenKernel M C D.seed D.pants) hne hsquare
  exact congrFun he

end LowDimensionalTopology.Geometry.Teichmuller
