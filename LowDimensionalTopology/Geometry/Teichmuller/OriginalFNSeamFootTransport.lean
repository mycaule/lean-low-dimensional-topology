module

public import LowDimensionalTopology.Statements.Teichmuller.OriginalFNTwistPhaseAnalytic

/-!
# The actual projected seam foot under the same marked transport

The supplied map between the original closed Nielsen kernels is retained.
The only additional seam input identifies the specified source seam start
with the specified target seam start at the same intrinsic label. The
existing projection square then identifies the actual global cuff feet.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set
open scoped unitInterval

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces

/-- The projection square for the actual closed-kernel map transports the
same labelled foot when it transports the actual specified seam start. -/
theorem OriginalFNMarkedTransport.foot_eq_of_seamStart
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X} {g : ℕ}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    {D₀ : OriginalFNRealization M inc} {m : MarkedRiemannSurface.{0, 0} R}
    {N : HyperbolicSurfaceModel m.surface.toRiemannSurface}
    {D : OriginalFNRealization N inc}
    (H : OriginalFNMarkedTransport D₀ m D)
    (J : X ≃ₜ m.carrier) (hmap : H.map = J)
    (s : Fin (3 * g - 3) × Fin 2)
    (hstart : H.closureMap (inc.copy s).1
        ⟨(D₀.seam s).curve 0, D₀.seam_closed s (mem_range_self (0 : I))⟩ =
      ⟨(D.seam s).curve 0, D.seam_closed s (mem_range_self (0 : I))⟩) :
    (D.foot s).val = J (D₀.foot s).val := by
  have h := H.closure_projection (inc.copy s).1
    ⟨(D₀.seam s).curve 0, D₀.seam_closed s (mem_range_self (0 : I))⟩
  rw [hstart] at h
  simpa only [OriginalFNRealization.foot, hmap] using h

end LowDimensionalTopology.Geometry.Teichmuller
