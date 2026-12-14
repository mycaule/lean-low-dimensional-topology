module

public import LowDimensionalTopology.Geometry.Teichmuller.FrickeRemainderScaling

/-! A uniform additive constant in a homogeneous coordinate error vanishes
on every actual Fricke remainder ray under the common scaling at infinity. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g)
    {e : X ≃ₜ PolygonQuotient g}
    (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R (Nat.lt_of_succ_le hg) e)
    (hAlt : ∀ m : MarkedRiemannSurface.{0, 0} R,
      Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA m))

theorem fricke_remainder_abs_coordinate_error
    (a₀ : EssentialSimpleFreeClass X) (f : NonzeroNonnegativeSpectrum X)
    (hf : projectivizeNonnegativeSpectrum f ∈
      frickeMarkedLengthSpectrumProjectiveClosure R hg hR hA hAlt a₀ \
        range (frickeProjectiveMarkedLengthSpectrum R hg hR hA hAlt a₀))
    (a b c : EssentialSimpleFreeClass X) (u v C : ℝ)
    (hbound : ∀ t : nativeFrickeImage hA,
      |(frickeMarkedLengthSpectrum R hg hR hA hAlt t a : ℝ) -
          u * (frickeMarkedLengthSpectrum R hg hR hA hAlt t b : ℝ)| ≤
        (frickeMarkedLengthSpectrum R hg hR hA hAlt t c : ℝ) +
          v * (frickeMarkedLengthSpectrum R hg hR hA hAlt t b : ℝ) + C) :
    |(f.val a : ℝ) - u * (f.val b : ℝ)| ≤ (f.val c : ℝ) + v * (f.val b : ℝ) := by
  obtain ⟨l, hn, hzero, ht⟩ := exists_fricke_remainder_scaled_limit R hg hR hA hAlt a₀ f hf
  let : l.NeBot := hn
  let L := frickeMarkedLengthSpectrum R hg hR hA hAlt
  have hscaled (z : Ioi (0 : ℝ) × nativeFrickeImage hA) :
      |z.1.val * (L z.2 a : ℝ) - u * (z.1.val * (L z.2 b : ℝ))| ≤
        z.1.val * (L z.2 c : ℝ) + v * (z.1.val * (L z.2 b : ℝ)) + C * z.1.val := by
    calc
      _ = z.1.val * |(L z.2 a : ℝ) - u * (L z.2 b : ℝ)| := by
        have he : z.1.val * (L z.2 a : ℝ) - u * (z.1.val * (L z.2 b : ℝ)) =
            z.1.val * ((L z.2 a : ℝ) - u * (L z.2 b : ℝ)) := by ring
        rw [he, abs_mul, abs_of_pos z.1.property]
      _ ≤ z.1.val * ((L z.2 c : ℝ) + v * (L z.2 b : ℝ) + C) :=
        mul_le_mul_of_nonneg_left (hbound z.2) z.1.property.le
      _ = _ := by ring
  have hl := ((ht a).sub ((ht b).const_mul u)).abs
  have hr := ((ht c).add ((ht b).const_mul v)).add (hzero.const_mul C)
  have hh := le_of_tendsto_of_tendsto hl hr (Eventually.of_forall hscaled)
  simpa only [mul_zero, add_zero] using hh

end LowDimensionalTopology.Geometry.Teichmuller
