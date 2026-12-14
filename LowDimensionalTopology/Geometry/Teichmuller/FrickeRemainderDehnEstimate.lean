module

public import LowDimensionalTopology.Geometry.Teichmuller.FrickeRemainderLinearErrorTransfer
public import LowDimensionalTopology.Geometry.Surfaces.MarkedQuantitativeDehnLength
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ZeroIntersectionDehnFixed

/-! Every actual Fricke remainder representative obeys the quantitative
Dehn estimate with its original geometric intersection multiplicity. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped unitInterval

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g)
    {e : X ≃ₜ PolygonQuotient g}
    (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R (Nat.lt_of_succ_le hg) e)
    (hAlt : ∀ m : MarkedRiemannSurface.{0, 0} R,
      Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA m))
    (hGeom : Unproved.Surfaces.ClosedCurveIntersectionGeometry R hg hR)

local notation "ι" => geometricIntersectionNumber R hg hR hGeom
local notation "L" => frickeMarkedLengthSpectrum R hg hR hA hAlt

set_option backward.isDefEq.respectTransparency false in
theorem fricke_remainder_dehn_pow_error_of_intersection_pos
    (a₀ : EssentialSimpleFreeClass X) (f : NonzeroNonnegativeSpectrum X)
    (hf : projectivizeNonnegativeSpectrum f ∈
      frickeMarkedLengthSpectrumProjectiveClosure R hg hR hA hAlt a₀ \
        range (frickeProjectiveMarkedLengthSpectrum R hg hR hA hAlt a₀))
    (c d : EssentialSimpleCircle X) (hi : 0 < ι c.freeClass d.freeClass)
    (A : Circle × I → X) (he : Topology.IsClosedEmbedding A)
    (ho : IsOpen (A '' {p : Circle × I | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}))
    (a : I) (ha : 0 < (a : ℝ) ∧ (a : ℝ) < 1)
    (hcore : range (fun z => A (z, a)) = range c.val) {k : ℕ} (hk : 0 < k) :
    let T := (dehnAmbientHomeomorph A he ho) ^ k
    (|(f.val (essentialSimpleFreeClassEquiv T d.freeClass) : ℝ) -
        (k : ℝ) * (ι c.freeClass d.freeClass : ℝ) * (f.val c.freeClass : ℝ)| ≤
      (f.val d.freeClass : ℝ) + 2 * (ι c.freeClass d.freeClass : ℝ) * (f.val c.freeClass : ℝ)) ∧
    (|(f.val (essentialSimpleFreeClassEquiv T.symm d.freeClass) : ℝ) -
        (k : ℝ) * (ι c.freeClass d.freeClass : ℝ) * (f.val c.freeClass : ℝ)| ≤
      (f.val d.freeClass : ℝ) + 2 * (ι c.freeClass d.freeClass : ℝ) * (f.val c.freeClass : ℝ)) := by
  let := nativeFrickeTopology hA
  let T := (dehnAmbientHomeomorph A he ho) ^ k
  let n : ℝ := ι c.freeClass d.freeClass
  have hbound (t : nativeFrickeImage hA) :=
    markedLengthSpectrum_dehn_pow_length_error_of_intersection_pos R hg hR hGeom c d hi
      A he ho a ha hcore hk ((nativeFrickeHomeomorph hA hAlt).symm t)
  have hforward := fricke_remainder_abs_coordinate_error R hg hR hA hAlt a₀ f hf
    (essentialSimpleFreeClassEquiv T d.freeClass) c.freeClass d.freeClass ((k : ℝ) * n) (2 * n) (4 * n) (by
      intro t
      have h := (hbound t).1
      change |(L t (essentialSimpleFreeClassEquiv T d.freeClass) : ℝ) -
          (k : ℝ) * n * (L t c.freeClass : ℝ)| ≤
        (L t d.freeClass : ℝ) + n * (2 * (L t c.freeClass : ℝ) + 4) at h
      convert h using 1; ring)
  have hbackward := fricke_remainder_abs_coordinate_error R hg hR hA hAlt a₀ f hf
    (essentialSimpleFreeClassEquiv T.symm d.freeClass) c.freeClass d.freeClass ((k : ℝ) * n) (2 * n) (4 * n) (by
      intro t
      have h := (hbound t).2
      change |(L t (essentialSimpleFreeClassEquiv T.symm d.freeClass) : ℝ) -
          (k : ℝ) * n * (L t c.freeClass : ℝ)| ≤
        (L t d.freeClass : ℝ) + n * (2 * (L t c.freeClass : ℝ) + 4) at h
      convert h using 1; ring)
  exact ⟨by simpa only [n, mul_assoc] using hforward,
    by simpa only [n, mul_assoc] using hbackward⟩

set_option backward.isDefEq.respectTransparency false in
theorem fricke_remainder_dehn_pow_error
    (a₀ : EssentialSimpleFreeClass X) (f : NonzeroNonnegativeSpectrum X)
    (hf : projectivizeNonnegativeSpectrum f ∈
      frickeMarkedLengthSpectrumProjectiveClosure R hg hR hA hAlt a₀ \
        range (frickeProjectiveMarkedLengthSpectrum R hg hR hA hAlt a₀))
    (c : EssentialSimpleCircle X)
    (A : Circle × I → X) (he : Topology.IsClosedEmbedding A)
    (ho : IsOpen (A '' {p : Circle × I | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}))
    (a : I) (ha : 0 < (a : ℝ) ∧ (a : ℝ) < 1)
    (hcore : range (fun z => A (z, a)) = range c.val)
    (b : EssentialSimpleFreeClass X) (k : ℕ) :
    let T := (dehnAmbientHomeomorph A he ho) ^ k
    (|(f.val (essentialSimpleFreeClassEquiv T b) : ℝ) -
        (k : ℝ) * (ι c.freeClass b : ℝ) * (f.val c.freeClass : ℝ)| ≤
      (f.val b : ℝ) + 2 * (ι c.freeClass b : ℝ) * (f.val c.freeClass : ℝ)) ∧
    (|(f.val (essentialSimpleFreeClassEquiv T.symm b) : ℝ) -
        (k : ℝ) * (ι c.freeClass b : ℝ) * (f.val c.freeClass : ℝ)| ≤
      (f.val b : ℝ) + 2 * (ι c.freeClass b : ℝ) * (f.val c.freeClass : ℝ)) := by
  by_cases hi : ι c.freeClass b = 0
  · have hfixed := zeroIntersectionDehnClassesFixed R hg hR hGeom c A he ho a ha hcore b hi k
    have hinverse : essentialSimpleFreeClassEquiv ((dehnAmbientHomeomorph A he ho) ^ k).symm b = b := by
      change (essentialSimpleFreeClassEquiv ((dehnAmbientHomeomorph A he ho) ^ k)).symm b = b
      exact (essentialSimpleFreeClassEquiv _).symm_apply_eq.mpr hfixed.symm
    dsimp only
    rw [hfixed, hinverse, hi]
    simp only [Nat.cast_zero, mul_zero, zero_mul, sub_zero, add_zero,
      abs_of_nonneg (NNReal.coe_nonneg _), le_refl, and_self]
  · obtain ⟨d, rfl⟩ := Quotient.exists_rep b
    have hip : 0 < ι c.freeClass d.freeClass := Nat.pos_of_ne_zero hi
    by_cases hk : k = 0
    · subst k
      dsimp only
      have hm : 0 ≤ 2 * (ι c.freeClass d.freeClass : ℝ) * (f.val c.freeClass : ℝ) := by positivity
      have hb : (f.val d.freeClass : ℝ) ≤
          (f.val d.freeClass : ℝ) + 2 * (ι c.freeClass d.freeClass : ℝ) * (f.val c.freeClass : ℝ) :=
        le_add_of_nonneg_right hm
      simpa only [pow_zero, show (1 : X ≃ₜ X) = Homeomorph.refl X from rfl,
        show (Homeomorph.refl X).symm = Homeomorph.refl X from rfl,
        Nat.cast_zero, zero_mul, sub_zero, essentialSimpleFreeClassEquiv_refl_apply,
        abs_of_nonneg (NNReal.coe_nonneg _), EssentialSimpleCircle.freeClass] using And.intro hb hb
    · exact fricke_remainder_dehn_pow_error_of_intersection_pos R hg hR hA hAlt hGeom
        a₀ f hf c d hip A he ho a ha hcore (Nat.pos_of_ne_zero hk)

end LowDimensionalTopology.Geometry.Teichmuller
