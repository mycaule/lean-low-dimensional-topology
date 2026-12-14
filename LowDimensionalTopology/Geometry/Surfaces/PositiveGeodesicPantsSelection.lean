module

public import LowDimensionalTopology.Geometry.Surfaces.FinitePositiveTwistSelection
public import LowDimensionalTopology.Geometry.Surfaces.FiniteSpectrumMinSlice
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNReferenceExistence
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedDecompositionExistence

/-! Positive smooth twist selection followed by simultaneous geodesic
straightening gives actual positive pants systems on the original closed
surface. The three twist inputs remain explicit theorem parameters. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- A genuine positive smooth automorphism moves the reference cuffs to
positive classes, whose actual geodesic representatives remain a complete
original decomposing system in the same original hyperbolic model. -/
theorem OriginalFNRealization.exists_positive_geodesic_cuffs_of_twist_data
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g)
    (hGeom : Unproved.Surfaces.ClosedCurveIntersectionGeometry R hg hR)
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (D₀ : OriginalFNRealization M inc)
    (f : NonzeroNonnegativeSpectrum X)
    (hpartner : HasPositiveCrossingPartners R hg hR hGeom f)
    (hfixed : ZeroIntersectionDehnClassesFixed R hg hR hGeom)
    (hgrowth : PositiveBoundaryDehnGrowth R hg hR hGeom f) :
    ∃ (φ : OrientedSurfaceAut R)
      (K L : Fin (3 * g - 3) → EssentialSimpleCircle X),
      (∀ j, range (K j).val = range (D₀.cuff j).curve) ∧
      Function.Injective (fun j => range (L j).val) ∧
      IsGeodesicDecomposingSystem M (range (fun j => range (L j).val)) ∧
      ∀ j, (L j).freeClass = essentialSimpleFreeClassEquiv φ.toHomeomorph (K j).freeClass ∧
        0 < (f.val (L j).freeClass : ℝ) := by
  classical
  let := R.compactSpace
  let := R.t2Space
  choose K hKtrace hKfree using fun j => (D₀.cuff j).exists_essentialSimpleCircle (D₀.simple j)
  obtain ⟨φ, hφ⟩ := exists_oriented_smooth_making_finite_circles_positive R hg hR hGeom f
    hpartner hfixed hgrowth K
  let m := originalFNSelfMarkedSurface R φ.smooth φ.orientation_preserving
  let := m.surface.compactSpace
  let := m.surface.t2Space
  obtain ⟨q, hqsimple, hqdistinct, hqdecomp, hqfree⟩ :=
    D₀.exists_marked_decomposing_cuffs (Nat.lt_of_succ_le hg) hR m M
  choose L hLtrace hLfree using fun j => (q j).exists_essentialSimpleCircle (hqsimple j)
  have hdistinct : Function.Injective (fun j => range (L j).val) := by
    intro i j hij
    apply hqdistinct
    simpa only [hLtrace] using hij
  have hdecomp : IsGeodesicDecomposingSystem M (range (fun j => range (L j).val)) := by
    simpa only [hLtrace] using hqdecomp
  refine ⟨φ, K, L, hKtrace, hdistinct, hdecomp, ?_⟩
  intro j
  have hf : LiZhongQC.FreelyHomotopic
      (circleRepresentativeLoop ((K j).mapHomeomorph φ.toHomeomorph).val) (q j).toLoop :=
    LiZhongQC.s30b_fh_trans (LiZhongQC.s30b_fh_map φ.toHomeomorph.continuous (hKfree j)) (hqfree j)
  have hclass : (L j).freeClass = ((K j).mapHomeomorph φ.toHomeomorph).freeClass :=
    ((L j).freeClass_eq_iff _).mpr (Or.inl ((circleRepresentativeLoop_freelyHomotopic_iff _ _).mp
      (LiZhongQC.s30b_fh_trans (hLfree j) (LiZhongQC.s30b_fh_symm hf))))
  exact ⟨hclass, hclass.symm ▸ hφ j⟩

end LowDimensionalTopology.Geometry.Teichmuller

namespace LowDimensionalTopology.Geometry.Surfaces
open Teichmuller

/-- The three separate twist inputs suffice for an actual positive
geodesic pants system on the unchanged original closed surface. -/
theorem exists_positive_geodesic_pants_of_twist_data
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g)
    (hGeom : Unproved.Surfaces.ClosedCurveIntersectionGeometry R hg hR)
    (f : NonzeroNonnegativeSpectrum X)
    (hpartner : HasPositiveCrossingPartners R hg hR hGeom f)
    (hfixed : ZeroIntersectionDehnClassesFixed R hg hR hGeom)
    (hgrowth : PositiveBoundaryDehnGrowth R hg hR hGeom f) :
    ∃ L : Fin (3 * g - 3) → EssentialSimpleCircle X,
      Function.Injective (fun j => range (L j).val) ∧
      IsGeodesicDecomposingSystem (R.hyperbolicOfGenusGeTwo hg hR).model
        (range (fun j => range (L j).val)) ∧
      ∀ j, 0 < (f.val (L j).freeClass : ℝ) := by
  obtain ⟨inc, ⟨D₀⟩⟩ := exists_original_fn_realization R hg hR (R.hyperbolicOfGenusGeTwo hg hR).model
  obtain ⟨φ, K, L, _hK, hL, hdecomp, hclass⟩ :=
    D₀.exists_positive_geodesic_cuffs_of_twist_data hg hR hGeom f hpartner hfixed hgrowth
  exact ⟨L, hL, hdecomp, fun j => (hclass j).2⟩

/-- Under the explicit twist inputs, positive actual geodesic pants
domains cover the entire original projective intersection boundary. -/
theorem originalThurstonBoundary_positive_pants_cover_of_twist_data
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g)
    (hGeom : Unproved.Surfaces.ClosedCurveIntersectionGeometry R hg hR)
    (hpartner : ∀ f : NonzeroNonnegativeSpectrum X,
      projectivizeNonnegativeSpectrum f ∈ originalThurstonBoundary R hg hR hGeom →
      HasPositiveCrossingPartners R hg hR hGeom f)
    (hfixed : ZeroIntersectionDehnClassesFixed R hg hR hGeom)
    (hgrowth : ∀ f : NonzeroNonnegativeSpectrum X,
      projectivizeNonnegativeSpectrum f ∈ originalThurstonBoundary R hg hR hGeom →
      PositiveBoundaryDehnGrowth R hg hR hGeom f)
    (w : ProjectiveNonnegativeSpectrum X) (hw : w ∈ originalThurstonBoundary R hg hR hGeom) :
    ∃ L : Fin (3 * g - 3) → EssentialSimpleCircle X,
      Function.Injective (fun j => range (L j).val) ∧
      IsGeodesicDecomposingSystem (R.hyperbolicOfGenusGeTwo hg hR).model
        (range (fun j => range (L j).val)) ∧
      w ∈ finiteSpectrumProjectiveDomain Finset.univ (fun j => (L j).freeClass) := by
  classical
  obtain ⟨f, rfl⟩ := Quotient.exists_rep w
  obtain ⟨L, hL, hdecomp, hpos⟩ := exists_positive_geodesic_pants_of_twist_data
    R hg hR hGeom f (hpartner f hw) hfixed (hgrowth f hw)
  exact ⟨L, hL, hdecomp, f, (fun j _ => hpos j), rfl⟩

end LowDimensionalTopology.Geometry.Surfaces
