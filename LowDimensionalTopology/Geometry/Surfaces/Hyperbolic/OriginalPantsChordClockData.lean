/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsSimpleChordClocks

/-! Concrete clock data on any given actual simple chord's two original
boundary lines. The ordinary six feet and the actual comparison are retained. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Fuchsian

variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
  {M : HyperbolicSurfaceModel R} {P : Set X} {z : M.discCover ⁻¹' P}

/-- The precise output for one given original chord: actual annular six feet,
both unchanged original boundary lines, projected ordinary seam-foot zeros,
and the exact signed two-cuff or returning-cuff formula. -/
structure OriginalPantsChordClockData
    (T : OriginalPantsAnnularClockLift M P z) (A B : HalfPlaneLine) where
  K12 : HalfPlaneLine
  K23 : HalfPlaneLine
  K31 : HalfPlaneLine
  p12 : ℍ
  p21 : ℍ
  p23 : ℍ
  p32 : ℍ
  p31 : ℍ
  p13 : ℍ
  h12 : (annularPairReflectionMirrors T.E T.r T.x (zero_lt_one.trans T.hE) T.hr 0).OrthogonalAt K12 p12
  h21 : (annularPairReflectionMirrors T.E T.r T.x (zero_lt_one.trans T.hE) T.hr 1).OrthogonalAt K12 p21
  h23 : (annularPairReflectionMirrors T.E T.r T.x (zero_lt_one.trans T.hE) T.hr 1).OrthogonalAt K23 p23
  h32 : (annularPairReflectionMirrors T.E T.r T.x (zero_lt_one.trans T.hE) T.hr 2).OrthogonalAt K23 p32
  h31 : (annularPairReflectionMirrors T.E T.r T.x (zero_lt_one.trans T.hE) T.hr 2).OrthogonalAt K31 p31
  h13 : (annularPairReflectionMirrors T.E T.r T.x (zero_lt_one.trans T.hE) T.hr 0).OrthogonalAt K31 p13
  i : Fin 3
  j : Fin 3
  k : Fin 3
  α : ℝ → ℍ
  β : ℝ → ℍ
  α_geodesic : IsHGeodesicParam α
  β_geodesic : IsHGeodesicParam β
  α_range : range α = A.carrier
  β_range : range β = B.carrier
  α_foot : ∃ l : Fin 6, M.halfPlaneCover (α 0) =
    T.project (T.model.halfPlaneCover (![p12,p21,p23,p32,p31,p13] l))
  β_foot : ∃ l : Fin 6, M.halfPlaneCover (β 0) =
    T.project (T.model.halfPlaneCover (![p12,p21,p23,p32,p31,p13] l))
  formula :
    let H := annularHalfCuffLength T.E T.r T.x T.hE T.hr
    (∀ u v : ℝ, Real.cosh (dist (α u) (β v)) = Real.cosh (u - v) +
      pantsSeamCoefficient (H i) (H j) (H k) * Real.cosh u * Real.cosh v) ∨
    (∀ u v : ℝ, Real.cosh (dist (α u) (β v)) = Real.cosh (u - v) +
      2 * pantsReturnProfile (H i) (H j) (H k) u * pantsReturnProfile (H i) (H j) (H k) v)

/-- Every actual pants and prescribed original half-plane component has
these concrete signed clocks on the two specified original boundary lines. -/
theorem originalPants_exists_chord_clock_data (M : HyperbolicSurfaceModel R) (P : Set X)
    (hP : IsHyperbolicPairOfPants M P) (u : ℍ) (hu : M.halfPlaneCover u ∈ P)
    (A B L : HalfPlaneLine)
    (hs : ∀ D : Matrix.SpecialLinearGroup (Fin 2) ℝ,
      (∀ w : ℍ, M.halfPlaneCover (D • w) = M.halfPlaneCover w) →
      Disjoint L.carrier ((D • · : ℍ → ℍ) '' L.carrier) ∨
        (D • · : ℍ → ℍ) '' L.carrier = L.carrier)
    (hA : A.carrier ⊆ frontier (connectedComponentIn (M.halfPlaneCover ⁻¹' P) u))
    (hB : B.carrier ⊆ frontier (connectedComponentIn (M.halfPlaneCover ⁻¹' P) u))
    (hd : Disjoint A.carrier B.carrier) (x y : ℍ)
    (hx : x ∈ A.carrier) (hy : y ∈ B.carrier) (hxL : x ∈ L.carrier) (hyL : y ∈ L.carrier) :
    ∃ (T : OriginalPantsAnnularClockLift M P (originalPantsHalfPlaneSeed M P u hu))
      (_D : OriginalPantsChordClockData T A B),
      T.lift '' T.nativeRegion = connectedComponentIn (M.halfPlaneCover ⁻¹' P) u := by
  obtain ⟨T, hT⟩ := originalPants_exists_annular_chamber_lift M P hP u hu
  obtain ⟨K12, K23, K31, p12, p21, p23, p32, p31, p13, h12, h21, h23, h32, h31, h13⟩ :=
    annularPairReflectionMirrors_exists_sixFeet T.E T.r T.x T.hE T.hr T.hin T.hout
  have hseed : (cayleyHomeomorph.trans discFiniteHomeomorph.symm).symm
      (originalPantsHalfPlaneSeed M P u hu).val = u :=
    (cayleyHomeomorph.trans discFiniteHomeomorph.symm).symm_apply_apply u
  have hA' : A.carrier ⊆ frontier (connectedComponentIn (M.halfPlaneCover ⁻¹' P)
      ((cayleyHomeomorph.trans discFiniteHomeomorph.symm).symm (originalPantsHalfPlaneSeed M P u hu).val)) := by
    rw [hseed]
    exact hA
  have hB' : B.carrier ⊆ frontier (connectedComponentIn (M.halfPlaneCover ⁻¹' P)
      ((cayleyHomeomorph.trans discFiniteHomeomorph.symm).symm (originalPantsHalfPlaneSeed M P u hu).val)) := by
    rw [hseed]
    exact hB
  obtain ⟨i, j, k, α, β, hα, hβ, hαr, hβr, hαf, hβf, hform⟩ :=
    T.simple_chord_clocks K12 K23 K31 p12 p21 p23 p32 p31 p13 h12 h21 h23 h32 h31 h13
      A B L hs hA' hB' hd x y hx hy hxL hyL
  let D : OriginalPantsChordClockData T A B :=
    ⟨K12, K23, K31, p12, p21, p23, p32, p31, p13, h12, h21, h23, h32, h31, h13,
      i, j, k, α, β, hα, hβ, hαr, hβr, hαf, hβf, hform⟩
  exact ⟨T, D, hT⟩

/-- The simplicity condition above follows directly from an actual original
simple closed geodesic and its given complete lift. -/
theorem originalPants_exists_simple_geodesic_chord_clock_data
    (M : HyperbolicSurfaceModel R) (P : Set X) (hP : IsHyperbolicPairOfPants M P)
    (u : ℍ) (hu : M.halfPlaneCover u ∈ P) (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (A B L : HalfPlaneLine) (hL : M.halfPlaneCover '' L.carrier ⊆ range q.curve)
    (hA : A.carrier ⊆ frontier (connectedComponentIn (M.halfPlaneCover ⁻¹' P) u))
    (hB : B.carrier ⊆ frontier (connectedComponentIn (M.halfPlaneCover ⁻¹' P) u))
    (hd : Disjoint A.carrier B.carrier) (x y : ℍ)
    (hx : x ∈ A.carrier) (hy : y ∈ B.carrier) (hxL : x ∈ L.carrier) (hyL : y ∈ L.carrier) :
    ∃ (T : OriginalPantsAnnularClockLift M P (originalPantsHalfPlaneSeed M P u hu))
      (_D : OriginalPantsChordClockData T A B),
      T.lift '' T.nativeRegion = connectedComponentIn (M.halfPlaneCover ⁻¹' P) u := by
  exact originalPants_exists_chord_clock_data M P hP u hu A B L
    (fun D hD => q.complete_lift_line_deck_simple hq L hL D hD)
    hA hB hd x y hx hy hxL hyL

end LowDimensionalTopology.Geometry.Surfaces
