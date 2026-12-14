/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularDisjointClassLengths
public import LowDimensionalTopology.Geometry.Teichmuller.FrickeGeodesicLengthWordCovers
public import LowDimensionalTopology.Geometry.Teichmuller.NormalizedLiftDeckActions

/-! The actual uniformizing deck periods on the raw target compute the native marked lengths. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter Metric
open scoped ENNReal NNReal
namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces Surfaces.HandlePresentation Hyperbolic Fuchsian MeasureTheory
open scoped UpperHalfPlane MatrixGroups
open AngularTwist
local notation "Deck" => SL(2, ℝ)

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
variable {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)

set_option backward.isDefEq.respectTransparency false in
/-- A single smooth marking realizes the actual QC class and the lengths of every
essential source loop, using the deck action of the given normalized lift. -/
theorem exists_native_marking_deck_lengths {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p) :
    let := R.toRiemannAtlas.toChartedSpace
    ∀ (m : LiZhongQC.MarkedRS X) (F : ℍ ≃ₜ ℍ),
      LiZhongQC.IsUniformization (LiZhongQC.s27u_conjGroup Γ F)
        (LiZhongQC.s27u_proj p m.marking F) →
      ∃ n : MarkedRiemannSurface.{0, 0} R,
        Quot.mk (LiZhongQC.MarkedRS.Equiv (S₀ := X)) m =
          TeichmullerSpace.toSource R (TeichmullerSpace.mk n) ∧
        ∀ b : LiZhongQC.Loop X, ¬ IsNullHomotopicLoop b →
          ∀ D ∈ Γ, LiZhongQC.Covers p D b →
            ∃ E : Deck, (∀ z : ℍ, F (D • z) = E • F z) ∧
              markedGeodesicLength R (Nat.succ_le_of_lt hg) hgenus b (TeichmullerSpace.mk n) =
                LiZhongQC.translationLength E := by
  let := R.toRiemannAtlas.toChartedSpace
  dsimp only
  intro m F hU
  obtain ⟨f, hf, hhom, hsame⟩ := exists_same_target_native_marking R hg hgenus m
  let n := MarkedRiemannSurface.ofSourceRepresentative (R := R) m f hf
  refine ⟨n, hsame.symm, ?_⟩
  intro b hb D hD hcov
  let p' := LiZhongQC.s27u_proj p m.marking F
  have hlift : LiZhongQC.IsLift p p' m.marking F := by
    intro z
    simp [p', LiZhongQC.s27u_proj]
  obtain ⟨E, he, heq⟩ := LiZhongQC.h23l_deck hp hU hlift hD
  refine ⟨E, heq, ?_⟩
  let c : LiZhongQC.Loop n.carrier := ⟨m.marking b.1, b.2.map m.marking.continuous⟩
  have hc : LiZhongQC.Covers p' E c := by
    obtain ⟨u, hu, hproj, hu1⟩ := hcov
    refine ⟨F ∘ u, F.continuous.comp_continuousOn hu, ?_, ?_⟩
    · intro t ht
      change p' (F (u t)) = _
      rw [hlift, hproj t ht]
      rfl
    · simp only [Function.comp_apply, hu1, heq]
  obtain ⟨N, hN⟩ := exists_hyperbolicSurfaceModel_of_uniformization
    m.X.toNative.toRiemannSurface (NormalizedCoefficientTransport.source_uniformization_toNative m.X hU)
  have hlen := markedGeodesicLength_mk_eq_freeLength_of_freelyHomotopic R hg hgenus b n N c
    (LiZhongQC.s30b_fh_symm (LiZhongQC.s30b_fh_of_homotopic hhom b))
  rw [hN] at hlen
  rcases LiZhongQC.s30a_classify hU (LiZhongQC.s27g_actsFreely hU) he hc with
    ⟨hzero, _⟩ | ⟨hh, hval⟩
  · have hpos := markedGeodesicLength_pos R (Nat.succ_le_of_lt hg) hgenus b hb
      (TeichmullerSpace.mk n)
    rw [hlen, hzero] at hpos
    simp at hpos
  · rw [hlen, hval, ENNReal.toReal_ofReal (LiZhongQC.s30a_tl_pos hh).le]

end LowDimensionalTopology.Geometry.Teichmuller
