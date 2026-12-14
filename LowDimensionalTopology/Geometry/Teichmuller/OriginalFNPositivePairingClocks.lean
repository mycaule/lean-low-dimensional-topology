/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNClosedPantsClockCorrection

/-! Equal actual paired-clock degrees produce simultaneous positive
corrections on every actual closed pants, including self-glued copies.
The corrections and their exact pairing squares are constructed; no
compatible piece maps or chosen collars are supplied. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces TauCeti

/-- Keep the first copy fixed and correct the second by the actual
inverse reference pairing followed by the actual target pairing. -/
def positivePairingClockChange {J : Type} (H₀ H₁ : J → Circle ≃ₜ Circle)
    (s : J × Fin 2) : Circle ≃ₜ Circle :=
  Fin.cases (Homeomorph.refl Circle) (fun _ => (H₀ s.1).symm.trans (H₁ s.1)) s.2

@[simp] theorem positivePairingClockChange_zero {J : Type}
    (H₀ H₁ : J → Circle ≃ₜ Circle) (j : J) :
    positivePairingClockChange H₀ H₁ (j, 0) = Homeomorph.refl Circle := rfl

@[simp] theorem positivePairingClockChange_one {J : Type}
    (H₀ H₁ : J → Circle ≃ₜ Circle) (j : J) :
    positivePairingClockChange H₀ H₁ (j, 1) = (H₀ j).symm.trans (H₁ j) := rfl

/-- The actual corrected pairings commute at every circle point. -/
theorem positivePairingClockChange_pair {J : Type}
    (H₀ H₁ : J → Circle ≃ₜ Circle) (j : J) (v : Circle) :
    positivePairingClockChange H₀ H₁ (j, 1) (H₀ j v) =
      H₁ j (positivePairingClockChange H₀ H₁ (j, 0) v) := by
  simp only [positivePairingClockChange_one, positivePairingClockChange_zero,
    Homeomorph.trans_apply, Homeomorph.symm_apply_apply, Homeomorph.refl_apply, id_eq]

/-- Equal pairing degrees force every constructed correction to be
positive; neither pairing itself needs degree plus one. -/
theorem positivePairingClockChange_orientation {J : Type}
    (H₀ H₁ : J → Circle ≃ₜ Circle)
    (hdeg : ∀ j, Homeomorph.circleOrientationHom (H₀ j) = Homeomorph.circleOrientationHom (H₁ j))
    (s : J × Fin 2) : Homeomorph.circleOrientationHom (positivePairingClockChange H₀ H₁ s) = 1 := by
  rcases s with ⟨j, c⟩
  have hc : c = 0 ∨ c = 1 := by omega
  rcases hc with rfl | rfl
  · simp
  · simp only [positivePairingClockChange_one, Homeomorph.circleOrientationHom_trans,
      Homeomorph.circleOrientationHom_symm, hdeg]
    simp

/-- The actual half-space charts and whole comparisons supply all
collars internally. Every component receives its three prescribed positive
clock corrections simultaneously, with a fixed interior neighborhood. -/
theorem exists_positive_paired_pants_clock_corrections
    {g : ℕ} (inc : OriginalFNCuffIncidence g)
    {Y : Fin (2 * g - 2) → Type} [∀ a, TopologicalSpace (Y a)]
    [∀ a, ChartedSpace (EuclideanHalfSpace 2) (Y a)]
    (C : ∀ a, Y a ≃ₜ pantsClosedPlanarRegion)
    (H₀ H₁ : Fin (3 * g - 3) → Circle ≃ₜ Circle)
    (hdeg : ∀ j, Homeomorph.circleOrientationHom (H₀ j) = Homeomorph.circleOrientationHom (H₁ j)) :
    ∃ Ψ : Fin (2 * g - 2) → AmbientIsotopy pantsClosedPlanarRegion,
      (∀ s v, (Ψ (inc.copy s).1).finalHomeomorph (pantsBoundaryClock (inc.copy s).2 v) =
        pantsBoundaryClock (inc.copy s).2 (positivePairingClockChange H₀ H₁ s v)) ∧
      (∀ a, ∃ V : Set pantsClosedPlanarRegion, IsOpen V ∧ pantsClosedOrigin ∈ V ∧
        ∀ t z, z ∈ V → (Ψ a).toContinuousMap (t, z) = z) := by
  let h := positivePairingClockChange H₀ H₁
  have hext (a : Fin (2 * g - 2)) :=
    exists_standard_pants_clock_isotopy_of_closed_comparison (C a)
      (fun i => h (inc.copy.symm (a, i)))
      (fun i => positivePairingClockChange_orientation H₀ H₁ hdeg _)
  choose Ψ hb hV using hext
  refine ⟨Ψ, ?_, hV⟩
  intro s v
  have hh := hb (inc.copy s).1 (inc.copy s).2 v
  simpa only [Prod.eta, Equiv.symm_apply_apply] using hh

end LowDimensionalTopology.Geometry.Teichmuller
