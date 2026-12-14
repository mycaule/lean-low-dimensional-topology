/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Hyperbolic.ModelMaps.CayleyIdealBoundary
public import LowDimensionalTopology.External.PaperLib.Topology.SurfaceMappingClass.PlanarSchoenflies
public import LowDimensionalTopology.External.TauCeti.Topology.Homotopy.Isotopy.Restrict
public import LowDimensionalTopology.External.TauCeti.Topology.Homotopy.AmbientIsotopyConj

/-! A genuine boundary-fixed closed-disc isotopy restricts to the entire
open disc and transports through the actual Cayley homeomorphism to an
ambient isotopy of the full upper half-plane. The whole evaluation square
is retained, not only the final map on a selected arc. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Metric
open scoped UpperHalfPlane unitInterval

namespace LowDimensionalTopology.Geometry.Teichmuller
open Hyperbolic TauCeti

abbrev CanonicalClosedDisc := closedBall (0 : ℂ) 1

def canonicalDiscInterior : Set CanonicalClosedDisc := {u | ‖(u : ℂ)‖ < 1}

/-- The literal interior of the closed disc is the original open unit disc. -/
def canonicalDiscInteriorHomeomorph : canonicalDiscInterior ≃ₜ Complex.UnitDisc where
  toFun u := Complex.UnitDisc.mk u.val.val u.property
  invFun z := ⟨⟨z.val, mem_closedBall_zero_iff.mpr z.norm_lt_one.le⟩,
    show ‖(z : ℂ)‖ < 1 from z.norm_lt_one⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    apply Complex.UnitDisc.isEmbedding_coe.continuous_iff.mpr
    change Continuous (fun u : canonicalDiscInterior => u.val.val)
    fun_prop
  continuous_invFun := by fun_prop

theorem canonicalDiscInteriorHomeomorph_coe (u : canonicalDiscInterior) :
    (canonicalDiscInteriorHomeomorph u : ℂ) = u.val.val := rfl

theorem canonicalDiscInteriorHomeomorph_symm_val (z : Complex.UnitDisc) :
    (canonicalDiscInteriorHomeomorph.symm z).val =
      ⟨(z : ℂ), mem_closedBall_zero_iff.mpr z.norm_lt_one.le⟩ := rfl

theorem canonicalDiscIsotopy_interior_iff
    (Φ : AmbientIsotopy CanonicalClosedDisc)
    (hfix : ∀ t : I, ∀ u : CanonicalClosedDisc, ‖(u : ℂ)‖ = 1 → Φ.toContinuousMap (t, u) = u)
    (t : I) (u : CanonicalClosedDisc) :
    Φ.toContinuousMap (t, u) ∈ canonicalDiscInterior ↔ u ∈ canonicalDiscInterior := by
  have hbd : ‖(Φ.toContinuousMap (t, u) : ℂ)‖ = 1 ↔ ‖(u : ℂ)‖ = 1 := by
    constructor
    · intro hu
      have hh := hfix t (Φ.toContinuousMap (t, u)) hu
      have hh' : Φ.homeomorph t (Φ.toContinuousMap (t, u)) = Φ.homeomorph t u := by
        simpa only [AmbientIsotopy.homeomorph_apply] using hh
      have he : Φ.toContinuousMap (t, u) = u := (Φ.homeomorph t).injective hh'
      simpa only [he] using hu
    · intro hu
      rw [hfix t u hu]
      exact hu
  have hu := mem_closedBall_zero_iff.mp u.property
  have hv := mem_closedBall_zero_iff.mp (Φ.toContinuousMap (t, u)).property
  change ‖(Φ.toContinuousMap (t, u) : ℂ)‖ < 1 ↔ ‖(u : ℂ)‖ < 1
  constructor
  · intro h
    exact lt_of_le_of_ne hu (fun he => h.ne (hbd.mpr he))
  · intro h
    exact lt_of_le_of_ne hv (fun he => h.ne (hbd.mp he))

/-- The actual full half-plane ambient isotopy obtained from a boundary-fixed
closed-disc isotopy, by restriction and the actual Cayley coordinate. -/
def canonicalDiscIsotopyToHalfPlane
    (Φ : AmbientIsotopy CanonicalClosedDisc)
    (hfix : ∀ t : I, ∀ u : CanonicalClosedDisc, ‖(u : ℂ)‖ = 1 → Φ.toContinuousMap (t, u) = u) :
    AmbientIsotopy ℍ :=
  (Φ.restrict canonicalDiscInterior (canonicalDiscIsotopy_interior_iff Φ hfix)).transport
    (canonicalDiscInteriorHomeomorph.trans cayleyHomeomorph.symm)

/-- The full original disc evaluation square of the transported isotopy. -/
theorem canonicalDiscIsotopyToHalfPlane_cayley
    (Φ : AmbientIsotopy CanonicalClosedDisc)
    (hfix : ∀ t : I, ∀ u : CanonicalClosedDisc, ‖(u : ℂ)‖ = 1 → Φ.toContinuousMap (t, u) = u)
    (t : I) (z : ℍ) :
    (cayleyHomeomorph ((canonicalDiscIsotopyToHalfPlane Φ hfix).toContinuousMap (t, z)) : ℂ) =
      (Φ.toContinuousMap (t, ⟨(cayleyHomeomorph z : ℂ),
        mem_closedBall_zero_iff.mpr (cayleyHomeomorph z).norm_lt_one.le⟩) : ℂ) := by
  rw [canonicalDiscIsotopyToHalfPlane, AmbientIsotopy.transport_apply]
  change (cayleyHomeomorph (cayleyHomeomorph.symm _ ) : ℂ) = _
  rw [cayleyHomeomorph.apply_symm_apply]
  simp only [Homeomorph.symm_trans_apply, Homeomorph.symm_symm]
  simp only [Homeomorph.coe_toEquiv]
  rw [canonicalDiscInteriorHomeomorph_coe]
  rw [AmbientIsotopy.coe_restrict_apply]
  rw [canonicalDiscInteriorHomeomorph_symm_val]

end LowDimensionalTopology.Geometry.Teichmuller
