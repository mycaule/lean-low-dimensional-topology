/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.PaperLibPantsNativeGeometry
public import Mathlib.Topology.Homeomorph.Quotient

/-! The whole actual native exact-stabilizer quotient and its original
Cayley-disc Möbius quotient are identified by their real equivariant
covering coordinate. Every kernel, closure and retained boundary copy
uses that same whole homeomorphism and original cover.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane MatrixGroups Pointwise

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Mobius Fuchsian DiscreteGroups
open TauCeti.UpperHalfPlane TauCeti.UpperHalfPlane.PantsDecomposition

variable {g : ℕ} (hg : 2 ≤ g)
local notation "P" => standardPantsDecomposition hg

/-- The unchanged actual Cayley coordinate on the whole half-plane. -/
def paperLibPantsDiscCoordinate : ℍ ≃ₜ extendedUnitDisc :=
  cayleyHomeomorph.trans discFiniteHomeomorph.symm

theorem paperLibPantsDiscCoordinate_coe (z : ℍ) :
    (paperLibPantsDiscCoordinate z).val = cayleyMobius.val (halfPlaneBoundaryPoint z) := by
  change _ = cayleyMobius.val (((z : ℂ) : ExtendedComplex))
  rw [cayleyMobius_apply, extendedCayley_halfPlane]
  exact discFiniteHomeomorph_symm_coe (halfPlaneToDisc z)

/-- The original group isomorphism retains every actual source deck element. -/
def paperLibPantsDiscGroupEquiv (p : Fin (2 * g - 3 + 1)) :
    (P).pantsSubgroup p ≃* paperLibPantsDiscGroup hg p :=
  ((paperLibPantsNativeGroupEquiv hg p).trans
    (paperLibRealPSLMobiusGroupEquiv ((P).pantsGroup p))).trans
      (Action.Actions.subgroupConjugateEquivalence cayleyMobius _)

theorem paperLibPantsDiscGroupEquiv_val (p : Fin (2 * g - 3 + 1))
    (γ : (P).pantsSubgroup p) :
    (paperLibPantsDiscGroupEquiv hg p γ).val =
      cayleyMobius * paperLibRealPSLMobiusHom (γ.val : PSL(2, ℝ)) * cayleyMobius⁻¹ := rfl

local instance pantsDiscAction (p : Fin (2 * g - 3 + 1)) :
    MulAction (paperLibPantsDiscGroup hg p) extendedUnitDisc :=
  mobiusDomainAction (paperLibPantsDiscData hg p).domain

theorem paperLibPantsDiscCoordinate_equivariant (p : Fin (2 * g - 3 + 1))
    (γ : (P).pantsSubgroup p) (z : ℍ) :
    paperLibPantsDiscCoordinate ((γ.val : PSL(2, ℝ)) • z) =
      paperLibPantsDiscGroupEquiv hg p γ • paperLibPantsDiscCoordinate z := by
  apply Subtype.ext
  change (paperLibPantsDiscCoordinate ((γ.val : PSL(2, ℝ)) • z)).val =
    (paperLibPantsDiscGroupEquiv hg p γ).val.val (paperLibPantsDiscCoordinate z).val
  rw [paperLibPantsDiscCoordinate_coe, paperLibPantsDiscCoordinate_coe,
    paperLibPantsDiscGroupEquiv_val, ← paperLibRealPSLMobiusHom_action]
  change cayleyMobius • (paperLibRealPSLMobiusHom (γ.val : PSL(2, ℝ)) • halfPlaneBoundaryPoint z) =
    (cayleyMobius * paperLibRealPSLMobiusHom (γ.val : PSL(2, ℝ)) * cayleyMobius⁻¹) •
      (cayleyMobius • halfPlaneBoundaryPoint z)
  simp only [mul_smul, inv_smul_smul]

/-- The whole native quotient is the actual original geometric quotient,
through the real Cayley coordinate and the same exact source stabilizer. -/
def paperLibPantsQuotientHomeomorph (p : Fin (2 * g - 3 + 1)) :
    (P).PantsOrbitSpace p ≃ₜ MobiusDomainQuotient (paperLibPantsDiscData hg p).domain :=
  Homeomorph.Quotient.congr paperLibPantsDiscCoordinate (fun u v => by
    constructor
    · rintro ⟨γ, hγ⟩
      refine ⟨paperLibPantsDiscGroupEquiv hg p γ, ?_⟩
      change (γ.val : PSL(2, ℝ)) • v = u at hγ
      exact (paperLibPantsDiscCoordinate_equivariant hg p γ v).symm.trans
        (congrArg paperLibPantsDiscCoordinate hγ)
    · rintro ⟨a, ha⟩
      obtain ⟨γ, rfl⟩ := (paperLibPantsDiscGroupEquiv hg p).surjective a
      refine ⟨γ, paperLibPantsDiscCoordinate.injective ?_⟩
      exact (paperLibPantsDiscCoordinate_equivariant hg p γ v).trans ha)

/-- The quotient homeomorphism retains the literal original half-plane cover. -/
theorem paperLibPantsQuotientHomeomorph_square (p : Fin (2 * g - 3 + 1)) (z : ℍ) :
    paperLibPantsQuotientHomeomorph hg p ((P).pantsOrbitProj p z) =
      (paperLibPantsQuotientModel hg p).halfPlaneCover z := rfl

/-- The actual open tile kernel in the original canonical Möbius quotient. -/
def paperLibPantsOriginalKernel (p : Fin (2 * g - 3 + 1)) :
    Set (MobiusDomainQuotient (paperLibPantsDiscData hg p).domain) :=
  (paperLibPantsQuotientModel hg p).halfPlaneCover '' interior ((P).pantsCover p)

theorem paperLibPantsQuotientHomeomorph_kernel_image (p : Fin (2 * g - 3 + 1)) :
    paperLibPantsQuotientHomeomorph hg p '' (P).pantsOrbitKernel p =
      paperLibPantsOriginalKernel hg p := by
  rw [pantsOrbitKernel, image_image]
  rfl

theorem paperLibPantsOriginalKernel_preimage (p : Fin (2 * g - 3 + 1)) :
    (paperLibPantsQuotientModel hg p).halfPlaneCover ⁻¹' paperLibPantsOriginalKernel hg p =
      interior ((P).pantsCover p) := by
  rw [← paperLibPantsQuotientHomeomorph_kernel_image hg p]
  ext z
  simp only [mem_preimage]
  rw [← paperLibPantsQuotientHomeomorph_square hg p z,
    (paperLibPantsQuotientHomeomorph hg p).injective.mem_set_image]
  exact Set.ext_iff.mp ((P).pantsOrbitKernel_preimage p) z

theorem paperLibPantsOriginalKernel_isOpen (p : Fin (2 * g - 3 + 1)) :
    IsOpen (paperLibPantsOriginalKernel hg p) := by
  rw [← paperLibPantsQuotientHomeomorph_kernel_image hg p]
  exact (paperLibPantsQuotientHomeomorph hg p).isOpenMap _ ((P).isOpen_pantsOrbitKernel p)

/-- The same original kernel retains the full closed lifted region. -/
theorem paperLibPantsOriginalKernel_closure (p : Fin (2 * g - 3 + 1)) :
    closure (paperLibPantsOriginalKernel hg p) =
      (paperLibPantsQuotientModel hg p).halfPlaneCover '' (P).pantsCover p := by
  rw [← paperLibPantsQuotientHomeomorph_kernel_image hg p,
    ← (paperLibPantsQuotientHomeomorph hg p).image_closure, (P).pantsOrbitKernel_closure p |>.1,
    image_image]
  rfl

theorem paperLibPantsOriginalKernel_compact_closure (p : Fin (2 * g - 3 + 1)) :
    IsCompact (closure (paperLibPantsOriginalKernel hg p)) := by
  rw [← paperLibPantsQuotientHomeomorph_kernel_image hg p,
    ← (paperLibPantsQuotientHomeomorph hg p).image_closure]
  exact ((P).isCompact_closure_pantsOrbitKernel p).image
    (paperLibPantsQuotientHomeomorph hg p).continuous

end LowDimensionalTopology.Geometry.Teichmuller
