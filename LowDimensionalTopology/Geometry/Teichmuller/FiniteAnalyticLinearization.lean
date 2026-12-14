/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Group.Units.Hom
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-! Cartan averaging for a finite analytic action at a common fixed point.
The representation is the actual complex derivative of the given action. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology

namespace LowDimensionalTopology.Geometry.Teichmuller
namespace FiniteAnalytic

variable {G E : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (F : G →* Equiv.Perm E) (p : E)
    (hfix : ∀ g, F g p = p) (hhol : ∀ g, AnalyticAt ℂ (F g) p)

/-- The derivative of an analytic group action at a common fixed point. -/
def derivativeRepresentation : G →* (E →L[ℂ] E) where
  toFun g := fderiv ℂ (F g) p
  map_one' := by
    have h : (F 1 : E → E) = id := by simp
    rw [h]
    exact fderiv_id
  map_mul' g h := by
    have hc : (F (g * h) : E → E) = (F g) ∘ (F h) := by
      ext x
      simp
    rw [hc]
    simpa only [hfix h, ContinuousLinearMap.mul_def] using fderiv_comp p
      (by simpa only [hfix h] using (hhol g).differentiableAt)
      (hhol h).differentiableAt

omit [Fintype G] [CompleteSpace E] in
@[simp] theorem derivativeRepresentation_apply (g : G) :
    derivativeRepresentation F p hfix hhol g = fderiv ℂ (F g) p := rfl

/-- The actual derivative representation takes values in complex linear automorphisms. -/
def derivativeEquivRepresentation : G →* (E ≃L[ℂ] E) :=
  (ContinuousLinearEquiv.unitsEquiv ℂ E).toMonoidHom.comp
    (derivativeRepresentation F p hfix hhol).toHomUnits

omit [Fintype G] [CompleteSpace E] in
@[simp] theorem derivativeEquivRepresentation_toContinuousLinearMap (g : G) :
    (derivativeEquivRepresentation F p hfix hhol g : E →L[ℂ] E) =
      derivativeRepresentation F p hfix hhol g := rfl

omit [Fintype G] [CompleteSpace E] in
@[simp] theorem derivativeEquivRepresentation_apply (g : G) (x : E) :
    derivativeEquivRepresentation F p hfix hhol g x =
      derivativeRepresentation F p hfix hhol g x := rfl

/-- The finite average, normalized so that its derivative at `p` is the identity. -/
def averageCoordinate (x : E) : E :=
  (Fintype.card G : ℂ)⁻¹ • ∑ g : G,
    derivativeRepresentation F p hfix hhol g⁻¹ (F g x - p)

omit [CompleteSpace E] in
@[simp] theorem averageCoordinate_fixed : averageCoordinate F p hfix hhol p = 0 := by
  simp [averageCoordinate, hfix]

omit [CompleteSpace E] in
theorem averageCoordinate_analyticAt : AnalyticAt ℂ (averageCoordinate F p hfix hhol) p := by
  have hs := Finset.analyticAt_sum Finset.univ (fun g _ =>
    ((derivativeRepresentation F p hfix hhol g⁻¹).analyticAt _).comp
      ((hhol g).sub (analyticAt_const (v := p))))
  have hf : ((Fintype.card G : ℂ)⁻¹ • ∑ g : G,
      (fun x => derivativeRepresentation F p hfix hhol g⁻¹ (F g x - p))) =
      averageCoordinate F p hfix hhol := by
    ext x
    simp only [averageCoordinate, Pi.smul_apply, Finset.sum_apply]
  have hs' : AnalyticAt ℂ ((Fintype.card G : ℂ)⁻¹ • ∑ g : G,
      (fun x => derivativeRepresentation F p hfix hhol g⁻¹ (F g x - p))) p := by
    simpa only [Function.comp_def, Pi.sub_apply] using
      hs.const_smul (c := (Fintype.card G : ℂ)⁻¹)
  rw [hf] at hs'
  exact hs'

omit [CompleteSpace E] in
theorem averageCoordinate_hasFDerivAt :
    HasFDerivAt (averageCoordinate F p hfix hhol) (ContinuousLinearMap.id ℂ E) p := by
  let ρ := derivativeRepresentation F p hfix hhol
  have ht (g : G) : HasFDerivAt (fun x => ρ g⁻¹ (F g x - p))
      (ContinuousLinearMap.id ℂ E) p := by
    have h := (ρ g⁻¹).hasFDerivAt.comp p ((hhol g).differentiableAt.hasFDerivAt.sub_const p)
    have hi : (ρ g⁻¹).comp (fderiv ℂ (F g) p) = ContinuousLinearMap.id ℂ E := by
      change ρ g⁻¹ * ρ g = 1
      rw [← map_mul, inv_mul_cancel, map_one]
    simpa only [hi, Function.comp_def] using h
  have hs := (HasFDerivAt.sum (u := Finset.univ) (fun g _ => ht g)).const_smul
    ((Fintype.card G : ℂ)⁻¹)
  have hn : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_ne_zero)
  have hf : ((Fintype.card G : ℂ)⁻¹ •
      ∑ i : G, fun x => ρ i⁻¹ (F i x - p)) = averageCoordinate F p hfix hhol := by
    ext x
    simp only [averageCoordinate, Pi.smul_apply, Finset.sum_apply, ρ]
  rw [hf] at hs
  simpa only [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul, inv_mul_cancel₀ hn, one_smul] using hs

omit [CompleteSpace E] in
/-- The averaged coordinate intertwines the original action and its derivative. -/
theorem averageCoordinate_equivariant (h : G) (x : E) :
    averageCoordinate F p hfix hhol (F h x) =
      derivativeRepresentation F p hfix hhol h (averageCoordinate F p hfix hhol x) := by
  let ρ := derivativeRepresentation F p hfix hhol
  have ht (g : G) : ρ g⁻¹ (F g (F h x) - p) =
      ρ h (ρ (g * h)⁻¹ (F (g * h) x - p)) := by
    have hf : F (g * h) x = F g (F h x) := by simp
    rw [hf]
    have hr : ρ h * ρ (g * h)⁻¹ = ρ g⁻¹ := by
      rw [← map_mul]
      simp [mul_inv_rev]
    exact (congrArg (fun T : E →L[ℂ] E => T (F g (F h x) - p)) hr).symm
  have hs : (∑ g : G, ρ g⁻¹ (F g (F h x) - p)) =
      ∑ g : G, ρ h (ρ g⁻¹ (F g x - p)) :=
    Fintype.sum_bijective (fun g : G => g * h) (Equiv.mulRight h).bijective _ _ ht
  change (Fintype.card G : ℂ)⁻¹ • (∑ g : G, ρ g⁻¹ (F g (F h x) - p)) =
    ρ h ((Fintype.card G : ℂ)⁻¹ • ∑ g : G, ρ g⁻¹ (F g x - p))
  rw [hs, map_smul, map_sum]

/-- Local analytic linearization with derivative exactly the identity.
No global section or global inverse of the average is asserted. -/
theorem exists_local_linearization :
    ∃ e : OpenPartialHomeomorph E E,
      p ∈ e.source ∧ e p = 0 ∧
      (e : E → E) = averageCoordinate F p hfix hhol ∧
      AnalyticAt ℂ e p ∧ AnalyticAt ℂ e.symm 0 ∧
      HasFDerivAt e (ContinuousLinearMap.id ℂ E) p ∧
      ∀ g x, e (F g x) = derivativeRepresentation F p hfix hhol g (e x) := by
  have ha := averageCoordinate_analyticAt F p hfix hhol
  have hd := averageCoordinate_hasFDerivAt F p hfix hhol
  have hs : HasStrictFDerivAt (averageCoordinate F p hfix hhol)
      (ContinuousLinearEquiv.refl ℂ E : E →L[ℂ] E) p := by
    convert ha.hasStrictFDerivAt using 1
    exact hd.fderiv.symm
  let e := hs.toOpenPartialHomeomorph (averageCoordinate F p hfix hhol)
  have he : (e : E → E) = averageCoordinate F p hfix hhol := rfl
  have hp : p ∈ e.source := hs.mem_toOpenPartialHomeomorph_source
  have hz : e p = 0 := averageCoordinate_fixed F p hfix hhol
  have hi : AnalyticAt ℂ e.symm (e p) :=
    e.analyticAt_symm' hp ha (i := ContinuousLinearEquiv.refl ℂ E) hd.fderiv
  refine ⟨e, hp, hz, he, ha, ?_, hd, ?_⟩
  · simpa only [hz] using hi
  · exact averageCoordinate_equivariant F p hfix hhol

end FiniteAnalytic
end LowDimensionalTopology.Geometry.Teichmuller
