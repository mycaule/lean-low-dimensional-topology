module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter08.SourceProjectionStep

@[expose] public section
noncomputable section

open Set Metric Matrix
open scoped UpperHalfPlane MatrixGroups

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.ArcReturn

open Hyperbolic

def returnPoint (E : Plane ≃L[ℝ] Plane) (k m : ℝ) (A : Mat) (i : Fin 8) (t : ℝ) : ℍ :=
  nativePoint (E (columns k m A t i))

def returnParameter (A : Mat) (t : ℝ) : ℝ := A.mulVec (param t) 0 / A.mulVec (param t) 1

theorem last_returnPoint (E : Plane ≃L[ℝ] Plane) (k m : ℝ) (A : Mat) (t : ℝ)
    (h₁ : A 1 1 ≠ 0) (h₂ : A.mulVec (param t) 1 ≠ 0) :
    returnPoint E k m A 7 t = nativePoint (E (base (param (returnParameter A t)))) := by
  let v := A.mulVec (param t)
  have hv : v = v 1 • param (returnParameter A t) := by
    funext i
    fin_cases i
    · change v 0 = v 1 * (v 0 / v 1)
      rw [mul_comm (v 1), div_mul_cancel₀ _ h₂]
    · change v 1 = v 1 * 1
      rw [mul_one]
  have hb (c : ℝ) (u : Line) : base (c • u) = c • base u := by
    funext i
    fin_cases i <;> simp [base]
  change nativePoint (E (base ((upper A).mulVec ((lower A).mulVec (param t))))) = _
  rw [mulVec_mulVec, upper_mul_lower, smul_mulVec]
  change nativePoint (E (base ((A 1 1)^2 • v))) = _
  rw [hb, map_smul, nativePoint_smul _ (pow_ne_zero 2 h₁), hv, hb, map_smul, nativePoint_smul _ h₂]

theorem four_native_steps (E : Plane ≃L[ℝ] Plane) (k m : ℝ) (A : Mat)
    (L N₀ N₁ : HalfPlaneLine)
    (hL : ∀ z, z ∈ L.carrier ↔ height (E.symm (pointColumn z)) = 0)
    (h₀ : ∀ z, z ∈ N₀.carrier ↔ side 0 k (E.symm (pointColumn z)) = 0)
    (h₁ : ∀ z, z ∈ N₁.carrier ↔ side 1 m (E.symm (pointColumn z)) = 0)
    (hk : k ≠ 0) (hm : m ≠ 0) (hoff : centersOffLines k m A)
    {D : Set ℂ} (hD : D ⊆ ball 0 1) {J : Set ℝ} (hJ : J.Nonempty)
    (hfin : ∀ t ∈ J, ∀ i, E (columns k m A t i) ∈ finiteOver D) :
    let z := fun i (t : J) => returnPoint E k m A i t
    Nonempty (ProjectionStep L N₀ (z 3) (z 4)) ∧ Nonempty (ProjectionStep N₀ L (z 4) (z 5)) ∧
    Nonempty (ProjectionStep L N₁ (z 5) (z 6)) ∧ Nonempty (ProjectionStep N₁ L (z 6) (z 7)) := by
  obtain ⟨t₀, ht₀⟩ := hJ
  let F := fun (ell : Plane →ₗ[ℝ] ℝ) => ell.comp E.symm.toLinearMap
  have build (L N : HalfPlaneLine) (f l : Plane →ₗ[ℝ] ℝ)
      (hfL : ∀ z, z ∈ L.carrier ↔ F f (pointColumn z) = 0)
      (hlN : ∀ z, z ∈ N.carrier ↔ F l (pointColumn z) = 0)
      (b : Plane) (u v : J → Plane) (hb : E b ∈ finiteOver D)
      (hu : ∀ t, E (u t) ∈ finiteOver D) (hv : ∀ t, E (v t) ∈ finiteOver D)
      (hfb : f b ≠ 0) (hlb : l b ≠ 0) (hfu : ∀ t, f (u t) = 0)
      (hp : ∀ t, centralProjection l b (u t) = v t)
      (hi : Function.Injective fun t => nativePoint (E (u t))) :
      Nonempty (ProjectionStep L N (fun t => nativePoint (E (u t)))
        (fun t => nativePoint (E (v t)))) := by
    apply homogeneous_projection_step L N (F f) (F l) hfL hlN hD (E b)
      (fun t => E (u t)) (fun t => E (v t)) hb hu hv
    · simpa [F] using hfb
    · simpa [F] using hlb
    · intro t
      simpa [F] using hfu t
    · intro t
      change centralProjection (l.comp E.toLinearEquiv.symm.toLinearMap) (E b) (E (u t)) = E (v t)
      exact (centralProjection_changeFrame E.toLinearEquiv l b (u t)).trans (congrArg E (hp t))
    · exact hi
  have hi : Function.Injective fun t : J => nativePoint (E (base (param t))) := by
    intro t s h
    apply (isEmbedding_arcParam E (fun x hx => (hfin x hx 3).1)).injective
    exact (nativePoint_klein hD (hfin t t.property 3)).symm.trans
      ((congrArg halfPlaneKleinCoordinate h).trans (nativePoint_klein hD (hfin s s.property 3)))
  obtain ⟨hv, hsk, hsm, ⟨hzH, hzS⟩, ⟨hiH, hiS⟩⟩ := hoff
  let w := fun i (t : J) => columns k m A t i
  have s₁ := build L N₀ height (side 0 k) hL h₀ vertex (w 3) (w 4) (hfin t₀ ht₀ 0)
    (fun t => hfin _ t.property 3) (fun t => hfin _ t.property 4) hv hsk
    (fun t => base_mem _) (fun t => project_to_side 0 k _) hi
  have s₂ := build N₀ L (side 0 k) height h₀ hL (zeroCenter k (lower A)) (w 4) (w 5)
    (hfin t₀ ht₀ 1) (fun t => hfin _ t.property 4) (fun t => hfin _ t.property 5) hzS hzH
    (fun t => sideLift_mem 0 k _) (fun t => project_from_zero_side hk (T := lower A) rfl _)
    s₁.some.output_inj
  have s₃ := build L N₁ height (side 1 m) hL h₁ vertex (w 5) (w 6) (hfin t₀ ht₀ 0)
    (fun t => hfin _ t.property 5) (fun t => hfin _ t.property 6) hv hsm
    (fun t => base_mem _) (fun t => project_to_side 1 m _) s₂.some.output_inj
  have s₄ := build N₁ L (side 1 m) height h₁ hL (infinityCenter m (upper A)) (w 6) (w 7)
    (hfin t₀ ht₀ 2) (fun t => hfin _ t.property 6) (fun t => hfin _ t.property 7) hiS hiH
    (fun t => sideLift_mem 1 m _) (fun t => project_from_infinity_side hm (T := upper A) rfl _)
    s₃.some.output_inj
  exact ⟨s₁, s₂, s₃, s₄⟩

end LowDimensionalTopology.Geometry.GeodesicRigidity.ArcReturn
