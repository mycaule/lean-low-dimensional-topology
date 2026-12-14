/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import LowDimensionalTopology.Geometry.Teichmuller.FiniteInvariantProperCoordinates
public import LowDimensionalTopology.Geometry.Teichmuller.FiniteInvariantFiniteEquations

/-! Polynomial zero-locus quotient charts for arbitrary invariant open domains. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace LowDimensionalTopology.Geometry.Teichmuller.FiniteInvariant

variable {d n : ℕ} (K : Subgroup ((Fin d → ℂ) ≃L[ℂ] (Fin d → ℂ)))

/-- Proper invariant coordinates realize every invariant open domain as an
open part of their finite polynomial zero locus, with exactly the orbit fibers. -/
theorem exists_open_zeroLocus_quotient [Finite K] (gen : Fin n → invariantAlgebra K)
    (hgen : Function.Surjective (MvPolynomial.aeval (R := ℂ) gen))
    (V : Set (Fin d → ℂ)) (hV : IsOpen V)
    (hinv : ∀ k : K, MapsTo k.val V V) :
    ∃ (r : ℕ) (W : Set (Fin n → ℂ)) (F : (Fin n → ℂ) → Fin r → ℂ),
      IsOpen W ∧ AnalyticOnNhd ℂ F W ∧ AnalyticOnNhd ℂ (coordinates K gen) V ∧
      (∃ q : V → {w : Fin n → ℂ | w ∈ W ∧ F w = 0},
        IsQuotientMap q ∧ (∀ x, (q x).val = coordinates K gen x.val) ∧
          ∀ x y : V, q x = q y ↔ ∃ k : K, k.val x.val = y.val) := by
  classical
  let a := coordinates K gen
  have ha := coordinates_isProperMap K gen hgen
  obtain ⟨r, F, hF, hrange⟩ := exists_entire_equations K gen hgen
  let W := (a '' Vᶜ)ᶜ
  have hW : IsOpen W := (ha.isClosedMap _ hV.isClosed_compl).isOpen_compl
  have hpre (x : Fin d → ℂ) : a x ∈ W ↔ x ∈ V := by
    constructor
    · intro hx
      by_contra hn
      exact hx (mem_image_of_mem a hn)
    · intro hx hbad
      obtain ⟨y, hy, hya⟩ := hbad
      obtain ⟨k, hk⟩ := (coordinates_eq_iff_orbit K gen hgen x y).mp hya.symm
      exact hy (hk ▸ hinv k hx)
  let Z := {y : Fin n → ℂ | F y = 0}
  have hrange' : range a = Z := hrange
  have hzero (x : Fin d → ℂ) : a x ∈ Z := hrange' ▸ mem_range_self x
  let q₀ : (Fin d → ℂ) → Z := fun x => ⟨a x, hzero x⟩
  have hq₀cont : Continuous q₀ := ha.continuous.subtype_mk hzero
  have hq₀closed : IsClosedMap q₀ := ha.isClosedMap.codRestrict hzero
  have hq₀surj : Function.Surjective q₀ := by
    intro y
    have hy : y.val ∈ range a := by rw [hrange']; exact y.property
    obtain ⟨x, hx⟩ := hy
    exact ⟨x, Subtype.ext hx⟩
  have hq₀ : IsQuotientMap q₀ := hq₀closed.isQuotientMap hq₀cont hq₀surj
  let S : Set Z := Subtype.val ⁻¹' W
  have hS : IsOpen S := hW.preimage continuous_subtype_val
  have hVS : V = q₀ ⁻¹' S := by
    ext x
    exact (hpre x).symm
  let e₁ : V ≃ₜ (q₀ ⁻¹' S) := Homeomorph.setCongr hVS
  let e₂ : S ≃ₜ {w : Fin n → ℂ | w ∈ W ∧ F w = 0} :=
    { toFun := fun y => ⟨y.val.val, y.property, y.val.property⟩
      invFun := fun y => ⟨⟨y.val, y.property.2⟩, y.property.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  let q := e₂ ∘ S.restrictPreimage q₀ ∘ e₁
  have hq : IsQuotientMap q := e₂.isQuotientMap.comp
    ((hq₀.restrictPreimage_isOpen hS).comp e₁.isQuotientMap)
  refine ⟨r, W, F, hW, hF.mono (subset_univ _), (coordinates_analytic K gen).mono (subset_univ _),
    q, hq, (fun _ => rfl), ?_⟩
  intro x y
  change (⟨a x.val, _⟩ : {w : Fin n → ℂ | w ∈ W ∧ F w = 0}) = ⟨a y.val, _⟩ ↔ _
  exact Subtype.ext_iff.trans (coordinates_eq_iff_orbit K gen hgen x.val y.val)

/-- Existence with a full generating family, retaining polynomial descent
for the separate local analytic extension theorem. -/
theorem exists_finiteInvariant_zeroLocus_chart
    (V : Set (Fin d → ℂ)) (hV : IsOpen V) [Finite K]
    (hinv : ∀ k : K, MapsTo k.val V V) :
    ∃ (n : ℕ) (gen : Fin n → invariantAlgebra K),
      Function.Surjective (MvPolynomial.aeval (R := ℂ) gen) ∧
      ∃ (r : ℕ) (W : Set (Fin n → ℂ)) (F : (Fin n → ℂ) → Fin r → ℂ),
        IsOpen W ∧ AnalyticOnNhd ℂ F W ∧ AnalyticOnNhd ℂ (coordinates K gen) V ∧
        (∃ q : V → {w : Fin n → ℂ | w ∈ W ∧ F w = 0},
          IsQuotientMap q ∧ (∀ x, (q x).val = coordinates K gen x.val) ∧
            ∀ x y : V, q x = q y ↔ ∃ k : K, k.val x.val = y.val) := by
  obtain ⟨n, gen, hgen⟩ := exists_generators K
  exact ⟨n, gen, hgen, exists_open_zeroLocus_quotient K gen hgen V hV hinv⟩

end LowDimensionalTopology.Geometry.Teichmuller.FiniteInvariant
