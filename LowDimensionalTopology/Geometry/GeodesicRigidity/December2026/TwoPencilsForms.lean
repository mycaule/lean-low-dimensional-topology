module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.December2026.TwoPencilsQuadratic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Linear forms and the centers detected by vanishing minors -/

@[expose] public section
noncomputable section

open Set Matrix

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.December2026

open Envelope AnalyticZeroLines

def formColumn (f : PencilForm) : Column :=
  ![f ![1,0,0], f ![0,1,0], f ![0,0,1]]

theorem formColumn_apply (f : PencilForm) (x : Column) : formColumn f ⬝ᵥ x = f x := by
  have he : x = x 0 • ![1,0,0] + x 1 • ![0,1,0] + x 2 • ![0,0,1] := by
    ext i
    fin_cases i <;> simp
  rw [vec3_dotProduct]
  change f ![1,0,0] * x 0 + f ![0,1,0] * x 1 + f ![0,0,1] * x 2 = f x
  rw [he]
  simp only [map_add, map_smul, smul_eq_mul]
  simp
  ring

theorem formColumn_ne {f : PencilForm} (hf : f ≠ 0) : formColumn f ≠ 0 := by
  intro he
  apply hf
  apply LinearMap.ext
  intro x
  rw [← formColumn_apply, he, zero_dotProduct]
  rfl

theorem form_ne_of_pair_kernel (p q : PencilForm) (a : Column) (ha : a ≠ 0)
    (hker : ∀ x, p x = 0 ∧ q x = 0 ↔ ∃ t : ℝ, x = t • a) : p ≠ 0 := by
  intro hp
  have hk : q.ker = ℝ ∙ a := by
    ext x
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    constructor
    · intro h
      obtain ⟨t, ht⟩ := (hker x).mp ⟨by rw [hp]; rfl, h⟩
      exact ⟨t, ht.symm⟩
    · rintro ⟨t, rfl⟩
      exact ((hker (t • a)).mpr ⟨t, rfl⟩).2
  have hd := q.finrank_range_add_finrank_ker
  have hr := q.range.finrank_le
  rw [hk, finrank_span_singleton ha] at hd
  norm_num at hd hr
  omega

theorem minor_incident_center (p q l : PencilForm) (a u v : Column)
    (hker : ∀ x, p x = 0 ∧ q x = 0 → ∃ t : ℝ, x = t • a)
    (hu : l u = 0) (hv : l v = 0) (hu₂ : u 2 = 1) (hv₂ : v 2 = 0) (hvn : v ≠ 0)
    (hminor : pencilMinor p q u v = 0) : l a = 0 := by
  have finish (z : Column) (hz : z ≠ 0) (hl : l z = 0) (hpq : p z = 0 ∧ q z = 0) :
      l a = 0 := by
    obtain ⟨t, ht⟩ := hker z hpq
    have ht0 : t ≠ 0 := by
      intro h
      exact hz (ht.trans (by rw [h, zero_smul]))
    rw [ht, map_smul, smul_eq_mul] at hl
    exact (mul_eq_zero.mp hl).resolve_left ht0
  by_cases hpv : p v = 0
  · by_cases hqv : q v = 0
    · exact finish v hvn hv ⟨hpv, hqv⟩
    · let z := q v • u - q u • v
      apply finish z
      · intro hz
        have := congrFun hz 2
        simp [z, hu₂, hv₂] at this
        exact hqv this
      · simp [z, hu, hv]
      · constructor
        · simp only [z, map_sub, map_smul, smul_eq_mul]
          unfold pencilMinor at hminor
          linear_combination hminor
        · simp only [z, map_sub, map_smul, smul_eq_mul]
          ring
  · let z := p v • u - p u • v
    apply finish z
    · intro hz
      have := congrFun hz 2
      simp [z, hu₂, hv₂] at this
      exact hpv this
    · simp [z, hu, hv]
    · constructor
      · simp only [z, map_sub, map_smul, smul_eq_mul]
        ring
      · simp only [z, map_sub, map_smul, smul_eq_mul]
        unfold pencilMinor at hminor
        linear_combination -hminor

def lineBase (L : AffineLine) : Column := lift (linePoint L 0)

def lineDirection : AffineLine → Column
  | .inl _ => ![0,1,0]
  | .inr v => ![1,v.1,0]

theorem lift_linePoint (L : AffineLine) (t : ℝ) :
    lift (linePoint L t) = lineBase L + t • lineDirection L := by
  cases L <;> ext i <;> fin_cases i <;>
    simp [lineBase, lineDirection, linePoint, lift, ZeroCurvature.affineLift,
      smul_eq_mul]
  ring

theorem lineBase_last (L : AffineLine) : lineBase L 2 = 1 := rfl

theorem lineDirection_last (L : AffineLine) : lineDirection L 2 = 0 := by
  cases L <;> rfl

theorem lineDirection_ne (L : AffineLine) : lineDirection L ≠ 0 := by
  cases L
  · intro h
    exact one_ne_zero (congrFun h 1)
  · intro h
    exact one_ne_zero (congrFun h 0)

theorem incident_lineBase (L : AffineLine) : incidentForm L (lineBase L) = 0 :=
  (mem_line_iff L _).mp (mem_range_self 0)

theorem incident_lineDirection (L : AffineLine) : incidentForm L (lineDirection L) = 0 := by
  have h := (mem_line_iff L _).mp (mem_range_self (1 : ℝ))
  rw [lift_linePoint, map_add, one_smul, incident_lineBase, zero_add] at h
  exact h

end LowDimensionalTopology.Geometry.GeodesicRigidity.December2026
