module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module

@[expose] public section
/-!
# The pure trace lemma for projectively related connections

The pointwise pure-trace decomposition supports the projective-rigidity argument.
The diagonal collinearity assumption determines the full symmetric bilinear
map, including the unique linear form and its trace recovery formula.
-/

noncomputable section

namespace LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.Projective

open Module

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The symmetric bilinear map determined by a linear form. -/
def pureTrace (ψ : V →ₗ[ℝ] ℝ) : V →ₗ[ℝ] V →ₗ[ℝ] V where
  toFun u := ψ u • LinearMap.id + ψ.smulRight u
  map_add' u v := by
    ext w
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      LinearMap.smulRight_apply, map_add]
    module
  map_smul' r u := by
    ext w
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      LinearMap.smulRight_apply, map_smul, RingHom.id_apply]
    module

@[simp] theorem pureTrace_apply (ψ : V →ₗ[ℝ] ℝ) (u v : V) :
    pureTrace ψ u v = ψ u • v + ψ v • u := rfl

/-- A coordinate proof of the pure trace lemma, valid for any real basis. -/
theorem existsUnique_pureTrace_of_basis {ι : Type*} (b : Basis ι ℝ V)
    (D : V →ₗ[ℝ] V →ₗ[ℝ] V)
    (hsymm : ∀ u v, D u v = D v u)
    (hdiag : ∀ v, ∃ a : ℝ, D v v = a • v) :
    ∃! ψ : V →ₗ[ℝ] ℝ, ∀ u v, D u v = ψ u • v + ψ v • u := by
  classical
  choose a ha using fun i => hdiag (b i)
  let ψ : V →ₗ[ℝ] ℝ := b.constr ℝ (fun i => a i / 2)
  have hψ (i : ι) : ψ (b i) = a i / 2 := by simp [ψ]
  have hbasis (i j : ι) : D (b i) (b j) = ψ (b i) • b j + ψ (b j) • b i := by
    rw [hψ, hψ]
    by_cases hij : i = j
    · subst j
      rw [ha]
      module
    obtain ⟨p, hp⟩ := hdiag (b i + b j)
    obtain ⟨m, hm⟩ := hdiag (b i - b j)
    have hi₁ := congrArg (fun v => b.repr v i) hp
    have hi₂ := congrArg (fun v => b.repr v i) hm
    have hj₁ := congrArg (fun v => b.repr v j) hp
    have hj₂ := congrArg (fun v => b.repr v j) hm
    simp [map_add, map_sub, hsymm (b j) (b i), ha, hij, Ne.symm hij] at hi₁ hi₂ hj₁ hj₂
    apply b.ext_elem
    intro k
    by_cases hki : k = i
    · subst k
      simp [hij]
      linarith
    by_cases hkj : k = j
    · subst k
      simp [Ne.symm hij]
      linarith
    have hk := congrArg (fun v => b.repr v k) hp
    simp [map_add, hsymm (b j) (b i), ha, hki, hkj] at hk
    simp [hki, hkj]
    linarith
  have hD : D = pureTrace ψ := by
    apply b.ext
    intro i
    apply b.ext
    intro j
    exact hbasis i j
  refine ⟨ψ, ?_, ?_⟩
  · intro u v
    rw [hD]
    rfl
  · intro χ hχ
    apply b.ext
    intro i
    have h := congrArg (fun v => b.repr v i) (hχ (b i) (b i))
    simp [ha] at h
    rw [hψ]
    linarith

/-- Lemma `lem:pure-trace`: diagonal collinearity forces a unique pure
trace expression. The basis proof also works in dimensions zero and one. -/
theorem existsUnique_pureTrace [FiniteDimensional ℝ V]
    (D : V →ₗ[ℝ] V →ₗ[ℝ] V)
    (hsymm : ∀ u v, D u v = D v u)
    (hdiag : ∀ v, ∃ a : ℝ, D v v = a • v) :
    ∃! ψ : V →ₗ[ℝ] ℝ, ∀ u v, D u v = ψ u • v + ψ v • u :=
  existsUnique_pureTrace_of_basis (Module.finBasis ℝ V) D hsymm hdiag

/-- The trace recovery identity in Lemma `lem:pure-trace`. -/
theorem trace_pureTrace [FiniteDimensional ℝ V] (ψ : V →ₗ[ℝ] ℝ) (u : V) :
    LinearMap.trace ℝ V (pureTrace ψ u) = (finrank ℝ V + 1 : ℝ) * ψ u := by
  change LinearMap.trace ℝ V (ψ u • LinearMap.id + ψ.smulRight u) = _
  simp only [map_add, map_smul, LinearMap.trace_id, LinearMap.trace_smulRight, smul_eq_mul]
  ring

/-- Recovery of the linear form from an arbitrary bilinear map expressed in
pure trace form, as in equation `eq:trace-recover-psi`. -/
theorem trace_recovery [FiniteDimensional ℝ V]
    (D : V →ₗ[ℝ] V →ₗ[ℝ] V) (ψ : V →ₗ[ℝ] ℝ)
    (hD : ∀ u v, D u v = ψ u • v + ψ v • u) (u : V) :
    LinearMap.trace ℝ V (D u) = (finrank ℝ V + 1 : ℝ) * ψ u := by
  have heq : D = pureTrace ψ := by
    ext u v
    exact hD u v
  rw [heq]
  exact trace_pureTrace ψ u

end LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.Projective
