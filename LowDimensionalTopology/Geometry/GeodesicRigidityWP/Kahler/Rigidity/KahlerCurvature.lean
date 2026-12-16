module

public import LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.Rigidity.KahlerSpaceForm

@[expose] public section
/-!
# Algebraic Kähler curvature consequences

Two pointwise identities needed in the Kähler rigidity argument are proved
here. The first derives invariance in the first curvature pair from pair
exchange and commutation with an isometric complex structure. The second
eliminates a one-form satisfying the resulting complex-structure wedge
identity in real dimension greater than two.

The hypotheses are explicit algebraic identities on an actual inner product
space. Their geometric derivation from a Kähler connection is a separate
obligation; these lemmas do not assume or assert that bridge has been proved.
-/

namespace LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.Rigidity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "⟪" x ", " y "⟫" => inner ℝ x y

/-- Pair exchange and commutation with an isometry imply simultaneous
invariance under that isometry in the first two curvature arguments.
No complex-structure square identity is needed for this implication. -/
theorem curvature_firstPair_invariant_of_pairExchange
    (J : E ≃ₗᵢ[ℝ] E) (R : E → E → E →ₗ[ℝ] E)
    (hpair : ∀ x y z w, ⟪R x y z, w⟫ = ⟪R z w x, y⟫)
    (hcomm : ∀ x y z, R x y (J z) = J (R x y z))
    (x y : E) : R (J x) (J y) = R x y := by
  apply LinearMap.ext
  intro z
  apply ext_inner_right ℝ
  intro w
  calc
    ⟪R (J x) (J y) z, w⟫ = ⟪R z w (J x), J y⟫ := hpair _ _ _ _
    _ = ⟪J (R z w x), J y⟫ := by rw [hcomm]
    _ = ⟪R z w x, y⟫ := J.inner_map_map _ _
    _ = ⟪R x y z, w⟫ := (hpair _ _ _ _).symm

/-- In dimension greater than two, the complex-structure wedge identity
forces a real one-form to vanish. The required perpendicular vector is
constructed using the dimension of the complement of `span {x, J x}`. -/
theorem oneForm_eq_zero_of_complexStructure_wedge_identity
    [FiniteDimensional ℝ E] (hdim : 2 < Module.finrank ℝ E)
    (J : E ≃ₗᵢ[ℝ] E) (hJ : ∀ x, J (J x) = -x)
    (ℓ : E →ₗ[ℝ] ℝ)
    (hwedge : ∀ x y, ℓ x • y - ℓ y • x =
      ℓ (J x) • J y - ℓ (J y) • J x) : ℓ = 0 := by
  apply LinearMap.ext
  intro x
  change ℓ x = 0
  obtain ⟨y, hy, hxy, hJxy⟩ :=
    exists_nonzero_orthogonal_complexSpan hdim J x
  have hJyy : ⟪J y, y⟫ = 0 := by
    rw [real_inner_comm]
    exact inner_complexStructure_self_eq_zero J hJ y
  have hinner := congrArg (fun v : E => ⟪v, y⟫) (hwedge x y)
  simp only [inner_sub_left, real_inner_smul_left, hxy, hJxy, hJyy,
    mul_zero, sub_zero] at hinner
  exact (mul_eq_zero.mp hinner).resolve_right (ne_of_gt (real_inner_self_pos.mpr hy))

end LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.Rigidity
