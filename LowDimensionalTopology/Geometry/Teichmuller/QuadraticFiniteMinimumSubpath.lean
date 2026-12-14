module

public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticFiniteMinimumFibers
public import Mathlib.Topology.Subpath

/-!
# Actual affine subpaths of a finite quadratic minimum

The accepted subinterval-distance theorem and the original affine length
transport show that the literal `Path.subpath` remains a finite all-path
minimum. This supplies the actual pieces used by the zero-cut smooth assembly.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped ENNReal

namespace LowDimensionalTopology.Geometry.Teichmuller
open LiZhongQC

/-- Every proper increasing affine subpath of the original finite minimum
is again finite and minimizes the same original quadratic length. -/
theorem quadratic_finite_minimum_subpath
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    {q : S → ℂ → ℂ} {a b : S} (γ : Path a b)
    (hfinite : phiLengthPath q γ < ⊤)
    (hmin : ∀ η : Path a b, phiLengthPath q γ ≤ phiLengthPath q η)
    (s t : unitInterval) (hst : s < t) :
    phiLengthPath q (γ.subpath s t) < ⊤ ∧
      ∀ η : Path (γ s) (γ t), phiLengthPath q (γ.subpath s t) ≤ phiLengthPath q η := by
  let δ := γ.subpath s t
  let L : ℝ := (t : ℝ) - (s : ℝ)
  let A : ℝ → ℝ := fun u => L * u + (s : ℝ)
  have hL : 0 < L := sub_pos.mpr hst
  have hcomb (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      (Icc.convexComb s t ⟨u, hu⟩ : ℝ) = A u := by
    rw [Icc.coe_convexComb]
    dsimp only [A, L]
    ring
  have hA (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : A u ∈ Icc (0 : ℝ) 1 := by
    rw [← hcomb u hu]
    exact (Icc.convexComb s t ⟨u, hu⟩).property
  have hext (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : δ.extend u = γ.extend (A u) := by
    rw [Path.extend_apply δ hu]
    change γ (Icc.convexComb s t ⟨u, hu⟩) = γ.extend (A u)
    rw [Path.extend_apply γ (hA u hu)]
    exact congrArg γ (Subtype.ext (hcomb u hu))
  have hlen : phiLengthPath q δ ≤ phiLengthOn q γ (s : ℝ) (t : ℝ) := by
    have h := s25i_transport (q := q) γ δ (l := L) (m := (s : ℝ))
      (x := 0) (y := 1) hL zero_le_one hext
    change phiLengthPath q δ ≤ phiLengthOn q γ (L * 0 + s) (L * 1 + s) at h
    simpa only [mul_zero, zero_add, mul_one, L, sub_add_cancel] using h
  have hOn : phiLengthOn q γ (s : ℝ) (t : ℝ) ≤ phiLengthPath q γ := by
    have hleft := s25i_split_ge (q := q) γ
      (x := 0) (y := (s : ℝ)) (z := (t : ℝ)) s.property.1 hst.le
    have hright := s25i_split_ge (q := q) γ
      (x := 0) (y := (t : ℝ)) (z := 1) t.property.1 t.property.2
    calc
      phiLengthOn q γ (s : ℝ) (t : ℝ) ≤
          phiLengthOn q γ 0 (s : ℝ) + phiLengthOn q γ (s : ℝ) (t : ℝ) := le_add_self
      _ ≤ phiLengthOn q γ 0 (t : ℝ) := hleft
      _ ≤ phiLengthOn q γ 0 (t : ℝ) + phiLengthOn q γ (t : ℝ) 1 := le_self_add
      _ ≤ phiLengthPath q γ := hright
  have hdist : phiLengthOn q γ (s : ℝ) (t : ℝ) = phiDistRS q (γ s) (γ t) := by
    simpa only [γ.extend_apply s.property, γ.extend_apply t.property] using
      quadratic_finite_minimum_subarc γ hfinite hmin s.property.1 hst t.property.2
  refine ⟨(hlen.trans hOn).trans_lt hfinite, ?_⟩
  intro η
  exact hlen.trans (hdist.le.trans (iInf_le _ η))

end LowDimensionalTopology.Geometry.Teichmuller
