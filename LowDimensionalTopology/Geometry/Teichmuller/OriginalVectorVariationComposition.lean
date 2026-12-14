module

public import LowDimensionalTopology.Geometry.Teichmuller.MappingClassGroup
public import LowDimensionalTopology.Geometry.Teichmuller.RiemannianConformality
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Geometry.Manifold.ContMDiff.Constructions
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Finite composition of actual original-surface variations

Jointly smooth families through the identity compose on the same original
surface. Their initial native velocities add. The finite composition is an
ordered list product in the existing homotopy-identity subgroup.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter Topology
open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.OriginalVectorVariation

open Surfaces
universe u v
variable {X : Type u} [TopologicalSpace X]

private theorem hasDerivAt_time_composition (P : ℝ × ℂ → ℂ) (g : ℝ → ℂ)
    (z a b : ℂ) (hP : DifferentiableAt ℝ P (0, z))
    (hzero : (fun w : ℂ => P (0, w)) =ᶠ[𝓝 z] id)
    (htime : HasDerivAt (fun t : ℝ => P (t, z)) a 0)
    (hg : HasDerivAt g b 0) (hgzero : g 0 = z) :
    HasDerivAt (fun t : ℝ => P (t, g t)) (a + b) 0 := by
  let D := fderiv ℝ P (0, z)
  have htime' : HasDerivAt (fun t : ℝ => P (t, z)) (D (1, 0)) 0 :=
    hP.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) z))
  have hDt : D (1, 0) = a := htime'.unique htime
  have hspace : HasFDerivAt (fun w : ℂ => P (0, w))
      (D.comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) z :=
    hP.hasFDerivAt.comp z (hasFDerivAt_prodMk_right (0 : ℝ) z)
  have hDs : D (0, b) = b := by
    have hh := hspace.fderiv
    rw [hzero.fderiv_eq, fderiv_id] at hh
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      ContinuousLinearMap.id_apply] using congrArg (fun L : ℂ →L[ℝ] ℂ => L b) hh.symm
  have hD : HasFDerivAt P D (0, g 0) := by
    rw [hgzero]
    exact hP.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ => P (t, g t)) (D (1, b)) 0 :=
    hD.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).prodMk hg)
  have hsum : D (1, b) = a + b := by
    calc
      D (1, b) = D ((1, 0) + (0, b)) := by simp
      _ = D (1, 0) + D (0, b) := map_add _ _ _
      _ = a + b := by rw [hDt, hDs]
  simpa only [hsum] using hcomp

/-- Multiplication is composition of the supplied actual families. -/
theorem contMDiffOn_mul_family (R : ClosedRiemannSurface X) (ε : ℝ)
    (Phi Psi : ℝ → ↥(OrientedSurfaceAut.homotopyIdentitySubgroup R)) :
    let := R.toRiemannAtlas.toChartedSpace
    ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      (fun p : ℝ × X => (Phi p.1).val.smooth.toHomeomorph p.2)
      (Ioo (-ε) ε ×ˢ univ) →
    ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      (fun p : ℝ × X => (Psi p.1).val.smooth.toHomeomorph p.2)
      (Ioo (-ε) ε ×ˢ univ) →
    ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      (fun p : ℝ × X => (Phi p.1 * Psi p.1).val.smooth.toHomeomorph p.2)
      (Ioo (-ε) ε ×ˢ univ) := by
  let := R.toRiemannAtlas.toChartedSpace
  dsimp only
  intro hPhi hPsi
  exact hPhi.comp (contMDiffOn_fst.prodMk hPsi) (fun p hp => ⟨hp.1, mem_univ _⟩)

/-- At the identity the initial chart velocities of two families add. -/
theorem hasDerivAt_mul_family (R : ClosedRiemannSurface X)
    (Phi Psi : ℝ → ↥(OrientedSurfaceAut.homotopyIdentitySubgroup R))
    (hPhi0 : ∀ x, (Phi 0).val.smooth.toHomeomorph x = x)
    (hPsi0 : ∀ x, (Psi 0).val.smooth.toHomeomorph x = x)
    (e : OriginalComplexChart R.toRiemannSurface) (x : X) (hx : x ∈ e.val.source)
    (a b : ℂ) :
    let := R.toRiemannAtlas.toChartedSpace
    ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      (fun p : ℝ × X => (Phi p.1).val.smooth.toHomeomorph p.2) (0, x) →
    ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      (fun p : ℝ × X => (Psi p.1).val.smooth.toHomeomorph p.2) (0, x) →
    HasDerivAt (fun t : ℝ => e.val ((Phi t).val.smooth.toHomeomorph x)) a 0 →
    HasDerivAt (fun t : ℝ => e.val ((Psi t).val.smooth.toHomeomorph x)) b 0 →
    HasDerivAt (fun t : ℝ => e.val ((Phi t * Psi t).val.smooth.toHomeomorph x))
      (a + b) 0 := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isRealManifold
  dsimp only
  intro hPhi hPsi ha hb
  let z := e.val x
  let P : ℝ × ℂ → ℂ := fun p =>
    e.val ((Phi p.1).val.smooth.toHomeomorph (e.val.symm p.2))
  let g : ℝ → ℂ := fun t => e.val ((Psi t).val.smooth.toHomeomorph x)
  have he : e.val ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ X :=
    IsManifold.subset_maximalAtlas e.property
  have hz : z ∈ e.val.target := e.val.map_source hx
  have hP : ContDiffAt ℝ ∞ P (0, z) := by
    have hback : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ, ℂ))
        (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) ∞
        (fun p : ℝ × ℂ => (p.1, e.val.symm p.2)) (0, z) :=
      contMDiffAt_id.prodMap (contMDiffAt_symm_of_mem_maximalAtlas he hz)
    have hPhi' : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
        (fun p : ℝ × X => (Phi p.1).val.smooth.toHomeomorph p.2)
        (0, e.val.symm z) := by
      simpa only [z, e.val.left_inv hx] using hPhi
    have hchart : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e.val
        ((Phi 0).val.smooth.toHomeomorph (e.val.symm z)) := by
      rw [hPhi0]
      exact contMDiffAt_of_mem_maximalAtlas he (e.val.map_target hz)
    have hh := hchart.comp (0, z) (hPhi'.comp (0, z) hback)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hh
    exact hh.contDiffAt
  have hPzero : (fun w : ℂ => P (0, w)) =ᶠ[𝓝 z] id := by
    filter_upwards [e.val.open_target.mem_nhds hz] with w hw
    change e.val ((Phi 0).val.smooth.toHomeomorph (e.val.symm w)) = w
    rw [hPhi0, e.val.right_inv hw]
  have hPtime : HasDerivAt (fun t : ℝ => P (t, z)) a 0 := by
    simpa only [P, z, e.val.left_inv hx] using ha
  have hgzero : g 0 = z := by simp only [g, z, hPsi0]
  have hcomp := hasDerivAt_time_composition P g z a b
    (hP.differentiableAt (by simp)) hPzero hPtime hb hgzero
  have hcurve : ContinuousAt (fun t : ℝ => (Psi t).val.smooth.toHomeomorph x) 0 :=
    ContinuousAt.comp (f := fun t : ℝ => (t, x)) (x := (0 : ℝ))
      hPsi.continuousAt (continuousAt_id.prodMk continuousAt_const)
  have hsource : (Psi 0).val.smooth.toHomeomorph x ∈ e.val.source := by
    rw [hPsi0]
    exact hx
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [hcurve (e.val.open_source.mem_nhds hsource)] with t ht
  change e.val ((Phi t).val.smooth.toHomeomorph ((Psi t).val.smooth.toHomeomorph x)) =
    e.val ((Phi t).val.smooth.toHomeomorph
      (e.val.symm (e.val ((Psi t).val.smooth.toHomeomorph x))))
  rw [e.val.left_inv ht]

/-- An ordered finite composition has the sum of the prescribed native
velocities and a common positive interval of joint smoothness. -/
theorem exists_finite_composition_variation (R : ClosedRiemannSurface X)
    {ι : Type v} (l : List ι)
    (Phi : ι → ℝ → ↥(OrientedSurfaceAut.homotopyIdentitySubgroup R))
    (V : ι → (x : X) → RealSurfaceTangent R.toRiemannSurface x) :
    let := R.toRiemannAtlas.toChartedSpace
    (∀ i ∈ l, ∃ ε : ℝ, 0 < ε ∧
      (∀ x, (Phi i 0).val.smooth.toHomeomorph x = x) ∧
      ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
        (fun p : ℝ × X => (Phi i p.1).val.smooth.toHomeomorph p.2)
        (Ioo (-ε) ε ×ˢ univ) ∧
      ∀ (e : OriginalComplexChart R.toRiemannSurface) (x : X)
          (hx : x ∈ e.val.source),
        HasDerivAt (fun t : ℝ => e.val ((Phi i t).val.smooth.toHomeomorph x))
          (SmoothSurfaceEquiv.originalChartDifferentialEquiv e x hx (V i x)) 0) →
    ∃ ε : ℝ, 0 < ε ∧
      (∀ x, ((l.map (fun i => Phi i 0)).prod).val.smooth.toHomeomorph x = x) ∧
      ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
        (fun p : ℝ × X => ((l.map (fun i => Phi i p.1)).prod).val.smooth.toHomeomorph p.2)
        (Ioo (-ε) ε ×ˢ univ) ∧
      ∀ (e : OriginalComplexChart R.toRiemannSurface) (x : X)
          (hx : x ∈ e.val.source),
        HasDerivAt (fun t : ℝ => e.val
          (((l.map (fun i => Phi i t)).prod).val.smooth.toHomeomorph x))
          (SmoothSurfaceEquiv.originalChartDifferentialEquiv e x hx
            ((l.map (fun i => V i x)).sum)) 0 := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isRealManifold
  dsimp only
  induction l with
  | nil =>
      intro _
      refine ⟨1, zero_lt_one, fun _ => rfl, ?_, ?_⟩
      · exact contMDiffOn_snd
      · intro e x hx
        simp only [List.map_nil, List.sum_nil, List.prod_nil, map_zero]
        change HasDerivAt (fun _ : ℝ => e.val x) 0 0
        exact hasDerivAt_const (0 : ℝ) (e.val x)
  | cons i l ih =>
      intro h
      obtain ⟨ε₁, hε₁, hzero₁, hs₁, hv₁⟩ := h i (by simp)
      obtain ⟨ε₂, hε₂, hzero₂, hs₂, hv₂⟩ :=
        ih (fun j hj => h j (List.mem_cons_of_mem i hj))
      let ε := min ε₁ ε₂
      have hε : 0 < ε := lt_min hε₁ hε₂
      have hdom (δ : ℝ) (hδ : ε ≤ δ) :
          Ioo (-ε) ε ×ˢ (univ : Set X) ⊆ Ioo (-δ) δ ×ˢ univ := by
        intro p hp
        exact ⟨⟨(neg_le_neg hδ).trans_lt hp.1.1, hp.1.2.trans_le hδ⟩, hp.2⟩
      have hs₁' := hs₁.mono (hdom ε₁ (min_le_left _ _))
      have hs₂' := hs₂.mono (hdom ε₂ (min_le_right _ _))
      refine ⟨ε, hε, ?_, ?_, ?_⟩
      · intro x
        change (Phi i 0).val.smooth.toHomeomorph
          (((l.map (fun j => Phi j 0)).prod).val.smooth.toHomeomorph x) = x
        rw [hzero₂, hzero₁]
      · exact contMDiffOn_mul_family R ε (Phi i)
          (fun t => (l.map (fun j => Phi j t)).prod) hs₁' hs₂'
      · intro e x hx
        have hmem : Ioo (-ε) ε ×ˢ (univ : Set X) ∈ 𝓝 ((0 : ℝ), x) :=
          (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨by linarith, hε⟩, mem_univ _⟩
        have hd := hasDerivAt_mul_family R (Phi i)
          (fun t => (l.map (fun j => Phi j t)).prod) hzero₁ hzero₂ e x hx
          _ _ (hs₁'.contMDiffAt hmem) (hs₂'.contMDiffAt hmem)
          (hv₁ e x hx) (hv₂ e x hx)
        simpa only [List.map_cons, List.prod_cons, List.sum_cons, map_add] using hd

end LowDimensionalTopology.Geometry.Teichmuller.OriginalVectorVariation
