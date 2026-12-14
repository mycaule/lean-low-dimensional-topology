/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Topology.CircleAnnulusConnector
public import LowDimensionalTopology.Geometry.Surfaces.Covering.PlaneUniversalDeck
public import LowDimensionalTopology.Geometry.Surfaces.Euclidean.EuclideanQuotientSurfaces

/-! A parametrized collar on a surface uniformized by the complex plane,
using the original deck translation and its period exponential. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Surfaces

open DiscreteGroups

variable {X : Type} [TopologicalSpace X]

private theorem plane_localHomeomorph_descends
    (p : ℂ → X) (hp : IsLocalHomeomorph p) (b : ℂ) (hb : b ≠ 0)
    (hper : Function.Periodic p b) :
    ∃ q : {z : ℂ // z ≠ 0} → X, IsLocalHomeomorph q ∧ q ∘ complexPeriodExponential b = p := by
  let F := complexPeriodExponential b
  have hs := (complexPeriodExponential_isQuotientMap b hb).surjective
  obtain ⟨G, hG⟩ := hs.hasRightInverse
  let q := p ∘ G
  have hcomp : q ∘ F = p := by
    funext z
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp
      ((complexPeriodExponential_fiber_iff b hb _ _).mp (hG (F z)))
    have h : G (F z) = z + n • b := by rw [hn, add_sub_cancel]
    change p (G (F z)) = _
    rw [h, hper.zsmul n]
  have hF : IsLocalHomeomorph F := by
    have hne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    exact (Complex.isCoveringMap_exp.comp_homeomorph
      (Homeomorph.mulLeft₀ _ (div_ne_zero hne hb))).isLocalHomeomorph
  have hqF : IsLocalHomeomorph (q ∘ F) := hcomp.symm ▸ hp
  have hq : IsLocalHomeomorphOn q (F '' univ) := hqF.isLocalHomeomorphOn.of_comp_right hF.isLocalHomeomorphOn
  refine ⟨q, isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr ?_, hcomp⟩
  simpa only [image_univ, show range F = univ from hs.range_eq] using hq

/-- The actual deck displacement gives a punctured plane in which a
single traversal closes. The null-homotopic case uses the plane itself. -/
theorem hasClosedCircleAnnulus_of_plane_cover (R : RiemannSurface X)
    (p : ℂ → X) (hp : IsCoveringMap p) (hs : Function.Surjective p)
    (ha : RiemannAnalyticMap complexPlaneRiemannSurface.toRiemannAtlas R.toRiemannAtlas p)
    {c : Circle → X} (hc : IsEmbedding c) :
    HasClosedCircleAnnulus c := by
  let := R.t2Space
  obtain ⟨v, hv, h01⟩ := exists_circle_connector hc.continuous p hp hs
  obtain ⟨d, hd⟩ := covering_exists_deck_map hp _ _ h01
  obtain ⟨b, hb⟩ := planeDeckMobiusRange_translations R.toRiemannAtlas p hp ha _ ⟨d, rfl⟩
  have hdeck (z : ℂ) : d • z = z + b := by
    apply OnePoint.coe_injective
    rw [← planeDeckMobiusHom_apply R.toRiemannAtlas p hp ha, hb, mobiusTranslation_coe]
  rw [hdeck] at hd
  by_cases hzero : b = 0
  · rw [hzero, add_zero] at hd
    exact hasClosedCircleAnnulus_of_planar_connector hc p hp.isLocalHomeomorph
      id IsOpenEmbedding.id v hv hd
  have hper : Function.Periodic p b := fun z => by rw [← hdeck, deck.proj_smul d z]
  obtain ⟨q, hq, he⟩ := plane_localHomeomorph_descends p hp.isLocalHomeomorph b hzero hper
  apply hasClosedCircleAnnulus_of_planar_connector hc q hq Subtype.val
    (isOpen_ne_fun continuous_id continuous_const).isOpenEmbedding_subtypeVal
    ((complexPeriodExponential b).comp v) (fun t => (congrFun he (v t)).trans (hv t))
  symm
  apply (complexPeriodExponential_fiber_iff b hzero (v 1) (v 0)).mpr
  rw [← hd, add_sub_cancel_left]
  exact AddSubgroup.mem_zmultiples b


end LowDimensionalTopology.Geometry.Surfaces
