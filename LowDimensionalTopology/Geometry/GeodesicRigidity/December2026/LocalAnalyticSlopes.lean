module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.December2026.LocalAnalyticAdditive
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Analysis.Real.Cardinality

@[expose] public section
noncomputable section

open Set

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.December2026

/-- The additive-analytic lemma, expressed in the original parametrization of an injective map. -/
theorem unique_slope_of_analytic_cover (B F : ℝ →+ ℝ) (hB : Function.Injective B)
    (hcover : AnalyticGraphCover B F) :
    ∃! c : ℝ, (range (F - (AddMonoidHom.mulLeft c).comp B)).Countable := by
  classical
  let U := B.range
  let f (y : ℝ) := F (Function.invFun B y)
  have hinv (x : ℝ) : Function.invFun B (B x) = x := Function.leftInverse_invFun hB x
  have hU : ¬ (U : Set ℝ).Countable := by
    change ¬ (range B).Countable
    intro hc
    apply Set.not_countable_univ (countable_of_injective_of_countable_image hB.injOn ?_)
    simpa only [image_univ] using hc
  have hadd : ∀ x ∈ U, ∀ y ∈ U, f (x + y) = f x + f y := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    dsimp only [f]
    rw [← map_add B, hinv, hinv, hinv, map_add]
  have hcov : AnalyticGraphCover (fun y : U ↦ (y : ℝ)) (fun y ↦ f y) := by
    obtain ⟨C, hC, hcov⟩ := hcover
    refine ⟨C, hC, fun y ↦ ?_⟩
    obtain ⟨x, hx⟩ := y.2
    obtain ⟨b, hb, hxb, he⟩ := hcov x
    have hfx : f (B x) = F x := by dsimp only [f]; rw [hinv]
    refine ⟨b, hb, ?_, ?_⟩
    · change (y : ℝ) ∈ b.domain
      rwa [← hx]
    · change b.map (y : ℝ) = f (y : ℝ)
      simpa only [← hx, hfx] using he
  have heq (c : ℝ) : ((fun y ↦ f y - c * y) '' (U : Set ℝ)) =
      range (F - (AddMonoidHom.mulLeft c).comp B) := by
    ext z
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      refine ⟨x, ?_⟩
      change F x - c * B x = F (Function.invFun B (B x)) - c * B x
      rw [hinv]
    · rintro ⟨x, rfl⟩
      refine ⟨B x, ⟨x, rfl⟩, ?_⟩
      change F (Function.invFun B (B x)) - c * B x = F x - c * B x
      rw [hinv]
  obtain ⟨c, hc⟩ := analytic_additive_rigidity U hU f hadd hcov
  refine ⟨c, by simpa only [heq c] using hc, fun d hd ↦ ?_⟩
  apply unique_analytic_additive_slope hU (b := c) (f := f)
  · simpa only [heq d] using hd
  · exact hc

end LowDimensionalTopology.Geometry.GeodesicRigidity.December2026
