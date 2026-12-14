module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCuffArclength

/-!
# Actual cuff feet under a given reversing covering isometry

The map, covering isometry, and reversed parameter correspondence are given
explicitly for the same original curve. Their geometric construction is
separate. The conclusion concerns the same two ordered actual feet and the
existing full BV phase, including arbitrary original clocks and origins.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set
open scoped UpperHalfPlane ENNReal

namespace LowDimensionalTopology.Geometry.Surfaces
open LowDimensionalTopology.Geometry.Hyperbolic

variable {Y : Type} [TopologicalSpace Y] {R : RiemannSurface Y}
    {B : HyperbolicSurfaceModel R}

/-- The actual foot coordinate modulo the full length can be computed at
any of its real parameters, without selecting a new fundamental interval. -/
theorem originalCuffLengthCoordinate_coe_of_arclength_parameter
    (q : OriginalClosedGeodesic B)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → Y))
    {γ : ℝ → ℍ} {κ : ℝ → ℝ}
    (hγ : IsHGeodesicParam γ) (hκcont : Continuous κ) (hκmono : StrictMono κ)
    (hproj : ∀ t : ℝ, B.halfPlaneCover (γ (κ t)) = q.curve t)
    (hperiod : ∀ t : ℝ, κ (t + 1) = κ t + q.length.toReal)
    (c : range q.curve) (t : ℝ) (hpoint : q.curve t = c.val) :
    ((originalCuffLengthCoordinate q hq c : ℝ) : AddCircle q.length.toReal) =
      ((κ t - κ 0 : ℝ) : AddCircle q.length.toReal) := by
  let f : ℝ → AddCircle q.length.toReal := fun s => ((κ s - κ 0 : ℝ) : AddCircle q.length.toReal)
  have hf : Function.Periodic f 1 := by
    intro s
    dsimp only [f]
    rw [hperiod, show κ s + q.length.toReal - κ 0 =
      (κ s - κ 0) + q.length.toReal by ring]
    exact AddCircle.coe_add_period q.length.toReal (κ s - κ 0)
  let u := originalCuffPointTime q hq c
  have htime : ((u : ℝ) : AddCircle (1 : ℝ)) = (t : AddCircle (1 : ℝ)) := by
    apply hq
    rw [q.periodic.lift_coe, q.periodic.lift_coe]
    exact (originalCuffPointTime_spec q hq c).trans hpoint.symm
  rw [originalCuffLengthCoordinate_of_arclength_coordinate q hq hγ hκcont hκmono hproj]
  change f u = f t
  calc
    f u = hf.lift ((u : ℝ) : AddCircle (1 : ℝ)) := (hf.lift_coe _).symm
    _ = hf.lift (t : AddCircle (1 : ℝ)) := congrArg hf.lift htime
    _ = f t := hf.lift_coe _

/-- The image under the specified map of the same actual cuff foot. -/
def originalCuffReflectionFoot (q : OriginalClosedGeodesic B) (J : Y ≃ₜ Y)
    (hJcuff : J '' range q.curve = range q.curve) (c : range q.curve) : range q.curve :=
  ⟨J c.val, by
    have hmem : J c.val ∈ J '' range q.curve := mem_image_of_mem J c.property
    exact (congrArg (fun s : Set Y => J c.val ∈ s) hJcuff).mp hmem⟩

/-- A given actual covering isometry reversing the given cuff parameter
inverts the full BV phase of its two image feet. The covering and parameter
correspondences are explicit geometric inputs for this same map. -/
theorem originalCuffTwistPhase_of_reversing_covering_isometry
    (q : OriginalClosedGeodesic B)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → Y))
    (J : Y ≃ₜ Y) (hJcuff : J '' range q.curve = range q.curve)
    (ι : ℍ ≃ᵢ ℍ)
    (hcover : ∀ z : ℍ, B.halfPlaneCover (ι z) = J (B.halfPlaneCover z))
    {γ : ℝ → ℍ} {κ σ : ℝ → ℝ}
    (hγ : IsHGeodesicParam γ) (hκcont : Continuous κ) (hκmono : StrictMono κ)
    (hproj : ∀ t : ℝ, B.halfPlaneCover (γ (κ t)) = q.curve t)
    (hperiod : ∀ t : ℝ, κ (t + 1) = κ t + q.length.toReal)
    (hσ : StrictAnti σ) (hlift : ∀ t : ℝ, ι (γ (κ t)) = γ (κ (σ t)))
    (c₀ c₁ : range q.curve) :
    originalCuffTwistPhase q hq (originalCuffReflectionFoot q J hJcuff c₀)
        (originalCuffReflectionFoot q J hJcuff c₁) =
      (originalCuffTwistPhase q hq c₀ c₁)⁻¹ := by
  have hdist (s t : ℝ) : dist (κ (σ s)) (κ (σ t)) = dist (κ s) (κ t) := by
    calc
      _ = dist (γ (κ (σ s))) (γ (κ (σ t))) := (hγ.1.dist_eq _ _).symm
      _ = dist (ι (γ (κ s))) (ι (γ (κ t))) := by rw [hlift, hlift]
      _ = dist (γ (κ s)) (γ (κ t)) := ι.dist_eq _ _
      _ = _ := hγ.1.dist_eq _ _
  have hordered (s t : ℝ) (hst : s ≤ t) :
      κ (σ t) - κ (σ s) = -(κ t - κ s) := by
    have hanti := hκmono.monotone (hσ.antitone hst)
    have hmono := hκmono.monotone hst
    have hh := hdist s t
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hanti),
      abs_of_nonpos (sub_nonpos.mpr hmono)] at hh
    linarith
  have hdifference (s t : ℝ) : κ (σ t) - κ (σ s) = -(κ t - κ s) := by
    rcases le_total s t with hst | hts
    · exact hordered s t hst
    · have hh := hordered t s hts
      linarith
  have hcoordinate (c : range q.curve) :
      ((originalCuffLengthCoordinate q hq (originalCuffReflectionFoot q J hJcuff c) : ℝ) :
        AddCircle q.length.toReal) =
      ((κ (σ (originalCuffPointTime q hq c)) - κ 0 : ℝ) : AddCircle q.length.toReal) := by
    apply originalCuffLengthCoordinate_coe_of_arclength_parameter q hq
      hγ hκcont hκmono hproj hperiod
    change q.curve (σ (originalCuffPointTime q hq c)) = J c.val
    rw [← hproj, ← hlift, hcover, hproj, originalCuffPointTime_spec]
  let u₀ := originalCuffPointTime q hq c₀
  let u₁ := originalCuffPointTime q hq c₁
  have hvalue :
      (κ (σ u₁) - κ 0) - (κ (σ u₀) - κ 0) =
        -((κ u₁ - κ 0) - (κ u₀ - κ 0)) := by
    have hh := hdifference u₀ u₁
    linarith
  have hclass := congrArg (fun a : ℝ => (a : AddCircle q.length.toReal)) hvalue
  simp only [AddCircle.coe_sub, AddCircle.coe_neg] at hclass
  unfold originalCuffTwistPhase originalCuffSignedDisplacement
  simp only [AddCircle.coe_sub]
  rw [hcoordinate c₁, hcoordinate c₀,
    originalCuffLengthCoordinate_of_arclength_coordinate q hq hγ hκcont hκmono hproj c₁,
    originalCuffLengthCoordinate_of_arclength_coordinate q hq hγ hκcont hκmono hproj c₀]
  simp only [AddCircle.coe_sub]
  rw [hclass]
  exact AddCircle.toCircle_neg _

end LowDimensionalTopology.Geometry.Surfaces
