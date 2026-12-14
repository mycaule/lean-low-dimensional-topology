/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicShortArcClocks
public import Mathlib.Topology.Order.IntermediateValue

/-! Actual lifted subarcs in the increasing covering clock of an original geodesic. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane unitInterval

namespace LowDimensionalTopology.Geometry.Surfaces

variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X} {M : HyperbolicSurfaceModel R}

/-- The actual affine interval on the unit-speed covering line. -/
def originalAxisClockLift (η : ℝ → ℍ) (hη : Continuous η) (κ : ℝ → ℝ) (s t : ℝ) : C(I, ℍ) :=
  ⟨fun u => η (κ s + (κ t - κ s) * (u : ℝ)), hη.comp (by fun_prop)⟩

/-- The same subarc projected to the original surface. -/
def OriginalClosedGeodesic.axisClockPath (q : OriginalClosedGeodesic M)
    (η : ℝ → ℍ) (hη : Continuous η) (κ : ℝ → ℝ)
    (hproj : ∀ r, M.halfPlaneCover (η (κ r)) = q.curve r) (s t : ℝ) :
    Path (q.curve s) (q.curve t) where
  toContinuousMap := ⟨fun u => M.halfPlaneCover (originalAxisClockLift η hη κ s t u),
    M.halfPlaneCover_covering.continuous.comp (originalAxisClockLift η hη κ s t).continuous⟩
  source' := by simpa only [originalAxisClockLift, ContinuousMap.coe_mk, Icc.coe_zero, mul_zero,
    add_zero] using hproj s
  target' := by simpa only [originalAxisClockLift, ContinuousMap.coe_mk, Icc.coe_one, mul_one,
    add_sub_cancel] using hproj t

/-- Every point on the lifted interval is a point of the actual original
clock between the two selected endpoint times, in either orientation. -/
theorem originalAxisClockLift_exists_time (η : ℝ → ℍ) (hη : Continuous η)
    (κ : ℝ → ℝ) (hκ : Continuous κ) (hmono : StrictMono κ) (s t : ℝ) (u : I) :
    ∃ r ∈ uIcc s t, originalAxisClockLift η hη κ s t u = η (κ r) := by
  have hmem : κ s + (κ t - κ s) * (u : ℝ) ∈ uIcc (κ s) (κ t) := by
    rcases le_total (κ s) (κ t) with hst | hts
    · rw [uIcc_of_le hst]
      constructor <;> nlinarith [u.property.1, u.property.2]
    · rw [uIcc_of_ge hts]
      constructor <;> nlinarith [u.property.1, u.property.2]
  have himage := hκ.continuousOn.image_uIcc_of_monotoneOn (hmono.monotone.monotoneOn (uIcc s t))
  obtain ⟨r, hr, hkr⟩ := himage.symm ▸ hmem
  exact ⟨r, hr, congrArg η hkr.symm⟩

/-- The projected interval has exactly the expected original trace support. -/
theorem OriginalClosedGeodesic.axisClockPath_point (q : OriginalClosedGeodesic M)
    (η : ℝ → ℍ) (hη : Continuous η) (κ : ℝ → ℝ) (hκ : Continuous κ) (hmono : StrictMono κ)
    (hproj : ∀ r, M.halfPlaneCover (η (κ r)) = q.curve r) (s t : ℝ) (u : I) :
    ∃ r ∈ uIcc s t, q.axisClockPath η hη κ hproj s t u = q.curve r := by
  obtain ⟨r, hr, he⟩ := originalAxisClockLift_exists_time η hη κ hκ hmono s t u
  exact ⟨r, hr, (congrArg M.halfPlaneCover he).trans (hproj r)⟩

theorem mem_halfOpen_of_mem_uIcc {s t r : ℝ} (hs : s ∈ Ico 0 1) (ht : t ∈ Ico 0 1)
    (hr : r ∈ uIcc s t) : r ∈ Ico (0 : ℝ) 1 := by
  rcases le_total s t with hst | hts
  · rw [uIcc_of_le hst] at hr
    exact ⟨hs.1.trans hr.1, hr.2.trans_lt ht.2⟩
  · rw [uIcc_of_ge hts] at hr
    exact ⟨ht.1.trans hr.1, hr.2.trans_lt hs.2⟩

/-- A subperiod of a simple original geodesic is an actual embedded arc. -/
theorem OriginalClosedGeodesic.axisClockPath_injective (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (η : ℝ → ℍ) (hη : Isometry η) (κ : ℝ → ℝ) (hκ : Continuous κ) (hmono : StrictMono κ)
    (hproj : ∀ r, M.halfPlaneCover (η (κ r)) = q.curve r)
    {s t : ℝ} (hs : s ∈ Ico 0 1) (ht : t ∈ Ico 0 1) (hst : s ≠ t) :
    Function.Injective (q.axisClockPath η hη.continuous κ hproj s t) := by
  intro u v huv
  obtain ⟨r, hr, hru⟩ := originalAxisClockLift_exists_time η hη.continuous κ hκ hmono s t u
  obtain ⟨w, hw, hwv⟩ := originalAxisClockLift_exists_time η hη.continuous κ hκ hmono s t v
  have hrw : r = w := q.injOn_halfOpen_clock hq
    (mem_halfOpen_of_mem_uIcc hs ht hr) (mem_halfOpen_of_mem_uIcc hs ht hw)
    (((congrArg M.halfPlaneCover hru).trans (hproj r)).symm.trans
      (huv.trans ((congrArg M.halfPlaneCover hwv).trans (hproj w))))
  have harg := hη.injective (hru.trans ((congrArg (fun z => η (κ z)) hrw).trans hwv.symm))
  apply Subtype.ext
  have hne : κ t - κ s ≠ 0 := sub_ne_zero.mpr (hmono.injective.ne hst.symm)
  exact mul_left_cancel₀ hne (add_left_cancel harg)

/-- Interior parameters of a forward interval give interior original times. -/
theorem OriginalClosedGeodesic.axisClockPath_interior_point (q : OriginalClosedGeodesic M)
    (η : ℝ → ℍ) (hη : Isometry η) (κ : ℝ → ℝ) (hκ : Continuous κ) (hmono : StrictMono κ)
    (hproj : ∀ r, M.halfPlaneCover (η (κ r)) = q.curve r)
    {s t : ℝ} (hst : s < t) {u : I} (hu : u ∈ Ioo (0 : I) 1) :
    ∃ r ∈ Ioo s t, q.axisClockPath η hη.continuous κ hproj s t u = q.curve r := by
  obtain ⟨r, _, hr⟩ := originalAxisClockLift_exists_time η hη.continuous κ hκ hmono s t u
  have harg := hη.injective hr
  change κ s + (κ t - κ s) * (u : ℝ) = κ r at harg
  have hu0 : (0 : ℝ) < u := hu.1
  have hu1 : (u : ℝ) < 1 := hu.2
  have hstκ := hmono hst
  have hsr : s < r := hmono.lt_iff_lt.mp (by nlinarith : κ s < κ r)
  have hrt : r < t := hmono.lt_iff_lt.mp (by nlinarith : κ r < κ t)
  exact ⟨r, ⟨hsr, hrt⟩, (congrArg M.halfPlaneCover hr).trans (hproj r)⟩

/-- Its lifted endpoint distance is the literal arclength difference. -/
theorem originalAxisClockLift_dist (η : ℝ → ℍ) (hη : Isometry η)
    (κ : ℝ → ℝ) (s t : ℝ) :
    dist (originalAxisClockLift η hη.continuous κ s t 0)
      (originalAxisClockLift η hη.continuous κ s t 1) = |κ t - κ s| := by
  simp only [originalAxisClockLift, ContinuousMap.coe_mk, Icc.coe_zero, Icc.coe_one, mul_zero,
    add_zero, mul_one, add_sub_cancel, hη.dist_eq, Real.dist_eq, abs_sub_comm]

end LowDimensionalTopology.Geometry.Surfaces
