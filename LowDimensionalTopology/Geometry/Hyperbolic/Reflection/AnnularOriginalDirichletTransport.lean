module

public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularPairAllMirrorNielsenInvariance
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularDirichletContainment
public import LowDimensionalTopology.Geometry.Fuchsian.Dirichlet.NativeDirichletNearestCycles

/-! Actual Dirichlet area transport between the original annular native group
and that same group's original Cayley disc. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Hyperbolic
open Fuchsian Mobius Surfaces
local instance annularAreaSphereMeasurableSpace : MeasurableSpace ExtendedComplex :=
  borel ExtendedComplex
local instance annularAreaSphereBorelSpace : BorelSpace ExtendedComplex := ⟨rfl⟩

variable (E r x : ℝ) (hE : 1 < E) (hr : 0 < r)
  (hin : 1 + r < x) (hout : x + r < E)
local notation "P" => annularPairReflectionHalfPlaneData E r x hE hr hin hout
local notation "D" => HalfPlaneFuchsianGroup.cayleyData P
local notation "G" => annularPairReflectionGroup E r x (zero_lt_one.trans hE) hr
local notation "hNE" => annularPairReflectionDiscGroup_nonElementary E r x hE hr hin
local notation "K" =>
  HalfPlaneFuchsianGroup.cayleyCoordinate P ⁻¹' fuchsianNielsenCore D hNE

/-- Absence of elliptic elements makes every actual original point a free
Dirichlet center, including the Cayley image of the unit-circle point I. -/
theorem annularOriginalDiscPoint_isDirichletCenter (w : (D).domain.carrier) :
    IsDirichletCenter D w := by
  intro g hg
  by_contra hn
  have hne : g.val ≠ 1 := fun he => hn (Subtype.ext he)
  exact annularPairReflectionDiscGroup_noElliptic E r x hE hr hin hout
    g.val g.property hne ((D).fixed_interior_elliptic w g hn hg)

/-- Pulling the actual original disc Dirichlet region back by its genuine
Cayley coordinate puts it in the original native weak Dirichlet region. -/
theorem annularOriginalDirichlet_preimage_subset_nativeClosed (w : ℍ) :
    (P).cayleyCoordinate ⁻¹' dirichletDomain D ((P).cayleyCoordinate w) ⊆
      nativeClosedDirichlet G w := by
  let : MulAction (annularPairReflectionDiscGroup E r x (zero_lt_one.trans hE) hr)
      (D).domain.carrier := mobiusDomainAction (D).domain
  let e := annularPairCayleyGroupEquiv E r x (zero_lt_one.trans hE) hr
  intro z hz g
  by_cases hg : e g = 1
  · have hgone : g = 1 := e.injective (hg.trans e.map_one.symm)
    subst g
    exact le_rfl
  · have hlt := hz (e g) hg
    change (D).hyperbolicDist ((P).cayleyCoordinate z) ((P).cayleyCoordinate w) <
      (D).hyperbolicDist ((P).cayleyCoordinate z) (e g • (P).cayleyCoordinate w) at hlt
    rw [← annularPairCayleyGroupEquiv_action E r x hE hr hin hout g w,
      (P).cayleyCoordinate_hyperbolicDist,
      (P).cayleyCoordinate_hyperbolicDist] at hlt
    exact hlt.le

/-- Every original Dirichlet center has core area bounded by the actual
native closed Dirichlet clip at I, using fundamental-domain independence
and the exact original Cayley density transport. -/
theorem annularOriginalNielsenCoreArea_le_nativeClosedDirichlet
    (w : (D).domain.carrier) (hw : IsDirichletCenter D w) :
    fuchsianNielsenCoreArea D hNE (dirichletDomain D w) ≤
      volume (nativeClosedDirichlet G UpperHalfPlane.I ∩ K) := by
  let w₀ := (P).cayleyCoordinate UpperHalfPlane.I
  have hw₀ : IsDirichletCenter D w₀ :=
    annularOriginalDiscPoint_isDirichletCenter E r x hE hr hin hout w₀
  rw [fuchsianNielsenCoreArea_independent D hNE
    (dirichletDomain_fundamental D w hw) (dirichletDomain_fundamental D w₀ hw₀)]
  change (D).area (dirichletDomain D w₀ ∩ fuchsianNielsenCore D hNE) ≤ _
  rw [← (P).cayleyCoordinate_area_map,
    Measure.map_apply (P).cayleyCoordinate.continuous.measurable
      ((dirichletDomain_isOpen D w₀).measurableSet.inter
        (fuchsianNielsenCore_isOpen D hNE).measurableSet)]
  apply measure_mono
  intro z hz
  exact ⟨annularOriginalDirichlet_preimage_subset_nativeClosed E r x hE hr hin hout
    UpperHalfPlane.I hz.1, hz.2⟩

end LowDimensionalTopology.Geometry.Hyperbolic
