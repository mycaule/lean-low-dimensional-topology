/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedPantsCutChambers
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.PantsNielsenExtension
import all LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.PantsNielsenExtension

/-!
# Actual completed-cut fibres and adjacent universal-cover chambers

The closed kernel of each exact chosen-lift stabilizer retains the whole
completed cut. Its points over one original point are identified with the
entire family of actual universal-cover chambers incident to a prescribed
lift of that point. This accounts for different components and distinct sides
of a self-glued component in the same literal construction.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace LowDimensionalTopology.Geometry.Surfaces

open Hyperbolic Mobius DiscreteGroups DiscreteGroups.Action
open LowDimensionalTopology.Geometry.Teichmuller

variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X} (M : HyperbolicSurfaceModel R)

local instance cutFiberDiscAction : MulAction M.group extendedUnitDisc :=
  mobiusDomainAction (unitDiscMobiusInvariantDomain M.group M.invariant)
local instance cutFiberDiscContinuous : ContinuousConstSMul M.group extendedUnitDisc :=
  mobiusDomainContinuousConstSMul (unitDiscMobiusInvariantDomain M.group M.invariant)

/-- Equal translated chosen chambers give equal exact-stabilizer points
over a prescribed original lift. -/
theorem HyperbolicSurfaceModel.cutKernel_eq_of_chamber_images
    (P : Set X) (s : M.discCover ⁻¹' P) (u : extendedUnitDisc) (g h : M.group)
    (him : (fun v : extendedUnitDisc => g • v) '' connectedComponentIn (M.discCover ⁻¹' P) s.val =
      (fun v : extendedUnitDisc => h • v) '' connectedComponentIn (M.discCover ⁻¹' P) s.val) :
    (pantsNielsenExtensionModel M P s).discCover (g⁻¹ • u) =
      (pantsNielsenExtensionModel M P s).discCover (h⁻¹ • u) := by
  let N := pantsNielsenExtensionModel M P s
  let d : M.group := h⁻¹ * g
  have hdimage : (fun v : extendedUnitDisc => d • v) ''
      connectedComponentIn (M.discCover ⁻¹' P) s.val = connectedComponentIn (M.discCover ⁻¹' P) s.val := by
    have he := congrArg (Set.image (fun v : extendedUnitDisc => h⁻¹ • v)) him
    simpa only [image_image, ← mul_smul, inv_mul_cancel, one_smul, image_id', d] using he
  have hdmem := (mem_pantsStabilizer_iff_component_image M P s d).mpr hdimage
  let dN : N.group := ⟨d.val, hdmem⟩
  have hact : dN • (g⁻¹ • u) = h⁻¹ • u := by
    change (h⁻¹ * g) • (g⁻¹ • u) = _
    simp only [mul_smul, smul_inv_smul]
  have hh := N.discCover_smul dN (g⁻¹ • u)
  rw [hact] at hh
  exact hh.symm

/-- Equal exact-stabilizer points determine the same entire translated
chosen chamber. The original free deck action is essential here. -/
theorem HyperbolicSurfaceModel.chamber_images_eq_of_cutKernel_eq
    (P : Set X) (s : M.discCover ⁻¹' P) (u : extendedUnitDisc) (g h : M.group)
    (he : (pantsNielsenExtensionModel M P s).discCover (g⁻¹ • u) =
      (pantsNielsenExtensionModel M P s).discCover (h⁻¹ • u)) :
    (fun v : extendedUnitDisc => g • v) '' connectedComponentIn (M.discCover ⁻¹' P) s.val =
      (fun v : extendedUnitDisc => h • v) '' connectedComponentIn (M.discCover ⁻¹' P) s.val := by
  let N := pantsNielsenExtensionModel M P s
  let := M.discAction_isCancelSMul
  obtain ⟨d, hd⟩ := (N.discCover_eq_iff_exists_smul (g⁻¹ • u) (h⁻¹ • u)).mp he
  let dM : M.group := ⟨d.val, d.property.1⟩
  have hdp : dM.val ∈ pantsNielsenStabilizer M P s := d.property
  have hdC := (mem_pantsStabilizer_iff_component_image M P s dM).mp hdp
  have hg : g = h * dM := by
    apply IsCancelSMul.right_cancel _ _ (g⁻¹ • u)
    rw [smul_inv_smul]
    change u = h • (d • (g⁻¹ • u))
    rw [hd, smul_inv_smul]
  rw [hg]
  calc
    (fun v : extendedUnitDisc => (h * dM) • v) '' connectedComponentIn (M.discCover ⁻¹' P) s.val =
        (fun v : extendedUnitDisc => h • v) ''
          ((fun v : extendedUnitDisc => dM • v) '' connectedComponentIn (M.discCover ⁻¹' P) s.val) := by
      rw [image_image]
      rfl
    _ = _ := congrArg (Set.image (fun v : extendedUnitDisc => h • v)) hdC

variable (L : Set (Set X))
  (seed : ∀ P : {P : Set X // P ∈ geodesicComplementComponents L}, M.discCover ⁻¹' P.val)

/-- The fibre over a prescribed original lift in the disjoint union of the
literal closed exact-stabilizer kernels of all actual cut components. -/
def geodesicClosedKernelFiber (u : extendedUnitDisc) : Type :=
  Σ P : {P : Set X // P ∈ geodesicComplementComponents L},
    {y : closure (pantsNielsenKernel M P.val (seed P)) //
      pantsNielsenExtensionProjection M P.val (seed P) y.val = M.discCover u}

/-- A completed-kernel point and an actual incident native chamber agree
when the same genuine ambient deck element moves their closed lift and its
entire chosen chamber to the prescribed original lift. -/
def geodesicClosedKernelFiberChamberRel (u : extendedUnitDisc)
    (a : geodesicClosedKernelFiber M L seed u) (D : Set extendedUnitDisc) : Prop :=
  ∃ g : M.group,
    (pantsNielsenExtensionModel M a.1.val (seed a.1)).discCover (g⁻¹ • u) = a.2.val.val ∧
      (fun v : extendedUnitDisc => g • v) ''
        connectedComponentIn (M.discCover ⁻¹' a.1.val) (seed a.1).val = D

/-- Every actual completed-kernel point supplies an entire native chamber
incident to the fixed original lift, without losing self-gluing sides. -/
theorem geodesicClosedKernelFiber_exists_chamber (u : extendedUnitDisc)
    (a : geodesicClosedKernelFiber M L seed u) :
    ∃ D ∈ cutAdjacentComponents (M.discCover ⁻¹' ⋃₀ L) u,
      geodesicClosedKernelFiberChamberRel M L seed u a D := by
  let P := a.1
  let s := seed P
  let N := pantsNielsenExtensionModel M P.val s
  let C := connectedComponentIn (M.discCover ⁻¹' P.val) s.val
  obtain ⟨v, hv⟩ := N.discCover_surjective a.2.val.val
  have hvcl : v ∈ closure C := by
    rw [← pantsNielsenExtensionModel_preimage_closure_kernel M P.val s]
    change N.discCover v ∈ closure (pantsNielsenKernel M P.val s)
    rw [hv]
    exact a.2.val.property
  have hvu : M.discCover v = M.discCover u :=
    (pantsNielsenExtensionProjection_discCover M P.val s v).symm.trans
      ((congrArg (pantsNielsenExtensionProjection M P.val s) hv).trans a.2.property)
  obtain ⟨g, hgv⟩ := (M.discCover_eq_iff_exists_smul v u).mp hvu
  let e : extendedUnitDisc ≃ₜ extendedUnitDisc := Homeomorph.smul g
  let D := e '' C
  have hsK : s.val ∈ (M.discCover ⁻¹' ⋃₀ L)ᶜ := by
    obtain ⟨x, _hx, hPx⟩ := P.property
    exact connectedComponentIn_subset (⋃₀ L)ᶜ x (hPx.symm ▸ s.property)
  have hfull : C = connectedComponentIn (M.discCover ⁻¹' ⋃₀ L)ᶜ s.val :=
    M.geodesicComplement_chosenLift_eq_full_component L P.val P.property s
  have hD : connectedComponentIn (M.discCover ⁻¹' ⋃₀ L)ᶜ (g • s.val) = D := by
    have heK : e '' (M.discCover ⁻¹' ⋃₀ L)ᶜ = (M.discCover ⁻¹' ⋃₀ L)ᶜ := M.discCut_image_compl L g
    rw [show D = e '' C from rfl, hfull, e.image_connectedComponentIn hsK, heK]
    rfl
  have hgsK : g • s.val ∈ (M.discCover ⁻¹' ⋃₀ L)ᶜ := by
    change M.discCover (g • s.val) ∉ ⋃₀ L
    rwa [M.discCover_smul]
  have huD : u ∈ closure D := by
    rw [show D = e '' C from rfl, ← e.image_closure]
    exact ⟨v, hvcl, hgv⟩
  refine ⟨D, ⟨g • s.val, hgsK, hD, huD⟩, g, ?_, rfl⟩
  have hgu : g⁻¹ • u = v := by rw [← hgv, inv_smul_smul]
  change N.discCover (g⁻¹ • u) = _
  rwa [hgu]

/-- A point of the genuine closed kernel has only one associated actual
incident native chamber, regardless of the chosen orbit representative. -/
theorem geodesicClosedKernelFiber_chamber_unique (u : extendedUnitDisc)
    (a : geodesicClosedKernelFiber M L seed u) (D E : Set extendedUnitDisc)
    (hD : geodesicClosedKernelFiberChamberRel M L seed u a D)
    (hE : geodesicClosedKernelFiberChamberRel M L seed u a E) : D = E := by
  obtain ⟨g, hg, hgD⟩ := hD
  obtain ⟨h, hh, hhE⟩ := hE
  exact hgD.symm.trans ((M.chamber_images_eq_of_cutKernel_eq a.1.val (seed a.1) u g h
    (hg.trans hh.symm)).trans hhE)

/-- Every actual translated chosen chamber projects onto its entire
original complementary component. -/
theorem HyperbolicSurfaceModel.geodesicComplement_translated_chosenLift_image
    (hL : L.Finite)
    (hgeo : ∀ T ∈ L, ∃ q : OriginalClosedGeodesic M, range q.curve = T)
    (P : {P : Set X // P ∈ geodesicComplementComponents L}) (g : M.group) :
    M.discCover '' ((fun v : extendedUnitDisc => g • v) ''
      connectedComponentIn (M.discCover ⁻¹' P.val) (seed P).val) = P.val := by
  have hconn := (M.geodesicComplement_open_pathConnected L hL hgeo P.val P.property).2
  have hi := discCover_component_image M P.val hconn (seed P)
  rw [image_image]
  convert hi using 1
  congr 1
  funext v
  exact M.discCover_smul g v

/-- Every entire actual incident native chamber supplies a point of the
correct literal closed kernel over the prescribed original point. -/
theorem geodesicClosedKernelFiber_exists_of_chamber
    (hL : L.Finite)
    (hgeo : ∀ T ∈ L, ∃ q : OriginalClosedGeodesic M, range q.curve = T)
    (u : extendedUnitDisc) (D : Set extendedUnitDisc)
    (hD : D ∈ cutAdjacentComponents (M.discCover ⁻¹' ⋃₀ L) u) :
    ∃ a : geodesicClosedKernelFiber M L seed u,
      geodesicClosedKernelFiberChamberRel M L seed u a D := by
  classical
  obtain ⟨v, hvK, hvD, huD⟩ := hD
  have hvcut : M.discCover v ∈ (⋃₀ L)ᶜ := hvK
  let P : {P : Set X // P ∈ geodesicComplementComponents L} :=
    ⟨connectedComponentIn (⋃₀ L)ᶜ (M.discCover v), M.discCover v, hvcut, rfl⟩
  let s := seed P
  let C := connectedComponentIn (M.discCover ⁻¹' P.val) s.val
  let N := pantsNielsenExtensionModel M P.val s
  have hvP : M.discCover v ∈ P.val := mem_connectedComponentIn hvcut
  have hCsP : M.discCover '' C = P.val :=
    discCover_component_image M P.val
      (M.geodesicComplement_open_pathConnected L hL hgeo P.val P.property).2 s
  obtain ⟨w, hwC, hwv⟩ := hCsP.symm ▸ hvP
  obtain ⟨g, hgw⟩ := (M.discCover_eq_iff_exists_smul w v).mp hwv
  let e : extendedUnitDisc ≃ₜ extendedUnitDisc := Homeomorph.smul g
  have hsK : s.val ∈ (M.discCover ⁻¹' ⋃₀ L)ᶜ := by
    change M.discCover s.val ∈ (⋃₀ L)ᶜ
    exact connectedComponentIn_subset (⋃₀ L)ᶜ (M.discCover v) s.property
  have hfull : C = connectedComponentIn (M.discCover ⁻¹' ⋃₀ L)ᶜ s.val :=
    M.geodesicComplement_chosenLift_eq_full_component L P.val P.property s
  have heK : e '' (M.discCover ⁻¹' ⋃₀ L)ᶜ = (M.discCover ⁻¹' ⋃₀ L)ᶜ := M.discCut_image_compl L g
  have hgfull : e '' C = connectedComponentIn (M.discCover ⁻¹' ⋃₀ L)ᶜ (g • s.val) := by
    rw [hfull, e.image_connectedComponentIn hsK, heK]
    rfl
  have hvg : v ∈ e '' C := ⟨w, hwC, hgw⟩
  have hgD : e '' C = D := hgfull.trans ((connectedComponentIn_eq (hgfull ▸ hvg)).trans hvD)
  have huimage : u ∈ e '' closure C := by
    rw [e.image_closure, hgD]
    exact huD
  obtain ⟨z, hzcl, hgz⟩ := huimage
  have hgu : g⁻¹ • u = z := by
    rw [← hgz]
    exact inv_smul_smul g z
  have hgcl : g⁻¹ • u ∈ closure C := hgu.symm ▸ hzcl
  have hyK : N.discCover (g⁻¹ • u) ∈ closure (pantsNielsenKernel M P.val s) := by
    change g⁻¹ • u ∈ N.discCover ⁻¹' closure (pantsNielsenKernel M P.val s)
    rw [pantsNielsenExtensionModel_preimage_closure_kernel]
    exact hgcl
  let y : closure (pantsNielsenKernel M P.val s) := ⟨N.discCover (g⁻¹ • u), hyK⟩
  have hyproj : pantsNielsenExtensionProjection M P.val s y.val = M.discCover u := by
    change pantsNielsenExtensionProjection M P.val s (N.discCover (g⁻¹ • u)) = _
    rw [pantsNielsenExtensionProjection_discCover, M.discCover_smul]
  let a : geodesicClosedKernelFiber M L seed u := ⟨P, y, hyproj⟩
  exact ⟨a, g, rfl, hgD⟩

/-- The same entire actual native chamber cannot represent different
points in the disjoint union of the completed original components. -/
theorem geodesicClosedKernelFiber_point_unique
    (hL : L.Finite)
    (hgeo : ∀ T ∈ L, ∃ q : OriginalClosedGeodesic M, range q.curve = T)
    (u : extendedUnitDisc) (a b : geodesicClosedKernelFiber M L seed u)
    (D : Set extendedUnitDisc)
    (ha : geodesicClosedKernelFiberChamberRel M L seed u a D)
    (hb : geodesicClosedKernelFiberChamberRel M L seed u b D) : a = b := by
  rcases a with ⟨P, a⟩
  rcases b with ⟨Q, b⟩
  obtain ⟨g, hg, hgD⟩ := ha
  obtain ⟨h, hh, hhD⟩ := hb
  have hP := M.geodesicComplement_translated_chosenLift_image L seed hL hgeo P g
  have hQ := M.geodesicComplement_translated_chosenLift_image L seed hL hgeo Q h
  rw [hgD] at hP
  rw [hhD] at hQ
  have hPQ : P = Q := Subtype.ext (hP.symm.trans hQ)
  cases hPQ
  have hpoints := M.cutKernel_eq_of_chamber_images P.val (seed P) u g h (hgD.trans hhD.symm)
  have hab : a = b := Subtype.ext (Subtype.ext (hg.symm.trans (hpoints.trans hh)))
  subst b
  rfl

/-- The actual disjoint completed-kernel fibre is equivalent to the entire
actual incident native chamber family. Finiteness and the number two are not
assumptions of this equivalence. -/
def geodesicClosedKernelFiberChamberEquiv
    (hL : L.Finite)
    (hgeo : ∀ T ∈ L, ∃ q : OriginalClosedGeodesic M, range q.curve = T)
    (u : extendedUnitDisc) :
    geodesicClosedKernelFiber M L seed u ≃
      {D : Set extendedUnitDisc // D ∈ cutAdjacentComponents (M.discCover ⁻¹' ⋃₀ L) u} := by
  classical
  let f (a : geodesicClosedKernelFiber M L seed u) :
      {D : Set extendedUnitDisc // D ∈ cutAdjacentComponents (M.discCover ⁻¹' ⋃₀ L) u} :=
    ⟨(geodesicClosedKernelFiber_exists_chamber M L seed u a).choose,
      (geodesicClosedKernelFiber_exists_chamber M L seed u a).choose_spec.1⟩
  have hf (a : geodesicClosedKernelFiber M L seed u) :
      geodesicClosedKernelFiberChamberRel M L seed u a (f a).val :=
    (geodesicClosedKernelFiber_exists_chamber M L seed u a).choose_spec.2
  apply Equiv.ofBijective f
  constructor
  · intro a b hab
    exact geodesicClosedKernelFiber_point_unique M L seed hL hgeo u a b (f a).val
      (hf a) ((congrArg Subtype.val hab).symm ▸ hf b)
  · intro D
    obtain ⟨a, ha⟩ := geodesicClosedKernelFiber_exists_of_chamber M L seed hL hgeo u D.val D.property
    exact ⟨a, Subtype.ext (geodesicClosedKernelFiber_chamber_unique M L seed u a (f a).val D.val (hf a) ha)⟩

/-- Over an actual original cut point, the whole disjoint completed-kernel
fibre has exactly two points, including self-gluing boundary copies. -/
theorem geodesicClosedKernelFiber_card_eq_two
    (hL : L.Finite) (hdis : L.Pairwise Disjoint)
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
    (u : extendedUnitDisc) (hu : M.discCover u ∈ ⋃₀ L) :
    Nat.card (geodesicClosedKernelFiber M L seed u) = 2 := by
  have hgeo' : ∀ T ∈ L, ∃ q : OriginalClosedGeodesic M, range q.curve = T := by
    intro T hT
    obtain ⟨q, _hq, htrace⟩ := hgeo T hT
    exact ⟨q, htrace⟩
  rw [Nat.card_congr (geodesicClosedKernelFiberChamberEquiv M L seed hL hgeo' u)]
  exact M.geodesicCut_disc_adjacent_components_ncard L hL hdis hgeo u hu

end LowDimensionalTopology.Geometry.Surfaces
