/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.PantsTransferCharts

/-! Countably many analytic candidates on an open connected set suffice to identify one global formula. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal unitInterval
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation

open Real


variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {U : Set V}

/-- Analyticity of a real function on the original parameter set. -/
def PantsAnalytic (f : U → ℝ) : Prop :=
  ∃ F : V → ℝ, AnalyticOnNhd ℝ F U ∧ ∀ t : U, F t = f t

namespace PantsAnalytic

variable {f g : U → ℝ}

theorem const (a : ℝ) : PantsAnalytic (fun _ : U => a) :=
  ⟨fun _ => a,fun _ _ => analyticAt_const,fun _ => rfl⟩

theorem add (hf : PantsAnalytic f) (hg : PantsAnalytic g) : PantsAnalytic (fun t => f t + g t) := by
  obtain ⟨F,hF,h⟩ := hf
  obtain ⟨G,hG,k⟩ := hg
  exact ⟨_,hF.add hG,fun t => congrArg₂ (· + ·) (h t) (k t)⟩

theorem sub (hf : PantsAnalytic f) (hg : PantsAnalytic g) : PantsAnalytic (fun t => f t - g t) := by
  obtain ⟨F,hF,h⟩ := hf
  obtain ⟨G,hG,k⟩ := hg
  exact ⟨_,hF.sub hG,fun t => congrArg₂ (· - ·) (h t) (k t)⟩

theorem neg (hf : PantsAnalytic f) : PantsAnalytic (fun t => -f t) := by
  simpa only [zero_sub] using (const 0).sub hf

theorem mul (hf : PantsAnalytic f) (hg : PantsAnalytic g) : PantsAnalytic (fun t => f t * g t) := by
  obtain ⟨F,hF,h⟩ := hf
  obtain ⟨G,hG,k⟩ := hg
  exact ⟨_,hF.mul hG,fun t => congrArg₂ (· * ·) (h t) (k t)⟩

theorem div (hf : PantsAnalytic f) (hg : PantsAnalytic g) (hpos : ∀ t, 0 < g t) :
    PantsAnalytic (fun t => f t / g t) := by
  obtain ⟨F,hF,h⟩ := hf
  obtain ⟨G,hG,k⟩ := hg
  exact ⟨_,hF.div hG (fun x hx => (k ⟨x,hx⟩).trans_ne (hpos _).ne'),
    fun t => congrArg₂ (· / ·) (h t) (k t)⟩

theorem half (hf : PantsAnalytic f) : PantsAnalytic (fun t => f t / 2) :=
  hf.div (const 2) (fun _ => two_pos)

theorem exponential (hf : PantsAnalytic f) : PantsAnalytic (fun t => exp (f t)) := by
  obtain ⟨F,hF,h⟩ := hf
  exact ⟨_,hF.rexp,fun t => congrArg exp (h t)⟩

theorem ch (hf : PantsAnalytic f) : PantsAnalytic (fun t => cosh (f t)) := by
  simp only [cosh_eq]
  exact (hf.exponential.add hf.neg.exponential).half

theorem sh (hf : PantsAnalytic f) : PantsAnalytic (fun t => sinh (f t)) := by
  simp only [sinh_eq]
  exact (hf.exponential.sub hf.neg.exponential).half

theorem root (hf : PantsAnalytic f) (hp : ∀ t, 0 < f t) : PantsAnalytic (fun t => √(f t)) := by
  obtain ⟨F,hF,h⟩ := hf
  refine ⟨fun z => exp (log (F z) * (1 / 2)),fun z hz => ?_,fun t => ?_⟩
  · have hpos : 0 < F z := (h ⟨z,hz⟩).symm ▸ hp _
    have hlog : AnalyticAt ℝ log (F z) :=
      AnalyticAt.log (f := id) analyticAt_id hpos
    exact ((hlog.comp (hF z hz)).mul analyticAt_const).rexp
  · dsimp only
    rw [h,sqrt_eq_rpow,rpow_def_of_pos (hp t)]

/-- The countable list may be infinite and the successful index at
each parameter need not be given by a continuous choice. -/
theorem global_choice [CompleteSpace V] {ι : Type} [Countable ι]
    (ho : IsOpen U) (hc : IsConnected U) (hf : PantsAnalytic f)
    (F : ι → U → ℝ) (hF : ∀ i, PantsAnalytic (F i))
    (h : ∀ t, ∃ i, f t = F i t) : ∃ i, ∀ t, f t = F i t := by
  obtain ⟨a,ha,ea⟩ := hf
  choose b hb eb using hF
  let _ := ho.baireSpace
  let _ : Nonempty U := hc.1.to_subtype
  let T (i : ι) := {t : U | a t = b i t}
  have hcl (i : ι) : IsClosed (T i) := isClosed_eq
    (continuousOn_iff_continuous_domRestrict.mp ha.continuousOn)
    (continuousOn_iff_continuous_domRestrict.mp (hb i).continuousOn)
  have hcover : ⋃ i, T i = univ := by
    apply eq_univ_of_forall
    intro t
    obtain ⟨i,hi⟩ := h t
    exact mem_iUnion.mpr ⟨i,(ea t).trans (hi.trans (eb i t).symm)⟩
  obtain ⟨i,t,ht⟩ := nonempty_interior_of_iUnion_of_closed hcl hcover
  have he : a =ᶠ[𝓝 t.val] b i := by
    filter_upwards [(ho.isOpenMap_subtype_val _ isOpen_interior).mem_nhds
      (mem_image_of_mem Subtype.val ht)] with y hy
    obtain ⟨z,hz,rfl⟩ := hy
    exact interior_subset hz
  exact ⟨i,fun z => (ea z).symm.trans
    ((ha.eqOn_of_preconnected_of_eventuallyEq (hb i) hc.2 t.property he z.property).trans (eb i z))⟩

end PantsAnalytic

end LowDimensionalTopology.Geometry.Teichmuller
