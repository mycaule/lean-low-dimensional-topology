module

public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Mathlib.Data.ZMod.Basic

/-! The actual cyclic translation, difference and norm on based ordered strings. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LowDimensionalTopology.Geometry.Auxiliary

abbrev CyclicLabel (n p : ℕ) := Fin n × ZMod p
abbrev CyclicString (n p : ℕ) := CyclicLabel n p × List (CyclicLabel n p)
abbrev CyclicStringChains (n p : ℕ) := CyclicString n p →₀ ZMod p

def cyclicLabelTranslate {n p : ℕ} (a : ZMod p) (v : CyclicLabel n p) : CyclicLabel n p :=
  (v.1, v.2 + a)

def cyclicStringTranslate {n p : ℕ} (a : ZMod p) (v : CyclicString n p) : CyclicString n p :=
  (cyclicLabelTranslate a v.1, v.2.map (cyclicLabelTranslate a))

def cyclicStringAction (n p : ℕ) (a : ZMod p) :
    CyclicStringChains n p →ₗ[ZMod p] CyclicStringChains n p :=
  Finsupp.lmapDomain (ZMod p) (ZMod p) (cyclicStringTranslate a)

def cyclicStringDelta (n p : ℕ) :
    CyclicStringChains n p →ₗ[ZMod p] CyclicStringChains n p :=
  cyclicStringAction n p 1 - LinearMap.id

def cyclicStringNorm (n p : ℕ) [NeZero p] :
    CyclicStringChains n p →ₗ[ZMod p] CyclicStringChains n p :=
  ∑ a : ZMod p, cyclicStringAction n p a

/-- Even resolution steps use `T - id`, odd steps use the cyclic norm. -/
def cyclicStringOp (n p : ℕ) [NeZero p] (e : ZMod 2) :
    CyclicStringChains n p →ₗ[ZMod p] CyclicStringChains n p := by
  classical
  exact if e = 0 then cyclicStringDelta n p else cyclicStringNorm n p

@[simp] theorem cyclicStringAction_single {n p : ℕ} (a : ZMod p) (v : CyclicString n p) (r : ZMod p) :
    cyclicStringAction n p a (Finsupp.single v r) = Finsupp.single (cyclicStringTranslate a v) r := by
  simp [cyclicStringAction]

end LowDimensionalTopology.Geometry.Auxiliary
