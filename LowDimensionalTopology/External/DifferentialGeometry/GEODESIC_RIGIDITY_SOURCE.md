# Differential geometry for Kähler geodesic rigidity

The 287 source modules in the `Analysis`, `Bundle`, `Geometry`, `Tensor`, and
`Topology/Manifold` subdirectories are the selected recursive dependency closure
of [qinz1yang/differential-geometry](https://github.com/qinz1yang/differential-geometry)
at revision `fd2f07fba4c6c102ba626c59153ad98da8f0d442`, under Apache-2.0.
The original `NOTICE`, `LICENSE`, declaration namespaces, and author headers are
retained. The full upstream notice also mentions sources outside this selection.
This closure contains no `DifferentialGeometry.External` source.

The upstream used Lean 4.35.0-rc3. This port uses the administrator's Lean and
Mathlib 4.36.0, without building or copying dependencies. Imports use this
library's `External` module prefix. Module visibility is explicit; definitions
are exposed across modules, and computational helpers needed by exposed public
definitions are public. Borel measurable-space instances stay local to their
original sections. Both third-party modules and project
proofs are checked with the standard project compiler options. The upstream
`maxSynthPendingDepth = 3` is retained only at the declarations that need it:
`ContinuousLinearMap.range_eq_on_Ioo_of_hasDerivAt_eq_comp` and
`contMDiffOn_tensorProductCoordChange`, and `riemannOp_section_contMDiff`.

Compatibility changes preserve the mathematical objects and statements:

- `Bundle/TangentSpace`: the conversion of a tangent bilinear form to the model
  space is definitionally the identity; an unused instance name is anonymous.
- `Analysis/ODE/Flow/HigherRegularity/FiniteOrder`: two simp steps use the public
  application API of `ContinuousLinearMap.smulRightL`.
- `Analysis/ODE/Flow/Uniqueness`: the closure argument explicitly identifies the
  inverse image set before applying `closure_subtype`.
- The Lie-bracket bridges in `Bundle/PartialMfderiv/Basic`,
  `Geometry/Connection/ChartFrame/ChartLieBracket`, and
  `Geometry/Connection/Realization/Embedding` use the public identity between
  the bracket and its restriction to `univ`. Derivative hypotheses follow the
  current argument order of Mathlib's bracket differentiation theorems.
- `Geometry/Connection/Realization/ConcreteConnection` uses the covariant
  derivative law specialized to `univ`.
- `Tensor/RSTensor/Defs`: application classes infer their domain and codomain,
  and the induced normed-space structure explicitly retains its existing
  module structure.
- `Tensor/Multilinear/PredualBasis` directly imports the finite-dimensional
  duality instance. Other missing transitive imports are explicit.
- Algebraic `MultilinearMap` constructors use `RingHom.id`; continuous
  multilinear maps keep the scalar-field parameter.
- Deprecated theorem names, redundant simp arguments, and computational
  annotations follow the current Lean/Mathlib API.

`CompactFundamentalGroup.lean` is a separate earlier port with its own fixed
source revision and scope, documented in `README.md`.
