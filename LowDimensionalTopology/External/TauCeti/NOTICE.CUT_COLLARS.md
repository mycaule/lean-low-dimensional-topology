# Topological cut collars and Euler additivity

These ten modules are copied and adapted from
[TauCetiProject/TauCeti, commit d5573ad059a8028aea4cb19c15fa53e5197803b2](https://github.com/TauCetiProject/TauCeti/tree/d5573ad059a8028aea4cb19c15fa53e5197803b2).
Copyright (c) 2026 The Tau Ceti contributors. Apache-2.0; see [LICENSE](LICENSE).
The exact source paths and local adaptations are in [UPSTREAM.CUT_COLLARS.json](UPSTREAM.CUT_COLLARS.json).
Original mathematical references, copyright notices and author lines are preserved.

The upstream source uses Lean 4.37.0-rc1. These copies use
Lean and Mathlib v4.36.0. Imports are relocated, the older
`continuous_subtype_val` spelling is used, and the Mayer–Vietoris finrank proof retains
its earlier definitional `rfl` comparison helper from
[the same upstream file at d91980b](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/AlgebraicTopology/Singular/MayerVietoris/Finrank.lean).
No shared dependency or external checkout is built or modified.

The collar results consume actual collars or locally collared embeddings. They do
not themselves recognize a cut component as a pair of pants. The Euler theorem
requires the stated actual open cover and finite CW type hypotheses. The project's
bridges must produce those inputs on its original carriers.

The additional `Topology/CWComplex/Classical/{Image,Sigma}.lean` and
`Topology/Maps/IsInducing.lean` modules give actual CW structures on disjoint
unions. The latter uses the 4.36 name `nhdsWithin_eq_map_subtype_coe`.

The project bridge `Geometry/Surfaces/Hyperbolic/ClosedPantsCollars.lean` adapts
the chartwise collar-transfer proof in the same pinned upstream
[`Collar/Topological.lean`](https://github.com/TauCetiProject/TauCeti/blob/d5573ad059a8028aea4cb19c15fa53e5197803b2/TauCeti/Geometry/Manifold/Boundary/Collar/Topological.lean).
It uses the actual intrinsic surface boundary and C0 half-space charts,
constructs the standard model collar explicitly, and retains the genuine
local-to-global collar hypotheses. The source author and Apache-2.0 attribution
are also preserved in the bridge header.

For actual circle collars, three further files from the same fixed Tau Ceti revision
are copied: `Topology/Compactification/OnePoint/UnitBall.lean`,
`Topology/CWComplex/Classical/Sphere/Basic.lean`, and `Circle.lean`.
The original sphere CW construction and Hatcher reference are retained.
`Circle.homeomorphSphere` is the identity, inlined as `Homeomorph.refl` to keep
the dependency closure small. The project copies target Lean v4.36.0.
