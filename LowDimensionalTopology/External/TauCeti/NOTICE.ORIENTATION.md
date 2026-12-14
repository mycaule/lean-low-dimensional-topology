# Smooth charts and homological orientation

These fifteen modules are copied from
[TauCetiProject/TauCeti at d91980bdc255e6e50506be147ad9bcb88eb9fcc0](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0).
Copyright (c) 2026 The Tau Ceti contributors; Apache-2.0, see [LICENSE](LICENSE).
Original authors, copyright notices and mathematical references are retained.
The exact source-to-local paths and adaptations are listed in [UPSTREAM.ORIENTATION.json](UPSTREAM.ORIENTATION.json).

The main reusable source is
[`AlgebraicTopology/Singular/LocalHomology/Orientation/Smooth.lean`](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/AlgebraicTopology/Singular/LocalHomology/Orientation/Smooth.lean).
It relates actual chart Jacobians to local homology orientations and their transport.
Its missing project-local dependencies supply oriented charts, vector-bundle orientations,
orientation lifts and elementary dimension/sign lemmas. Existing vendored dependencies are reused.

Imports are rewritten to the project-local TauCeti namespace; upstream mathematical declaration
names, visibility and the package's `autoImplicit=true` setting are retained.
These copies use Lean and Mathlib v4.36.0.
No external checkout or shared dependency is modified or compiled. The exact fixed revision is
source attribution; no extra content-hash verification is performed.

The project must still construct the actual complex-atlas orientation and prove that its actual
marked transport preserves local sides. Importing these theorems alone does not close that obligation.
