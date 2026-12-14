# EllipticPDE attribution

This directory contains selected Lean proofs by **Alejandro Soto Franco** from
[EllipticPDE](https://github.com/alejandro-soto-franco/EllipticPDE), fixed at commit
[`0ccb4cf910ea8f14c63247869d2f640203e03a4f`](https://github.com/alejandro-soto-franco/EllipticPDE/tree/0ccb4cf910ea8f14c63247869d2f640203e03a4f).

Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
The source is distributed under the Apache License, Version 2.0. Its complete
license is retained in [LICENSE](LICENSE), and the original copyright and author
headers remain in each selected source file. The upstream snapshot contains no
separate NOTICE file.

The selection is the 123-module transitive import closure of
`EllipticPdes.Regularity.Local.Evans`, whose
`EllipticPdes.Regularity.exists_contDiffOn_of_localWeakSol` proves interior
smoothness for an actual locally square-integrable weak solution and weak
gradient with smooth uniformly elliptic coefficients. The selection uses
Mathlib and adds no further third-party Lean dependency.

The original files are listed in [UPSTREAM.json](UPSTREAM.json). For every listed
`lean/EllipticPdes/<path>.lean`, the local file is `<path>.lean` in this directory.
Local adaptation rewrites imports to
`LowDimensionalTopology.External.EllipticPdes`, while retaining the original
mathematical namespaces and proof statements. Global
`linter.unusedSectionVars false` overrides are removed from the five files named
in the modification record; no replacement diagnostic suppression is introduced.
Further compatibility repairs, if needed by the current Lean toolchain, must be
recorded in the same modification record.

The project's Beltrami specialization is in
`Geometry/Quasiconformal/SmoothBeltramiEllipticMatrix.lean`,
`Geometry/Quasiconformal/BeltramiScalarRegularity.lean`, and
`Geometry/Quasiconformal/SmoothCompactBeltramiRegularity.lean`. It proves the
elliptic coefficient identities and the weak equation for the original C1
solution, then uses continuity to identify the smooth representative with that
same solution. These specialization arguments are local additions.
