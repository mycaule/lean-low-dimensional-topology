# OpenAI math topology reuse

The Lean files in this directory are adapted from the public repository
[openai/math](https://github.com/openai/math), fixed commit
`231fff3d84657fd4e36282e32c099d048bbe6b68`, under its Apache 2.0 license.
The full upstream license is retained as `LICENSE`.

Upstream paths:

- `lean/OAI/Yamabe/Manifolds/AtlasLocalHomeomorphism.lean`
- `lean/OAI/Yamabe/Surgery/BlockQuotientTopology.lean`

The upstream files do not include per-file author or copyright notices.
Only import paths and local elaboration settings have been adapted initially.
These are generic topology proofs: pointwise local homeomorphisms and a quotient
of a closed set glued along finitely many closed faces. They do not supply pants,
a hyperbolic metric, an analytic atlas, or the star-cover hypotheses.
Only project-local copies are compiled. The source checkout is never compiled.
