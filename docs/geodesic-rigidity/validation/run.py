#!/usr/bin/env python3
"""Check the active rigidity proof, its legacy import, dependencies and axioms."""

import argparse
from pathlib import Path
import subprocess
import sys
import tempfile


LEGACY = Path("LowDimensionalTopology/Geometry/GeodesicRigidity/Chapter14/Main.lean")
MAIN = Path("LowDimensionalTopology/Geometry/GeodesicRigidity/December2026/Main.lean")
CONTRACT = """
open LowDimensionalTopology.Geometry.Hyperbolic LowDimensionalTopology.Geometry.Surfaces

example : ∀ {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (S : ClosedHyperbolicSurface X) (T : ClosedHyperbolicSurface Y) (f : X → Y),
    Function.Bijective f →
    (∀ L : HalfPlaneLine, ∃ M : HalfPlaneLine,
      f '' (S.model.halfPlaneCover '' L.carrier) = T.model.halfPlaneCover '' M.carrier) →
    ∀ x y : X, T.model.distance (f x) (f y) = S.model.distance x y :=
  @LowDimensionalTopology.Geometry.GeodesicRigidity.completeGeodesicRigidity

example : ∀ {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (S : ClosedHyperbolicSurface X) (T : ClosedHyperbolicSurface Y) (f : X → Y),
    Function.Bijective f →
    (∀ L : HalfPlaneLine, ∃ M : HalfPlaneLine,
      f '' (S.model.halfPlaneCover '' L.carrier) = T.model.halfPlaneCover '' M.carrier) →
    letI : MetricSpace X := S.metricSpace
    letI : MetricSpace Y := T.metricSpace
    Isometry f :=
  @LowDimensionalTopology.Geometry.GeodesicRigidity.completeGeodesicRigidity_isometry
"""


ROUTES = """
public section

open Lean Elab Command
open LowDimensionalTopology.Geometry.GeodesicRigidity

private def rigidityDeps (env : Environment) (root : Name) : NameHashSet := Id.run do
  let mut pending := #[root]
  let mut seen : NameHashSet := {}
  while !pending.isEmpty do
    let decl := pending.back!
    pending := pending.pop
    if seen.contains decl then continue
    let some idx := env.getModuleIdxFor? decl | continue
    let owner := env.header.moduleNames[idx]!
    if !(`LowDimensionalTopology.Geometry.GeodesicRigidity).isPrefixOf owner then continue
    seen := seen.insert decl
    let some info := env.find? decl | continue
    for dep in info.getUsedConstantsAsSet do
      pending := pending.push dep
  return seen

set_option maxHeartbeats 4000000 in
run_cmd do
  let env := (← getEnv).setExporting false
  let main := ``completeGeodesicRigidity
  let isometry := ``completeGeodesicRigidity_isometry
  let route := rigidityDeps env main
  for n in [main, isometry] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing declaration {n}"
    unless env.header.moduleNames[idx]! == `LowDimensionalTopology.Geometry.GeodesicRigidity.December2026.Main do
      throwError "Wrong module for the active declaration {n}"
  for n in [`LowDimensionalTopology.Geometry.GeodesicRigidity.December2026.completeGeodesicRigidity,
      `LowDimensionalTopology.Geometry.GeodesicRigidity.December2026.completeGeodesicRigidity_isometry] do
    if env.contains n then throwError "Duplicate theorem entry {n}"
  let archivedSteps := [``ArcReturn.GeometricAdditionTrace.projectiveCover,
    ``local_countable_additive_defect_rigidity,
    ``exists_uniform_additive_error_of_square_polarization,
    ``split_multiplicative_defects_excluded, ``circle_multiplicative_defects_excluded,
    ``Collapse.model_projective_collapse,
    ``Collapse.local_projectivity_of_analytic_cover,
    ``Envelope.model_projective_envelope,
    ``isometry_lift_of_local_projective_agreement]
  let requiredSteps := [``December2026.analytic_additive_rigidity,
    ``December2026.inversion_scalar_unique,
    ``December2026.analytic_square_cover,
    ``December2026.analytic_scalar_standard,
    ``December2026.analytic_inverse_cover,
    ``December2026.consecutive_powers,
    ``December2026.torus_finite_solutions,
    ``December2026.pencil_dichotomy,
    ``December2026.disk_projective_cover,
    ``December2026.coincidence_lines,
    ``December2026.single_projectivity,
    ``December2026.deck_inclusion,
    ``December2026.circle_in_orbit_closure,
    ``December2026.orbit_conic,
    ``December2026.conic_similarity]
  for n in archivedSteps do
    if route.contains n then throwError "Active proof uses an archived step: {n}"
  for n in requiredSteps do
    unless route.contains n do throwError "Missing step of the December proof: {n}"
  unless (rigidityDeps env isometry).contains main do
    throwError "The isometry corollary must use the active distance theorem"
  for n in [main, isometry] do
    let axs ← collectAxioms n
    logInfo m!"{n} uses {axs}"
    for a in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "Unexpected axiom {a} in {n}"
"""


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo-root", type=Path, default=Path(__file__).resolve().parents[3])
    root = parser.parse_args().repo_root.resolve()
    with tempfile.TemporaryDirectory(prefix="geodesic-rigidity-") as directory:
        check = Path(directory) / "GeodesicRigidityContract.lean"

        def verify(text: str) -> int:
            check.write_text(text, encoding="utf-8")
            return subprocess.run(
                ["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true", str(check)],
                cwd=root,
            ).returncode

        # The historical import must expose the same public names. Its old
        # proof stays inside a block comment and is never extracted or run.
        for source in [root / MAIN, root / LEGACY]:
            if not source.is_file():
                print(f"Missing Lean source: {source}", file=sys.stderr)
                return 1
            result = verify(source.read_text(encoding="utf-8") + "\n" + CONTRACT)
            if result:
                return result

        # The module system hides proof bodies even from transitive imports.
        # Request implementation data for each chapter to follow actual proof terms.
        modules = sorted((root / MAIN.parent.parent).rglob("*.lean"))
        imports = "".join(
            f"import all {'.'.join(path.relative_to(root).with_suffix('').parts)}\n" for path in modules
        )
        return verify("module\npublic import Lean\n" + imports + ROUTES)


if __name__ == "__main__":
    raise SystemExit(main())
