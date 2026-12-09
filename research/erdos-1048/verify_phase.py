"""Recheck all sources against the pinned Lean project. Python standard library only.

From this directory: python verify_phase.py PATH/TO/formal-conjectures
Use --lake PATH/TO/lake if Lake is not on PATH. Upstream dependencies and
the target module must be built; the README gives the build command.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
PIN = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
ALLOW = {"propext", "Quot.sound", "Classical.choice"}
AUDIT = {
    "Cubic1048": ("counterexample", "cubic_expanded", "low_degree_has_large_component", "least_degree"),
    "SymmetricCubic1048": ("exact_diameter", "family_criterion"),
    "Quadratic1048": ("low_degree", "degree_at_least_three"),
    "DegreeBounds1048": ("near_two", "at_least_four"),
    "CubicPhase1048": ("polynomial_test", "two_boundaries", "least_of_score",
                       "family_phase_and_degree", "least_on_certified_interval"),
    "Quartic1048": ("component_bound", "least_degree"),
}
WAVES = (("Cubic1048", "SymmetricCubic1048"), ("Quadratic1048", "DegreeBounds1048"),
         ("CubicPhase1048", "Quartic1048"))


def run(argv, cwd, env=None):
    result = subprocess.run(argv, cwd=cwd, env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
    if result.returncode:
        raise RuntimeError(f"{Path(argv[0]).name} exited {result.returncode}:\n{result.stdout}")
    return result.stdout.strip()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("project", type=Path)
    p.add_argument("--lake", default="lake")
    p.add_argument("--jobs", type=int, choices=(1, 2), default=1)
    args = p.parse_args()
    fc = args.project.resolve()
    head = run(["git", "rev-parse", "HEAD"], fc)
    if head != PIN:
        raise SystemExit(f"Expected formal-conjectures {PIN}, got {head}.")
    if run(["git", "status", "--porcelain", "--", "FormalConjectures/ErdosProblems/1048.lean",
            "lean-toolchain", "lake-manifest.json"], fc):
        raise SystemExit("Tracked checker inputs have local changes.")
    lake = shutil.which(args.lake) or args.lake
    # Read the exact Lean binary and library path selected by the project.
    probe = ("import json,os,shutil; print(json.dumps([shutil.which('lean'),"
             "os.environ.get('LEAN_PATH','')]))")
    lean, libs = json.loads(run([lake, "env", sys.executable, "-c", probe], fc))
    version = run([lean, "--version"], fc)
    if not re.search(r"version 4\.33\.1\b", version):
        raise SystemExit(f"Expected Lean 4.33.1, got {version}.")
    rows = {}
    logs = {}
    with TemporaryDirectory(dir=HERE, prefix=".phase-check-") as name:
        isolated = Path(name)
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join([str(isolated), libs])
        # No previously compiled local proof is copied or used.
        for module in AUDIT:
            shutil.copyfile(HERE / f"{module}.lean", isolated / f"{module}.lean")

        def check(module):
            src = isolated / f"{module}.lean"
            out = run([lean, "-j", "3", "-DwarningAsError=true", "-R", str(isolated), "-o",
                       str(isolated / f"{module}.olean"), str(src)], fc, env)
            declarations = {}
            for decl, ax in re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", out, re.M):
                axioms = [a.strip() for a in ax.split(",") if a.strip()]
                if set(axioms) - ALLOW:
                    raise RuntimeError(f"Unexpected axioms for {decl}: {axioms}")
                declarations[decl] = axioms
            expected = {f"{module}.{short}" for short in AUDIT[module]}
            if expected != set(declarations):
                raise RuntimeError(f"Missing or unexpected audit output for {module}: {out}")
            return module, out, {"source_sha256": hashlib.sha256(src.read_bytes()).hexdigest(),
                                 "exit_code": 0, "axioms": declarations}

        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            for wave in WAVES:
                for mod, log, result in pool.map(check, wave):
                    rows[mod] = result
                    logs[mod] = log
                    print(f"PASS {mod}: {len(result['axioms'])} declarations", flush=True)

    report = {"checked_at_utc": datetime.now(timezone.utc).isoformat(),
              "formal_conjectures_commit": head, "compiler": version,
              "warning_as_error": True, "fresh_local_modules": len(rows),
              "declarations_audited": sum(len(row["axioms"]) for row in rows.values()),
              "modules": rows}
    (HERE / "phase-verification.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    (HERE / "phase-lean-check.log").write_text("\n".join(logs.values()) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
