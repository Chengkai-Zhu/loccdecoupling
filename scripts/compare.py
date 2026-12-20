#!/usr/bin/env python3
"""Compare reviewed statements and replay the original proofs in a fresh Lean kernel."""

import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
PROJECT = ROOT / "comparator"
OUTPUT = ROOT / ".lake" / "comparator"


def run(*args, cwd=ROOT, env=None):
    subprocess.run(args, cwd=cwd, env=env, check=True)


def main():
    if (ROOT / "lean-toolchain").read_text().strip() != (PROJECT / "lean-toolchain").read_text().strip():
        raise SystemExit("The comparator must use the library's Lean version")
    run("lake", "build", "Decoupling")
    run("lake", "--no-cache", "build", cwd=PROJECT)
    (OUTPUT / "Statements").mkdir(parents=True, exist_ok=True)
    lean_path = subprocess.check_output(
        ["lake", "env", sys.executable, "-c", "import os; print(os.environ['LEAN_PATH'])"],
        cwd=ROOT, text=True,
    ).strip()
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(OUTPUT), lean_path]))
    modules = []
    for source in sorted((PROJECT / "Statements").glob("*.lean")):
        dest = OUTPUT / "Statements" / (source.stem + ".olean")
        run("lean", "-DautoImplicit=false", "-DwarningAsError=true", "-R", PROJECT,
            "-o", dest, source, env=env)
        modules.append("Statements." + source.stem)
    if not modules:
        raise SystemExit("No statement modules found")
    checker = PROJECT / ".lake" / "build" / "bin" / "checkDecoupling"
    run(checker, PROJECT / "targets.txt", *modules, env=env)


if __name__ == "__main__":
    main()
