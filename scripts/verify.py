#!/usr/bin/env python3
"""Build the library and all regressions, then check the kernel axiom reports."""

from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
SOURCES = ROOT / "Decoupling"
AUDIT = SOURCES / "Audit.lean"
LOGS = ROOT / ".lake" / "verification"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def run_checked(command, log):
    """Keep full diagnostics on disk, including those from cached targets."""
    target = LOGS / log
    with target.open("w", encoding="utf-8") as output:
        result = subprocess.run(command, cwd=ROOT, stdout=output, stderr=subprocess.STDOUT)
    text = target.read_text(encoding="utf-8")
    diagnostics = [
        line for line in text.splitlines()
        if re.search(r"(?:^|:\d+:\d+: )(?:warning|error)(?:\([^)]*\))?:", line)
    ]
    if result.returncode or diagnostics:
        print("\n".join(diagnostics[:15] or text.splitlines()[-15:]), file=sys.stderr)
        raise SystemExit(f"Verification failed. See {target}")
    return text


def check_audit(output):
    expected = re.findall(r"^#print axioms (\S+)", AUDIT.read_text(encoding="utf-8"), re.M)
    results = re.findall(
        r"^'(.+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
        output, re.M,
    )
    if not expected or len(expected) != len(results):
        raise SystemExit(f"Received {len(results)} axiom reports for {len(expected)} declarations")
    seen = set()
    for name, (resolved, axioms) in zip(expected, results):
        if name != resolved and not resolved.endswith("." + name):
            raise SystemExit(f"Expected {name} but got {resolved}")
        if resolved in seen:
            raise SystemExit(f"Repeated axiom check for {resolved}")
        seen.add(resolved)
        extra = {a.strip() for a in axioms.split(",") if a.strip()} - ALLOWED
        if extra:
            raise SystemExit(f"Unexpected axioms in {resolved} — {sorted(extra)}")
    return len(seen)


def main():
    LOGS.mkdir(parents=True, exist_ok=True)
    sources = sorted(SOURCES.rglob("*.lean"))
    examples = [p for p in sources if p.name.endswith("Examples.lean")]
    imports = re.findall(r"^import (Decoupling\.\S+)", (ROOT / "Decoupling.lean").read_text(), re.M)
    libraries = [".".join(p.relative_to(ROOT).with_suffix("").parts)
                 for p in sources if p != AUDIT and p not in examples]
    if sorted(imports) != sorted(libraries):
        raise SystemExit("Check for missing, extra or duplicate imports in Decoupling.lean")
    modules = [".".join(p.relative_to(ROOT).with_suffix("").parts) for p in examples]
    if not modules:
        raise SystemExit("No regression suites found")
    print(f"Checking Decoupling, Decoupling.Audit and {len(modules)} regression suites", flush=True)
    build = run_checked(["lake", "build", "Decoupling", "Decoupling.Audit", *modules], "build.log")
    print(build.strip().splitlines()[-1], flush=True)
    audit = run_checked(["lake", "env", "lean", "-DautoImplicit=false", "Decoupling/Audit.lean"],
                        "audit.log")
    count = check_audit(audit)
    print(f"Verified {count} distinct declarations. No warnings or unexpected axioms.")


if __name__ == "__main__":
    main()
