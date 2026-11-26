"""Require exactly the core Lean theorem declarations recorded in the audit list."""
import re
import sys
from collections import Counter
from pathlib import Path

AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
RESULT = re.compile(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$")


def check_audit(expected_text, log):
    expected = [line.strip() for line in expected_text.splitlines() if line.strip()]
    counts = Counter()
    errors = []
    if not expected or len(expected) != len(set(expected)):
        errors.append("The expected theorem list must be nonempty and contain no duplicates.")
    for line in log.splitlines():
        if not line.strip():
            continue
        match = RESULT.fullmatch(line.strip())
        if match is None:
            errors.append(f"Unexpected audit output: {line}")
            continue
        name, axioms = match.groups()
        counts[name] += 1
        unexpected = {a.strip() for a in (axioms or "").split(",") if a.strip()} - AXIOMS
        if unexpected:
            errors.append(f"{name}: unexpected axioms {sorted(unexpected)}")
    missing = set(expected) - counts.keys()
    extra = counts.keys() - set(expected)
    duplicates = {name for name, count in counts.items() if count != 1}
    for label, names in [("missing", missing), ("extra", extra), ("duplicate", duplicates)]:
        if names:
            errors.append(f"{label}: {', '.join(sorted(names))}")
    return errors


def main():
    manifest, log = map(Path, sys.argv[1:])
    errors = check_audit(manifest.read_text(encoding="utf-8"), log.read_text(encoding="utf-8-sig"))
    if errors:
        raise SystemExit("\n".join(errors))
    print(f"Verified {len(manifest.read_text(encoding='utf-8').split())} theorem axiom declarations.")


if __name__ == "__main__":
    main()
