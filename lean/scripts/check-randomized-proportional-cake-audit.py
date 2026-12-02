#!/usr/bin/env python3
"""Check the four headline theorems and five supporting results in a Lean axiom audit."""

import argparse
from collections import Counter
import json
from pathlib import Path
import re
import sys

from check_axioms import ALLOWED_AXIOMS, ANSI, REPORT


HEADLINES = {
    "RandomizedProportionalCake.cake_queries_theta",
    "RandomizedProportionalCake.burnt_cake_queries_theta",
    "RandomizedProportionalCake.connected_queries_theta",
    "RandomizedProportionalCake.deterministic_queries_theta",
}


def check(log_path, expected_path):
    expected = json.loads(expected_path.read_text(encoding="utf-8"))
    if (not isinstance(expected, list) or len(expected) != 9
            or any(not isinstance(name, str) or not name.startswith("RandomizedProportionalCake.")
                   for name in expected) or len(set(expected)) != 9
            or not HEADLINES.issubset(expected)):
        raise ValueError("Expected four headline theorems and five distinct supporting results")

    log = ANSI.sub("", log_path.read_text(encoding="utf-8"))
    if re.search(r"\berror(?:\([^\n)]*\))?:", log):
        raise ValueError("Lean reported an error")
    if re.search(r"depends on axioms|does not depend on any axioms", REPORT.sub("", log)):
        raise ValueError("Malformed Lean axiom report")

    counts = Counter()
    for match in REPORT.finditer(log):
        name, body = match.groups()
        counts[name] += 1
        if body is not None:
            axioms = [item.strip() for item in body.split(",")] if body.strip() else []
            unexpected = set(axioms) - ALLOWED_AXIOMS
            if unexpected:
                raise ValueError(f"{name} depends on unapproved axioms {sorted(unexpected)}")
    if counts != Counter(expected):
        missing = list((Counter(expected) - counts).elements())
        extra = list((counts - Counter(expected)).elements())
        raise ValueError(f"Endpoint audit mismatch. Missing {missing}. Extra {extra}.")
    print("All four headline theorems and five supporting results passed the transitive axiom audit.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("log", type=Path)
    parser.add_argument("--expected", type=Path, required=True)
    args = parser.parse_args()
    try:
        check(args.log, args.expected)
    except (ValueError, OSError) as error:
        sys.exit(str(error))
