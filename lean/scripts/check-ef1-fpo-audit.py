#!/usr/bin/env python3
"""Check exact transitive axiom reports for the EF1/FPO certificate."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import sys

from check_axioms import ALLOWED_AXIOMS, ANSI

ENDPOINTS = [
    "EF1FPO.ef1_fpo_polynomial",
    "EF1FPO.ef1_po_strongly_polynomial",
    "EF1FPO.ef1_fpo_strongly_polynomial",
    "EF1FPO.ef1_fpo_fixed_agents",
    "EF1FPO.Chores.two_kkm_points",
    "EF1FPO.Chores.two_kkm_points_perturbation",
    "EF1FPO.Chores.two_kkm_points_shrunken",
    "EF1FPO.FixedAgents.fixedAgentsCode_certified",
]
REPORT = re.compile(
    r"^'([^'\r\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|"
    r"does not depend on any axioms)[ \t]*\r?$",
    re.MULTILINE,
)
AXIOM = re.compile(r"[A-Za-z_]\w*(?:\.[A-Za-z_]\w*)*")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("log", type=Path)
    parser.add_argument("--expected", type=Path, required=True)
    args = parser.parse_args()
    if json.loads(args.expected.read_text(encoding="utf-8")) != ENDPOINTS:
        raise ValueError("Expected the exact eight EF1/FPO endpoint names")

    text = ANSI.sub("", args.log.read_text(encoding="utf-8"))
    if re.search(r"\berror(?:\([^\n)]*\))?:", text):
        raise ValueError("Lean reported an error")
    reports = list(REPORT.finditer(text))
    if re.search(r"depends? on (?:any )?axioms", REPORT.sub("", text)):
        raise ValueError("Malformed or truncated axiom report")

    counts = Counter(report[1] for report in reports)
    issues = [
        f"{name}: expected one report, found {counts[name]}"
        for name in ENDPOINTS if counts[name] != 1
    ]
    issues.extend(f"Unexpected endpoint: {name}" for name in sorted(counts.keys() - set(ENDPOINTS)))
    for report in reports:
        name, body = report.groups()
        axioms = [] if body is None else [entry.strip() for entry in body.split(",")]
        if any(not AXIOM.fullmatch(axiom) for axiom in axioms):
            issues.append(f"{name}: malformed transitive axiom list")
            continue
        if len(axioms) != len(set(axioms)):
            issues.append(f"{name}: duplicate axiom in Lean report")
        extra = set(axioms) - ALLOWED_AXIOMS
        if extra:
            issues.append(f"{name}: unapproved transitive axioms: {', '.join(sorted(extra))}")
    if issues:
        raise ValueError("\n".join(issues))
    print("All eight EF1/FPO endpoints passed the transitive axiom audit.")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError) as error:
        sys.exit("EF1/FPO audit failed: " + str(error))
