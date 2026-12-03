#!/usr/bin/env python3
"""Check the five CutEvalTradeoff certificate endpoints and their transitive axioms."""

import argparse
import json
from pathlib import Path
import sys

from check_axioms import check

ENDPOINTS = [
    "CutEvalTradeoff.exact_tradeoff",
    "CutEvalTradeoff.approximate_tradeoff",
    "CutEvalTradeoff.similar_tradeoff",
    "CutEvalTradeoff.near_uniform_lower",
    "CutEvalTradeoff.randomized_budget",
]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("log", type=Path)
    parser.add_argument("--expected", type=Path, required=True)
    args = parser.parse_args()
    try:
        if json.loads(args.expected.read_text(encoding="utf-8")) != ENDPOINTS:
            raise ValueError("Expected the exact five CutEvalTradeoff endpoints")
        check(args.log, args.expected, expected_count=len(ENDPOINTS))
    except (OSError, ValueError) as error:
        sys.exit(f"CutEvalTradeoff audit failed. {error}")


if __name__ == "__main__":
    main()
