#!/usr/bin/env python3
"""Check the 15 named balanced mixed-manna certificate endpoints."""

import argparse
from pathlib import Path

from check_axioms import check


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("log", type=Path)
    parser.add_argument("--expected", type=Path, required=True)
    args = parser.parse_args()
    try:
        check(args.log, args.expected, expected_count=15)
    except (OSError, ValueError) as error:
        parser.exit(1, f"Balanced mixed-manna audit failed. {error}\n")


if __name__ == "__main__":
    main()
