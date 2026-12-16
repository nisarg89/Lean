#!/usr/bin/env python3
"""Check the complete Santa Claus certificate axiom audit."""
import argparse
from pathlib import Path
import sys

from check_axioms import check


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("log", type=Path)
    parser.add_argument("--expected", type=Path, required=True)
    args = parser.parse_args()
    try:
        check(args.log, args.expected, expected_count=27)
    except (OSError, ValueError) as error:
        print(f"Santa Claus audit failed: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
