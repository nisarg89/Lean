#!/usr/bin/env python3
"""Check all 25 Additament Core certificate and supporting endpoints."""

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
        check(args.log, args.expected, expected_count=25)
    except (OSError, ValueError) as error:
        sys.exit(f"Additament Core audit failed. {error}")


if __name__ == "__main__":
    main()
