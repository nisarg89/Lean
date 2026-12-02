#!/usr/bin/env python3
"""Check the Balanced Fair Division addendum axiom audit."""

import argparse
from pathlib import Path
import sys

from check_axioms import check


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("log", type=Path, help="fresh output of the addendum CertificateAudit.lean")
    parser.add_argument("--expected", type=Path, required=True)
    args = parser.parse_args()
    try:
        check(args.log, args.expected, expected_count=23)
    except (OSError, ValueError) as error:
        sys.exit(f"Axiom audit FAILED: {error}")
