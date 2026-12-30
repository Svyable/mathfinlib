"""CLI entry point for the Lean verification runner.

Usage:
    python -m tools.verify.cli benchmarks/stochastic_calculus.json [-v] [--config mathfinlib.toml] [--timeout 120]
"""

from __future__ import annotations

import argparse
import asyncio
import json
import logging
import math
import sys
from pathlib import Path

from .config import load_config
from .lean_backend import LeanBackend
from .models import TheoremStatement, VerificationStatus
from .orchestrator import Orchestrator
from .router import Router


def load_theorems(path: str | Path) -> list[TheoremStatement]:
    """Load theorems from a JSON file."""
    with open(path, encoding="utf-8") as f:
        data = json.load(f)

    rows = data.get("theorems") if isinstance(data, dict) else data
    if not isinstance(rows, list) or not rows:
        raise ValueError("Expected a nonempty list of theorems")
    for row in rows:
        if not isinstance(row, dict) or not isinstance(row.get("code", {}), dict):
            raise ValueError("Expected a theorem object with a code map")
        if not isinstance(row.get("code", {}).get("lean", ""), str):
            raise ValueError("Expected Lean code to be a string")
    return [TheoremStatement.from_dict(t) for t in rows]


def format_result(vr) -> str:
    """Format a VerificationResult for display."""
    lines = [
        f"\n{'='*60}",
        f"Theorem: {vr.theorem.name}",
        f"  ID: {vr.theorem.id}",
        f"  Domain: {vr.theorem.domain.value}",
        f"  Overall confidence: {vr.overall_confidence.name} ({vr.overall_confidence.value}/5)",
        f"  Verified: {vr.is_verified}",
    ]

    for backend, result in vr.results.items():
        status_icon = {
            VerificationStatus.SUCCESS: "[OK]",
            VerificationStatus.PARTIAL: "[~~]",
            VerificationStatus.FAILED: "[FAIL]",
            VerificationStatus.TIMEOUT: "[TIME]",
            VerificationStatus.UNAVAILABLE: "[N/A]",
            VerificationStatus.NOT_ATTEMPTED: "[SKIP]",
        }.get(result.status, "[??]")

        lines.append(
            f"  {status_icon} {backend.value}: "
            f"{result.status.value} "
            f"(confidence={result.confidence.name}, "
            f"elapsed={result.elapsed_seconds:.2f}s)"
        )
        if result.error_message:
            lines.append(f"       Error: {result.error_message}")
        if result.sorry_count > 0:
            lines.append(f"       Sorries: {result.sorry_count}")

    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="mathfinlib-verify",
        description="Lean 4 verification runner for the MathFinLib formal-finance library",
    )
    parser.add_argument(
        "theorems",
        type=str,
        help="Path to JSON file with theorem definitions",
    )
    parser.add_argument(
        "--config",
        type=str,
        default=None,
        help="Path to TOML config file",
    )
    parser.add_argument(
        "--timeout",
        type=float,
        default=None,
        help="Per-theorem elaboration timeout in seconds, excluding initial project setup "
             "(each REPL call also respects LEAN_ELAB_TIMEOUT)",
    )
    parser.add_argument(
        "-v", "--verbose",
        action="store_true",
        help="Enable verbose logging",
    )
    parser.add_argument(
        "--parallel",
        action="store_true",
        help="Verify all theorems in parallel",
    )

    args = parser.parse_args(argv)

    # Setup logging
    log_level = logging.DEBUG if args.verbose else logging.WARNING
    logging.basicConfig(
        level=log_level,
        format="%(asctime)s %(name)s %(levelname)s %(message)s",
    )

    # Load config
    config = load_config(args.config)
    timeout = config.orchestrator.default_timeout if args.timeout is None else args.timeout
    if not isinstance(timeout, (int, float)) or not math.isfinite(timeout) or timeout <= 0:
        parser.error("timeout must be a finite positive number of seconds")

    # Load theorems
    theorem_path = Path(args.theorems)
    try:
        theorems = load_theorems(theorem_path)
    except (OSError, ValueError, KeyError) as e:
        print(f"Error loading {theorem_path}: {e}", file=sys.stderr)
        return 1
    print(f"Loaded {len(theorems)} theorems from {theorem_path}")

    # Lean is the sole verification backend.
    lean = LeanBackend(local_project=config.lean.local_project)

    # Create orchestrator
    orchestrator = Orchestrator(
        router=Router(),
        lean=lean,
        default_timeout=timeout,
    )

    # Run verification
    try:
        verify = orchestrator.verify_batch_parallel if args.parallel else orchestrator.verify_batch
        results = asyncio.run(verify(theorems))
    finally:
        orchestrator.shutdown()

    # Print results
    successes = 0
    partials = 0
    failures = 0

    for vr in results:
        print(format_result(vr))
        if vr.is_verified:
            successes += 1
        elif any(
            r.status == VerificationStatus.PARTIAL for r in vr.results.values()
        ):
            partials += 1
        else:
            failures += 1

    print(f"\n{'='*60}")
    print(f"Summary: {successes} verified, {partials} partial, {failures} failed")
    print(f"Total theorems: {len(results)}")

    return 0 if successes == len(theorems) else 1


if __name__ == "__main__":
    sys.exit(main())
