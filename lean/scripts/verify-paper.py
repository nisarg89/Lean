#!/usr/bin/env python3
"""Build or restore a catalogue target, audit its endpoints, and check its statements."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import urllib.request

ROOT = Path(__file__).resolve().parents[2]
WORKSPACE = ROOT / 'lean'

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def verify_frozen_fingerprints(snapshot, spec):
    if spec.get('fingerprint_format') != 'lean-expr-v1':
        raise ValueError('Unknown frozen fingerprint format')
    expected = spec['frozen_fingerprints']
    names = spec['theorem_names'] + spec['frozen_definitions'] + spec.get('frozen_inductives', [])
    if len(names) != len(set(names)) or set(names) != expected.keys():
        raise ValueError('Frozen fingerprints differ from the declaration inventory')
    actual = {}
    for line in snapshot.read_text(encoding='utf-8').splitlines():
        name, _ = json.loads(line)
        if name in actual:
            raise ValueError('Duplicate statement snapshot for ' + name)
        actual[name] = hashlib.sha256(line.encode('utf-8')).hexdigest()
    differences = sorted(name for name in actual.keys() | expected.keys()
                         if actual.get(name) != expected.get(name))
    if differences:
        raise ValueError('Frozen declarations differ: ' + ', '.join(differences))
    theorem_count = len(spec['theorem_names'])
    print(f'Matched {theorem_count} frozen theorem types and {len(names) - theorem_count} interpreting declarations.')

def run(command, log=None):
    print('+ ' + ' '.join(map(str, command)), flush=True)
    if log is None:
        subprocess.run(command, cwd=WORKSPACE, check=True)
    else:
        with log.open('w') as out:
            subprocess.run(command, cwd=WORKSPACE, stdout=out, stderr=subprocess.STDOUT, check=True)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('paper')
    parser.add_argument('--skip-cache', action='store_true')
    parser.add_argument('--no-build', action='store_true',
                        help='Verify existing build artifacts and skip cache downloads')
    parser.add_argument('--skip-comparator', action='store_true', help='Local build/audit only; not a release gate')
    args = parser.parse_args()
    catalogue = json.loads((ROOT / 'certificates.json').read_text())
    paper = catalogue['papers'][args.paper]
    if not paper['regression_required'] or not paper['target']:
        parser.error('This paper is not an executable certificate target')
    frozen = paper.get('frozen_comparison', False)
    baseline_ref = paper['semantic_baseline']
    if frozen and baseline_ref is not None:
        raise ValueError('Configure either a local frozen comparison or a sealed baseline')
    if args.no_build and baseline_ref is not None and not args.skip_comparator:
        parser.error('The sealed comparator requires its own build')
    if args.paper == 'RandomSizeMetricDistortion':
        required = ['-j1', '-DElab.async=false', '-Dlinter.all=false',
                    '-Ddebug.byAsSorry=false', '-Ddebug.proofAsSorry=false',
                    '-Ddebug.skipKernelTC=false']
        if (paper.get('dependency_aware_audits') is not True or
            paper.get('target') != 'MetricDistortion.StarCertificate' or
            paper.get('audit_lean_args') != required or
            paper.get('additional_audits') != ['../Library/Voting/Audit.lean', '../Library/Voting/Distortion/Audit.lean']):
            raise ValueError('metric audit paths or required Lean options changed')
    logs = WORKSPACE / 'artifacts/verification' / args.paper
    logs.mkdir(parents=True, exist_ok=True)
    # No previous success-looking reports survive a failed new invocation.
    for name in ['build.log', 'axioms.log', 'comparator-build.log', 'comparator.log', 'cache.log']:
        (logs / name).unlink(missing_ok=True)
    for path in logs.glob('axioms-extra-*.log'):
        path.unlink()
    lock = WORKSPACE / 'lake-manifest.json'
    before = lock.read_bytes()
    try:
        lake = ['lake']
        if args.no_build:
            lake.extend(['--no-cache', '--rehash', '--no-build'])
        elif not args.skip_cache:
            run(['lake', 'exe', 'cache', 'get'], logs / 'cache.log')
        target = '+' + paper['target'] + (':olean' if frozen else '')
        run([*lake, 'build', target], logs / 'build.log')
        audit_args = paper.get('audit_lean_args', [])
        if paper.get('dependency_aware_audits', False) and not args.no_build:
            primary = [*lake, 'lean', paper['audit_file']]
            if audit_args: primary.extend(['--', *audit_args])
        else:
            primary = [*lake, 'env', 'lean', *audit_args, paper['audit_file']]
        run(primary, logs / 'axioms.log')
        checker = [sys.executable, str(ROOT / paper['audit_checker']), str(logs / 'axioms.log'),
                   '--expected', str(ROOT / paper['endpoints'])]
        for i, audit in enumerate(paper.get('additional_audits', []), 1):
            extra = logs / ('axioms-extra-' + str(i) + '.log')
            # `lake lean` builds needed imports, including newly added shared facades.
            if args.no_build:
                command = [*lake, 'env', 'lean', *audit_args, audit]
            else:
                command = [*lake, 'lean', audit]
                if audit_args: command.extend(['--', *audit_args])
            run(command, extra)
            checker.extend(['--additional-log', str(extra)])
        run(checker)
        if baseline_ref is None:
            if paper['status'] == 'certified':
                raise ValueError('Certified entry has no sealed semantic baseline')
            if not frozen:
                print('Certificate build and axiom audit passed; no cross-commit semantic baseline configured.')
            elif args.skip_comparator:
                print('LOCAL CHECK ONLY: frozen statement comparison explicitly skipped.')
            else:
                config = ROOT / paper['comparator']
                spec = json.loads(config.read_text())
                endpoints = json.loads((ROOT / paper['endpoints']).read_text())
                if (spec['solution_module'] != paper['target']
                        or spec['theorem_names'] + spec['solution_only'] != endpoints):
                    raise ValueError('Frozen statement comparison differs from the catalogue target or endpoints')
                if 'frozen_fingerprints' in spec:
                    if spec['solution_only'] or 'challenge_module' in spec:
                        raise ValueError('Fingerprint comparison requires a frozen type for every endpoint')
                    snapshot = logs / 'comparator.log'
                    run([*lake, 'env', 'lean', '--run', 'scripts/snapshot-statements.lean', str(config),
                         spec['solution_module']], snapshot)
                    verify_frozen_fingerprints(snapshot, spec)
                else:
                    run([*lake, 'build', '+' + spec['challenge_module'] + ':olean'],
                        logs / 'comparator-build.log')
                    run([*lake, 'env', 'lean', '--run', 'scripts/compare-frozen-statements.lean', str(config)],
                        logs / 'comparator.log')
        elif args.skip_comparator:
            print('LOCAL CHECK ONLY: sealed semantic comparison explicitly skipped.')
        else:
            baseline = json.loads((ROOT / baseline_ref).read_text())
            config = WORKSPACE / 'ComparatorChallenges' / (args.paper + 'Regression.json')
            if digest(config) != baseline['comparator_config_sha256']:
                raise ValueError('Comparator config differs from sealed baseline')
            if digest(ROOT / paper['endpoints']) != baseline['endpoints_sha256']:
                raise ValueError('Endpoint list differs from sealed baseline')
            if (WORKSPACE / 'lean-toolchain').read_text().strip() != baseline['toolchain']:
                raise ValueError('Toolchain differs from sealed baseline; use reviewed upgrade process')
            export = logs / 'baseline.ndjson'
            if not export.exists() or digest(export) != baseline['export_sha256']:
                partial = export.with_suffix('.partial')
                partial.unlink(missing_ok=True)
                with urllib.request.urlopen(baseline['export_url'], timeout=60) as source, partial.open('wb') as out:
                    while True:
                        block = source.read(1024 * 1024)
                        if not block:
                            break
                        out.write(block)
                if digest(partial) != baseline['export_sha256']:
                    partial.unlink(missing_ok=True)
                    raise ValueError('Downloaded baseline SHA256 mismatch')
                partial.replace(export)
            run(['lake', 'comparator', '--config=' + str(config),
                 '--challenge-from-export=' + str(export)], logs / 'comparator.log')
    finally:
        if lock.read_bytes() != before:
            raise ValueError('Dependency lock changed during verification; run rejected')
    print('Checks completed for ' + args.paper + '; logs: ' + str(logs))

if __name__ == '__main__':
    try:
        main()
    except (KeyError, ValueError, OSError, subprocess.CalledProcessError) as error:
        print('Verification failed: ' + str(error), file=sys.stderr)
        raise SystemExit(1)
