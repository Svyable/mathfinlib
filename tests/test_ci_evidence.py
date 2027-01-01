"""Acceptance depends on exact coverage, not just successful child processes."""
import json
from pathlib import Path

import pytest

from tools.verify import ci_evidence as evidence


def test_only_proven_docs_can_avoid_compilation():
    def compile(*paths, **options):
        flags = {'pull_request': True, 'reuse': True, 'trusted': True, **options}
        return evidence.decision(set(paths), **flags)['compile']

    assert not compile('README.md', 'docs/manual.md')
    assert compile('README.md', trusted=False)
    assert compile('README.md', reuse=False)
    assert compile('README.md', pull_request=False)
    assert compile('README.md', 'unknown')
    assert compile('docs/landmarks.toml')
    assert compile('verification_ledger.json')
    assert compile()
    for pin in evidence.PIN_FILES:
        assert evidence.decision({pin}, pull_request=True, reuse=True, trusted=True)['replay']


def test_matrix_and_receipts_partition_the_inventory():
    entries = [{'id': 'first', 'key': 'A'}, {'id': 'second', 'key': 'B'}]
    base = {'first': 'A', 'second': 'old', 'removed': 'C'}
    shadow = evidence.comparator_plan(entries, base, False)
    assert shadow['matrix'] == entries and shadow['candidates'] == ['first']
    plan = evidence.comparator_plan(entries, base, True)
    assert plan['matrix'] == entries[1:]
    receipt = dict(entries[1], revision='merge', status='passed')
    assert evidence.judge(plan, [receipt], 'merge')['keys'] == {'first': 'A', 'second': 'B'}
    for bad in ([], [receipt, receipt], [dict(receipt, key='old')], [dict(receipt, revision='head')],
                [dict(receipt, id='first')], [dict(receipt, status='cancelled')]):
        with pytest.raises(ValueError):
            evidence.judge(plan, bad, 'merge')
    unchanged = evidence.comparator_plan(entries, {'first': 'A', 'second': 'B'}, True)
    assert not unchanged['matrix']
    assert evidence.judge(unchanged, [], 'merge')['reused'] == ['first', 'second']
    for bad in ([], entries * 2):
        with pytest.raises(ValueError):
            evidence.comparator_plan(bad, {}, True)


def test_reexecution_binds_the_revision_and_the_mathematical_result():
    rows = {'a': dict(verified_at_commit='tested', audit={'axioms': ['propext']})}
    submitted = {'a': dict(verified_at_commit='author', audit=rows['a']['audit'])}
    assert evidence.benchmark_checks(rows, submitted, 'tested', 1)['receipts'] == rows
    with pytest.raises(ValueError, match='revision'):
        evidence.benchmark_checks(rows, submitted, 'old', 1)
    with pytest.raises(ValueError, match='count'):
        evidence.benchmark_checks({}, submitted, 'tested', 1)
    with pytest.raises(ValueError, match='inconsistent submitted audit'):
        evidence.benchmark_checks(rows, {'a': {'audit': {'axioms': []}}}, 'tested', 1)


def test_submitted_rows_are_not_proof_of_themselves():
    original = {'A': {'input_hash': 'a'}, 'B': {'input_hash': 'b'}}
    changed = {'A': {'input_hash': 'a'}, 'B': {'input_hash': 'new'}, 'C': {'input_hash': 'c'}}
    assert evidence.trusted_rows(changed, original) == {'A': original['A']}
    assert not evidence.trusted_rows(changed, {})


@pytest.mark.parametrize('kind', ['assurance', 'verification'])
def test_promotion_refuses_substitution_and_incomplete_inventory(tmp_path: Path, kind: str):
    artifacts = {}
    for filename in evidence.FILES[kind]:
        target = tmp_path / filename
        target.write_text(json.dumps({'revision': 'main', 'artifact': filename}))
        artifacts[filename] = evidence.digest(target)
    manifest = tmp_path / f'{kind}.json'
    report = {'schema': 1, 'revision': 'main', 'status': 'passed', 'artifacts': artifacts}
    evidence.write(manifest, report)
    assert evidence.validate(tmp_path, kind, 'main')['artifacts'] == artifacts
    with pytest.raises(ValueError, match='invalid'):
        evidence.validate(tmp_path, kind, 'other')
    target = tmp_path / evidence.FILES[kind][0]
    target.write_text('different evidence')
    with pytest.raises(ValueError, match='digest'):
        evidence.validate(tmp_path, kind, 'main')
    del artifacts[target.name]
    evidence.write(manifest, report)
    with pytest.raises(ValueError, match='inventory'):
        evidence.validate(tmp_path, kind, 'main')


def test_source_evidence_requires_disjoint_complete_coverage(tmp_path, monkeypatch):
    files = [Path('A.lean'), Path('B.lean')]
    monkeypatch.setattr(evidence.proof_integrity, 'discover_sources', lambda _: files)
    for path in files:
        (tmp_path / path).write_text(str(path))
    inputs = {str(path): evidence.digest(tmp_path / path) for path in files}
    reports = [dict(revision='main', status='passed', source_mode='all', source_sha256=inputs,
                    compiled={'status': 'passed'}, source_audits=[dict(source=name, status='passed')])
               for name in inputs]
    combined = evidence.combine_sources(reports[::-1], 'main', tmp_path)
    assert combined['source_files'] == list(inputs)
    for incomplete in (reports[:1], reports * 2, [reports[0], dict(reports[1], revision='other')]):
        with pytest.raises(ValueError):
            evidence.combine_sources(incomplete, 'main', tmp_path)


def test_replay_cannot_substitute_one_module_for_another():
    expected = ['Private', 'Parent', 'Parent.Child']
    for bad in (expected[1:], expected + ['Other'], ['Private', 'Parent', 'Parent']):
        with pytest.raises(ValueError, match='coverage'):
            evidence.coverage(expected, bad)
