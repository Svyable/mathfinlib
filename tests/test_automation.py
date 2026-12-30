"""The import publisher never runs the dispatched branch or writes its files to disk."""
import json
import subprocess

import pytest

from tools.verify import automation


def test_shake_accepts_import_narrowing_and_lower_counts_only(tmp_path, monkeypatch):
    monkeypatch.chdir(tmp_path)

    def git(*args):
        return subprocess.check_output(['git', '-c', 'user.name=test', '-c', 'user.email=test@example.org', *args])

    git('init', '-q')
    module = tmp_path / 'MathFinLib/Module.lean'
    module.parent.mkdir()
    module.write_text('public import Mathlib\n\ndef x := 123\n')
    ratchet = tmp_path / 'ratchet.json'
    ratchet.write_text(json.dumps({'baseline': {'whole_mathlib_imports': 1}}))
    git('add', '.')
    git('commit', '-qm', 'base')
    base = git('rev-parse', 'HEAD').decode().strip()
    patch = tmp_path / 'imports.patch'

    def propose(text, count):
        module.write_text(text)
        ratchet.write_text(json.dumps({'baseline': {'whole_mathlib_imports': count}}))
        patch.write_bytes(git('diff', 'HEAD'))
        git('restore', '.')
        return automation.tree('shake', patch, base)

    valid = 'public import Mathlib.Data.Real.Basic\n\ndef x := 123\n'
    tree = propose(valid, 0)
    assert git('show', f'{tree}:MathFinLib/Module.lean') == valid.encode()
    assert git('diff', 'HEAD') == b'' and git('write-tree') == git('rev-parse', 'HEAD^{tree}')
    with pytest.raises(ValueError, match='more than imports'):
        propose(valid.replace('123', '456'), 0)
    with pytest.raises(ValueError, match='only lower'):
        propose(valid, 2)
