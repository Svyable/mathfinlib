"""Exercise the benchmark CLI without launching a Lean project."""

import json
from types import SimpleNamespace

import pytest

from tools.verify import cli


def benchmark(tmp_path, *codes):
    path = tmp_path / "bench.json"
    rows = []
    for i, code in enumerate(codes):
        row = {"id": str(i), "name": f"claim {i}", "domain": "martingales"}
        if code is not None:
            row["code"] = {"lean": code}
        rows.append(row)
    path.write_text(json.dumps({"theorems": rows}))
    return str(path)


@pytest.fixture
def replies(monkeypatch):
    responses = {}

    def run(self, code, *, timeout):
        if code not in responses:
            pytest.fail(f"Unexpected elaboration: {code!r}")
        return responses[code]

    monkeypatch.setattr(cli.LeanBackend, "is_available", lambda self: True)
    monkeypatch.setattr(cli.LeanBackend, "run_raw", run)
    return responses


@pytest.mark.parametrize("args", [[], ["--parallel"]])
def test_only_complete_proofs_exit_successfully(tmp_path, replies, capsys, args):
    replies["proved"] = SimpleNamespace(messages=[], sorries=[])
    replies["gap"] = SimpleNamespace(messages=[], sorries=[object()])
    replies["gaps"] = SimpleNamespace(messages=[], sorries=[object(), object()])
    assert cli.main([benchmark(tmp_path, "proved"), *args]) == 0
    out = capsys.readouterr().out
    assert "Verified: True" in out and "[OK] lean: success (confidence=L5" in out
    assert cli.main([benchmark(tmp_path, "proved", "gap", "gaps"), *args]) == 1
    out = capsys.readouterr().out
    assert "1 verified, 2 partial, 0 failed" in out
    assert "partial (confidence=L4" in out and "Sorries: 1" in out
    assert "partial (confidence=L3" in out and "Sorries: 2" in out


def test_sorry_warning_without_goals_still_fails(tmp_path, replies, capsys):
    warning = SimpleNamespace(severity="warning", data="declaration uses 'sorry'")
    replies["gap"] = SimpleNamespace(messages=[warning], sorries=[])
    assert cli.main([benchmark(tmp_path, "gap")]) == 1
    assert "0 verified, 1 partial, 0 failed" in capsys.readouterr().out


def test_errors_take_priority_over_sorries_and_missing_replies_fail(tmp_path, replies, capsys):
    error = SimpleNamespace(severity="error", data="type mismatch", start_pos=SimpleNamespace(line=7))
    replies["broken"] = SimpleNamespace(messages=[error], sorries=[object()])
    replies["missing"] = None
    replies["server error"] = SimpleNamespace(message="invalid command")
    assert cli.main([benchmark(tmp_path, "broken", "missing", "server error")]) == 1
    out = capsys.readouterr().out
    assert "0 verified, 0 partial, 3 failed" in out
    assert "line 7: type mismatch" in out and "No Lean command response" in out and "invalid command" in out


def test_absent_code_and_unavailable_backend_are_not_proofs(tmp_path, replies, monkeypatch, capsys):
    monkeypatch.setattr(cli.LeanBackend, "is_available", lambda self: False)
    assert cli.main([benchmark(tmp_path, None, "  \n", "claim")]) == 1
    out = capsys.readouterr().out
    assert out.count("[SKIP] lean: not_attempted") == 2
    assert "[N/A] lean: unavailable" in out and "0 verified, 0 partial, 3 failed" in out


@pytest.mark.parametrize("contents", [None, "[]", '{"theorems": []}', "[", '[{"id": "missing fields"}]'])
def test_unreadable_or_empty_batches_fail(tmp_path, capsys, contents):
    path = tmp_path / "bench.json"
    if contents is not None:
        path.write_text(contents)
    assert cli.main([str(path)]) == 1
    assert str(path) in capsys.readouterr().err


@pytest.mark.parametrize("value", ["0", "-1", "nan", "inf"])
def test_invalid_deadlines_are_usage_errors(tmp_path, value):
    with pytest.raises(SystemExit) as error:
        cli.main([benchmark(tmp_path, None), "--timeout", value])
    assert error.value.code == 2
