"""`scripts/catedra-deliver.sh`, run as the runner runs it, against a local `origin` and a
stand-in `gh` that records its calls. The foundry's longest outage was a crash in shell that no
test executed (its 2026-09-27 postmortem); this runs the runner's shell on every build."""
from __future__ import annotations

import json
import os
import shutil
import subprocess
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
RUN = "https://github.com/formal-applied-math/mathfinlib/actions/runs/77"
GH = """#!/usr/bin/env bash
echo "$*" >> "$GH_LOG"
case "$1 $2" in
  "pr create") echo "https://github.com/formal-applied-math/mathfinlib/pull/9" ;;
  "issue comment") echo "https://github.com/formal-applied-math/mathfinlib/issues/$3#issuecomment-1" ;;
esac
"""

pytestmark = pytest.mark.skipif(not (shutil.which("jq") and shutil.which("git")),
                                reason="needs jq and git")


def git(cwd: Path, *args: str) -> str:
    return subprocess.run(["git", *args], cwd=cwd, check=True, capture_output=True,
                          text=True).stdout


@pytest.fixture
def tree(tmp_path):
    """A repository holding what the script runs (the catedra tools, the catalogue, the log)
    and a bare `origin` with its main."""
    repo, origin, bin_ = tmp_path / "repo", tmp_path / "origin.git", tmp_path / "bin"
    shutil.copytree(ROOT / "tools", repo / "tools",
                    ignore=shutil.ignore_patterns("__pycache__"))
    shutil.copytree(ROOT / "docs/research-problems", repo / "docs/research-problems")
    shutil.copy(ROOT / "scripts/catedra-deliver.sh", repo / "deliver.sh")
    shutil.copy(ROOT / ".gitignore", repo / ".gitignore")
    (repo / "docs/notes.md").write_text("main\n")
    git(tmp_path, "init", "-q", "--bare", "-b", "main", str(origin))
    git(tmp_path, "init", "-q", "-b", "main", str(repo))
    for k, v in (("user.name", "t"), ("user.email", "t@t"), ("commit.gpgsign", "false")):
        git(repo, "config", k, v)
    git(repo, "add", "-A")
    git(repo, "commit", "-q", "-m", "main")
    git(repo, "remote", "add", "origin", str(origin))
    git(repo, "push", "-q", "origin", "main")
    bin_.mkdir()
    (bin_ / "gh").write_text(GH)
    (bin_ / "gh").chmod(0o755)
    (tmp_path / "t").mkdir()
    return tmp_path


def deliver(tmp: Path, result: dict | None, report: dict | None = None, *, edit: bool = False,
            patch: str = ""):
    # Each publication starts from a fresh checkout, not the chair's tree or an earlier log.
    repo, t = tmp / "repo", tmp / "t"
    git(repo, "restore", "--source=HEAD", "--staged", "--worktree", ".")
    (t / "result.json").write_text(json.dumps(result) if result is not None else "")
    (t / "catedra-report.json").unlink(missing_ok=True)
    if report is not None:
        (t / "catedra-report.json").write_text(json.dumps(report))
    if edit:
        (repo / "docs/notes.md").write_text("the chair's edit\n")
        patch = git(repo, "diff")
        git(repo, "restore", "docs/notes.md")
    (t / "change.patch").write_text(patch)
    env = {**os.environ, "PATH": f"{tmp / 'bin'}:{os.environ['PATH']}", "GH_LOG": str(tmp / "gh.log"),
           "CHAIR": "formalizer", "TARGET": "#101", "ISSUE": "101", "RUNNER_TEMP": str(tmp),
           "GITHUB_SHA": git(repo, "rev-parse", "HEAD").strip(),
           "MODEL": "claude-sonnet-5-5", "RUN_URL": RUN, "T": str(t)}
    return subprocess.run(["bash", "deliver.sh"], cwd=repo, env=env, capture_output=True,
                          text=True)


def gh_calls(tmp: Path) -> list[str]:
    log = tmp / "gh.log"
    return log.read_text().splitlines() if log.exists() else []


def row_on(tmp: Path, branch: str) -> list[dict]:
    text = git(tmp / "origin.git", "show", f"{branch}:docs/research-problems/attempts.jsonl")
    main = git(tmp / "origin.git", "show", "main:docs/research-problems/attempts.jsonl")
    return [json.loads(line) for line in text.splitlines() if line not in main.splitlines()]


DONE = {"subtype": "success", "is_error": False, "usage": {"input_tokens": 5}}


def test_a_reported_run_with_edits_is_a_pull_request(tree):
    p = deliver(tree, DONE, {"outcome": "statement", "note": "stated it"}, edit=True)
    assert p.returncode == 0, p.stderr
    branch = "catedra/formalizer-101-77"
    assert git(tree / "origin.git", "show", f"{branch}:docs/notes.md") == "the chair's edit\n"
    assert (tree / "repo/docs/notes.md").read_text() == "main\n"
    [row] = row_on(tree, branch)
    assert row["outcome"] == "statement" and row["link"].endswith("/pull/9")
    assert row["tokens"] == 5
    calls = gh_calls(tree)
    assert calls[0].startswith("pr create --head " + branch) and calls[1].startswith(
        "issue comment 101")


def test_a_reported_run_without_edits_goes_on_the_log_branch(tree):
    p = deliver(tree, DONE, {"outcome": "verdict", "note": "no statement needed"})
    assert p.returncode == 0, p.stderr
    [row] = row_on(tree, "catedra/log")
    assert row["outcome"] == "verdict" and "issuecomment" in row["link"]
    calls = gh_calls(tree)
    assert calls[0].startswith("issue comment 101") and any(
        c.startswith('pr create --head catedra/log') for c in calls)


def test_a_run_out_of_turns_is_logged_and_its_edits_dropped(tree):
    assert deliver(tree, DONE, {"outcome": "verdict", "note": "first"}).returncode == 0
    p = deliver(tree, {"subtype": "error_max_turns", "is_error": True, "num_turns": 300},
                edit=True)
    assert p.returncode == 0, p.stderr
    rows = row_on(tree, "catedra/log")                      # the earlier row is carried over
    assert [r["outcome"] for r in rows] == ["verdict", "nothing"] and rows[1]["link"] == RUN
    assert git(tree / "origin.git", "show", "catedra/log:docs/notes.md") == "main\n"
    assert sum(c.startswith("issue comment") for c in gh_calls(tree)) == 1


@pytest.mark.parametrize("result,report", [(None, None),
                                           ({"subtype": "success", "is_error": False}, None),
                                           (DONE, {"outcome": "solved", "note": "x"})])
def test_a_broken_run_delivers_nothing_and_fails(tree, result, report):
    p = deliver(tree, result, report, edit=True)
    assert p.returncode != 0 and "not delivered" in p.stdout + p.stderr
    assert gh_calls(tree) == []
    assert git(tree / "origin.git", "for-each-ref", "--format=%(refname:short)",
               "refs/heads").split() == ["main"]


@pytest.mark.parametrize("path,mode", [
    ("tools/verify/bad.py", "100644"), (".github/workflows/bad.yml", "100644"),
    ("verification_ledger.json", "100644"), ("docs/hook.md", "100755"),
    ("MathFinLib/Link.lean", "120000"), ("docs/research-problems/attempts.jsonl", "100644"),
])
def test_rejected_chair_patch_cannot_be_delivered_or_make_a_comment(tree, path, mode):
    patch = (f"diff --git a/{path} b/{path}\nnew file mode {mode}\n--- /dev/null\n+++ b/{path}\n"
             "@@ -0,0 +1 @@\n+other\n")
    p = deliver(tree, DONE, {"outcome": "statement", "note": "done"}, patch=patch)
    assert p.returncode != 0
    assert gh_calls(tree) == []
    assert git(tree / "origin.git", "branch", "--format=%(refname:short)").split() == ["main"]


def test_stale_dispatch_never_posts_or_pushes(tree):
    repo = tree / "repo"
    old = git(repo, "rev-parse", "HEAD").strip()
    git(repo, "commit", "--allow-empty", "-qm", "another maintainer")
    git(repo, "push", "-q", "origin", "main")
    git(repo, "checkout", "-q", "--detach", old)
    p = deliver(tree, DONE, {"outcome": "statement", "note": "done"}, edit=True)
    assert p.returncode != 0 and "main moved" in p.stdout and gh_calls(tree) == []


def test_no_new_row_can_overwrite_a_concurrent_log_change(tree):
    assert deliver(tree, DONE, {"outcome": "verdict", "note": "first"}).returncode == 0
    origin = tree / "origin.git"
    expected = git(origin, "rev-parse", "catedra/log").strip()
    other = git(origin, "rev-parse", "main").strip()
    gh = tree / "bin/gh"
    gh.write_text(GH.replace('echo "$*"',
                              f'git --git-dir="{origin}" update-ref refs/heads/catedra/log {other} {expected}\n'
                              'echo "$*"'))
    p = deliver(tree, DONE, {"outcome": "verdict", "note": "second"})
    assert p.returncode != 0 and git(origin, "rev-parse", "catedra/log").strip() == other
