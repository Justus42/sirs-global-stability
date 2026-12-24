#!/usr/bin/env python3
"""Decides in GitHub Actions whether the Lean part has to be checked. Needs a checkout with depth 2.

    scope.py    writes `lean=false` to the step output if only texts changed, otherwise `lean=true`

`lean=false` needs a proof that nothing changed that the check looks at. Every doubt means `lean=true`:
an unknown event, an unexpected commit, no answer from GitHub, an empty list of changes.

Pull request: the whole difference between main and the merge result counts, not just the last push. A
pull request into another branch is always checked in full, because GitHub can redirect it to main later
without a new run.
Push to main: the difference to the state before the push counts, and that state must have a successful run
of this workflow on main. So a green check on main always goes back to a full check of the same Lean files.
"""
import json
import os
import subprocess
import sys
import time
import urllib.request
from pathlib import Path


class Doubt(Exception):
    """A reason to check everything."""


def git(*args):
    done = subprocess.run(["git", *args], capture_output=True)
    if done.returncode:
        raise Doubt(f"git {args[0]} failed: {done.stderr.decode(errors='replace').strip()}")
    return done.stdout


def matters(path):
    """Does the check depend on this file? `path` starts at the root of the repository.

    Nothing in lean/ reads files outside: source_check.py forbids `include_str`, `bv_check`, symbolic links
    and paths in the settings of Lake that lead out of lean/.
    """
    parts = path.lower().split("/")
    return (parts[0] in ("lean", ".github")
            or parts[-1].endswith(".lean")  # check.sh lists Lean files outside lean/
            or parts[-1].startswith(".git"))  # .gitattributes and the like change what a checkout contains


def successful_run(commit):
    """Is there a successful run of this workflow for `commit` as a push to main?"""
    repo = os.environ["GITHUB_REPOSITORY"]
    url = (f"{os.environ['GITHUB_API_URL']}/repos/{repo}/actions/workflows/lean.yml/runs"
           f"?event=push&branch=main&status=success&head_sha={commit}")
    request = urllib.request.Request(url, headers={
        "Authorization": f"Bearer {os.environ['GH_TOKEN']}", "Accept": "application/vnd.github+json"})
    for attempt in range(3):
        try:
            with urllib.request.urlopen(request, timeout=20) as answer:
                runs = json.load(answer)["workflow_runs"]
            break
        except OSError as e:
            if attempt == 2:
                raise Doubt(f"no answer from GitHub about earlier runs: {e}") from e
            time.sleep(5)
    # The filters of the request again, in case GitHub ignores one of them.
    return any(run["head_sha"] == commit and run["conclusion"] == "success" and run["event"] == "push"
               and run["head_branch"] == "main" for run in runs)


def text_only():
    """Returns a sentence that says why the Lean check is not needed, or raises an exception."""
    event = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_text("utf-8"))
    kind = os.environ["GITHUB_EVENT_NAME"]
    head, *parents = git("rev-list", "--parents", "-n", "1", "HEAD").decode().split()
    if head != os.environ["GITHUB_SHA"]:
        raise Doubt("the checkout is not the commit of this run")
    if kind == "pull_request":
        pull = event["pull_request"]
        if pull["base"]["ref"] != "main":
            raise Doubt("the pull request does not go into main")
        if len(parents) != 2 or parents[1] != pull["head"]["sha"]:
            raise Doubt("the checkout is not the merge of this pull request into main")
    elif kind == "push":
        if event["ref"] != "refs/heads/main":
            raise Doubt("not a push to main")
        if not parents or parents[0] != event["before"]:
            raise Doubt("the push contains more than one step")
    else:
        raise Doubt(f"unknown event {kind}")
    # Without rename detection a file moved out of lean/ appears with both its paths.
    changed = [os.fsdecode(p) for p in git(
        "diff-tree", "-r", "-z", "--name-only", "--no-renames", "--no-relative", parents[0], head).split(b"\0") if p]
    if not changed:
        raise Doubt("no changed files found")
    for path in changed:
        print(f"changed: {path!r}")
    needed = [path for path in changed if matters(path)]
    if needed:
        raise Doubt(f"{len(needed)} changed files belong to the check, the first is {needed[0]!r}")
    if kind == "push" and not successful_run(parents[0]):
        raise Doubt(f"the state before this push, {parents[0]}, has no successful run yet")
    return f"Only texts outside lean/ and .github/ changed. The Lean files are those of main at {parents[0]}."


def main():
    try:
        lean, text = "false", "LEAN CHECK NOT RUN. " + text_only()
    except Exception as e:  # whatever goes wrong here, the full check is the safe answer
        lean, text = "true", f"Full Lean check: {e if isinstance(e, Doubt) else repr(e)}"
    print(text)
    if lean == "false":
        print(f"::notice title=Lean check not run::{text}")
    with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as out:
        out.write(f"lean={lean}\n")


if __name__ == "__main__":
    sys.exit(main())
