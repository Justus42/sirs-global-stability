#!/usr/bin/env python3
"""Checks on the source tree. They run before anything is built, because building runs code.

    source_check.py ROOT         check the tree of the Lean project at ROOT
    source_check.py --scan FILE  check the text of one file

Tree: no symbolic links; every Lean file is one that the later steps look at.
Text: no gaps, and nothing that runs code during the build or changes how a statement reads.
The text rules are deliberately crude. They also match comments; reword the comment then.
"""
import os
import re
import sys
from pathlib import Path

RULES = [
    (r"sorry|(?<![a-z])admit(?![a-z])", "gap in a proof"),
    (r"native_decide|(?<![A-Za-z])native(?![A-Za-z])", "trusts the compiler"),
    (r"run_|by_elab|#eval|eval%|initialize(?!_simps)|(?<![A-Za-z_.])init(?![A-Za-z0-9_])|simproc"
     r"|unsafe|implemented_by|extern(?!al)|csimp|#exit", "runs or replaces code"),
    (r"elab(?!orat)|macro|syntax|notation|infix|prefix|postfix|_parser|unexpand|delab"
     r"|(?<![A-Za-z_])tactic(?![A-Za-z])", "extends or changes the language"),
    (r"(?<![A-Za-z_])(Lean|IO)(?!['A-Za-z0-9_])", "access to Lean's internals or to files"),
    (r"set_option(?!\s+(maxHeartbeats|maxRecDepth|synthInstance\.\w+|linter\.[\w.]+)\s)",
     "option that is not on the list of harmless ones"),
    (r"^(?=.*(?<![A-Za-z_])import(?![A-Za-z_]))(?!import (Mathlib|SIRS)(\.[A-Za-z0-9_]+)*$).*$",
     "only `import Mathlib…` and `import SIRS…`, one per line"),
]


def scan(path):
    """Problems in the text of one file."""
    text = path.read_text(encoding="utf-8")
    found = []
    for pattern, why in RULES:
        for m in re.finditer(pattern, text, re.MULTILINE):
            line = text.count("\n", 0, m.start()) + 1
            found.append(f"{path}:{line}: `{m.group(0).strip()[:60]}`: {why}")
    return found


def check_tree(root):
    """Problems in the project at `root`; the texts of the proof files are checked too."""
    found, proofs = [], []
    for folder, dirs, files in os.walk(root):
        here = Path(folder)
        if here == root and ".lake" in dirs and not (root / ".lake").is_symlink():
            dirs.remove(".lake")  # build output, never part of a checkout
        for name in dirs + files:
            path = here / name
            rel = path.relative_to(root).as_posix()
            if path.is_symlink():
                found.append(f"{rel}: symbolic link")
            elif name in dirs:
                continue
            elif rel == "SIRS.lean" or re.fullmatch(r"SIRS(/[A-Za-z0-9_]+)+\.lean", rel):
                proofs.append(path)
            elif re.search(r"\.(lean|olean|ilean|ir|c|so|a|o)(\.|$)", name, re.IGNORECASE) and not (
                rel == "scripts/AxiomAudit.lean"
                or re.fullmatch(r"controls/(Controls|scan)/[A-Za-z0-9_]+\.lean", rel)
            ):
                found.append(f"{rel}: not allowed here, no later step would check it")
    for path in proofs:
        found += scan(path)
    root_file = root / "SIRS.lean"
    if not root_file.is_file():
        found.append("SIRS.lean: missing")
    elif not re.fullmatch(r"(import SIRS(\.[A-Za-z0-9_]+)+\n|\n)*", root_file.read_text("utf-8")):
        found.append("SIRS.lean: may only contain imports of its submodules")
    return found


def main(args):
    if len(args) == 2 and args[0] == "--scan":
        found = scan(Path(args[1]))
    elif len(args) == 1:
        found = check_tree(Path(args[0]))
    else:
        sys.exit(__doc__)
    for line in found:
        print("REJECTED", line)
    return 1 if found else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
