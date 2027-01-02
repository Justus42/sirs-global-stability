#!/usr/bin/env python3
"""Checks on the source tree. They run before anything is built, because building runs code.

    source_check.py ROOT         check the tree of the Lean project at ROOT
    source_check.py --scan FILE  check the text of one file, as if it were a file below SIRS/
    source_check.py --targets ROOT [CONFIG]
                                 print the theorems that CONFIG compares, one per line; CONFIG is
                                 comparator.json (default), comparator-sairs.json,
                                 comparator-network-sairs.json, comparator-age-sirs.json or
                                 comparator-waning-sirs.json

Tree: no symbolic links; every Lean file is one that the later steps look at. Challenge.lean (the
statements, each with a gap), Solution.lean (the proofs) and comparator.json come together or not at all.
The same holds for the second entry, ChallengeSAIRS.lean, SolutionSAIRS.lean, comparator-sairs.json, for
the third, ChallengeNetworkSAIRS.lean, SolutionNetworkSAIRS.lean, comparator-network-sairs.json, for the fourth,
ChallengeAgeSIRS.lean, SolutionAgeSIRS.lean, comparator-age-sirs.json, and for the fifth,
ChallengeWaningSIRS.lean, SolutionWaningSIRS.lean, comparator-waning-sirs.json.
Text: no gaps outside the five files with statements, and nothing that runs code during the build or changes how a
statement reads. Nothing in lean/ may read files outside lean/, because scope.py relies on that.
A file starts with its imports, or with exactly the header described at `HEADER`.
The text rules are deliberately crude. They also match comments; reword the comment then.
"""
import json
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
    # In Lean and Mathlib v4.37.1 only these two let a proof file read a file of its own choice.
    (r"include_|bv_check", "reads another file, perhaps one outside lean/ that scope.py does not count"),
    (r"set_option(?!\s+(maxHeartbeats|maxRecDepth|synthInstance\.\w+|linter\.[\w.]+)\s)",
     "option that is not on the list of harmless ones"),
    (r"^(?=.*(?<![A-Za-z_])import(?![A-Za-z_]))(?!import (Mathlib|SIRS)(\.[A-Za-z0-9_]+)*$).*$",
     "only `import Mathlib…` and `import SIRS…`, one per line"),
    (r"(?<![A-Za-z_])(public|meta|(no_)?expose)(?![A-Za-z0-9_])",
     "changes what other modules see; allowed only in the module header"),
]

# The one admissible module header: `module`, imports that are all public, and one section that makes
# everything public. Between them only one comment `/-! … -/`. No private import, no `import all`, no
# `meta`: such an import would be invisible in the files that import this one.
HEADER = re.compile(
    r"module\n\n(?P<imports>(?:public import [A-Za-z0-9_.]+\n)+)"
    r"(?P<section>\n(?P<comment>/-!(?:(?!-/|/-).)*-/\n\n)?@\[expose\] public section(?=\n))?", re.DOTALL)
# What a file with a module header may import: a pattern, and the same in words.
IMPORTS = {
    "Challenge.lean": ("Mathlib", "only `import Mathlib`"),
    "ChallengeSAIRS.lean": ("Mathlib", "only `import Mathlib`"),
    "ChallengeNetworkSAIRS.lean": ("Mathlib", "only `import Mathlib`"),
    "ChallengeAgeSIRS.lean": ("Mathlib", "only `import Mathlib`"),
    "ChallengeWaningSIRS.lean": ("Mathlib", "only `import Mathlib`"),
    "SIRS.lean": (r"SIRS(\.[A-Za-z0-9_]+)+", "only `import SIRS.…`"),
    "": (r"(Mathlib|SIRS)(\.[A-Za-z0-9_]+)*", "only `import Mathlib…` and `import SIRS…`"),
}

# The files that the comparison of statements and proofs needs: statements, proofs, configuration.
ENTRIES = [["Challenge.lean", "Solution.lean", "comparator.json"],
           ["ChallengeSAIRS.lean", "SolutionSAIRS.lean", "comparator-sairs.json"],
           ["ChallengeNetworkSAIRS.lean", "SolutionNetworkSAIRS.lean", "comparator-network-sairs.json"],
           ["ChallengeAgeSIRS.lean", "SolutionAgeSIRS.lean", "comparator-age-sirs.json"],
           ["ChallengeWaningSIRS.lean", "SolutionWaningSIRS.lean", "comparator-waning-sirs.json"]]
STATEMENTS = [entry[0] for entry in ENTRIES]
PAIRS = [name for entry in ENTRIES for name in entry[:2]]
# The settings of Lake. With `..`, an absolute path or a `file:` address they could take sources from outside
# lean/. A backslash could hide such a path.
SETTINGS = ["lakefile.toml", "lake-manifest.json"]
OUTSIDE = re.compile(r"""\.\.|["']/|file:|\\""", re.IGNORECASE)
AXIOMS = ["Classical.choice", "Quot.sound", "propext"]


def without_header(path, text, rel):
    """Problems in the module header, and the text with the header blanked out."""
    pattern, words = IMPORTS.get(rel, IMPORTS[""])
    bad = f"{path}:1: `{text[:40].splitlines()[0] if text else ''}`: "
    if not text.startswith("module\n"):
        if rel in PAIRS:
            return [bad + "this file needs the module header"], text
        # A header behind a space or a comment would escape the rules below, whatever the comment says.
        # Lean reads `module` only before the first import, so nothing may come before that import.
        if not text.startswith("import "):
            return [bad + "module header not in the one admissible form, or text before the imports"], text
        return [], text
    m = HEADER.match(text)
    if not m or (m.group("section") is None) != (rel == "SIRS.lean"):
        return [bad + "module header not in the one admissible form"], text
    found = [f"{path}:1: `{line}`: not an admissible import, {words}"
             for line in m.group("imports").splitlines()
             if not re.fullmatch("public import " + pattern, line)]
    comment = m.group("comment") or ""
    blank = "\n" * (m.group(0).count("\n") - comment.count("\n"))
    if "import" in re.findall(r"[A-Za-z_]+", comment + text[m.end():]):
        found.append(f"{path}: `import` outside the module header")
    return found, blank + comment + text[m.end():]


def scan(path, rel="SIRS/File.lean"):
    """Problems in the text of one file; `rel` is its place in the project."""
    found, text = without_header(path, path.read_text(encoding="utf-8"), rel)
    if rel in STATEMENTS:
        # The only admissible gap: the whole proof of a theorem. That it belongs to a theorem which is
        # compared with its proof is checked in the compiled file (AxiomAudit.lean --challenge).
        text = re.sub(r"(?<= := by\n)  sorry(?=\n)", "", text)
    for pattern, why in RULES:
        for m in re.finditer(pattern, text, re.MULTILINE):
            line = text.count("\n", 0, m.start()) + 1
            found.append(f"{path}:{line}: `{m.group(0).strip()[:60]}`: {why}")
    return found


def targets(root, entry):
    """The compared theorems of one entry, and problems in its configuration."""
    challenge, solution, file = entry
    def once(pairs):
        if len({k for k, _ in pairs}) != len(pairs):
            raise ValueError("a key occurs twice")
        return dict(pairs)

    try:
        config = json.loads((root / file).read_text("utf-8"), object_pairs_hook=once)
        names = config["theorem_names"]
        fixed = {k: v for k, v in config.items() if k != "theorem_names"}
        fixed["permitted_axioms"] = sorted(fixed["permitted_axioms"])
        fixed.setdefault("definition_names", [])
    except (ValueError, KeyError, TypeError, AttributeError) as e:
        return [], [f"{file}: not readable: {e!r}"]
    found = []
    if fixed != {"challenge_module": challenge.removesuffix(".lean"),
                 "solution_module": solution.removesuffix(".lean"), "definition_names": [], "permitted_axioms": AXIOMS}:
        found.append(f"{file}: must compare {challenge} with {solution}, with the three axioms, "
                     "without open definitions and without other settings")
    if not (isinstance(names, list) and names and all(
            isinstance(n, str) and re.fullmatch(r"[A-Za-z_][A-Za-z0-9_.']*", n) for n in names)):
        return [], found + [f"{file}: theorem_names must be a nonempty list of plain names"]
    return names, found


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
            elif rel in ["SIRS.lean", *PAIRS] or re.fullmatch(
                r"SIRS(/[A-Za-z0-9_]+)+\.lean", rel
            ):
                proofs.append((path, rel))
            elif re.search(r"\.(lean|olean|ilean|ir|c|so|a|o)(\.|$)", name, re.IGNORECASE) and not (
                rel == "scripts/AxiomAudit.lean"
                or re.fullmatch(r"controls/(Controls|scan)/[A-Za-z0-9_]+\.lean", rel)
            ):
                found.append(f"{rel}: not allowed here, no later step would check it")
    for path, rel in proofs:
        found += scan(path, rel)
    for name in SETTINGS:
        if (root / name).is_file():
            for number, line in enumerate((root / name).read_text("utf-8").splitlines(), 1):
                if OUTSIDE.search(line):
                    found.append(f"{name}:{number}: `{line.strip()[:60]}`: path that may lead out of lean/")
    for entry in ENTRIES:
        present = [name for name in entry if (root / name).exists()]
        if present and present != entry:
            found.append(f"{', '.join(present)}: only complete with {', '.join(entry)}")
        elif present:
            found += targets(root, entry)[1]
    root_file = root / "SIRS.lean"
    if not root_file.is_file():
        found.append("SIRS.lean: missing")
    elif not re.fullmatch(r"(module\n\n(public import SIRS(\.[A-Za-z0-9_]+)+\n)+"
                          r"|(import SIRS(\.[A-Za-z0-9_]+)+\n|\n)*)", root_file.read_text("utf-8")):
        found.append("SIRS.lean: may only contain imports of its submodules")
    return found


def main(args):
    if len(args) == 2 and args[0] == "--scan":
        found = scan(Path(args[1]))
    elif len(args) in (2, 3) and args[0] == "--targets":
        entry = [e for e in ENTRIES if e[2] == (args[2:] or ["comparator.json"])[0]]
        if not entry:
            sys.exit(__doc__)
        names, found = targets(Path(args[1]), entry[0])
        if not found:
            print("\n".join(names))
    elif len(args) == 1:
        found = check_tree(Path(args[0]))
    else:
        sys.exit(__doc__)
    for line in found:
        print("REJECTED", line)
    return 1 if found else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
