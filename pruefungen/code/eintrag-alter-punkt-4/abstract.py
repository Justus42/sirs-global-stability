"""Compare title and abstracts of the entry with the approved wording. Usage: abstract.py [commit of the draft]"""
import re
import subprocess
import sys

APPROVED = "98e6970d3548e0ce3e80abd725b8f2b9204afabe"
FILE = "palomar-altersstruktur/KURZFASSUNG.md"
HEADS = ("Titel", "Abstract, englisch (dieser Wortlaut wird eingereicht)", "Abstract, deutsche Übersetzung")


def paragraphs(commit, head):
    text = subprocess.run(["git", "show", f"{commit}:{FILE}"], capture_output=True, text=True, check=True).stdout
    section = re.split(r"\n## ", text.split(f"\n## {head}\n")[1])[0]
    return [p for p in section.strip().split("\n\n") if p != "---"]


draft = sys.argv[1] if len(sys.argv) > 1 else "ffbe872a28063dea4feab804cfec74d26148bf0e"
for head in HEADS:
    old, new = paragraphs(APPROVED, head), paragraphs(draft, head)
    extra = [p for p in new if p.startswith("4. ")]
    rest = [p for p in new if not p.startswith("4. ")]
    print(f"{head}: {'same as approved' if rest == old else 'DIFFERENT'}, new paragraphs: {len(extra)}")

g, d = 365 / 14, 2
for bound in (13, (g**0.5 - d**0.5) ** 2):
    print(f"force of infection {bound:.2f} per year without age: R0 = {1 + bound * (g + d) / (g * d):.2f}")
