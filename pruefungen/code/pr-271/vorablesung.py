"""Is Statement.lean the file that was read before the proof? Usage: vorablesung.py PATH/TO/Statement.lean

Takes out the two comments that were added after the reading; the rest must have the checksum that the report of
the reading names (8429574d...).
"""
import hashlib
import sys

ADDED = [(" For arbitrary measurable rates the paper only asks for the equations at almost every age. So\n"
          "there are at least as many equilibria in the sense of the paper as in the sense of this file.", ""),
         (" The\npaper writes the two integrals in the other order.", "")]
text = open(sys.argv[1], encoding="utf-8").read()
print("now:   ", hashlib.sha256(text.encode()).hexdigest())
for new, old in ADDED:
    assert text.count(new) == 1
    text = text.replace(new, old)
print("before:", hashlib.sha256(text.encode()).hexdigest())
