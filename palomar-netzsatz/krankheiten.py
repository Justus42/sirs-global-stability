#!/usr/bin/env python3
"""Checks conditions of the network theorem for published ranges of disease rates.

Part A: the condition planned for the final version, "dA <= dI or g + nu <= dI" (nu: vaccination rate).
Part B: condition (d) of the present version.

Standard library only. All durations are in days. Sources: see KRANKHEITEN.md.
Condition (d) in one city, with w = 1 / (mean duration of an infection):
  1. dA <= dI
  2. g * (dI - dA) <= w * min(al + dA + mu, dI + mu)
  3. g <= w   (needed only if vaccination and deaths together are faster than w)
We always ask for 3, so that the result holds for every vaccination rate.
"""
from itertools import product
from math import log

YEAR = 365.25
MONTH = YEAR / 12
MU = 1 / (70 * YEAR)  # life expectancy; the result barely depends on it


def grid(lo, hi, k=9):
    return [lo] if lo == hi else [lo + (hi - lo) * j / (k - 1) for j in range(k)]


def longest_loss(al, dA, dI):
    """Shortest mean immunity (days) for which 2 and 3 hold, or None if 1 fails."""
    if dA > dI * (1 + 1e-12):
        return None
    w = (dI + MU) * (al + dA + MU) / (al + dI + MU)
    lam = max(0.0, dI - dA) / (w * min(al + dA + MU, dI + MU))
    return max(1 / w, lam)


def latent(name, latent_d, infectious_d, immunity_d):
    """Stage A = infected, not yet infectious. Nobody recovers from it: dA = 0."""
    need = [longest_loss(1 / a, 0.0, 1 / b) for a, b in product(grid(*latent_d), grid(*infectious_d))]
    ok = max(need) <= immunity_d[0]
    print(f"{name:34s} needs immunity >= {min(need):5.1f} to {max(need):5.1f} d, "
          f"published >= {immunity_d[0]:6.0f} d: {'holds' if ok else 'NOT always'}")


def early(name, asym, pre, dur_a, after, immunity_d):
    """Stage A = infectious without symptoms, stage I = with symptoms.

    asym: share without symptoms throughout; pre: infectious days before symptoms;
    dur_a: infectious days of people without symptoms; after: infectious days from onset.
    Stage A has mean length (1 - asym) * pre + asym * dur_a.
    Then dA <= dI says: asym * (pre + after - dur_a) <= pre.
    """
    hold = total = 0
    need = []
    for q, p, d, t in product(grid(*asym), grid(*pre), grid(*dur_a), grid(*after)):
        length = (1 - q) * p + q * d
        al, dA, dI = (1 - q) / length, q / length, 1 / t
        x = longest_loss(al, dA, dI)
        assert (x is not None) == (q * (p + t - d) <= p + 1e-9)
        total += 1
        if x is not None and x <= immunity_d[0]:
            hold += 1
            need.append(x)
    verdict = "holds" if hold == total else "fails" if hold == 0 else "depends"
    gap = (pre[0] + after[1] - dur_a[0], pre[1] + after[0] - dur_a[1])
    limit = [min(1.0, p / g) if g > 0 else 1.0 for p, g in zip(pre, gap)]
    print(f"{name:34s} {verdict:8s} grid points that satisfy (d): {hold}/{total}; "
          f"largest share without symptoms allowed: {limit[0]:.0%} (worst case) to {limit[1]:.0%} (best case)")


def vaccination_limit(name, after, immunity):
    """Fastest vaccination with g + nu <= dI, where dI = 1 / after. Then the size of dA does not matter."""
    nu = 1 / after - 1 / immunity
    print(f"{name:34s} after onset <= {after:4.1f} d, immunity >= {immunity:5.0f} d: nu <= {nu:.1%} of the "
          f"susceptible per day, i.e. half of them in >= {log(2) / nu:4.1f} d")


print("Part A. Reading 1 (latent period): dA = 0 <= dI, so the condition always holds.")
print("Reading 2, if dA > dI:")
for days in (None, 60):  # published immunity, and a pessimistic value for all
    vaccination_limit("Covid-19, culture", 9, days or 7.7 * MONTH)
    vaccination_limit("Covid-19, PCR", 15.8, days or 7.7 * MONTH)
    vaccination_limit("RSV, all ages", 13.5, days or 87)
    vaccination_limit("RSV, infants", 18, days or 87)
    vaccination_limit("Influenza", 5.29, days or 5 * YEAR)
    vaccination_limit("Pertussis", 15, days or 4 * YEAR)
print(f"Israel, 29 December 2020: {150_000 / 9.3e6:.1%} of the population per day")
print(f"Israel, first 12 days: {-log(1 - .11) / 12:.1%} of the unvaccinated per day on average")

print("\nPart B.")
print("Reading 1: stage A = latent period")
latent("Covid-19 (Omicron, Delta)", (2.65, 6.0), (6.5, 15.8), (7.7 * MONTH, 9.3 * MONTH))
latent("Influenza", (0.5, 1.0), (4.31, 5.29), (5 * YEAR, 10 * YEAR))
latent("RSV", (0.5, 4.9), (3.4, 14.0), (87, 222))
latent("Pertussis", (8, 8), (14, 15), (4 * YEAR, 60 * YEAR))

print("\nReading 2: stage A = infectious without symptoms")
covid = (7.7 * MONTH, 9.3 * MONTH)
early("Covid-19, 15-25 % asym., culture", (.15, .25), (1, 4), (6.5, 9.5), (9, 9), covid)
early("Covid-19, 15-25 % asym., PCR", (.15, .25), (1, 4), (6.5, 9.5), (10.9, 15.8), covid)
early("Covid-19, 50 % asym., culture", (.50, .50), (1, 4), (6.5, 9.5), (9, 9), covid)
early("Covid-19, 85 % asym., culture", (.85, .85), (1, 4), (6.5, 9.5), (9, 9), covid)
for pre in (0.5, 1, 2, 3):
    early(f"RSV, {pre} d before symptoms", (.424, .424), (pre, pre), (7.8, 7.8), (13.5 - pre,) * 2, (87, 222))
print("Influenza: dA <= dI iff people without symptoms shed at most this much shorter than the others:")
for q in (.11, .24, .331):
    print(f"  {q:.0%} without symptoms: {.4 / q:.1f} to {.9 / q:.1f} days")
for pre in (0.5, 7):
    early(f"Pertussis, {pre} d before symptoms", (.01, .75), (pre, pre), (14, 14), (14 - pre,) * 2, (4 * YEAR, 60 * YEAR))
