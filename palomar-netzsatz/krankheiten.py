#!/usr/bin/env python3
"""How fast may people be vaccinated so that "gamma + nu <= deltaI" holds, for published ranges of disease rates?

This is the second condition of the theorem `convergence`. The first one, deltaA <= deltaI, always holds if stage A is a latent
period, because nobody recovers from it. Standard library only. All durations are in days. Sources: see KRANKHEITEN.md.
"""
from math import log

YEAR = 365.25
MONTH = YEAR / 12


def vaccination_limit(name, after, immunity):
    """Fastest vaccination with g + nu <= dI, where dI = 1 / after. Then the size of dA does not matter."""
    nu = 1 / after - 1 / immunity
    print(f"{name:34s} after onset <= {after:4.1f} d, immunity >= {immunity:5.0f} d: nu <= {nu:.1%} of the "
          f"susceptible per day, i.e. half of them in >= {log(2) / nu:4.1f} d")


for days in (None, 60):  # published immunity, and a pessimistic value for all
    vaccination_limit("Covid-19, culture", 9, days or 7.7 * MONTH)
    vaccination_limit("Covid-19, PCR", 15.8, days or 7.7 * MONTH)
    vaccination_limit("RSV, all ages", 13.5, days or 87)
    vaccination_limit("RSV, infants", 18, days or 87)
    vaccination_limit("Influenza", 5.29, days or 5 * YEAR)
    vaccination_limit("Pertussis", 15, days or 4 * YEAR)
print(f"Israel, 29 December 2020: {150_000 / 9.3e6:.1%} of the population per day")
print(f"Israel, first 12 days: {-log(1 - .11) / 12:.1%} of the unvaccinated per day on average")
