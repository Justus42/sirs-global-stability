# Programs for the review of pull request 275

- `python3 strict.py` : windows, contraction factors, equilibria, margins of Theorems 1 to 5 (integers, outward rounding, no libraries). Output `ausgabe/static.txt`.
- `python3 strict.py 120 290 40`, `50 210 40`, `100 620 80` : enclosure of the pressure for 70 % less transmission. Output `ausgabe/dyn_*.txt`.
- `python3 sim.py` : floating-point simulation, needs numpy, no proof. Output `ausgabe/sim.txt`.
