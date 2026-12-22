# Impfung mit Latenzzeit oder zwei Genesungsraten: was nicht geht

22.12.2026, Claude Opus 5.6. Was trägt, steht in `verallgemeinerung/impfung/SATZ.md`, Bezeichnungen von dort. Fall: SAIRS oder SEIRS mit ν > κ.
Gesucht war eine Funktion für beliebig viele Städte. Auch für eine Stadt ist der Fall offen: Theorem 14 in arXiv 2109.05122 behauptet ihn für β_A < γ, also auch für SEIRS, der Beweis hat aber nach unserer Lesart eine Lücke
(`pruefungen/pr-073.md`). Widerlegt ist das Theorem damit nicht. Nur Numerik und Rechnung in führender Ordnung.
Die Suchprogramme zu 2 wurden nicht abgelegt.

**1. G(z) mit echten Immunen, G(y) und das Logarithmusglied, Gewicht M(1+n)/(1+nM) vor G(z) und a* vor G(y)** (n = νx*/(γy*), M = a* + y*, μ = 0). Passt zu beiden Grenzfällen ν = 0 und ν → ∞ und hielt in 4.800 zufälligen
Parametersätzen. Es bricht nahe R0 = 1 (M klein, nM um 1): Sind dort viele im zweiten Stadium und zugleich x < x*, z > z*, dann wächst V. `sairs.py first` findet es ab M = 10^(−5).

**2. Dieselben drei Glieder mit freien Gewichten.** Für M → 0 bei festem nM widersprechen sich zwei Forderungen. Zustände fast ohne y verlangen das Gewicht 1 vor G(z), Zustände mit viel y ein kleineres, sobald a* deutlich größer als y* ist.
In einem Raster mit M = 10^(−5), x* = 0,9, a*/y* = 30, n = 10^5 passte kein Gewicht. Grund: Nahe der Schwelle muss die Vergleichsgröße z selbst klein sein, die Zahl der Immunen ist es bei Impfung nicht.

**3. Verschobenes z mit Gewicht ϱ für y** (Abschnitt 7 dort). z wird klein nahe der Schwelle. Nicht widerlegt, aber die Ungleichung für eine Stadt ist nicht bewiesen. Hindernis: Die Rückkehr aus a ist der dritte Term neben denen aus Pull Request 46,
und die Reserve steckt je nach Zustand in h(u/s) oder im Logarithmusglied. Für ν > γ ist die Ungleichung falsch.

**Nächster Schritt, falls gewünscht:** Bei festem Zustand (s, u, 1 + θ(ρ − 1)) und festem x*, M ist die Ungleichung im Fall m = 0 linear in e und, mit größtmöglichem e, stückweise linear in ŷ* (nach Erweitern mit einem positiven Nenner).
Damit bleiben nur Ecken zu prüfen, jede mit weniger Variablen. Das ist nur skizziert, nicht ausgeführt.
