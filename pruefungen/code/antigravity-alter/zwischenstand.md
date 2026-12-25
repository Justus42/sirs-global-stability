# Zwischenstand der unabhängigen Gegenlese (vor Lesen von pr-275, pr-278 und Aussage-Prüfungen)

Stand: 25.12.2026, vor Vergleich mit den internen Prüfberichten.

## Block A: `verallgemeinerung/altersstruktur-zwei-niveaus/BEWEIS.md`
- **Vorläufiges Urteil:** stimmt mit Lücken (Kernbeweise Satz 1, 2, 3, 5 und OIK-2019-Voraussetzungen stimmen vollständig; nur kleinere Begründungslücken/Ungenauigkeiten).
- **Mit Fehlerschranken geprüft (`block_a_verify.py`, eigene 80-stellige Decimal-Intervallrechnung `iv.py`):** Alle Zahlenschranken in Lemma 1, Lemma 2, Satz 1 (inkl. R0, vier Intervalle, J_A, J_M, J_B), Satz 2, Satz 3 (dV, dq, OIK-Abstand), Satz 4 (M=1000), Satz 5 (Fall 1 und 2) bestätigt.
- **Selbst hergeleitet:** Formel (1), (3), R0 = G'(0) (identisch mit OIK (3.21)), partielle Ableitungen für Lemma 2, E_{n+1} <= q E_n, lineare Instabilität von J_M (auch für vorzeichenwechselndes k in L^1 gültig), Satz 2, Satz 3 (inkl. κ-Störungsschranke), Satz 4, Satz 5.
- **Kleine Befunde:**
  1. Satz 3, R0 > 1 (Z. 132): „streng kleiner“ wird nicht explizit begründet (folgt aus s(τ) ≥ exp(-‖b̃‖∞ J τ) > 0, also s < 1 für τ > inf{ξ: ∫_0^ξ b̃ > 0}).
  2. Abschnitt 1 (Z. 16): „J ist stetig“ gilt für min(V, 1/20) und stetiges θ(t), nicht für beliebiges unstetiges messbares θ(t).
  3. Satz 4 (Z. 152): Störung der Mücken-/Menschenzahl („kommt ein Störterm hinzu, der von selbst gegen 0 geht, das ändert nichts“) ist nur skizziert, nicht ausgeführt.
  4. Satz 1, Teil 1 (Z. 89): Terme mit e in G'(J) auf [1/5, 9/5] — der erste e-Term ist sogar positiv, der negative Anteil aus 4u(1-u)e ist höchstens 404 e^{-80} < 2000 e^{-80} < 10^{-6}.
  5. `measure.py`-Zellentabelle (Z. 172–176) nicht mit eigener Intervallrechnung nachgerechnet.
- **OIK 2019 (10.3934/mbe.2019304):** Abschnitte 1 bis 4.2 (S. 1–19, bis Theorem 4.8) im Volltext von aimspress.com gelesen. Alle dortigen Voraussetzungen (Abschnitt 2.1, Annahmen 3.3.1, 3.3.2, 3.8) sind für b̃ = max(b, 10^{-8}) erfüllt. Seiten ab S. 19 (Abschnitt 4.3 ff., inkl. Abschnitt 8) wegen Tool-Kürzung nicht geprüft.

## Block B: `verallgemeinerung/altersstruktur-lange-immunitaet/BEWEIS.md` (Satz 3 & Hilfssatz)
- **Vorläufiges Urteil:** stimmt mit Lücken (Eigenwerte, R0, c und J·max(b)-Schranken streng mit eigener Intervallrechnung bestätigt; Hilfssatz bis auf Randfall w = 0 schlüssig; nichtlineare Instabilitätsübertragung nur über Zitat).
- **Selbst hergeleitet:** Charakteristische Gleichung F(z) = ∫ H j - ∫ H i* = 0 (Normierung δJ = J*), äquivalent zu OIK (4.26). Alle Ableitungen und Vorzeichen im Hilfssatz (`altersstruktur-realismus/BERICHT.md`, Abschnitt 3) nachgerechnet.
- **Mit Fehlerschranken geprüft (`block_b_verify.py`, Krawczyk/Banach-Kontraktion auf Kreisscheibe in ℂ, Re-Run nach `copy_negate`-Fix läuft):** M10, M5, M2 haben alle R0 > 1 und je eine eindeutig zertifizierte Nullstelle mit Re(z*) > 0.
- **Kleine Befunde:**
  1. Hilfssatz (Z. 41): Für max w = 0 existiert kein endliches optimales c > 0 (Grenzfall c → ∞ liefert g ≥ λ). Für M10, M5, M2 kein Problem, da w > 0 konstant.
  2. Hilfssatz (Z. 53): Begründung des strengen Fallens Φ'(J) < 0 ist knapp (braucht τ > inf{ξ: ∫_0^ξ b > 0} und R0 > 1).
  3. Übertragung von Re(z*) > 0 auf nichtlineare Instabilität (Satz 3) ist nicht explizit ausgeführt (in OIK 4.2 liefert Lemma 4.7 Spektralcharakterisierung).
  4. Hilfssatz hat laut Text Status `behauptet` (kein Lean).

## Block C: `lean/SIRS/AgeStructure/{Statement,UniqueStatement,ConvergenceStatement}.lean`
- **Vorläufiges Urteil:** stimmt.
- **Prüfung:** Modell, Voraussetzungen, Separable, nextGen/HasR0, rates B, slowRates B, IsEquilibrium/AE, IsSolution/AE stimmen mit OIK 2019 (S. 1–19) und den drei BEWEIS.md überein. Keine sorry/axiom/admit/native_decide in den drei Statement-Dateien.
- **Kleine Befunde:**
  1. Punktweise Schranken/Produktform und Borel-Messbarkeit in Lean statt f.ü./Lebesgue in OIK 2019 (in `UniqueStatement.lean` und `eindeutig-lean/BEWEIS.md` offengelegt, in `gegenbeispiel-lean/BEWEIS.md` nicht erwähnt — dort verschärft es aber das Gegenbeispiel).
  2. OIK 2019 schreibt μ ∈ L¹_loc,+(0, ω), meint aber wegen (2.4) ∫_0^a μ offenbar L¹_loc,+[0, ω); Lean verlangt korrekt `IntervalIntegrable μ volume 0 a`.
  3. `UniqueStatement.lean` enthält keinen eigenen Zeugen für R0 ≤ 1 (liegt laut BEWEIS.md in `pruefungen/code/pr-273/Gegen.lean`).
  4. `Statement.lean` Z. 22–24 verweist auf Abschnitt 8 von OIK 2019 — wegen PDF-Kürzung ab S. 19 nicht geprüft.
  5. `ConvergenceStatement.lean` Z. 16: Docstring „limit for t → 0“ etwas ungenau (in `IsSolutionAE` wird nur `0 < c + a` verlangt).
