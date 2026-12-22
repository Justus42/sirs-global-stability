# Status

Eine Bildschirmseite. Führt der Koordinator. Stand 22.12.2026.

- **Hauptergebnis: Die Vermutung von Gatti und Como ist in Lean bewiesen und nach Abschnitt 4 geprüft** (`pruefungen/pr-026.md`).
- **Stufen:** Die Kriterien aller Stufen bis 4 sind erfüllt. **Runden verbraucht:** 3 von 12.

## Hauptsatz

`SIRS.globalStabilityConjecture` in `lean/SIRS/Global/Main.lean`, Klartext in `stufe4/vermutung/LEAN.md`.

**Voraussetzungen, mehr nicht:** beliebig viele Städte (endlich), W nichtnegativ und irreduzibel, alle γ_i, δ_i > 0, R0 > 1.
**Aussage:** Es gibt genau ein endemisches Gleichgewicht, und jede Lösung mit zulässigem Start und mindestens einer infizierten Stadt läuft
dorthin. Dass es zu jedem solchen Start genau eine Lösung gibt, ist mitbewiesen.

**Was man dazu wissen muss:**

- Beweis, Prüfung und Texte stammen von KI (Claude Opus 5.6). **Kein Mathematiker hat das gelesen.**
- Verfasser und Prüfer sind dasselbe Modell und können dieselben blinden Flecken haben. Zwei fremde Prüfprogramme (`nanoda`, `con-ron`) haben
  den Lean-Beweis angenommen. Ob die Aussage das Modell der Arbeit trifft, hat nur der Prüfer mit dem Original verglichen.
- **Neuheit nicht belegt.** Ein früherer Beweis wurde nicht gefunden, das heißt nicht „neu“. Teile der Methode sind bekannt. Lücken der Suche: MathSciNet,
  zbMATH und Google Scholar nicht durchsucht, mehrere einschlägige Arbeiten ungelesen (`literatur/2026-12-22_hauptergebnis.md`).
- Bewiesen ist die Konvergenz. Dass kleine Störungen klein bleiben (lokale Stabilität), steht nicht im Lean-Satz. Laut Prüfer ist das Theorem 3(ii) der Arbeit
  von Gatti und Como. „Global asymptotisch stabil“ braucht beides.

## Weitere geprüfte Sätze

Alle sind Sonderfälle des Hauptsatzes oder Bausteine dafür: Konvergenz bei zwei Städten unter δ_i ≥ ¾ γ_i, Q-Bedingung, B0 oder B (`pr-009`, `pr-010`, `pr-013`, `pr-019`),
bei beliebig vielen Städten unter δ_i ≥ γ_i oder Bedingung S (`pr-014`), Existenz von Lösungen und Gleichgewicht (`pr-013`), eine Stadt (`pr-002`).

## Behauptet

- **Zwei Handbeweise der ganzen Vermutung**, ein Prüfer fand jeweils keinen Fehler, der den Satz berührt: Funktion V (`stufe2/bauform/SATZ.md`, `pr-024`), sie liegt dem Lean-Beweis
  zugrunde, und Zeitmittel (`stufe4/zeitmittel/SATZ.md`, `pr-023`), ein anderer Weg, nicht in Lean.
- **Numerik** (`numerik/NOTIZ.md`): Grenzen der klassischen Bauform. Kein Gegenbeispiel, passend zum Hauptsatz.

## Offen

- Gegenlesen durch einen Mathematiker, Neuheit, `AUSWERTUNG.md`. Vor einer Einreichung liest ein Modell einer anderen Familie gegen (Protokoll, Abschnitt 8).
- **Offen bei Justus:** was mit dem Ergebnis nach außen geschieht.
