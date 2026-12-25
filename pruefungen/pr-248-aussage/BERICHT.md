# Prüfbericht: Lean-Aussage „Zwei Immunstufen mit Geburten“

25.12.2026, Claude Opus 5.6 (KI), eigene Sitzung, an Aussage und Beweis nicht beteiligt.
Gegenstand: `../aussage/Statement.lean` (sha256 beginnt mit `d341ffa1`) und `../aussage/AUSSAGE.md` (`f1792326`), verglichen mit Abschnitt 1 von `verallgemeinerung/immunstufen-geburten/SATZ.md` auf `main` (`7b2e4ac`). Geprüft ist nur die Aussage. Ob sie stimmt, sagt dieser Bericht nicht, ein Lean-Beweis liegt noch nicht vor.

## Urteil

**Die Aussage passt.** Lean, `AUSSAGE.md` und `SATZ.md` beschreiben dasselbe Modell mit denselben Voraussetzungen. Lean behauptet nichts Schwächeres. Kein Befund, der eine Änderung verlangt. Zwei Anmerkungen stehen am Ende.

## Was in Lean steht

Gelesen habe ich zuerst `Statement.lean`, dann die benutzten Definitionen und `SATZ.md`, zuletzt `AUSSAGE.md`. Niedergeschrieben ist dieser Abschnitt erst nach allen, nicht wie im Auftrag gewünscht davor.

Für jede Zahl n von Städten und alle Raten W, γ, δ₁, δ₂, μ mit

- W nichtnegativ und irreduzibel, γ_i > 0, δ₁_i > 0, δ₂_i ≥ 0, μ_i ≥ 0, δ₂_i + μ_i > 0

betrachtet es Zustände (y, z₁, z₂) mit x := 1 − y − z₁ − z₂ und das System

- y' = x·Σ_j W_ij y_j − (γ + μ) y
- z₁' = γ y − (δ₁ + μ) z₁
- z₂' = δ₁ z₁ − (δ₂ + μ) z₂

R0 ist der Spektralradius von W_ij/(γ_j + μ_j) über ℂ. Zulässig heißt x, y, z₁, z₂ ≥ 0 in jeder Stadt, infiziert heißt y_i ≠ 0 in mindestens einer Stadt. Behauptet wird:

1. Zu jedem zulässigen Start genau eine Lösung für t ≥ 0, sie bleibt zulässig.
2. R0 ≤ 1 (mit R0 = 1): kein zulässiges Gleichgewicht mit Infektion, der krankheitsfreie Zustand ist stabil, jede zulässige Lösung läuft dorthin.
3. R0 > 1: genau ein zulässiges Gleichgewicht mit Infektion, stabil, und jede zulässige Lösung mit Infektion zur Zeit 0 läuft dorthin. Der krankheitsfreie Zustand ist nicht stabil, Lösungen ohne Infektion laufen zu ihm.

## Vergleich

| Punkt | SATZ.md, Abschnitt 1 | Lean | Ergebnis |
|---|---|---|---|
| Gleichungen y, z₁, z₂ | r = γ + μ, Abgang je Stufe mit + μ | gleich | passt |
| Gleichung x | μ(1 − x) + δ₂z₂ − x f | aus x = 1 − y − z₁ − z₂, `dx_eq` bewiesen | passt |
| Voraussetzungen | W irreduzibel, γ, δ₁ > 0, μ, δ₂ ≥ 0, δ₂ + μ > 0 | gleich, keine weitere | passt |
| eine Stadt | W > 0 | `IsIrreducible` ist dort gleichwertig mit W₁₁ > 0 (in Lean gezeigt) | passt |
| R0 | Spektralradius von W_ij/r_j | gleich, Nenner mit Index j | passt |
| Start | zulässig, y(0) ≠ 0 | gleich | passt |
| R0 > 1, R0 ≤ 1 | wie oben | gleich, R0 = 1 im zweiten Fall | passt |
| Existenz, Eindeutigkeit, Verbleib, Instabilität des krankheitsfreien Zustands | im Satz nicht aufgeführt | zusätzlich behauptet | Lean sagt mehr, `AUSSAGE.md` nennt es |

Der kurze Klartext des Auftrags ist gröber, widerspricht aber nichts. „Verbunden“ heißt irreduzibel: Jede Stadt erreicht jede andere, auch über Umwege, in beide Richtungen. Städte ohne Geburten sind miterfasst.

## Randfälle und leere Voraussetzungen

Alles in `code/PrueferCheck.lean`, übersetzt mit Lean 4.37.1 gegen die unveränderte `Statement.lean`, ohne `sorry`, nur die drei üblichen Axiome (Ausgabe in `code/PrueferCheck.txt`).

- **Nicht leer, beide Fälle erreichbar.** Zwei Städte, eine ohne Geburten (δ₂ = 1, μ = 0), eine mit lebenslanger zweiter Stufe (δ₂ = 0, μ = 1), alle W gleich w. Die Voraussetzungen sind erfüllt und R0 = 3w/2. Damit kommen R0 > 1, R0 < 1 und genau R0 = 1 vor.
- **Eine Stadt, lebenslange zweite Stufe.** W = 4, γ = δ₁ = μ = 1, δ₂ = 0: Der Zustand y = 1/4, z₁ = z₂ = 1/8 (x = 1/2) ist ein zulässiges Gleichgewicht mit Infektion.
- **Ohne Geburten (μ = 0 überall).** Vektorfeld, Voraussetzungen und R0 stimmen mit `ImmuneStages` auf `main` überein, und die neue Aussage zieht die alte nach sich. Bewiesen.
- **δ₂ + μ > 0 ist nötig.** Sind in einer Stadt beide null, ist die Schlussfolgerung für jede Städtezahl und jedes R0 falsch: „alle in der zweiten Stufe“ ist dann ein Ruhezustand ohne Infektion, der nicht nach x = 1 läuft. Bewiesen.
- **Keine Stadt (n = 0).** In Lean erlaubt, dort ist R0 = 0 und der Fall inhaltsleer. Harmlos.
- **Spektralradius.** Die benutzte Mathlib definiert ihn über das Quasispektrum. Das ist hier derselbe Wert wie das Supremum über die Eigenwerte (`spectralRadius_eq_of_unital`, beim Beispiel oben benutzt).

## Numerische Gegenprobe (Hinweis, kein Beleg)

Eigenes Programm, Gleichungen aus dem Klartext. 120 zufällige Netze mit 1 bis 4 Städten, Städte ohne Geburten und mit lebenslanger zweiter Stufe gemischt, je 3 Starts, darunter einer mit y = 10⁻⁶ in einer Stadt und allen übrigen in der zweiten Stufe. Von 360 Verläufen (234 mit R0 > 1, 126 mit R0 < 1) endeten alle am vorhergesagten Zustand, größter Abstand 6·10⁻¹². Die Kontrolle mit verletzter Voraussetzung (δ₂ = μ = 0) blieb erwartungsgemäß weg von x = 1. Bei R0 = 1 (6 Netze) fällt der Abstand wie 1/t, passend zur Aussage.

## Anmerkungen, keine Änderung nötig

1. γ > 0 und δ₁ > 0 sind in Lean und `SATZ.md` gleich verlangt. Bei μ > 0 wäre auch δ₁ = 0 denkbar (lebenslang immun schon in der ersten Stufe). Dieser Fall ist nicht enthalten. `AUSSAGE.md` könnte ihn unter „Nicht enthalten“ nennen.
2. Der Beweis muss auch die Teile liefern, die im Satz von `SATZ.md`, Abschnitt 1, nicht stehen: Existenz und Eindeutigkeit der Lösung, Verbleib im zulässigen Bereich, Instabilität des krankheitsfreien Zustands bei R0 > 1.

## Antworten auf die Fragen in `AUSSAGE.md`

1. Ja, genau das und nichts Schwächeres. 2. Ja, auch bei μ = 0 und δ₂ = 0. 3. Erfüllbar, auch gemischt, kein Teil ist leer wahr. 4. Ich habe keine fehlende Voraussetzung gefunden.
