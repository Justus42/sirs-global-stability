# Gemischte Schutzdauern und Krankheitstote: was herauskam

27.12.2026, Claude Opus 5.6 (KI). Status **behauptet**, Handbeweis. Eine andere Sitzung desselben KI-Modells hat ihn gelesen und die Rechenschritte mit einem eigenen Programm bestätigt (`../../pruefungen/pr-400.md`, die erste Fassung bis R0 = 2: `../../pruefungen/pr-396.md`). Ein Mathematiker hat ihn nicht gelesen. Herleitung: `SATZ.md`. Auftrag: Vermutung 8 aus `../schutzverlauf-verstaerkung/SATZ.md` beweisen oder widerlegen.

**Ergebnis: ein Teilsatz, kein Gegenbeispiel.** Die volle Vermutung bleibt offen.

## Der Teilsatz

Nach jeder Ansteckung entscheidet der Zufall neu, ob der Schutz kurz, lang oder lebenslang hält oder ob jemand an der Krankheit stirbt. Es gibt also keine festen Gruppen von Menschen. Bei jeder dieser Möglichkeiten ist die Dauer exponentiell verteilt. Dann pendelt sich die Infektion bei jedem zulässigen Verlauf der Ansteckungskraft ein, wenn eine dieser Bedingungen gilt:

| R0 höchstens | längste mittlere Dauer höchstens … mal der Durchschnitt | sicher erfüllt, wenn auf die längste Dauer mindestens … entfallen |
|---|---|---|
| 3 | 8 | 1 von 8 Ansteckungen |
| 2 | 20 | 1 von 20 |
| 1,5 | 80 | 1 von 80 |
| 1,25 | 300 | 1 von 300 |

Lebenslanger Schutz und Krankheitstod zählen dabei zusammen, ihre Dauer ist etwa die restliche Lebenszeit. Die Dauer schließt die ansteckende Zeit ein.

**Grenzen:** nur eine Bevölkerung, kein Netz. Offen sind R0 über 3 (bis 10 siehe unten, „Wie weiter“), seltene Fälle mit sehr langem Schutz bei größerem R0 (etwa 1 Prozent Krankheitstote bei R0 = 2) und Mischungen ohne eine längste mittlere Dauer.

## Was schon bekannt ist

Bleibt die Ansteckungskraft während der ansteckenden Zeit gleich, ist **mehr** bekannt als hier: Aus Thieme und van den Driessche 1999 folgt das Einpendeln dann für jedes R0 über 1, ohne Bedingung an die Dauern. Das gilt mit Geburten und Todesfällen und ist an der frei zugänglichen Autorenfassung nachgesehen (1.1.2027). Der Teilsatz hier betrifft den beliebigen Verlauf der Ansteckungskraft. Neuheit wird nicht behauptet (`../../literatur/2026-12-27_schutzmischungen-neuheit.md`).

## Beweisidee

Verglichen wird die Infektion mit ihren eigenen gleitenden Mittelwerten, für jede Schutzdauer über deren Länge. Daraus entsteht eine Größe, die im Zeitmittel null ist. Zieht man sie ab, bleibt ein Ausdruck, der zu jedem Zeitpunkt mindestens null ist, und das genügt. Am Ende stehen zwei Ungleichungen in je zwei Veränderlichen, die `lemma_check.py` mit exakten Brüchen nachweist. Neu gegenüber der ersten Fassung ist eine besser gewählte Größe.

## Spricht etwas gegen die volle Vermutung?

Nein, nur gerechnet und mit wenig empfindlichen Suchen:

- 5 000 zufällige Fälle ohne die Zusatzannahme (Mischungen, auch mit Krankheitstoten), auch bei kurzen Perioden: keine Verletzung. Dieselbe Suche findet im falschen Kontrollfall (Gammaform 1,5) nur 80 Verletzungen in 2 500 Läufen. Bei langen Perioden ist das Gitter grob.
- Verdächtig war seltener sehr langer Schutz, während alle anderen fast sofort wieder ansteckbar sind. 4 500 gezielte Fälle und der Grenzfall sehr langsamer Wellen: keine Verletzung.
- Auch die eigene Suche des Prüfers fand keine.

## Wie weiter

*Nachtrag 1.1.2027:* Mit einer anderen Hilfsgröße geht es bis R0 = 10, mit strengerer Bedingung an die längste Gruppe (`ERWEITERUNG.md`). Es genügt, wenn auf die längste Dauer der Anteil (R0−1)/(R0+8) entfällt, bei R0 = 5 also 31 %, bei R0 = 10 die Hälfte. Dieser Satz ist in Lean bewiesen und geprüft (`../schutzverlauf-mischungen-lean/BEWEIS.md`). Inzwischen gibt es einen Beweis für jedes R0 und ohne Bedingung an die längste Gruppe, also auch für sehr seltene lange Dauern (`../schutzverlauf-mischungen-alle/SATZ.md`, Stand dort). Ob der Satz in einen Eintrag kommt, entscheidet Justus.
