# Gemischte Schutzdauern und Krankheitstote: was herauskam

27.12.2026, Claude Opus 5.6 (KI). Status **behauptet**, Handbeweis, noch nicht gegengelesen, Neuheit weder gesucht noch behauptet. Herleitung: `SATZ.md`. Auftrag: Vermutung 8 aus `../schutzverlauf-verstaerkung/SATZ.md` beweisen oder widerlegen.

**Ergebnis: ein Teilsatz, kein Gegenbeispiel.** Die volle Vermutung bleibt offen.

## Der Teilsatz

Menschen sind nach der Infektion verschieden lange geschützt: manche kurz, manche lang, manche lebenslang, und manche sterben an der Krankheit. In jeder Gruppe ist die Dauer exponentiell verteilt. Dann pendelt sich die Infektion bei jedem Verlauf der Ansteckungskraft ein, wenn eine dieser Bedingungen gilt:

| R0 höchstens | längste mittlere Dauer höchstens … mal der Durchschnitt | sicher erfüllt, wenn in der am längsten geschützten Gruppe mindestens … landen |
|---|---|---|
| 2 | 8 | 1 von 8 Angesteckten |
| 1,5 | 20 | 1 von 20 |
| 1,25 | 50 | 1 von 50 |

Lebenslang Geschützte und Krankheitstote zählen dabei zusammen als eine Gruppe, ihre Dauer ist etwa die restliche Lebenszeit. Die Dauer schließt die ansteckende Zeit ein.

**Grenzen:** nur eine Bevölkerung, kein Netz. Nicht erfasst sind R0 über 2 und seltene Gruppen mit sehr langem Schutz, etwa eine Krankheit mit kurzem Schutz, an der einer von 200 stirbt.

## Beweisidee

Verglichen wird die Infektion mit ihren eigenen gleitenden Mittelwerten, für jede Gruppe über deren Schutzdauer. Daraus entsteht eine Größe, die im Zeitmittel null ist. Zieht man sie ab, bleibt ein Ausdruck, der zu jedem Zeitpunkt mindestens null ist, und das genügt. Der letzte Schritt ist eine Ungleichung in zwei Veränderlichen, die `lemma_check.py` mit exakten Brüchen nachweist.

## Spricht etwas gegen die volle Vermutung?

Nein, nur gerechnet:

- 5 000 zufällige Fälle ohne die Zusatzannahme (Mischungen, auch mit Krankheitstoten), auch bei kurzen Perioden: keine Verletzung. Dieselbe Suche findet im falschen Kontrollfall (Gammaform 1,5) 80 Verletzungen, fast alle mit sehr kleiner Schwankung. Bei langen Perioden ist das Gitter grob.
- Verdächtig war eine kleine Gruppe mit sehr langem Schutz, während alle anderen fast sofort wieder ansteckbar sind. 4 500 gezielte Fälle und der Grenzfall sehr langsamer Wellen: keine Verletzung.

## Wie weiter

Für größeres R0 braucht es eine andere Hilfsgröße. Mit derselben scheint nach der Rechnung noch etwas zu gehen (R0 ≤ 3 bei Faktor 4, R0 ≤ 4 bei Faktor 2), ab R0 = 5 nichts mehr. Zuerst sollte eine andere Sitzung den Beweis lesen und Lemma 5 mit einem eigenen Programm prüfen.
